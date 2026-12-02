"""The n=12 ladder campaign: the LP/MILP greedy at every s = 1, 2, ... until COLLAPSE.
The sparse-incidence form (the dense 531K x 1900 matrix would need ~8GB; the sparse form:
~15M non-zeros ~= 180MB). The third window: the ceiling-sequence's third point (3, 6, 13, ?)
and the integral-region's n-dependence."""
import sys as _sys
import json as _json
import itertools
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 12
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)
print("SAT_12: ON", sum(T.values()), "OFF", (1 << n) - sum(T.values()), flush=True)

def admissible(off_pts):
    return [''.join(p) for p in itertools.product('*01', repeat=n)
            if not any(covers(p, o) for o in off_pts)]

on_index_cache = {}

def build_sparse(on_pts, pats):
    """the sparse incidence: rows = patterns, cols = ON points.
    The fast form: per pattern, enumerate the stars' 0/1 fills (2^stars points covered);
    the total across all patterns is 3^n, so this is linear in the pattern count overall."""
    on_index = {x: i for i, x in enumerate(on_pts)}
    rows, cols = [], []
    for j, p in enumerate(pats):
        stars = [i for i in range(n) if p[i] == '*']
        fixed = [(i, p[i]) for i in range(n) if p[i] != '*']
        for fill in itertools.product('01', repeat=len(stars)):
            bits = list(p)
            for pos, b in zip(stars, fill):
                bits[pos] = b
            i = on_index.get(''.join(bits))
            if i is not None:
                rows.append(j); cols.append(i)
    data = np.ones(len(rows), dtype=float)
    return sp.csr_matrix((data, (rows, cols)), shape=(len(pats), len(on_pts)))

def packing_lp(on_pts, off_pts):
    pats = admissible(off_pts)
    k = len(on_pts)
    if k == 0:
        return 0.0, {}, pats
    A = build_sparse(on_pts, pats)
    res = linprog(c=-np.ones(k), A_ub=A, b_ub=np.ones(len(pats)),
                  bounds=[(0, None)] * k, method='highs')
    w = {x: float(res.x[i]) for i, x in enumerate(on_pts)}
    return -float(res.fun), w

def integer_cover(on_pts, off_pts, s):
    pats = admissible(off_pts)
    k, m = len(on_pts), len(pats)
    A_pt = build_sparse(on_pts, pats)
    A = A_pt.T.tocsr()
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success:
        return [pats[j] for j in range(m) if res.x[j] > 0.5]
    return None

S0 = int(_sys.argv[1]) if len(_sys.argv) > 1 else 1
for s in range(S0, 30):
    A = []
    verdict = None
    nu_out, w_out = None, None
    for step in range(1200):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [x for x in inputs if T[x] == 1]
            A.append(errs[0])
            continue
        nu, w = packing_lp(on_pts, off_pts)
        if nu is not None and nu > s:
            verdict = f'WITNESS (nu* = {round(nu, 3)} > {s})'
            nu_out, w_out = nu, w
            break
        cover = integer_cover(on_pts, off_pts, s)
        if cover is None:
            verdict = f'WITNESS (no integer {s}-cover)'
            break
        errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
        if not errs:
            verdict = 'COLLAPSE'
            print(f"s={s}: COLLAPSE - the full-correct {s}-term DNF: {cover}", flush=True)
            break
        A.append(errs[0])
    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)})", flush=True)
    with open('record/data/rung_n12_results.jsonl', 'a', encoding='utf-8') as _f:
        _f.write(_json.dumps({'s': s, 'verdict': verdict, 'A': A, 'nu': nu_out, 'w': w_out}) + chr(10))
    if nu_out is not None:
        sep = [x for x in on_pts if w_out.get(x, 0) > 0.4]
        print(f"   non-zero-weight points ({len(sep)}): {sep}", flush=True)
    if verdict and verdict.startswith('COLLAPSE'):
        print(f"THE n={n} LADDER TERMINATES AT s={s}: COLLAPSE.", flush=True)
        break
print("CAMPAIGN COMPLETE", flush=True)
