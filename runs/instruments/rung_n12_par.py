"""The n=12 ladder campaign, PARALLEL-SWEEP form (run 215, rev 4).
The greedy is self-contained per-s, so the rungs are independent. The orchestrator spawns
each rung as its own SUBPROCESS (the single-mode run); a wave-queue caps the concurrency.
Usage: python rung_n12_par.py [S0] [S1] [workers]  (default: 9 .. 21, 4)
"""
import os
import subprocess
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
    pats0 = admissible(off_pts)
    keep = covers_mask_vec(pats0, on_pts)
    pats = [p for j, p in enumerate(pats0) if keep[j]]
    k = len(on_pts)
    if k == 0:
        return 0.0, {}, pats
    A = build_sparse(on_pts, pats)
    res = linprog(c=-np.ones(k), A_ub=A, b_ub=np.ones(len(pats)),
                  bounds=[(0, None)] * k, method='highs')
    w = {x: float(res.x[i]) for i, x in enumerate(on_pts)}
    return -float(res.fun), w

def covers_mask_vec(pats, on_pts):
    """The boolean vector: which patterns cover at least one ON point (the exact
    zero-cut filter; verified: the feasible sets and the optimal values unchanged)."""
    import numpy as np
    nn = len(pats[0]) if pats else 12
    Z = np.zeros(len(pats), dtype=np.uint32)
    O = np.zeros(len(pats), dtype=np.uint32)
    for j, p in enumerate(pats):
        for i, c in enumerate(p):
            if c == '0':
                Z[j] |= np.uint32(1 << (nn - 1 - i))
            elif c == '1':
                O[j] |= np.uint32(1 << (nn - 1 - i))
    keep = np.zeros(len(pats), dtype=bool)
    for x in on_pts:
        xb = 0
        for i, c in enumerate(x):
            if c == '1':
                xb |= 1 << (nn - 1 - i)
        xb = np.uint32(xb)
        keep |= ((Z & xb) == 0) & ((O & ~xb) == 0)
    return keep

def integer_cover(on_pts, off_pts, s):
    pats = admissible(off_pts)
    keep = covers_mask_vec(pats, on_pts)
    pats = [p for j, p in enumerate(pats) if keep[j]]
    k, m = len(on_pts), len(pats)
    A_pt = build_sparse(on_pts, pats)
    A = A_pt.T.tocsr()
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success:
        return [pats[j] for j in range(m) if res.x[j] > 0.5]
    return None

def run_s(s):
    A = []
    verdict = None
    nu_out, w_out = None, None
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
    sep = [x for x in on_pts if w_out and w_out.get(x, 0) > 0.4]
    r = {'s': s, 'verdict': verdict, 'A': A, 'nu': nu_out, 'w': w_out,
         'on': len(on_pts), 'off': len(off_pts), 'sep': sep}
    with open('record/data/rung_n12_results.jsonl', 'a', encoding='utf-8') as f:
        f.write(_json.dumps(r) + '\n')
    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)})", flush=True)
    if sep:
        print(f"   non-zero-weight points ({len(sep)}): {sep}", flush=True)
    return r


if __name__ == '__main__':
    S0 = int(_sys.argv[1]) if len(_sys.argv) > 1 else 9
    S1 = int(_sys.argv[2]) if len(_sys.argv) > 2 else 21
    W = int(_sys.argv[3]) if len(_sys.argv) > 3 else 4
    if S1 - S0 == 1:
        run_s(S0)
    else:
        print(f'THE PARALLEL SWEEP: s = {S0}..{S1 - 1}, {W} concurrent workers', flush=True)
        import time as _t
        pending = list(range(S0, S1))
        running = []
        while pending or running:
            while pending and len(running) < W:
                k = pending.pop(0)
                p = subprocess.Popen([_sys.executable, os.path.abspath(_sys.argv[0]), str(k), str(k + 1)])
                running.append((k, p))
            still = []
            for k, p in running:
                if p.poll() is None:
                    still.append((k, p))
                elif p.returncode != 0:
                    print(f's={k}: EXITED {p.returncode}', flush=True)
            running = still
            if pending or running:
                _t.sleep(5)
        print('SWEEP COMPLETE', flush=True)
