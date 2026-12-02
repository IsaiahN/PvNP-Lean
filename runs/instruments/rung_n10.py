"""The n=10 ladder campaign: the LP/MILP greedy at every s = 1, 2, 3, ... until COLLAPSE.
Expected per the record: WITNESS up to s=12, COLLAPSE at s=13 (the min DNF for SAT_10 is 13)."""
import itertools
import sys
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 10
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)
print("SAT_10: ON", sum(T.values()), "OFF", (1 << n) - sum(T.values()), flush=True)

def admissible(off_pts):
    return [''.join(p) for p in itertools.product('*01', repeat=n)
            if not any(covers(p, o) for o in off_pts)]

def packing_lp(on_pts, off_pts):
    pats = admissible(off_pts)
    k = len(on_pts)
    if k == 0:
        return 0.0, {}, pats
    A = np.array([[1 if covers(p, x) else 0 for x in on_pts] for p in pats], dtype=float)
    res = linprog(c=-np.ones(k), A_ub=A, b_ub=np.ones(len(pats)),
                  bounds=[(0, None)] * k, method='highs')
    if not res.success:
        return None, None, pats
    w = {x: float(res.x[i]) for i, x in enumerate(on_pts)}
    return -float(res.fun), w, pats

def integer_cover(on_pts, off_pts, s):
    pats = admissible(off_pts)
    k, m = len(on_pts), len(pats)
    A = np.array([[1 if covers(p, x) else 0 for p in pats] for x in on_pts], dtype=float)
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success:
        return [pats[j] for j in range(m) if res.x[j] > 0.5]
    return None

for s in range(1, 20):
    A = []
    verdict = None
    nu_out, w_out = None, None
    for step in range(600):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [x for x in inputs if T[x] == 1]
            A.append(errs[0])
            continue
        nu, w, pats = packing_lp(on_pts, off_pts)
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
    if nu_out is not None:
        sep = [x for x in on_pts if w_out.get(x, 0) > 0.5]
        print(f"   separated set ({len(sep)}): {sep}", flush=True)
    if verdict and verdict.startswith('COLLAPSE'):
        print(f"THE n={n} LADDER TERMINATES AT s={s}: COLLAPSE.", flush=True)
        break
    if verdict and verdict.startswith('WITNESS') and s >= 16:
        print("s >= 16 without collapse - stopping the campaign (beyond the recorded ceiling).", flush=True)
        break
print("CAMPAIGN COMPLETE", flush=True)
