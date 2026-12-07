#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""THE n=10 STRATA DATA REGENERATION + GROUND TRUTH (the run-194 pipeline, rung_n10.py's
exact greedy, s=1..11, dumping the full certificate split per stratum).

For each s: sep = the separated ON set (the LP's weight-1 points, expected exactly s+1),
on = A's ON-labeled points, off = A's OFF-labeled points. Then the FULL 3^10 = 59,049
pattern scan per stratum (the receipt's ground truth): every pattern either errs on an
OFF point or covers at most 1 separated point (the mass s+1 > s route).
NO P=NP CLAIM: toy stratum content, the filters are never verdicts.
"""
import itertools, json, sys
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

src = open(r'C:\Users\Admin\Desktop\decode\run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 10
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)
print(f"SAT_10: ON {sum(T.values())} OFF {(1 << n) - sum(T.values())}", flush=True)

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

STRATA_FULL = {}
for s in range(1, 12):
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
            break
        A.append(errs[0])
    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    sep = sorted(x for x in on_pts if w_out is not None and w_out.get(x, 0) > 0.5)
    STRATA_FULL[s] = dict(verdict=verdict, sep=sep, on=on_pts, off=off_pts)
    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)}) "
          f"| sep ({len(sep)}): {sep}", flush=True)
    if verdict is None or verdict.startswith('COLLAPSE'):
        break

# ---- the FULL SCAN ground truth per stratum (3^10 patterns) ----
def lit_sat(l, b):
    if l == '0': return not b
    if l == '1': return b
    return True

def term_sat(t, a):
    return all(lit_sat(t[i], a[i]) for i in range(len(t)))

def pat_of(j):
    out = []
    for _ in range(n):
        out.append(str(j % 3))
        j //= 3
    return ''.join(out)

MAPS = {}
for s in sorted(STRATA_FULL):
    d = STRATA_FULL[s]
    sep, off = d['sep'], d['off']
    total = len(sep)
    fails = []
    maxload = 0
    for j in range(3 ** n):
        p = pat_of(j)
        hits_off = any(term_sat(p, o) for o in off)
        if hits_off:
            continue
        load = sum(1 for q in sep if term_sat(p, q))
        maxload = max(maxload, load)
        if load > 1:
            fails.append(j)
    leaf = len(off) * n + total * n
    MAPS[s] = dict(s=s, sep=total, off=len(off), total=total, mass_ok=total > s,
                   size=len(sep) + len(off), size_bound=2 * (s + 1),
                   scan_fails=len(fails), max_admissible_load=maxload,
                   leaf_evals=leaf, patterns=3 ** n)
    print(f"SCAN s={s}: total={total}>{s}={total > s} scan_fails={len(fails)} "
          f"max_admissible_load={maxload} size={len(sep) + len(off)} "
          f"vs 2(s+1)={2 * (s + 1)} leaf_evals={leaf}", flush=True)
    if fails:
        print(f"  !! FAILS: {fails[:10]}", flush=True)

with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata.json', 'w') as f:
    json.dump({str(k): v for k, v in STRATA_FULL.items()}, f)
with open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_scan_maps.json', 'w') as f:
    json.dump({str(k): v for k, v in MAPS.items()}, f)
print("DUMPED n10_strata.json + n10_scan_maps.json", flush=True)
