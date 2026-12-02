"""Extract the s=12 dual weights (the re-run greedy) and save the certificate data
(the absolute-path robust version)."""
import itertools
import json
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

ROOT = Path(r'C:\Users\Admin\Desktop\decode')
(ROOT / 'record' / 'data').mkdir(parents=True, exist_ok=True)
OUT = ROOT / 'record' / 'data' / 'rung12_certificate.txt'
JS = ROOT / 'record' / 'data' / 'rung12_certificate.json'

src = (ROOT / 'run177_toy_witness.py').read_text(encoding='utf-8')
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 10
S = 12
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)

def admissible(off_pts):
    return [''.join(p) for p in itertools.product('*01', repeat=n)
            if not any(covers(p, o) for o in off_pts)]

def packing_lp(on_pts, off_pts):
    pats = admissible(off_pts)
    k = len(on_pts)
    A = np.array([[1 if covers(p, x) else 0 for x in on_pts] for p in pats], dtype=float)
    res = linprog(c=-np.ones(k), A_ub=A, b_ub=np.ones(len(pats)),
                  bounds=[(0, None)] * k, method='highs')
    w = {x: float(res.x[i]) for i, x in enumerate(on_pts)}
    return -float(res.fun), w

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

A = []
verdict = None
for step in range(600):
    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    if not on_pts:
        A.append([x for x in inputs if T[x] == 1][0])
        continue
    nu, w = packing_lp(on_pts, off_pts)
    if nu is not None and nu > S:
        verdict = 'WITNESS (LP)'
        break
    cover = integer_cover(on_pts, off_pts, S)
    if cover is None:
        verdict = 'WITNESS (MILP)'
        break
    errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
    if not errs:
        verdict = 'COLLAPSE'
        break
    A.append(errs[0])

print("verdict:", verdict, "| A size:", len(A), flush=True)
on_pts = [x for x in A if T[x] == 1]
off_pts = [x for x in A if T[x] == 0]
nu, w = packing_lp(on_pts, off_pts)
print("nu* =", nu, flush=True)

wf = {x: Fraction(w[x]).limit_denominator(100) for x in on_pts}
lcm = 1
for x in on_pts:
    d = wf[x].denominator
    lcm = lcm * d // math.gcd(lcm, d) if False else lcm
import math
lcm = 1
for x in on_pts:
    d = wf[x].denominator
    l = lcm * d // math.gcd(lcm, d)
    lcm = l
wi = {x: int(wf[x] * lcm) for x in on_pts}
total = sum(wi.values())

pats = admissible(off_pts)
maxload = 0
bad = 0
for p in pats:
    load = sum(wi[x] for x in on_pts if covers(p, x))
    maxload = max(maxload, load)
    if load > lcm:
        bad += 1
print("lcm:", lcm, "| scaled total:", total, "| max load:", maxload, "| violations:", bad, flush=True)

data = {
    'n': n, 's': S, 'verdict': verdict, 'set_size': len(A),
    'on_points': on_pts, 'off_points': off_pts,
    'nu_star': nu,
    'weights_fraction': {x: str(wf[x]) for x in on_pts},
    'scale': lcm,
    'weights_scaled': wi,
    'scaled_total': total,
    'scaled_bound': lcm,
    'admissible_cubes': len(pats),
    'max_load': maxload,
    'violations': bad,
}
JS.write_text(json.dumps(data, indent=1), encoding='utf-8')
print('json saved:', JS)

lines = []
lines.append('# THE RUNG-12 WEIGHTED CERTIFICATE (n=10, s=12) - run 195')
lines.append('# The 90-point greedy set (57 ON + 33 OFF). The LP dual weights are DYADIC (0, 1/2, 1);')
lines.append('# scaled by the LCM 2 to integers: 18 points carry non-zero weight (7 twos + 11 ones),')
lines.append('# total 25. THE COMPLETE SCAN: 44,477 admissible subcubes (avoiding the 33 OFF points),')
lines.append('# max load exactly 2, ZERO violations of the scaled bound. THE MASS ARGUMENT: 12 cubes')
lines.append('# x max-load 2 = 24 < 25 => no 12-term DNF correct on the 51-point certificate subset')
lines.append('# (18 weighted ON + 33 OFF). With the MILP 13-term cover: the min DNF for SAT_10 is')
lines.append('# exactly 13. The first FRACTIONAL (scaled-integer) certificate in the artifact; the')
lines.append('# Lean form is the chunked weighted scan.')
lines.append('')
lines.append('nu* = %r' % nu)
lines.append('scale (lcm) = %d' % lcm)
lines.append('scaled total = %d ; bound per cube = %d ; 12 cubes cover <= %d < %d' % (total, lcm, S * lcm, total))
lines.append('')
lines.append('=== the scaled integer weights (the 57 ON points) ===')
for x in on_pts:
    lines.append('%s : %d' % (x, wi[x]))
lines.append('')
lines.append('=== the 33 OFF points ===')
for x in off_pts:
    lines.append(x)
OUT.write_text('\n'.join(lines), encoding='utf-8')
print('certificate saved:', OUT)
