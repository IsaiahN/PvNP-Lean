"""RUNG extraction, LP/MILP-driven (from run 190's final architecture).

Per greedy step:
  1. enumerate ALL admissible subcubes (3^8 scan, avoiding the OFF points);
  2. solve the FRACTIONAL PACKING LP:  max sum(w_x)  s.t.  every admissible cube C has
     sum_{x in C} w_x <= 1,  w >= 0.   Value nu*.
       - nu* > s  =>  no s-cover exists (weak duality: an s-cover gives mass <= s < nu*)
         => WITNESS, and the optimal w IS the dual-certificate weight vector (Move 2's data).
  3. otherwise solve the INTEGER cover MILP:  min sum(y_C)  s.t.  every ON point covered,
     y_C in {0,1}.   Optimal > s => WITNESS.  Else the cover errs somewhere: append errs[0].

Validation block: rungs 2 and 3 (the known sets) must come out WITNESS with nu* > s, and the
premature rung-4 set (A7) must come out COVERABLE (nu* <= 4) - confirming the bug story.
"""
import itertools
import sys
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 8
S = int(sys.argv[1]) if len(sys.argv) > 1 else 4

print("=== rung extraction at s =", S, "===")

def admissible(off_pts):
    return [''.join(p) for p in itertools.product('*01', repeat=n)
            if not any(covers(p, o) for o in off_pts)]

def packing_lp(on_pts, off_pts):
    """max sum(w) s.t. for every admissible cube C: sum_{x in C} w_x <= 1, w >= 0.
    returns (nu_star, weights dict, best cubes info)."""
    pats = admissible(off_pts)
    k = len(on_pts)
    if k == 0:
        return 0.0, {}, pats
    # incidence[m][k]: does pattern m cover on-point k
    A = np.array([[1 if covers(p, x) else 0 for x in on_pts] for p in pats], dtype=float)
    # linprog: minimize c.w with A_ub w <= 1  ->  c = -1
    res = linprog(c=-np.ones(k), A_ub=A, b_ub=np.ones(len(pats)),
                  bounds=[(0, None)] * k, method='highs')
    if not res.success:
        return None, None, pats
    w = {x: float(res.x[i]) for i, x in enumerate(on_pts)}
    return -float(res.fun), w, pats

def integer_cover(on_pts, off_pts, s):
    """min sum(y) s.t. every ON point covered, y in {0,1}. Returns the cover list or None."""
    pats = admissible(off_pts)
    k, m = len(on_pts), len(pats)
    A = np.array([[1 if covers(p, x) else 0 for p in pats] for x in on_pts], dtype=float)
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success:
        chosen = [pats[j] for j in range(m) if res.x[j] > 0.5]
        return chosen
    return None

def labels():
    T = {}
    for i in range(1 << n):
        x = format(i, f'0{n}b')
        t = parse_prefix(x)
        T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
    return T

T = labels()
inputs = sorted(T)

# ---------- validation on the known sets ----------
print("=== validation ===")
A5 = ['01000000', '00000000', '10000000', '10100000', '10100100']
nu, w, _ = packing_lp([x for x in A5 if T[x] == 1], [x for x in A5 if T[x] == 0])
print("A5 (rung 2 set) vs s=2: nu* =", round(nu, 3), "weights", {k: round(v, 2) for k, v in w.items()},
      "=> WITNESS:", nu > 2)
A6 = A5 + ['10101000']
nu, w, _ = packing_lp([x for x in A6 if T[x] == 1], [x for x in A6 if T[x] == 0])
print("A6 (rung 3 set) vs s=3: nu* =", round(nu, 3), "weights", {k: round(v, 2) for k, v in w.items()},
      "=> WITNESS:", nu > 3)
A7 = A6 + ['10101001', '11100010']
nu, w, _ = packing_lp([x for x in A7 if T[x] == 1], [x for x in A7 if T[x] == 0])
print("A7 (the false rung-4 set) vs s=4: nu* =", round(nu, 3), "=> coverable:", nu <= 4,
      "(the bug story confirmed)" if nu <= 4 else "!!!")

# ---------- the LP-driven greedy at s=4 ----------
print("=== the s=4 greedy (LP/MILP) ===")
A = []
verdict = None
weights_out = None
for step in range(80):
    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    if not on_pts:
        errs = [x for x in inputs if T[x] == 1]
        print("step", step, "| A empty | seeding with the first ON input", errs[0])
        A.append(errs[0])
        continue
    nu, w, pats = packing_lp(on_pts, off_pts)
    if nu is not None and nu > S:
        verdict = 'WITNESS (dual certificate: nu* > s)'
        weights_out = (nu, w)
        print("step", step, "| A size", len(A), "| nu* =", round(nu, 3), ">", S, "-> WITNESS by weak duality")
        break
    cover = integer_cover(on_pts, off_pts, S)
    if cover is None:
        verdict = 'WITNESS (integer: no s-cover)'
        print("step", step, "| A size", len(A), "| no integer", S, "-cover -> WITNESS")
        break
    errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
    if not errs:
        verdict = 'COLLAPSE'
        print('THE FULL-CORRECT', S, '-TERM DNF:', cover)
        break
    print("step", step, "| A size", len(A), "| nu* =", round(nu, 3), "| cover", len(cover), "terms | adding", errs[0])
    A.append(errs[0])

print("verdict:", verdict, "| A size:", len(A))
print("A =", A)
print("labels:", [T[x] for x in A])
on_pts = [x for x in A if T[x] == 1]
off_pts = [x for x in A if T[x] == 0]
print("ON (%d):" % len(on_pts), on_pts)
print("OFF(%d):" % len(off_pts), off_pts)
if weights_out:
    nu, w = weights_out
    print("DUAL CERTIFICATE: nu* =", round(nu, 4))
    for x in on_pts:
        print("  w[%s] = %.4f" % (x, w[x]))
    print("  sum = %.4f > %d * 1" % (nu, S))
