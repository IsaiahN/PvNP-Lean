"""THE SHAPE-CATALOG (run 219, rev 2): the per-rung NEW-shape-families via the EXACT
zero-cut MILP cover-checks (the 10-hour backtracking search replaced - the same answers,
orders faster). The construction-rule's prediction-check: does the shape-family
entry-order predict the rungs' new points without running the cover?
Usage: python catalog_shapes2.py [n] [smax]   (default: 10 12)
"""
import sys, json, itertools
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = N
T = {}
for i in range(1 << n):
    x = format(i, f'0{n}b')
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
inputs = sorted(T)

def covers_mask_vec(pats, on_pts):
    nn = len(pats[0]) if pats else n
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

def build_sparse(on_pts, pats):
    k, m = len(on_pts), len(pats)
    rows, cols, data = [], [], []
    for j, p in enumerate(pats):
        stars = [i for i in range(n) if p[i] == '*']
        fixed = [(i, p[i]) for i in range(n) if p[i] != '*']
        for ki, x in enumerate(on_pts):
            if all((x[i] == '1') == (v == '1') for i, v in fixed):
                rows.append(ki); cols.append(j); data.append(1)
    return sp.csr_matrix((data, (rows, cols)), shape=(k, m))

def min_cover(on_pts, off_pts):
    """The minimum integer cover of the ON points by the OFF-consistent patterns;
    None if the MILP fails. The size = len(cover)."""
    pats0 = [''.join(p) for p in itertools.product('*01', repeat=n)
             if not any(covers(p, o) for o in off_pts)]
    keep = covers_mask_vec(pats0, on_pts)
    pats = [p for j, p in enumerate(pats0) if keep[j]]
    k, m = len(on_pts), len(pats)
    if m == 0:
        return None
    A_pt = build_sparse(on_pts, pats)
    A = A_pt.tocsr()
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success:
        return [pats[j] for j in range(m) if res.x[j] > 0.5]
    return None

# ---------- the shape-layer ----------
def shape_of(tree):
    if tree is None:
        return 'FAIL'
    k = tree[0]
    if k == 'var':
        return 'V'
    if k == 'false':
        return 'F'
    if k == 'not':
        return 'N(' + shape_of(tree[1]) + ')'
    if k == 'and':
        return 'A(' + shape_of(tree[1]) + ',' + shape_of(tree[2]) + ')'
    if k == 'or':
        return 'O(' + shape_of(tree[1]) + ',' + shape_of(tree[2]) + ')'
    return '?'

def neg_depth(tree):
    if tree is None:
        return 0
    k = tree[0]
    if k == 'not':
        return 1 + neg_depth(tree[1])
    if k in ('and', 'or'):
        return max(neg_depth(tree[1]), neg_depth(tree[2]))
    return 0

def label(tree):
    if tree is None:
        return 'FAIL'
    return 'ON' if satisfiable(tree) else 'OFF'

# ---------- the greedy per-rung ----------
prev_shapes = set()
out_rows = []
for s in range(1, SMAX + 1):
    A = []
    verdict = None
    min_size = None
    for step in range(600):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [x for x in inputs if T[x] == 1]
            A.append(errs[0])
            continue
        cover = min_cover(on_pts, off_pts)
        if cover is None:
            verdict = 'MILP-FAIL'
            break
        min_size = len(cover)
        if min_size > s:
            verdict = 'WITNESS'
            break
        errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
        if not errs:
            verdict = 'COLLAPSE'
            break
        A.append(errs[0])
    shapes = {}
    for x in A:
        t = parse_prefix(x)
        sh = shape_of(t)
        shapes.setdefault(sh, []).append((x, label(t), neg_depth(t)))
    new_shapes = [sh for sh in shapes if sh not in prev_shapes]
    print(f"rung s={s}: {verdict} | A size {len(A)} | min cover {min_size} | shapes {len(shapes)} distinct, {len(new_shapes)} NEW", flush=True)
    for sh in new_shapes:
        ex = shapes[sh][0]
        print(f"   NEW {sh}  (e.g. {ex[0]} {ex[1]}, negdepth {ex[2]})", flush=True)
    prev_shapes |= set(shapes)
    out_rows.append({'n': n, 's': s, 'verdict': verdict, 'A': A, 'min_cover': min_size,
                     'shapes': {k: v for k, v in shapes.items()}, 'new': new_shapes})
    if verdict == 'COLLAPSE':
        break

with open('record/data/shape_catalog_results.jsonl', 'a', encoding='utf-8') as f:
    for r in out_rows:
        f.write(json.dumps(r) + '\n')
print('CATALOG COMPLETE', flush=True)
