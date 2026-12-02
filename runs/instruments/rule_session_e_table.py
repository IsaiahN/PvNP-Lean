import sys, json, itertools
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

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

# the n=12 + the n=10 A-sets from the persisted jsonls
sets = {}
for f, tag in [('record/data/rung_n12_results.jsonl', 12), ('record/data/shape_catalog_results.jsonl', 10)]:
    for l in Path(f).read_text(encoding='utf-8').splitlines():
        r = json.loads(l)
        if r.get('n', tag) == tag:
            sets[r['s']] = r['A']

# the n=8 catalog: rebuild fast (the rungs 1..5 via the exact small-window MILP)
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds

def build_window(nn, smax):
    T = {}
    for i in range(1 << nn):
        x = format(i, f'0{nn}b')
        t = parse_prefix(x)
        T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
    inputs = sorted(T)
    def covers_mask_vec(pats, on_pts):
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
            keep |= ((Z & xb) == 0) & ((O & ~np.uint32(xb)) == 0)
        return keep
    def min_cover(on_pts, off_pts):
        pats0 = [''.join(p) for p in itertools.product('*01', repeat=nn)
                 if not any(covers(p, o) for o in off_pts)]
        keep = covers_mask_vec(pats0, on_pts)
        pats = [p for j, p in enumerate(pats0) if keep[j]]
        k, m = len(on_pts), len(pats)
        if m == 0:
            return None
        rows, cols, data = [], [], []
        for j, p in enumerate(pats):
            fixed = [(i, p[i]) for i in range(nn) if p[i] != '*']
            for ki, x in enumerate(on_pts):
                if all((x[i] == '1') == (v == '1') for i, v in fixed):
                    rows.append(ki); cols.append(j); data.append(1)
        A = sp.csr_matrix((data, (rows, cols)), shape=(k, m))
        res = milp(c=np.ones(m),
                   constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
                   integrality=np.ones(m), bounds=Bounds(0, 1))
        if res.success:
            return [pats[j] for j in range(m) if res.x[j] > 0.5]
        return None
    out = {}
    prev = set()
    for s in range(1, smax + 1):
        A = []
        verdict = None
        for step in range(400):
            on_pts = [x for x in A if T[x] == 1]
            off_pts = [x for x in A if T[x] == 0]
            if not on_pts:
                errs = [x for x in inputs if T[x] == 1]
                A.append(errs[0]); continue
            cover = min_cover(on_pts, off_pts)
            if cover is None:
                verdict = 'MILP-FAIL'; break
            if len(cover) > s:
                verdict = 'WITNESS'; break
            errs = [x for x in inputs if (any(covers(p, x) for p in cover)) != (T[x] == 1)]
            if not errs:
                verdict = 'COLLAPSE'; break
            A.append(errs[0])
        shapes = {}
        for x in A:
            t = parse_prefix(x)
            shapes.setdefault(shape_of(t), []).append(x)
        new = [sh for sh in shapes if sh not in prev]
        out[s] = (verdict, len(A), new)
        prev |= set(shapes)
        if verdict == 'COLLAPSE':
            break
    return out

n8 = build_window(8, 8)
print('=== THE FAMILY-ENTRY TABLE E(n, f): the first rung where family f appears ===')
print()
print('n=8:', {s: v[0] for s, v in n8.items()})
for s, (v, a, new) in sorted(n8.items()):
    print(f'  s={s}: {v} | A {a} | NEW {new[:6]}')
