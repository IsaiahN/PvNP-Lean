import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('rung_n12_par.py')
s = p.read_text(encoding='utf-8')

# the exact zero-cut (verified: the feasible sets and the optimal values unchanged) -
# the patterns covering no ON point are all-zero rows for the cover and zero-columns
# for the packing-LP; drop them BEFORE the sparse build. The vectorized filter.
old_ic = """def integer_cover(on_pts, off_pts, s):
    pats = admissible(off_pts)
    k, m = len(on_pts), len(pats)
    A_pt = build_sparse(on_pts, pats)
    A = A_pt.T.tocsr()"""
new_ic = """def covers_mask_vec(pats, on_pts):
    \"\"\"The boolean vector: which patterns cover at least one ON point (the exact
    zero-cut filter; verified: the feasible sets and the optimal values unchanged).\"\"\"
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
    A = A_pt.T.tocsr()"""
assert old_ic in s, 'integer_cover anchor'
s = s.replace(old_ic, new_ic)

# the packing_lp: the same cut on its pattern-columns
i = s.find('def packing_lp')
j = s.find('\ndef ', i + 1)
body = s[i:j]
old2 = "    pats = admissible(off_pts)"
assert old2 in body
new_body = body.replace(old2, """    pats0 = admissible(off_pts)
    keep = covers_mask_vec(pats0, on_pts)
    pats = [p for j, p in enumerate(pats0) if keep[j]]""", 1)
s = s[:i] + new_body + s[j:]

p.write_text(s, encoding='utf-8')
import ast
ast.parse(s)
print('zero-cut ported to packing_lp + integer_cover; syntax OK')
