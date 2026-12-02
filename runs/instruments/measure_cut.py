import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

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

# a realistic s=9-like A-set: take the recorded s=8 certificate's shape (60 pts, 43 ON, 17 OFF)
# build the admissible patterns (consistent with no OFF point) and count the zero-rows
off_pts = [x for x in inputs if T[x] == 0][:17]
import itertools
pats = [''.join(p) for p in itertools.product('*01', repeat=n)]
def covers(p, x):
    return all(pc == '*' or pc == xc for pc, xc in zip(p, x))
adm = [p for p in pats if not any(covers(p, o) for o in off_pts)]
print('patterns total:', len(pats), '| admissible (consistent with 17 OFF):', len(adm))

# now with ON points: the zero-rows = the patterns covering NO ON point
on_pts = [x for x in inputs if T[x] == 1][:43]
# vectorized count
import numpy as np
def pat_masks(p):
    z = 0; o = 0
    for i, c in enumerate(p):
        if c == '0': z |= 1 << (n - 1 - i)
        elif c == '1': o |= 1 << (n - 1 - i)
    return z, o
Z = np.zeros(len(adm), dtype=np.uint32); O = np.zeros(len(adm), dtype=np.uint32)
for j, p in enumerate(adm):
    Z[j], O[j] = pat_masks(p)
covs_any_on = np.zeros(len(adm), dtype=bool)
for x in on_pts:
    xb = 0
    for i, c in enumerate(x):
        if c == '1': xb |= 1 << (n - 1 - i)
    ok = (Z & xb) == 0
    need1 = (O & ~np.uint32(xb)) == 0
    covs_any_on |= ok & need1
zero_rows = int((~covs_any_on).sum())
print('reduction: the patterns covering NO ON point (the droppable rows):', zero_rows,
      'of', len(adm), f'({100*zero_rows/len(adm):.1f}%)')
print('the MILP binaries: 531441 ->', len(adm) - zero_rows)
