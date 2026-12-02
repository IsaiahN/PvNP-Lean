import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
rows.sort(key=lambda r: r['s'])
r = rows[-1]
A = r['A']
n = 12
on = [x for x in A if x.count('1') and True]
# the toy-labels: ON = satisfiable - use the recorded split from the row
print(f"the last rung s={r['s']}: A {len(A)}")

# the pairwise minimum Hamming distance within A, and within the ON-points
def ham(a, b):
    return sum(1 for i in range(n) if a[i] != b[i])

def min_ham(pts):
    m = 99
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            d = ham(pts[i], pts[j])
            if d < m:
                m = d
    return m

print('min pairwise Hamming within the whole A-set:', min_ham(A))
# the ON points: the satisfiable ones (use the recorded jsonl's on-count split: take the
# recorded ON/OFF counts to infer which are ON via the toy - recompute labels)
ONc = r.get('on', 0)
# recompute labels exactly
lab = {}
for x in A:
    t = parse_prefix(x)
    lab[x] = (1 if satisfiable(t) else 0) if t is not None else 0
on_pts = [x for x in A if lab[x] == 1]
print('recomputed ON count:', len(on_pts), '(recorded:', ONc, ')')
print('min pairwise Hamming within the ON-points:', min_ham(on_pts))

# the coding-theory-style bound: a subset of the {0,1}^12 cube with pairwise distance >= d
# has size at most 2^12 / (the minimum ball-packing). For d=2: at most 2^11 (one per
# parity class); for d=3: <= 2^12 / (1 + 12) by the Hamming bound = 315...
total = 2 ** n
for d in [1, 2, 3, 4]:
    ball = sum(sum(1 for k in range(d + 1) if True) for _ in [0])
    # the Hamming bound: |C| * Vol(d/2) <= 2^n
    import math
    t = (d - 1) // 2
    vol = sum(math.comb(n, k) for k in range(0, t + 1))
    print(f'Hamming bound for min-distance {d}: max subset <= {total // vol if vol else "?"} '
          f'(volume of radius-{t} balls = {vol})')
print()
print('=> the earliest s a cover could possibly catch the ladder, given the A-sets'
      ' keep their observed min-distances, is bounded by the matching coding bound.')
