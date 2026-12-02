import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
rows.sort(key=lambda r: r['s'])
A = rows[-1]['A']
n = 12
lab = {}
for x in A:
    t = parse_prefix(x)
    lab[x] = (1 if satisfiable(t) else 0) if t is not None else 0
on_pts = [x for x in A if lab[x] == 1]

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

print('ON-points:', len(on_pts), '| min pairwise Hamming within ON:', min_ham(on_pts))
