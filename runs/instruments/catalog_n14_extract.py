import sys, json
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

rows = [json.loads(l) for l in Path('record/data/rung_n14_results.jsonl').read_text(encoding='utf-8').splitlines()]
# the dedupe: keep the last per s
seen = {}
for r in rows:
    seen[r['s']] = r
rows = [seen[s] for s in sorted(seen)]
prev = set()
print('=== THE n=14 SHAPE-CATALOG (extracted from the persisted A-sets) ===')
for r in rows:
    shapes = {}
    for x in r['A']:
        t = parse_prefix(x)
        sh = shape_of(t)
        shapes.setdefault(sh, []).append(x)
    new = [sh for sh in shapes if sh not in prev]
    print(f"rung s={r['s']}: A {len(r['A'])} | distinct {len(shapes)} | NEW {len(new)}: {new[:10]}")
    prev |= set(shapes)
