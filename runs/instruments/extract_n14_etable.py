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
seen = {}
for r in rows:
    seen[r['s']] = r
rows = [seen[s] for s in sorted(seen)]
prev = set()
out_rows = []
print('=== THE n=14 E-TABLE (the fourth window, extracted solver-free) ===')
for r in rows:
    shapes = {}
    for x in r['A']:
        t = parse_prefix(x)
        sh = shape_of(t)
        shapes.setdefault(sh, []).append(x)
    new = [sh for sh in shapes if sh not in prev]
    nu = r['nu'] if r['nu'] is not None else '?'
    kind = 'FRAC' if isinstance(nu, float) and nu != int(nu) else 'int'
    print(f"rung s={r['s']}: nu*={nu}({kind}) | A {len(r['A'])} | NEW {len(new)}: {new[:6]}")
    prev |= set(shapes)
    out_rows.append({'n': 14, 's': r['s'], 'verdict': r['verdict'], 'A': r['A'],
                     'nu': r['nu'], 'new_shapes': new, 'shape_counts': {k: len(v) for k, v in shapes.items()}})

with open('record/data/shape_catalog_n14.jsonl', 'a', encoding='utf-8') as f:
    for r in out_rows:
        f.write(json.dumps(r) + '\n')
print()
print('persisted to record/data/shape_catalog_n14.jsonl -', len(out_rows), 'rungs')
print('THE FOUR-WINDOW E-TABLE IS NOW COMPLETE: n=8, 10, 12, 14')
