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

def shape_params(sh):
    """The structural parameters: the negation-depth (the wrapper-depth!), the
    connective-count, the atom-count, the max-argument-depth."""
    depth = 0
    stack = [sh]
    conns = 0
    atoms = 0
    maxargs = 0
    while stack:
        cur = stack.pop()
        if cur.startswith('N('):
            depth += 1
            stack.append(cur[2:-1])
        elif cur.startswith('A(') or cur.startswith('O('):
            conns += 1
            inner = cur[2:-1]
            # split top-level args
            lvl = 0; parts = []; cur2 = ''
            for c in inner:
                if c == '(':
                    lvl += 1; cur2 += c
                elif c == ')':
                    lvl -= 1; cur2 += c
                elif c == ',' and lvl == 0:
                    parts.append(cur2); cur2 = ''
                else:
                    cur2 += c
            parts.append(cur2)
            maxargs = max(maxargs, len(parts))
            stack.extend(parts)
        elif cur in ('V', 'F'):
            atoms += 1
        elif cur == 'FAIL':
            atoms += 1
    return depth, conns, atoms, maxargs

# the per-window catalogs: the per-SHAPE first-entry
entries = {}
for f, nn in [('record/data/shape_catalog_results.jsonl', 10),
              ('record/data/shape_catalog_n14.jsonl', 14),
              ('record/data/rung_n12_results.jsonl', 12)]:
    rr = [json.loads(l) for l in Path(f).read_text(encoding='utf-8').splitlines()]
    seen = {}
    for r in rr:
        seen[r['s']] = r
    prev = set()
    for s in sorted(seen):
        r = seen[s]
        A = r.get('A', [])
        shapes = {}
        for x in A:
            t = parse_prefix(x)
            sh = shape_of(t)
            shapes.setdefault(sh, []).append(x)
        for sh in shapes:
            if sh not in prev:
                d, c, a, ma = shape_params(sh)
                entries.setdefault(sh, []).append({'n': nn, 'E': s, 'depth': d,
                                                   'conns': c, 'atoms': a, 'maxargs': ma,
                                                   'count': len(shapes[sh])})
        prev |= set(shapes)

print('=== THE PER-SHAPE ENTRY TABLE (Track 2: the mechanism-candidate\'s data) ===')
print(f"{'shape':34s} {'n':>3} {'E':>3} {'wrapD':>5} {'conns':>5} {'atoms':>5}")
for sh in sorted(entries):
    for e in entries[sh]:
        print(f"{sh:34s} {e['n']:>3} {e['E']:>3} {e['depth']:>5} {e['conns']:>5} {e['atoms']:>5}")

# the persistence
with open('record/data/track2_shape_entries.json', 'w', encoding='utf-8') as f:
    json.dump(entries, f, indent=1)
print()
print('persisted: record/data/track2_shape_entries.json -', len(entries), 'distinct shapes')
