import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
rows.sort(key=lambda r: r['s'])

print('=== THE SPHERE-COVERING BOUND vs THE MEASURED MIN-COVERS (n=12) ===')
print('the toy-form of the proven bound: s >= #ON / max_admissible_cube_volume')
print()
for r in rows:
    s, A = r['s'], r['A']
    lab = {}
    for x in A:
        t = parse_prefix(x)
        lab[x] = (1 if satisfiable(t) else 0) if t is not None else 0
    on_pts = [x for x in A if lab[x] == 1]
    off_pts = [x for x in A if lab[x] == 0]
    # the max admissible cube volume: a pattern consistent with all OFF points, with
    # the FEWEST fixed positions, maximizes covered inputs = 2^(n - fixed_count)
    max_fixed = 0
    import itertools
    # the greedy: find the fewest-fixed pattern consistent with all OFF points
    for p in itertools.product('*01', repeat=n):
        pc = ''.join(p)
        if not any(covers(pc, o) for o in off_pts):
            f = sum(1 for c in pc if c != '*')
            if f > max_fixed:
                max_fixed = f
    # hmm - actually for MAXIMUM volume we want the FEWEST fixed positions among the
    # OFF-consistent patterns; but more fixed positions cover FEWER inputs each.
    # the true max volume = 2^(n - min_fixed_count) over OFF-consistent patterns.
    min_fixed = None
    for p in itertools.product('*01', repeat=n):
        pc = ''.join(p)
        if not any(covers(pc, o) for o in off_pts):
            f = sum(1 for c in pc if c != '*')
            if min_fixed is None or f < min_fixed:
                min_fixed = f
    max_vol = 2 ** (n - min_fixed)
    bound = -(-len(on_pts) // max_vol)  # ceiling division
    print(f"s={s}: #ON {len(on_pts)} | OFF {len(off_pts)} | max-admissible-cube "
          f"covers 2^{n - min_fixed} = {max_vol} inputs | sphere-bound s >= {bound} "
          f"| measured min-cover was > {s} (WITNESS)" if r['verdict'].startswith('W') else "")
