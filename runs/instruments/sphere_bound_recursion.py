import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())

n = 12
rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
rows.sort(key=lambda r: r['s'])

# THE LOOP-BODY RECURSION METHOD: each rung's state derives from the previous rung's -
# the A-set accumulates, the labels are computed once per NEW point, the OFF-set grows
# monotonically, and the min-fixed-count (the tightest OFF-consistent cube's fixed count)
# is NON-DECREASING as the OFF constraints tighten. The bound tightens by recursion, not
# per-rung re-enumeration.

min_fixed = 0   # the empty OFF-set admits the all-stars cube (fixed=0, volume=2^n)
off_seen = set()
on_count = 0

print('=== THE SPHERE-BOUND BY RECURSION (n=12): each rung updates the state ===')
print(f"{'s':>3} {'#ON':>5} {'OFF':>5} {'min-fixed':>9} {'max-vol':>9} {'bound':>6} {'track nu*':>9}")
for r in rows:
    A = r['A']
    # incremental label computation: only the NEW points since the last rung
    # (the A-sets are cumulative; recompute labels for any point not yet labeled)
    for x in A:
        if x not in off_seen and x not in globals().get('_labeled', {}):
            t = parse_prefix(x)
            lab = (1 if satisfiable(t) else 0) if t is not None else 0
            globals().setdefault('_labeled', {})[x] = lab
    on_pts = [x for x in A if globals()['_labeled'][x] == 1]
    off_pts = [x for x in A if globals()['_labeled'][x] == 0]
    new_off = [x for x in off_pts if x not in off_seen]
    # the recursion step: the new OFF points tighten the cube constraints
    if new_off:
        import itertools
        for p in itertools.product('*01', repeat=n):
            pc = ''.join(p)
            if not any(covers(pc, o) for o in new_off):
                continue
        # the incremental min-fixed update: try reducing from the current upward
        # (the monotone climb: the constraints only tighten)
        min_fixed_new = None
        for f in range(min_fixed, n + 1):
            # check: is there an OFF-consistent pattern with exactly f fixed positions?
            found = False
            for combo in itertools.combinations(range(n), f):
                for bits in itertools.product('01', repeat=f):
                    pc = ['*'] * n
                    for i, b in zip(combo, bits):
                        pc[i] = b
                    pcc = ''.join(pc)
                    if not any(covers(pcc, o) for o in off_pts):
                        found = True
                        break
                if found:
                    break
            if found:
                min_fixed_new = f
                break
        min_fixed = min_fixed_new if min_fixed_new is not None else n
        off_seen |= set(new_off)
    on_count = len(on_pts)
    max_vol = 2 ** (n - min_fixed)
    bound = -(-on_count // max_vol) if max_vol else n
    nu = r['nu']
    print(f"{s if (s:=r['s']) else 0:>3} {on_count:>5} {len(off_pts):>5} {min_fixed:>9} "
          f"{max_vol:>9} {bound:>6} {nu:>9}")
