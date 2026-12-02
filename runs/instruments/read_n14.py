import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

rows = [json.loads(l) for l in Path('record/data/rung_n14_results.jsonl').read_text(encoding='utf-8').splitlines()]
seen = {}
for r in rows:
    seen[r['s']] = r
for s in sorted(seen):
    r = seen[s]
    nu = r['nu'] if r['nu'] is not None else '?'
    kind = 'FRACTIONAL' if isinstance(nu, float) and nu != int(nu) else 'integral'
    print(f"s={s}: nu* = {nu} ({kind}) | A {len(r['A'])} (ON {r['on']}, OFF {r['off']})")
