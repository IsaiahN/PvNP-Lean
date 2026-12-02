import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
seen = {}
for r in rows: seen[r['s']] = r
for s in sorted(seen):
    if s >= 20:
        r = seen[s]
        v = r['verdict'][:30]
        print(f"s={s}: nu* = {r['nu']} | {v}")
print('total rows:', len(rows), '| distinct s:', len(seen))
