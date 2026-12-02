import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

rows = [json.loads(l) for l in Path('record/data/rung_n12_results.jsonl').read_text(encoding='utf-8').splitlines()]
rows.sort(key=lambda r: r['s'])
for r in rows:
    s, nu, w = r['s'], r['nu'], r.get('w')
    if not w:
        print(f"s={s}: no weights"); continue
    nz = sorted(((x, round(v, 3)) for x, v in w.items() if v > 0.01), key=lambda t: -t[1])
    halves = [x for x, v in nz if abs(v - 0.5) < 0.01]
    ones = [x for x, v in nz if abs(v - 1.0) < 0.01]
    print(f"s={s}: nu* = {nu} | weight-1 points: {len(ones)} | half-weight points: {len(halves)}")
    print(f"   halves: {halves}")
    print(f"   ones:   {ones}")
