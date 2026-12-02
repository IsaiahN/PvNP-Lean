import json
import sys
from collections import Counter

sys.stdout.reconfigure(encoding="utf-8")
rows = [json.loads(l) for l in open("record/data/rung_n14_results.jsonl", encoding="utf-8") if l.strip()]
sc = Counter(r["s"] for r in rows)
print("rows:", len(rows))
print("duplicate s:", {s: c for s, c in sc.items() if c > 1})
# the s=16..24 rows' verdicts (the contamination window)
for r in rows:
    if 15 <= r["s"] <= 25:
        v = r["verdict"][:60]
        print(f"s={r['s']}: {v}")
