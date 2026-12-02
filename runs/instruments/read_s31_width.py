import sys
import json

sys.stdout.reconfigure(encoding="utf-8")
d = json.loads(open("record/data/region_width_n14_v2_filters.json", encoding="utf-8").read())
rows = [r for r in d["per_rung"] if r["s"] in (30, 31)]
for r in rows:
    print(f"s={r['s']}: width={r['width_all5']:.4f} pass_C5={r['pass_C5']:.3f} "
          f"pass_C4={r['pass_C4']:.3f} invisible={r['invisible_swaps']:.3f}")
