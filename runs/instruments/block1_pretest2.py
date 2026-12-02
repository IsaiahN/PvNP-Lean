import json
import sys

sys.stdout.reconfigure(encoding="utf-8")
for name in ("rung_n12_results.jsonl", "rung_n14_results.jsonl"):
    rows = [json.loads(l) for l in
            open(f"record/data/{name}", encoding="utf-8") if l.strip()]
    rows = [r for r in rows if r.get("w") and isinstance(r.get("nu"), (int, float))]
    rows.sort(key=lambda r: r["s"])
    # dedupe by s (keep the last)
    bys = {}
    for r in rows:
        bys[r["s"]] = r
    ss = sorted(bys)
    print(f"== {name}: {len(ss)} rungs s={ss[0]}..{ss[-1]}")
    prev = None
    for s in ss:
        nu = bys[s]["nu"]
        d = "" if prev is None else f"delta={nu - prev:+.2f} from s={ps}"
        kind = "frac" if abs(nu - (s + 1)) > 1e-6 else "integ"
        print(f"  s={s:2d}: nu*={nu:6.2f} ({kind}, s+1={s + 1}) {d}")
        prev, ps = nu, s
