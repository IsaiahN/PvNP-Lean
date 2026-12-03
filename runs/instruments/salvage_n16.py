import re
import json
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
OUT = r"C:\Users\Admin\.local\share\opencode\shell\521b5c0dd61ef6c3f9de2e00badd4cf5ee5bf02b\sh_238638c6d001eEeD8b9r0PPx0C.out"
text = open(OUT, encoding="utf-8", errors="replace").read()

# the WITNESS rows: s=N: WITNESS (nu* = X.X > N) | A size ...
rows = []
for m in re.finditer(r"s=(\d+): (WITNESS|COLLAPSE) \(nu\* = ([\d.]+) > (\d+)\) \| A size (\d+) \(ON (\d+), OFF (\d+)\)", text):
    rows.append({"s": int(m.group(1)), "verdict": m.group(2),
                 "nu": float(m.group(3)), "s_ref": int(m.group(4)),
                 "A_size": int(m.group(5)), "on": int(m.group(6)), "off": int(m.group(7))})

# the non-zero-weight supports: the lines after each row
supports = {}
cur = None
for line in text.splitlines():
    m = re.match(r"s=(\d+): (WITNESS|COLLAPSE)", line)
    if m:
        cur = int(m.group(1))
    m2 = re.match(r"\s+non-zero-weight points \((\d+)\): \[(.*)\]", line)
    if m2 and cur is not None:
        pts = re.findall(r"'([01]{16})'", m2.group(2))
        supports[cur] = {"count": int(m2.group(1)), "points": pts}

out = {"instrument": "the n=16 probe's salvage (run 383) — the verdicts + the nu* + the supports from the orchestrator's stdout (the full A-sets were not printed — the rerun is the come-back item)",
       "rows": rows, "supports": supports}
p = Path(r"C:\Users\Admin\Desktop\decode\record\data\rung_n16_salvage.json")
p.write_text(json.dumps(out, indent=1), encoding="utf-8")
print(f"salvaged {len(rows)} rows, {len(supports)} supports")
for r in rows:
    print(f"  s={r['s']}: {r['verdict']} nu*={r['nu']} (s+1={r['s']+1})")
