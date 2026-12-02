import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("region_width_remeasure.py")
s = p.read_text(encoding="utf-8")
hits = [(i + 1, l.strip()[:100]) for i, l in enumerate(s.splitlines()) if "width_all4" in l]
print("remaining width_all4 refs:", hits)
s = s.replace("tight['width_all4']", "tight['width_all5']")
s = s.replace("loose['width_all4']", "loose['width_all5']")
p.write_text(s, encoding="utf-8")
left = [l for l in s.splitlines() if "width_all4" in l]
print("patched; remaining:", len(left))
