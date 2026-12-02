import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("region_width_remeasure.py")
s = p.read_text(encoding="utf-8")
n0 = s.count("width_all4")
s = s.replace('tight["width_all4"]', 'tight["width_all5"]')
s = s.replace('loose["width_all4"]', 'loose["width_all5"]')
p.write_text(s, encoding="utf-8")
print(f"fixed {n0} -> remaining width_all4: {s.count('width_all4')}")
