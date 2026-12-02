import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("region_width_n14_remeasure.py")
s = p.read_text(encoding="utf-8")
s = s.replace("_src = Path('rung_n14.py').read_text(encoding='utf-8')",
              "_src = Path('run177_toy_witness.py').read_text(encoding='utf-8')")
p.write_text(s, encoding="utf-8")
print("reverted the toy head to run177_toy_witness.py (length-general);",
      "N=14:", "N = 14" in s, "; n14 data:", "rung_n14_results" in s)
