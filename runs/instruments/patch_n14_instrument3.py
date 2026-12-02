import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path("region_width_n14_remeasure.py")
s = p.read_text(encoding="utf-8")

# 1. snap: the n=14 duals carry quarters -> denominators (2, 3, 4, 6)
s = s.replace("    for denom in (2, 3):", "    for denom in (2, 3, 4, 6):")

# 2. the exact weight-codes: /6 covers only {0,1/6..}; /12 covers 2,3,4,6
s = s.replace("self.codes = np.rint(self.sw * 6).astype(np.int64)   # w*6: exact codes",
              "self.codes = np.rint(self.sw * 12).astype(np.int64)   # w*12: exact codes (2,3,4,6)")
s = s.replace("self.avail0 = sorted((c / 6.0, n) for c, n in cnt.items())",
              "self.avail0 = sorted((c / 12.0, n) for c, n in cnt.items())")
s = s.replace("pools0.setdefault(c / 6.0, []).append(i)",
              "pools0.setdefault(c / 12.0, []).append(i)")
s = s.replace("wqc = int(round(wq * 6))", "wqc = int(round(wq * 12))")
s = s.replace("wfq = wqc / 6.0", "wfq = wqc / 12.0")

p.write_text(s, encoding="utf-8")
print("snap denoms:", "(2, 3, 4, 6)" in s, "; w*12 codes:", s.count("* 12"))
