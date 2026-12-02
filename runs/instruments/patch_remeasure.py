# THE V2 PATCH (run 305): copy region_width_calib.py with C5 = the tier-1
# printable mass filter (F_T1_03/F_T1_05's flat threshold s+1) added.
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
src = Path("region_width_calib.py").read_text(encoding="utf-8")

# 1. greedy_packing: the need parameter (C5's flat threshold)
old_gp = """    def greedy_packing(self, on_pts, off_pts, rng, restarts=12):
        k = int(on_pts.size)
        if k < self.c1:
            return 0"""
new_gp = """    def greedy_packing(self, on_pts, off_pts, rng, restarts=12, need=None):
        nd = self.c1 if need is None else need
        k = int(on_pts.size)
        if k < nd:
            return 0"""
assert src.count(old_gp) == 1
src = src.replace(old_gp, new_gp)
src = src.replace("if cnt >= self.c1:\n                        return cnt",
                  "if cnt >= nd:\n                        return cnt")

# 2. run_mc: the C5 check after C4, and the AND into all_ok
old_c4 = """            if c1_ok:
                st['C1'] += 1"""
new_c5 = """            # C5 (run 305, the tier-1 filter's printable mass form): a pairwise
            # OFF-separated ON family of size >= s+1 - the FLAT threshold
            # (F_T1_03/F_T1_05_chk), vs C4's rung-specific core threshold.
            need5 = max(self.c1, self.s + 1)
            if need5 == self.c1:
                c5_ok = c4_ok          # implied: no added power at this rung
            else:
                c5_ok = self.greedy_packing(onp, offp, rng, need=need5) >= need5
            if c5_ok:
                st['C5'] += 1
            all_ok = c1_ok and c2_ok and c3_ok and c4_ok and c5_ok
            if c1_ok:
                st['C1'] += 1"""
assert src.count(old_c4) == 1
src = src.replace(old_c4, new_c5)
src = src.replace("""            all_ok = c1_ok and c2_ok and c3_ok and c4_ok
            if all_ok:""", """            if all_ok:""")

# 3. the visible-class mirror
src = src.replace("""                if c4_ok:
                    stv['C4'] += 1
                if all_ok:""", """                if c4_ok:
                    stv['C4'] += 1
                if c5_ok:
                    stv['C5'] += 1
                if all_ok:""")

# 4. the per-rung row fields
src = src.replace("            'pass_C4': st['C4'] / N_MUT,",
                  "            'pass_C4': st['C4'] / N_MUT,\n            'pass_C5': st['C5'] / N_MUT,")
src = src.replace("            'visible_pass_C4': (stv['C4'] / vis) if vis else None,",
                  "            'visible_pass_C4': (stv['C4'] / vis) if vis else None,\n            'visible_pass_C5': (stv['C5'] / vis) if vis else None,")

# 5. the output identity
src = src.replace("OUT = DATA / 'region_width_n12.json'",
                  "OUT = DATA / 'region_width_n12_v2_filters.json'")
src = src.replace("'instrument': 'region-width calibration (run 252), cheap-constraint-web',",
                  "'instrument': 'region-width calibration v2 (run 305), cheap-web + the tier-1 printable mass filter (C5)',")
src = src.replace("'width_all4': width,", "'width_all5': width,")
src = src.replace("widths = [r['width_all4'] for r in per_rung]",
                  "widths = [r['width_all5'] for r in per_rung]")
src = src.replace("tight = min(per_rung, key=lambda r: r['width_all4'])",
                  "tight = min(per_rung, key=lambda r: r['width_all5'])")
src = src.replace("loose = max(per_rung, key=lambda r: r['width_all4'])",
                  "loose = max(per_rung, key=lambda r: r['width_all5'])")

Path("region_width_remeasure.py").write_text(src, encoding="utf-8")
print("wrote region_width_remeasure.py;",
      "C5 hooks:", src.count("c5_ok"), "; need5:", src.count("need5"))
