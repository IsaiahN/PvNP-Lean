import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
s = Path("region_width_remeasure.py").read_text(encoding="utf-8")

# THE N=14 PARAMETERIZATION (run 310): the same instrument, the n=14 window -
# the pre-registered C5-collapse test (the run-309 S4 reading: the width must
# collapse at n=14's hit-rungs 14-19, 24, 28, 30 or the reading is falsified).
s = s.replace("N = 12", "N = 14")
s = s.replace("format(i, '012b')", "format(i, f'0{N}b')")
s = s.replace("_src = Path('run177_toy_witness.py').read_text(encoding='utf-8')",
              "_src = Path('rung_n14.py').read_text(encoding='utf-8')")
s = s.replace("for line in (DATA / 'rung_n12_results.jsonl')",
              "for line in (DATA / 'rung_n14_results.jsonl')")
s = s.replace("OUT = DATA / 'region_width_n12_v2_filters.json'",
              "OUT = DATA / 'region_width_n14_v2_filters.json'")
s = s.replace("'instrument': 'region-width calibration v2 (run 305), cheap-web + the tier-1 printable mass filter (C5)',",
              "'instrument': 'region-width calibration v2 at n=14 (run 310), cheap-web + C5 - the run-309 S4-reading pre-registered test',")
s = s.replace("'n': N,", "'n': N,")
s = s.replace("'data_source': 'record/data/rung_n12_results.jsonl '",
              "'data_source': 'record/data/rung_n14_results.jsonl '")
Path("region_width_n14_remeasure.py").write_text(s, encoding="utf-8")
print("wrote region_width_n14_remeasure.py")
