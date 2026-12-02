import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
s = Path("region_width_n14_remeasure.py").read_text(encoding="utf-8")

# THE N=16 PARAMETERIZATION (run 317): the P-1 test harness, ready before the
# probe's rungs land - the same instrument, the n=16 window.
s = s.replace("N = 14", "N = 16")
s = s.replace("for line in (DATA / 'rung_n14_results.jsonl')",
              "for line in (DATA / 'rung_n16_results.jsonl')")
s = s.replace("OUT = DATA / 'region_width_n14_v2_filters.json'",
              "OUT = DATA / 'region_width_n16_v2_filters.json'")
s = s.replace("'instrument': 'region-width calibration v2 at n=14 (run 310), cheap-web + C5 - the run-309 S4-reading pre-registered test',",
              "'instrument': 'region-width calibration v2 at n=16 (run 317), cheap-web + C5 - the P-1 pre-registered test (the hit-zone ~s=16-24, the alternation included)'")
s = s.replace("'data_source': 'record/data/rung_n14_results.jsonl '",
              "'data_source': 'record/data/rung_n16_results.jsonl '")
Path("region_width_n16_remeasure.py").write_text(s, encoding="utf-8")
print("wrote region_width_n16_remeasure.py; N=16:", "N = 16" in s,
      "; n16 data:", "rung_n16_results" in s)
