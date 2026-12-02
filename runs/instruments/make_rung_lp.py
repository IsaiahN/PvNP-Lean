"""Generalize rung4_lp.py into rung_lp.py (S from argv) and run the rung-5 extraction."""
from pathlib import Path
import re

s = Path('rung4_lp.py').read_text(encoding='utf-8')
s = s.replace('import itertools\nimport numpy as np',
              'import itertools\nimport sys\nimport numpy as np')
s = s.replace('n = 8\n\ndef admissible',
              'n = 8\nS = int(sys.argv[1]) if len(sys.argv) > 1 else 4\n\nprint("=== rung extraction at s =", S, "===")\n\ndef admissible')
s = s.replace('"""\nimport itertools', '"""\nimport itertools')
s = s.replace('S = 4\nA = []', 'A = []')
s = s.replace("'nu* = 5.0 > 4 -> WITNESS by weak duality'", "'nu* > s -> WITNESS by weak duality'")
s = s.replace('nu = 5.0 > 4', 'nu* > s')
s = s.replace('nu* = 5.0', 'nu*')
s = s.replace('RUNG FOUR, take three: the LP/MILP-driven greedy (run 190',
              'RUNG extraction, LP/MILP-driven (from run 190')
s = s.replace('4-term DNFs', 's-term DNFs')
s = s.replace('the 4-term DNF says true', 'the s-term DNF says true')
s = s.replace('4*1', 's*1')
Path('rung_lp.py').write_text(s, encoding='utf-8')
print('rung_lp.py written')
