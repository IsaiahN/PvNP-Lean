import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('rung_npar.py').read_text(encoding='utf-8')
lines = s.splitlines()
# the lines 44-60: the NPAR/N_PAT region verbatim
for i in range(43, 62):
    print(i+1, repr(lines[i][:110]))
print()
# every assignment to bare N or NPAR
import re
for m in re.finditer(r'^\s*(N|NPAR)\s*=', s, re.M):
    a = s.rfind('\n', 0, m.start()) + 1
    print('ASSIGN:', s[a:s.find('\n', m.end())][:100])
