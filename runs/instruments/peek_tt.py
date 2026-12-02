import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('convert_docs.py').read_text(encoding='utf-8')
print('mentions:', s.count('truth_table'))
i = s.find("'truth_table.html'")
if i == -1:
    i = s.find('truth_table')
print(s[max(0, i - 500):i + 150])
