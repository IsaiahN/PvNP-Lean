import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('problem_space_graph.html').read_text(encoding='utf-8')
i = s.find("row=(k,v)")
print('found at', i)
print(repr(s[i-60:i+160]))
