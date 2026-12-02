import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('problem_space_graph.html').read_text(encoding='utf-8')
i = 0
while True:
    i = s.find('row=(k,v)', i + 1)
    if i == -1:
        break
    print('AT', i, ':', repr(s[i-80:i+140]))
    print()
