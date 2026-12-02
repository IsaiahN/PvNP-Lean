import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

s = Path('pvnp.css').read_text(encoding='utf-8')
i = s.find('@keyframes fadeIn')
print('fadeIn at byte', i, 'of', len(s))
print('--- the 900 chars after the fadeIn block ---')
print(s[i:i+900])

# the brace-balance scan from the fadeIn onward
depth = 0
line = s.count('\n', 0, i) + 1
for k, ch in enumerate(s[i:], start=i):
    if ch == '\n':
        line += 1
    elif ch == '{':
        depth += 1
    elif ch == '}':
        depth -= 1
        if depth < 0:
            print('EXTRA } at byte', k, 'line', line)
            depth = 0
print('final brace depth from fadeIn to EOF:', depth)
