import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

lines = Path('LeanReceipts/LeanReceipts/Statement.lean').read_text(encoding='utf-8').split('\n')
i = next(k for k, l in enumerate(lines) if l.startswith('def wpts12'))
seen = set()
for l in lines[i:i+22]:
    if l not in seen:
        seen.add(l)
        print(repr(l[:95]))
print('...')
j = next(k for k, l in enumerate(lines) if l.startswith('def off12'))
seen2 = set()
for l in lines[j:j+36]:
    if l not in seen2:
        seen2.add(l)
        print(repr(l[:95]))
