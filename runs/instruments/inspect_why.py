import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# 1. the why.html body structure: what do its "cards" look like
s = Path('why.html').read_text(encoding='utf-8')
i = s.find('<body')
body = s[i:i+3500]
print('=== why.html body head ===')
print(body[:3000])
