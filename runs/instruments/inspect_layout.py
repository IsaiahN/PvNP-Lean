import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# 1. the why page: its grid / cards
s = Path('why.html').read_text(encoding='utf-8')
for m in re.finditer(r'class="[^"]*grid[^"]*"', s):
    print('why grid:', m.group(0))
cards = len(re.findall(r'class="card"', s))
print('why plain-cards:', cards)
i = s.find('grid')
print('why around first grid:', s[max(0,i-150):i+250].replace('\n',' | ')[:380])

# 2. the 95 percent width mechanism for doc pages
s2 = Path('pvnp.css').read_text(encoding='utf-8')
i = s2.find('max-width: 95%')
print()
print('doc 95% region:')
print(s2[i-600:i+300])

# 3. the make_hub grid/footer nesting check
s3 = Path('make_hub.py').read_text(encoding='utf-8')
i0 = s3.find('</a>\n\n    <footer>')
print()
print('make_hub footer nesting (is there a </div> before footer?):')
print(repr(s3[i0:i0+60]))
