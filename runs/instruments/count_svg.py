import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
from collections import Counter

s = Path('problem_space_graph.svg').read_text(encoding='utf-8')
i = s.find('<svg'); j = s.rfind('</svg>')
body = s[i:j]
elems = re.findall(r'<(\w+)[ /]', body)
print('total elements:', len(elems), dict(Counter(elems)))

# the canvas
m = re.search(r'<svg[^>]*viewBox="([\d.\-]+ [\d.\-]+ [\d.\-]+ [\d.\-]+)"', body)
if m:
    print('viewBox:', m.group(1))
m2 = re.search(r'<svg[^>]*width="([\d.]+)[a-z]*" height="([\d.]+)[a-z]*"', body)
if m2:
    print('width/height:', m2.group(1), m2.group(2))
