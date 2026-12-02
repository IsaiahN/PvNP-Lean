from pathlib import Path

p = Path('inject_nav.py')
s = p.read_text(encoding='utf-8')
bad = "'\u21c4',\n        ('why.html', 'Why', '\u2726'))"
good = "'\u21c4'),\n        ('why.html', 'Why', '\u2726')"
assert bad in s, 'glued tuple anchor'
s = s.replace(bad, good)
p.write_text(s, encoding='utf-8')
print('links-list fixed')
