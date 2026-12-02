from pathlib import Path

# 1. the inject_nav's links: add the why-entry
p = Path('inject_nav.py')
s = p.read_text(encoding='utf-8')
old = "'reversers.html', 'Reversers', '\u21c4'"
new = old + ",\n        ('why.html', 'Why', '\u2726')"
assert old in s, 'nav links anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('nav links updated')

# 2. the convert_docs: the why-page
p2 = Path('convert_docs.py')
s2 = p2.read_text(encoding='utf-8')
old2 = "    page('reverser_flag_notice.md', 'Reversers and Flag Discipline - PvNP Lean', 'reversers.html', 'rev')"
assert old2 in s2, 'pages anchor'
s2 = s2.replace(old2, old2 + "\n    page('WHY.md', 'Why This Program Exists - PvNP Lean', 'why.html', 'why')")
p2.write_text(s2, encoding='utf-8')
print('convert_docs why-page added')

# 3. the hub: the why-card
p3 = Path('make_hub.py')
s3 = p3.read_text(encoding='utf-8')
old3 = '      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean">'
new3 = '''      <a class="card" href="why.html">
        <h2><span class="tag doc">Why</span> Why This Program Exists</h2>
        <p>The deep why: the toy ladder instead of direct attacks, the machine-checked receipts, the circling discipline, and the part that is just true.</p>
      </a>
      <a class="card" href="https://github.com/IsaiahN/PvNP-Lean">'''
assert old3 in s3, 'hub anchor'
s3 = s3.replace(old3, new3)
p3.write_text(s3, encoding='utf-8')
print('hub card added')
