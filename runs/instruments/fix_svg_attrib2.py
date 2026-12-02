from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
s = p.read_text(encoding='utf-8')
old2 = '<text x="706" y="1539">existence known unconditionally (Lipton–Young).</text>'
new2 = '<text x="706" y="1539">existence is conditional on hardness (Lipton–Young).</text>'
print('row2', old2 in s)
s = s.replace(old2, new2, 1)
old3 = '<text x="706" y="1737">FOCS 1990: universal random sampler =&gt; uniform.</text>'
new3 = '<text x="706" y="1737">FOCS 1990: universal sampler =&gt; uniform. Domination is 1986,</text><text x="706" y="1753">not Levin 1973; universal search is a separate object.</text>'
print('row3', old3 in s)
s = s.replace(old3, new3, 1)
p.write_text(s, encoding='utf-8')
