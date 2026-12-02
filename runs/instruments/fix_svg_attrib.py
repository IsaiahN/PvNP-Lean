from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
s = p.read_text(encoding='utf-8')
old1 = '''      <text x="706" y="1376">Feige–Kilian, STOC 2000 / SICOMP 2002: anti-checker,</text><text x="706" y="1392">existence by min–max. Oliveira–Pich–Santhanam 2019:</text><text x="706" y="1408">constructive Gap-MCSP, greedy + approx. counting</text><text x="706" y="1424">solvable by a small NP oracle. AH worst case assumed;</text><text x="706" y="1440">Average-Case AH PROVED by random sampling + union bound.</text>'''
new1 = '''      <text x="706" y="1376">CORRECTION: Lipton–Young, not Feige–Kilian, proved the</text><text x="706" y="1392">anti-checker by min–max (STOC 1994 / SICOMP 2002),</text><text x="706" y="1408">conditional on hardness at size s. Oliveira–Pich–</text><text x="706" y="1424">Santhanam 2019: constructive Gap-MCSP with small NP oracle.</text><text x="706" y="1440">Average-Case AH PROVED by sampling + union bound.</text>'''
print('row1', old1 in s)
s = s.replace(old1, new1, 1)
old2 = '''      <text x="706" y="1523">solving SAT on A implies F(B) solves SAT on z. Set</text><text x="706" y="1539">existence known unconditionally (Lipton–Young).</text>'''
new2 = '''      <text x="706" y="1523">solving SAT on A implies F(B) solves SAT on z. Set</text><text x="706" y="1539">existence is conditional on hardness (Lipton–Young).</text>'''
print('row2', old2 in s)
s = s.replace(old2, new2, 1)
old3 = '''      <text x="706" y="1737">FOCS 1990: universal random sampler =&gt; uniform.</text>'''
new3 = '''      <text x="706" y="1737">FOCS 1990: universal sampler =&gt; uniform. Domination is</text><text x="706" y="1753">1986, not Levin 1973; universal search is a separate object.</text>'''
print('row3', old3 in s)
s = s.replace(old3, new3, 1)
p.write_text(s, encoding='utf-8')
