from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
old = 'source:\'Levin, "Average Case Complete Problems", SIAM J. Comput. 1986; Goldreich, "Average Case Complexity, Revisited"; Impagliazzo–Levin, FOCS 1990\','
new = 'source:\'Levin, "Average Case Complete Problems", SIAM J. Comput. 15(1) 1986 — domination belongs here, not Levin 1973; Goldreich, Average Case Complexity Revisited; Impagliazzo–Levin, FOCS 1990. Levin 1973 universal search problems are a separate unmapped object\','
print('found', old in s)
s = s.replace(old, new, 1)
p.write_text(s, encoding='utf-8')
