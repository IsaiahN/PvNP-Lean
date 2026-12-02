import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('publish_repo.py')
s = p.read_text(encoding='utf-8')
s = s.replace("'index.html', 'literature_graph.html', 'p_np_venn.html'",
              "'index.html', 'problem_space_graph.html', 'p_np_venn.html'")
s = s.replace("if f != 'literature_graph.html':",
              "if f != 'problem_space_graph.html':")
p.write_text(s, encoding='utf-8')
print('publish list updated')

q = Path('scrub_repo_html.py')
s2 = q.read_text(encoding='utf-8')
n = s2.count("literature_graph.html")
s2 = s2.replace("literature_graph.html", "problem_space_graph.html")
q.write_text(s2, encoding='utf-8')
print('scrub_repo_html updated:', n, 'references')

import ast
ast.parse(p.read_text(encoding='utf-8'))
ast.parse(q.read_text(encoding='utf-8'))
print('syntax OK')
