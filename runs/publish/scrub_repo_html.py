import shutil
from pathlib import Path

shutil.copy2('problem_space_graph.html', r'PvNP-Lean\docs\problem_space_graph.html')
repo = Path(r'PvNP-Lean\docs\problem_space_graph.html')
s = repo.read_text(encoding='utf-8')
key = '["Analytic number theory / Riemann hypothesis closure'
i = s.find(key)
if i != -1:
    line_start = s.rfind('\n', 0, i) + 1
    j = s.find('],', i)
    s = s[:line_start] + s[j + 3:]
    repo.write_text(s, encoding='utf-8')
    print('RH ledger row scrubbed from the repo copy')
else:
    print('RH row not present')
