import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# 1. the gen: the file-scope options (no `in`) so every chunk gets the budget
p = Path('gen_rung12w.py')
s = p.read_text(encoding='utf-8')
old = 'R.append("set_option maxHeartbeats 100000000 in")\nR.append("set_option maxRecDepth 1000000 in")'
new = 'R.append("set_option maxHeartbeats 100000000")\nR.append("set_option maxRecDepth 1000000")'
assert old in s, 'gen options'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('gen: file-scope options')

# 2. ScratchS: the file-scope options after the import
p2 = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s2 = p2.read_text(encoding='utf-8')
i = s2.find('import LeanReceipts.Rung12w')
head = 'import LeanReceipts.Rung12w\n\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 1000000\n'
if 'set_option maxHeartbeats 100000000\n' not in s2:
    s2 = head + s2[i + len('import LeanReceipts.Rung12w\n'):]
    print('ScratchS: file-scope options added')
# drop the now-redundant per-theorem in-scopes
s2 = s2.replace('set_option maxHeartbeats 100000000 in\nset_option maxRecDepth 1000000 in\ntheorem on12_sat',
                'theorem on12_sat')
s2 = s2.replace('set_option maxHeartbeats 100000000 in\nset_option maxRecDepth 1000000 in\ntheorem off12_unsat',
                'theorem off12_unsat')
p2.write_text(s2, encoding='utf-8')
print('ScratchS cleaned')
