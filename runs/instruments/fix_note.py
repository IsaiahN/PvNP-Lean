import sys, ast
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('publish_repo.py')
lines = p.read_text(encoding='utf-8').split('\n')
note = ("STAMP_NOTE = 'THIRTEEN Lean receipts kernel-certified; rungs 1-5 + the n=8 ceiling CLOSED; "
        "the n=10 ladder CLOSED at the Python ground (WITNESS to s=12, COLLAPSE at 13); "
        "the s=12 WITNESS receipt (the fractional regime, no 12-term DNF correct on A12w) "
        "CLOSED: the scan + the full mass-assembly certified'")
lines[35] = note
p.write_text('\n'.join(lines), encoding='utf-8')
ast.parse(p.read_text(encoding='utf-8'))
print('publish_repo.py syntax OK')
