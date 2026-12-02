import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# 1. the README: the s=12 receipt-row
p = Path('PvNP-Lean/README.md')
s = p.read_text(encoding='utf-8')
anchor = '| The general-s step (a uniform antichecker generator) | **OPEN, frontier-priced** |'
assert anchor in s, 'row anchor'
row = ('| The s = 12 WITNESS (the fractional regime, n = 10): no 12-term DNF of length-10 terms '
       'is correct on the 51-point weighted certificate A12w (18 weighted ON points, total '
       'scaled weight 25; every pattern either errs on an OFF point or carries load <= 2; '
       '25 > 12 * 2 = 24) '
       '| **CLOSED (proven)** | 2 Dec 2026 | 2 Dec 2026 | '
       '[ScratchS.lean](lean/LeanReceipts/ScratchS.lean) + [Rung12w.lean](lean/LeanReceipts/Rung12w.lean) |\n')
s = s.replace(anchor, row + anchor, 1)
p.write_text(s, encoding='utf-8')
print('README: s=12 row added (CLOSED)')

# 2. the stamp-note in publish_repo.py
p2 = Path('publish_repo.py')
s2 = p2.read_text(encoding='utf-8')
import re
m = re.search(r'STAMP_NOTE\s*=\s*["\'](.*?)["\']', s2, re.S)
if m:
    print('current STAMP_NOTE:', m.group(1)[:120])
    s2 = s2[:m.start()] + ("STAMP_NOTE = 'THIRTEEN Lean receipts kernel-certified; rungs 1-5 + the n=8 "
                           'ceiling CLOSED; the n=10 ladder CLOSED at the Python ground (WITNESS to s=12, '
                           'COLLAPSE at 13); the s=12 WITNESS receipt (the fractional regime, no 12-term DNF '
                           'correct on A12w) CLOSED: the scan + the full mass-assembly certified') + s2[m.end():]
    p2.write_text(s2, encoding='utf-8')
    print('STAMP_NOTE updated')
else:
    print('no STAMP_NOTE constant found (skip)')
