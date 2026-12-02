from pathlib import Path

# Challenge: the rung-six proven note; the frontier to the n=10 window
p = Path('LeanReceipts/LeanReceipts/Challenge.lean')
s = p.read_text(encoding='utf-8')
old = 'CLAIMED, OPEN: rung six (the s=6 extraction) - the next LP/MILP beat.'
new = ('PROVEN (see Rung6.lean): receipt_collapse8 - the n=8 CEILING, kernel-certified, propext\n'
       'only (the 6-term DNF correct on all 256 inputs; with receipt_rung5 the minimum DNF size\n'
       'for SAT_8 is exactly 6 - the fixed-n ladder terminates, as the trichotomy predicts).\n'
       'CLAIMED, OPEN: the n=10 window (the rungs at n=10 up to its 13-term ceiling) and the\n'
       'general-s program at growing n.')
assert old in s, 'challenge anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('Challenge flipped')

# build_repo: the rung-6 files
p2 = Path('build_repo.py')
s2 = p2.read_text(encoding='utf-8')
a1 = "    'LeanReceipts/LeanReceipts/Rung5.lean',"
assert a1 in s2, 'rung5 lean anchor'
s2 = s2.replace(a1, a1 + '\n    \'LeanReceipts/LeanReceipts/Rung6.lean\',')
a2 = "    'LeanReceipts/CheckRung5.lean',"
assert a2 in s2, 'checkrung5 anchor'
s2 = s2.replace(a2, a2 + '\n    \'LeanReceipts/CheckRung6.lean\',')
p2.write_text(s2, encoding='utf-8')
print('build_repo map updated')

# README: rung 6 CLOSED (COLLAPSE), the exactness row, the n=10 window
p3 = Path('PvNP-Lean/README.md')
s3 = p3.read_text(encoding='utf-8')
old6 = '| Rung 6: the s = 6 extraction | **IN PROGRESS** (the LP/MILP pipeline) | | | [runs/extraction/](runs/extraction/) |'
new6 = '| Rung 6 / the n=8 ceiling: SAT_8 has a 6-term DNF (COLLAPSE) | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung6.lean](lean/LeanReceipts/Rung6.lean) |'
assert old6 in s3, 'readme rung6 row'
s3 = s3.replace(old6, new6)
s3 = s3.replace(new6, new6 + '\n| The minimum DNF size for SAT_8 is exactly 6 (both sides certified) | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung6.lean](lean/LeanReceipts/Rung6.lean) + [Rung5.lean](lean/LeanReceipts/Rung5.lean) |')
s3 = s3.replace('| Rung 5: certificate subset vs 5-term DNFs, n = 8 |',
                '| Rung 5 (the n=8 WITNESS ceiling): certificate subset vs 5-term DNFs |')
s3 = s3.replace('Last updated: 1 Dec 2026 (run 191 closed: rung five proven; the Move-2 weight sequence 3,4,5,6,7 all integral)',
                'Last updated: 1 Dec 2026 (run 192 closed: the n=8 ladder COMPLETE - the ceiling certified, min DNF exactly 6)')
p3.write_text(s3, encoding='utf-8')
print('README flipped')
