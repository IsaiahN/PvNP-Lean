from pathlib import Path

# Challenge: the frontier to rung six
p = Path('LeanReceipts/LeanReceipts/Challenge.lean')
s = p.read_text(encoding='utf-8')
old = 'CLAIMED, OPEN: rung five (the s=5 extraction) - the next LP/MILP beat.'
new = ('PROVEN (see Rung5.lean): receipt_rung5 - rung five, kernel-certified, propext + Quot.sound\n'
       '(the dual certificate: six pairwise OFF-separated ON points of Cert5, integral weights,\n'
       'nu* = 6 > 5; the generated 6-points/5-cubes pigeonhole).\n'
       'CLAIMED, OPEN: rung six (the s=6 extraction) - the next LP/MILP beat.')
assert old in s, 'challenge anchor'
s = s.replace(old, new)
p.write_text(s, encoding='utf-8')
print('Challenge flipped')

# build_repo: the rung-5 files
p2 = Path('build_repo.py')
s2 = p2.read_text(encoding='utf-8')
a1 = "    'LeanReceipts/LeanReceipts/Rung4.lean',"
assert a1 in s2
s2 = s2.replace(a1, a1 + "\n    'LeanReceipts/LeanReceipts/Rung5.lean',")
a2 = "    'LeanReceipts/CheckRung4.lean',"
assert a2 in s2
s2 = s2.replace(a2, a2 + "\n    'LeanReceipts/CheckRung5.lean',")
a3 = "'rung4_lp.py', 'probe177.py'"
assert a3 in s2
s2 = s2.replace(a3, "'rung4_lp.py', 'rung_lp.py', 'probe177.py'")
a4 = "'gen_rung3.py', 'gen_rung4.py'"
assert a4 in s2
s2 = s2.replace(a4, a4[:-1] + ", 'gen_rung5.py', 'make_rung_lp.py'" + a4[-1])
p2.write_text(s2, encoding='utf-8')
print('build_repo map updated')

# README: rung 5 CLOSED, rung 6 IN PROGRESS
p3 = Path('PvNP-Lean/README.md')
s3 = p3.read_text(encoding='utf-8')
old5 = '| Rung 5: the s = 5 extraction | **IN PROGRESS** (the LP/MILP pipeline is now the standard tool) | | | [runs/extraction/](runs/extraction/) |'
new5 = '| Rung 5: certificate subset vs 5-term DNFs, n = 8 | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung5.lean](lean/LeanReceipts/Rung5.lean) |'
assert old5 in s3, 'readme rung5 row'
s3 = s3.replace(old5, new5)
s3 = s3.replace(new5, new5 + '\n| Rung 6: the s = 6 extraction | **IN PROGRESS** (the LP/MILP pipeline) | | | [runs/extraction/](runs/extraction/) |')
s3 = s3.replace('Last updated: 1 Dec 2026 (run 190 closed: rung four proven)',
                'Last updated: 1 Dec 2026 (run 191 closed: rung five proven; the Move-2 weight sequence 3,4,5,6,7 all integral)')
p3.write_text(s3, encoding='utf-8')
print('README flipped')
