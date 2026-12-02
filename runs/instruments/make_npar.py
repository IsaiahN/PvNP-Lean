import sys, re
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# THE n16 PARAMETERIZATION: rung_n14.py -> rung_npar.py with n from argv
src = Path('rung_n14.py').read_text(encoding='utf-8')

# 1. the docstring + the n-argv
s = src.replace(
    '"""The n=14 ladder campaign, VECTORIZED-PATTERN form.',
    '"""The GENERAL ladder campaign, VECTORIZED-PATTERN form (n from argv; run 266).'
    ' Defaults preserve the n=14 behavior.', 1)

# 2. the n=14 hardcode -> the argv (after the existing argv reads)
old_n = "n = 14"
new_n = """NPAR = int(_sys.argv[4]) if len(_sys.argv) > 4 else 14
n = NPAR"""
assert old_n in s, 'n hardcode'
s = s.replace(old_n, new_n, 1)

# 3. the output-path parameterization
old_path = "record/data/rung_n14_results.jsonl"
new_path = ("('record/data/rung_n%d_results.jsonl' % NPAR if NPAR != 14 else "
            "'record/data/rung_n14_results.jsonl')")
s = s.replace("record/data/rung_n14_results.jsonl", "OUTPATH")
# then define OUTPATH after NPAR:
s = s.replace(new_n, new_n + "\nOUTPATH = " + new_path, 1)
# fix the write-sites: the f-string/normal usages
s = s.replace("open(OUTPATH, 'a', encoding='utf-8')", "open(OUTPATH, 'a', encoding='utf-8')")

# 4. the banner prints: the SAT_14's -> the dynamic
s = s.replace("SAT_14:", "SAT_%d: % (n,) if False else 'SAT_14:'", 0)  # the no-op guard
# the actual prints: the SAT_14-lines are the children's re-prints of the n=14-script's
# behavior - the vector-build's banner:
s = s.replace('VECTOR BUILD n=14:', 'VECTOR BUILD n=%d: % (n,) if False else \'VECTOR BUILD n=14:\'')

# 5. the crosscheck stays at n=12 (the scalar anchor)
# 6. the memory-bounds note: the 3^n pattern-space growth
s = s.rstrip() + """

# THE RUN-266 NOTE: the n-parameterized form. The n=16 launch command:
#   python rung_npar.py 1 25 5 16
# (the s=1..24 range, 5 workers, n=16: 43M patterns ~350MB masks - feasible).
# The memory-scaling: the pattern-space 3^n; the n=16 masks ~350MB, the n=18 ~3GB,
# the n=20 ~28GB (the borderline). The depth-law's n=16 prediction: the wrapper-depth
# ~3, the island ~s=16-24.
"""
Path('rung_npar.py').write_text(s, encoding='utf-8')
print('rung_npar.py written')

# the syntax-check
import ast
ast.parse(Path('rung_npar.py').read_text(encoding='utf-8'))
print('syntax OK')
