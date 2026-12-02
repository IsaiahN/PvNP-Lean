import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('rung_npar.py')
s = p.read_text(encoding='utf-8')

# 1. the mask-build's N: bind to NPAR
old1 = 'N = 14'
assert old1 in s, 'N hardcode'
s = s.replace(old1, 'N = NPAR', 1)

# 2. the banner's mangled f-string guard: fix to the plain dynamic form
old2 = """    print(f"VECTOR BUILD n=%d: % (n,) if False else 'VECTOR BUILD n=14:' {N_PAT:,} patterns -> two uint32 bitmasks (Z, O) in {T_MASK}"""
if old2 in s:
    i = s.find(old2)
    j = s.find('\n', i)
    line = s[i:j]
    fixed = line.replace("VECTOR BUILD n=%d: % (n,) if False else 'VECTOR BUILD n=14:'",
                         "VECTOR BUILD n=%d: ' % (n,) + \"")
    # rebuild: the simplest correct form - rewrite the whole print with an f-string
    s = s[:i] + f'    print(f"VECTOR BUILD n={{N}}: {{N_PAT:,}} patterns -> two uint32 bitmasks (Z, O) in {{T_MASK}}' + s[j:]
    print('banner fixed')

p.write_text(s, encoding='utf-8')
print('N -> NPAR bound; ready for the re-smoke')
