import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/lakefile.toml')
s = p.read_text(encoding='utf-8')
add = '''
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
# the version-pin: the lean-toolchain's v4.36.0 compatibility - resolved by lake update
'''
s = s.rstrip() + '\n' + add
p.write_text(s, encoding='utf-8')
print('lakefile: mathlib require added')

# the lean-toolchain pin check
tc = Path('LeanReceipts/lean-toolchain')
if tc.exists():
    print('lean-toolchain:', tc.read_text(encoding='utf-8').strip())
