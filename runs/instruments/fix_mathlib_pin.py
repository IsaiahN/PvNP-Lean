import sys
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

p = Path('LeanReceipts/lakefile.toml')
s = p.read_text(encoding='utf-8')
old = '''[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
# the version-pin: the lean-toolchain's v4.36.0 compatibility - resolved by lake update
'''
new = '''[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"
git = "https://github.com/leanprover-community/mathlib4"
# THE LOCKSTEP PIN (run 270): the Mathlib tags match the Lean versions - the v4.36.0
# tag pins the toolchain-matched Mathlib release (the no-rc-jump, no-toolchain change).
'''
assert old in s, 'mathlib require anchor'
s = s.replace(old, new, 1)
p.write_text(s, encoding='utf-8')
print('lakefile pinned to mathlib v4.36.0')
