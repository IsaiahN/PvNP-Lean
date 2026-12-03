import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\monotone_harness.py")
s = p.read_text(encoding="utf-8")
old = '''        print(f"size {size}: {count} formulas enumerated, "
              f"{len(tables)} DISTINCT truth-tables realized "
              f"(coverage {len(tables) / (1 << n):.4f} of 2^{n})")'''
new = '''        space = 2 ** (1 << n)
        print(f"size {size}: {count} formulas enumerated, "
              f"{len(tables)} DISTINCT functions realized "
              f"(the volume {len(tables)} of the function-space {space} - "
              f"the fraction {len(tables) / space:.2e})")'''
assert old in s
s = s.replace(old, new)
p.write_text(s, encoding="utf-8")
print("the coverage framing corrected to the function-space")
