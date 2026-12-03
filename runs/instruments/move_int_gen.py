import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
p = Path(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block1b.lean")
s = p.read_text(encoding="utf-8")

# cut the foldl_int_gen block (the docstring + the theorem, up to the next /-- or def)
i = s.find("/-- The Int-typed accumulator-general foldl")
assert i >= 0
j = s.find("\n/-- ", i + 10)
assert j > i
block = s[i:j]
s = s[:i] + s[j:]

# re-insert before the totalDelta_split's block
k = s.find("/-- THE TOTALDELTA'S SPLIT")
assert k >= 0
s = s[:k] + block + s[k:]
p.write_text(s, encoding="utf-8")
print("foldl_int_gen moved before the split; positions:",
      s.find("theorem foldl_int_gen"), "<", s.find("theorem totalDelta_split"))
