p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

# 1. the import (ensure it exists after the header comment)
if "import LeanReceipts.Block5qBase" not in t:
    t = t.replace("-- THE MACHINERY PROBE v9", "-- THE MACHINERY PROBE v9\nimport LeanReceipts.Block5qBase")

# 2. getD_forall_split's h1: drop the spurious `a <= j` (the caller supplies it)
old1 = "(h1 : forall j : Nat, a <= j -> j < a + c -> P (l.getD j d) = true)"
new1 = "(h1 : forall j : Nat, j < a + c -> P (l.getD j d) = true)"
assert old1 in t, "site1 missing"
t = t.replace(old1, new1)
old1b = "\u00b7 exact h1 j hja hlt"
new1b = "\u00b7 exact h1 j hlt"
assert old1b in t, "site1b missing"
t = t.replace(old1b, new1b)

open(p, "w", encoding="utf-8").write(t)
print("patched (import + the h1 shape)")
