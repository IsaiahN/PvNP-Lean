p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = """  rcases Nat.lt_or_ge j (a + c) with hlt | hge
  \u00b7 exact h1 j (by omega) (by omega)
  \u00b7 exact h2 j (by omega) (by omega)"""
new = """  rcases Nat.lt_or_ge j (a + c) with hlt | hge
  \u00b7 exact h1 j hja hlt
  \u00b7 exact h2 j hge hj"""
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (the direct hypothesis applications)")
