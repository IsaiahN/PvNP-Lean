p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = "cases l1 <;> cases l2 <;> simp [zipW] <;> first | rfl | omega"
new = "cases l1 <;> cases l2 <;> simp [zipW] <;> first | rfl | simp_all"
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (simp_all for the impossible branches)")
