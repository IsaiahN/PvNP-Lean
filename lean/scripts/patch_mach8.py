p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = """  | zero =>
    cases l1 <;> cases l2 <;> simp [zipW]"""
new = """  | zero =>
    cases l1 <;> cases l2 <;> simp [zipW] <;> first | rfl | omega"""
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (the zero case's impossible branches closed by omega)")
