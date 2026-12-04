p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = "        exact ih xs ys (by simp) (by simp)"
new = "        exact ih xs ys (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)"
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (explicit side-conditions)")
