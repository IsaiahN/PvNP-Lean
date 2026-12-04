p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = "      | cons y ys => simp only [zipW, List.getD_cons_succ]; exact ih xs ys"
new = "      | cons y ys => simp only [zipW, List.getD_cons_succ]\n        exact ih xs ys (by simp) (by simp)"
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (the ih side-conditions supplied)")
