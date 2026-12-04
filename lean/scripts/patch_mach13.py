p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = "      | cons y ys => simp only [zipW, List.getD_cons_succ]\n        exact ih xs ys (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)"
new = ("      | cons y ys => first\n"
       "        | rfl\n"
       "        | (simp only [zipW, List.getD_cons_succ]\n"
       "          exact ih xs ys (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj))\n"
       "        | (simp [zipW, List.getD_cons_succ]\n"
       "          exact ih xs ys (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj))\n"
       "        | omega")
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (the first-try chain)")
