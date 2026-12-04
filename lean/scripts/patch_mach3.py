p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = """      refine \u27e8i + 1, ?_, ?_\u27e9
      \u00b7 simp
      \u00b7 simp only [List.getD_cons_succ]
        exact hget"""
new = """      refine \u27e8i + 1, ?_, ?_\u27e9
      \u00b7 simp only [List.length_cons]
        exact Nat.succ_lt_succ hi
      \u00b7 simp only [List.getD_cons_succ]
        exact hget"""
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched")
