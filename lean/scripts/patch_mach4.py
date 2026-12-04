p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = "  have hm := List.mem_range.mpr (show j - a < c by omega)"
new = "  have hm : (j - a) \u2208 List.range c := by\n    apply List.mem_range.mpr\n    omega"
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched")
