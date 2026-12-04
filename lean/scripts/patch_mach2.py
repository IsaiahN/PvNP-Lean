p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old1 = "  rw [\u2190 hget]\n  exact hall i hi"
new1 = "  rw [\u2190 hget]"
assert old1 in t, "site1 missing"
t = t.replace(old1, new1)

old2 = "  have hm : (j - a) \u2208 List.range c := by rw [List.mem_range]; omega"
new2 = "  have hm : (j - a) \u2208 List.range c := List.mem_range.mpr (by omega)"
assert old2 in t, "site2 missing"
t = t.replace(old2, new2)

open(p, "w", encoding="utf-8").write(t)
print("patched both sites")
