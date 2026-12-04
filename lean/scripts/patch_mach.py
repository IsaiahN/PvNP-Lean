p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old1 = "        rcases hx with hhe | hta"
new1 = "        rw [List.mem_cons] at hx\n        rcases hx with hhe | hta"
assert old1 in t, "site1 missing"
t = t.replace(old1, new1)

old2 = "  have h2 : P x = true := by\n    rw [\u2190 hget] at hall\n    exact hall i hi"
new2 = "  rw [\u2190 hget]\n  exact hall i hi"
assert old2 in t, "site2 missing"
t = t.replace(old2, new2)

open(p, "w", encoding="utf-8").write(t)
print("patched both sites")
