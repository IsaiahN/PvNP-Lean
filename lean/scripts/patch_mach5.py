p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

old = "    apply List.mem_range.mpr\n    omega"
new = "    apply List.mem_range.mpr\n    trace_state\n    omega"
assert old in t, "site missing"
t = t.replace(old, new)
open(p, "w", encoding="utf-8").write(t)
print("patched (trace)")
