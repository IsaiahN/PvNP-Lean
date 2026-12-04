p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t = open(p, encoding="utf-8").read()

start = t.index("      | cons y ys => first")
end = t.index("      | cons y ys => first") # placeholder
# find the end: the next line starting with '      | nil' or the theorem end — locate the zipW_getD block's end
# simpler: rebuild from the succ case to the end of that theorem
start_marker = "      | cons y ys => first"
i = t.index(start_marker)
# the block ends before the next blank line followed by nothing — find the last line of the first-try chain: the '| omega' line
j = t.index("        | omega", i)
j = t.index("\n", j) + 1
new_block = """      | cons y ys =>
        have hxs : n < xs.length := Nat.lt_of_succ_lt_succ hi
        have hys : n < ys.length := Nat.lt_of_succ_lt_succ hj
        simp only [zipW, List.getD_cons_succ]
        exact ih xs ys hxs hys
"""
t = t[:i] + new_block + t[j:]
open(p, "w", encoding="utf-8").write(t)
print("patched (the have-form)")
