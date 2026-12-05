p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_defssplit.py"
t = open(p, encoding="utf-8").read()

# WinComplete lives in the ORIGINAL Block5q.lean core (line 120) - the defs
# parts' copies consume it. The fix: extract the WinComplete def (+ its
# docstring) from Block5q.lean into the machinery probe file (it is a pure
# definition - no decides), so every part imports it via ProbeMach.

# 1. read the def from Block5q.lean
bq = open(r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean", encoding="utf-8").read()
i = bq.index("def WinComplete")
j = bq.index("\n\n", i)
windef = bq[i:j]

# 2. append it to ProbeMach.lean (inside the B5Q namespace? ProbeMach has no
#    namespace - emit it in the B5Q namespace wrapper)
pm = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeMach.lean"
t2 = open(pm, encoding="utf-8").read()
if "def WinComplete" not in t2:
    t2 = t2.rstrip() + "\n\nnamespace B5Q\n\nopen B5F B5J B5L Step\n\n" + windef + "\n\nend B5Q\n"
    open(pm, "w", encoding="utf-8").write(t2)
    print("WinComplete def appended to ProbeMach.lean")

# 3. also write it as a standalone defs block the parts can see via ProbeMach
print("done")
