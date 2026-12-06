import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# locate by content, verify by neighbors
i_wid = next(i for i, l in enumerate(lines) if l.strip().startswith("richWidth 6 (pairCirc dodge8s1_head"))
assert "dodge8s1_wid" in lines[i_wid - 1] or "dodge8s1_wid" in lines[i_wid - 2], "wid anchor"
lines[i_wid] = lines[i_wid].replace("richWidth 6", "richWidth 8", 1)
print("wid literal fixed at line", i_wid + 1)

# the replicate branches: find the rw [he] lines and replace with subst
fixed = 0
for i, l in enumerate(lines):
    if l.strip() == "rw [he]":
        lines[i] = l.replace("rw [he]", "subst he", 1)
        fixed += 1
    elif l.strip() == "rw [he] at hi":
        lines[i] = l.replace("rw [he] at hi", "subst he", 1)
        fixed += 1
print("rw->subst fixes:", fixed)

open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
