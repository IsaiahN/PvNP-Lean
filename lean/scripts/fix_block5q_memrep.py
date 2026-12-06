import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# locate the two have blocks by content
i_s = next(i for i, l in enumerate(lines) if l.strip().startswith("have hsuppPad :"))
i_w = next(i for i, l in enumerate(lines) if l.strip().startswith("have hwidthPad :"))
# hsuppPad block: i_s .. (i_w - 1); hwidthPad block: i_w .. (i_w + 7)
assert "exact hc0w" in lines[i_w - 1], "suppPad tail anchor"
assert "exact hc0width i hi" in lines[i_w + 6], "widthPad tail anchor"

new_supp = [
    "  have hsuppPad : richSupportW (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) w := by",
    "    intro gg hmem",
    "    unfold padTo at hmem",
    "    rcases List.mem_append.mp hmem with hmem | hmem",
    "    \u00b7 exact hsupp gg (List.mem_cons.mpr (Or.inl hmem))",
    "    \u00b7 rcases List.mem_replicate.mp hmem with \u27e8_hne, he\u27e9",
    "      subst he",
    "      exact hc0w",
]
new_wid = [
    "  have hwidthPad : richWidth n (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) := by",
    "    intro gg hmem i hi",
    "    unfold padTo at hmem",
    "    rcases List.mem_append.mp hmem with hmem | hmem",
    "    \u00b7 exact hwidth gg (List.mem_cons.mpr (Or.inl hmem)) i hi",
    "    \u00b7 rcases List.mem_replicate.mp hmem with \u27e8_hne, he\u27e9",
    "      subst he",
    "      exact hc0width i hi",
]
lines = lines[:i_s] + new_supp + new_wid + lines[i_w + 7:]
open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print("both pad-membership haves rewritten (the correct mem_replicate order)")
