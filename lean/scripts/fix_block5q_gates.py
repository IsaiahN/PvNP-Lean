import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
lines = open(p, encoding="utf-8").read().split("\n")

def block_bounds(idx):
    j = idx + 1
    while j < len(lines) and not (lines[j].strip().startswith("have ") or
                                  lines[j].strip().startswith("theorem ") or
                                  lines[j].strip().startswith("obtain ") or
                                  lines[j].strip() == ""):
        j += 1
    return j

i_s = next(i for i, l in enumerate(lines) if l.strip().startswith("have hsuppPad :"))
i_w = next(i for i, l in enumerate(lines) if l.strip().startswith("have hwidthPad :"))
e_s, e_w = block_bounds(i_s), block_bounds(i_w)

new_supp = [
    "  have hsuppPad : richSupportW (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) w := by",
    "    intro gg hmem",
    "    unfold padTo at hmem",
    "    simp only [B5F.pairCirc, Ac0Rich.gates] at hmem",
    "    rcases List.mem_cons.mp hmem with rfl | hmem",
    "    \u00b7 exact hsupp g (List.mem_cons.mpr (Or.inl rfl))",
    "    rcases List.mem_append.mp hmem with hmem | hmem",
    "    \u00b7 exact hsupp gg (List.mem_cons.mpr (Or.inr hmem))",
    "    \u00b7 rcases List.mem_replicate.mp hmem with \u27e8_hne, he\u27e9",
    "      subst he",
    "      exact hc0w",
]
new_wid = [
    "  have hwidthPad : richWidth n (pairCirc g (Ac0Rich.mk (padTo c0 rest.gates s))) := by",
    "    intro gg hmem i hi",
    "    unfold padTo at hmem",
    "    simp only [B5F.pairCirc, Ac0Rich.gates] at hmem",
    "    rcases List.mem_cons.mp hmem with rfl | hmem",
    "    \u00b7 exact hwidth g (List.mem_cons.mpr (Or.inl rfl)) i hi",
    "    rcases List.mem_append.mp hmem with hmem | hmem",
    "    \u00b7 exact hwidth gg (List.mem_cons.mpr (Or.inr hmem)) i hi",
    "    \u00b7 rcases List.mem_replicate.mp hmem with \u27e8_hne, he\u27e9",
    "      subst he",
    "      exact hc0width i hi",
]
lines = lines[:i_s] + new_supp + new_wid + lines[e_w:]
open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
print("both pad haves rewritten (the gates chain + the head-gate branch)")

# the width branch of prodDodgeFree_of_misclassPF: subst -> rw at hi
t = "\n".join(lines)
t = t.replace("subst he; exact (hsup g hg).2 i hi", "rw [he] at hi; exact (hsup g hg).2 i hi", 1)
open(p, "w", encoding="utf-8", newline="\n").write(t)
print("the width branch fixed (rw at hi)")
