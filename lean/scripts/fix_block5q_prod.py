import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# 1. hprod's application: the 6th arg is hpair'.2 (defeats3, ProdDodgeFree's
#    4th hypothesis); the separate hpair' arg is dropped
i = next(i for i, l in enumerate(lines) if l.strip().startswith("hprod g' rest' hg' hrest' hs' hpair'"))
lines[i] = "    hprod g' rest' hg' hrest' hs' hpair'.2"
print("hprod call fixed at line", i + 1)

# 2. hgoT: the hfunPad rewrite belongs at h2 (after the evalRich_pairCirc at h2),
#    and the goal-side rw keeps only evalRich_pairCirc
i = next(i for i, l in enumerate(lines) if "rw [B5F.evalRich_pairCirc] at h2" in l)
assert "rw [hfunPad p]" in lines[i + 2], "hgoT shape"
lines[i + 2] = lines[i + 2].replace("rw [B5F.evalRich_pairCirc, hfunPad p]", "rw [B5F.evalRich_pairCirc]")
lines[i + 1] = lines[i + 1]  # keep
lines.insert(i + 1, "    rw [hfunPad p] at h2")
print("hgoT rw placement fixed at line", i + 1)

# 3. the prodDodgeFree_of_misclassPF branches: rw [he] -> subst he
n = 0
for i, l in enumerate(lines):
    if l.strip() == "rw [he]; exact (hsup g hg).1":
        lines[i] = l.replace("rw [he]; exact", "subst he; exact")
        n += 1
    elif l.strip() == "rw [he]; exact (hsup g hg).2 i hi":
        lines[i] = l.replace("rw [he]; exact", "subst he; exact")
        n += 1
print("subst fixes:", n)
assert n == 2, "expected 2 subst fixes"

open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
