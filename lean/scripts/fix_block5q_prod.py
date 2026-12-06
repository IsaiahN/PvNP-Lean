import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
lines = open(p, encoding="utf-8").read().split("\n")
changed = False

# 1. the hprod call (if not yet fixed)
for i, l in enumerate(lines):
    if l.strip() == "hprod g' rest' hg' hrest' hs' hpair'":
        lines[i] = "    hprod g' rest' hg' hrest' hs' hpair'.2"
        print("hprod call fixed at line", i + 1)
        changed = True
        break
else:
    print("hprod call already fixed (ok)")

# 2. the hgoT goal-side rw (if not yet fixed)
for i, l in enumerate(lines):
    if "rw [B5F.evalRich_pairCirc] at h2" in l and ", hfunPad p]" in lines[i + 2]:
        lines[i + 2] = lines[i + 2].replace("rw [B5F.evalRich_pairCirc, hfunPad p]", "rw [B5F.evalRich_pairCirc]")
        print("hgoT goal-side rw fixed at line", i + 3)
        changed = True
        break
else:
    print("hgoT goal-side rw already fixed (ok)")

# 3. the misclass branches: rw [he]; exact -> subst he; exact (content-scan)
n = 0
for i, l in enumerate(lines):
    s = l.strip()
    if s.startswith("rw [he]; exact (hsup g hg)."):
        lines[i] = l.replace("rw [he]; exact", "subst he; exact")
        n += 1
        changed = True
print("subst fixes:", n)
if n != 2:
    print("WARNING: expected 2 subst fixes, got", n, "- reading the branch text:")
    for i, l in enumerate(lines):
        if "hsup g hg" in l or "hprod g'" in l:
            print("  line", i + 1, repr(l[:120]))

if changed or n:
    open(p, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
    print("WRITTEN")
else:
    print("nothing changed - not written")
