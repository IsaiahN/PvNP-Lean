p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QFixRestSig.lean"
lines = open(p, encoding="utf-8").read().split("\n")

# find the l2Ex6s2 def line (the last clean line before the damage)
# the damaged lines are the resist6s2_l2_exhibited block + the fallback lines
# rebuild the tail: keep everything through l2Ex6s2_correct's decide, then
# write the exhibited theorem with clean Unicode
out = []
for i, ln in enumerate(lines):
    if "l2Ex6s2" in ln and "def " in ln:
        # this and the correct theorem + decide are clean, keep them
        pass
out = lines[:247]  # keep through line 247 (blank after decide)

# append the clean exhibited theorem
out += [
    "theorem resist6s2_l2_exhibited : \u2203 e \u2208 restData6s2,",
    "    (List.range 5).all (fun k =>",
    "      evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k) := by",
    "  refine \u27e8(restIdx6s2.getD 577 (0, 0), restSig6s2.getD 577 []), ?_, l2Ex6s2_correct\u27e9",
    "  rw [restData6s2, zipW]",
    "  exact List.getElem_zipW_left",
    "",
    "end B5Q",
]
open(p, "w", encoding="utf-8").write("\n".join(out))
print("tail rebuilt (clean Unicode)")
