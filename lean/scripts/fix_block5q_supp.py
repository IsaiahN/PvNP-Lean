import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. remove the orphaned PRODUCT DATUM docstring (it now precedes a doc-comment)
old_doc = """/-- **THE PRODUCT DATUM AT n = 6 s = 2, THE SIG LEVEL (PROVEN):** every
cert-correct census-product
pair is IN the emitted sample \u2014 the generator's exact enumeration datum. -/
"""
if old_doc not in t:
    # try a looser match: find the docstring block by its opening line
    i = t.find("/-- **THE PRODUCT DATUM AT n = 6 s = 2, THE SIG LEVEL (PROVEN):**")
    assert i >= 0, "docstring not found"
    j = t.find("-/", i) + 2
    old_doc = t[i:j]
t = t.replace(old_doc + "\n", "", 1)

# 2. the and_eq_true name: Bool.and_eq_true_iff.mp
t = t.replace("Bool.and_eq_true.mp dodge6s1_check_true", "Bool.and_eq_true_iff.mp dodge6s1_check_true")
t = t.replace("Bool.and_eq_true.mp dodge8s1_check_true", "Bool.and_eq_true_iff.mp dodge8s1_check_true")

# 3. the support/width obligation lemmas (inserted after each check_true theorem)
supp6 = """
theorem dodge6s1_supp :
    richSupportW (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) 2 := by
  intro g' hg'
  simp [Ac0Rich.gates, pairCirc] at hg'
  rcases hg' with rfl | rfl
  \u00b7 simp [dodge6s1_head, G2] <;> omega
  \u00b7 simp [dodge6s1_rest, G2] <;> omega

theorem dodge6s1_wid :
    richWidth 6 (pairCirc dodge6s1_head (Ac0Rich.mk [dodge6s1_rest])) := by
  intro g' hg' i hi
  simp [Ac0Rich.gates, pairCirc] at hg'
  rcases hg' with rfl | rfl
  \u00b7 simp [dodge6s1_head, G2] at hi
    omega
  \u00b7 simp [dodge6s1_rest, G2] at hi
    omega
"""
supp8 = supp6.replace("dodge6s1", "dodge8s1")

for frag, supp in [("dodge6s1", supp6), ("dodge8s1", supp8)]:
    anchor = f"theorem {frag}_check_true : {frag}_check = true := by decide"
    assert anchor in t, f"anchor miss {frag}"
    t = t.replace(anchor, anchor + "\n" + supp, 1)

# 4. the frag theorems pass the lemma proofs (not by decide)
for frag, cert, pt in [("dodge6s1", "cert6s1", "p6s1"), ("dodge8s1", "cert8s1", "p8s1")]:
    old_f = f"""    (h {frag}_head (Ac0Rich.mk [{frag}_rest]) rfl (by decide) (by decide)
      \u27e8rfl, {frag}_neg.2.1\u27e9)"""
    new_f = f"""    (h {frag}_head (Ac0Rich.mk [{frag}_rest]) rfl {frag}_supp {frag}_wid
      \u27e8rfl, {frag}_neg.2.1\u27e9)"""
    assert old_f in t, f"frag arg miss {frag}"
    t = t.replace(old_f, new_f, 1)

open(p, "w", encoding="utf-8", newline="\n").write(t)
print("patched: the orphaned docstring removed, and_eq_true_iff, the supp/wid lemmas, the frag args")
