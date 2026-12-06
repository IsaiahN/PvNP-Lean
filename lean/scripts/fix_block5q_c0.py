import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. the and_eq-style all_congr: bne_false_iff is an Eq - apply it at the Bool
old = "  rw [List.all_congr (fun pr _ => bne_false_iff (evalRich (pairCirc pr.1 pr.2) p6))]"
new = "  rw [List.all_congr (fun pr _ => @bne_false_iff (evalRich (pairCirc pr.1 pr.2) p6))]"
assert old in t, "all_congr miss"
t = t.replace(old, new, 1)

# 2. the c0 obligation lemmas (the empty-wires gate), inserted before the
#    first consumer (standalone in Block5q - the anchor lives in Block5qBase)
anchor = "theorem hF1_of_datum6s2"
i = t.find(anchor)
assert i >= 0, "hF1_of_datum6s2 miss"
lemmas = """
theorem c0gate6_supp : c0gate6.wires.length \u2264 2 := by
  simp [c0gate6, G0c]

theorem c0gate6_wid : \u2200 i \u2208 c0gate6.wires, i < 6 := by
  simp [c0gate6, G0c]

theorem c0gate8_supp : c0gate8.wires.length \u2264 2 := by
  simp [c0gate8, G0c]

theorem c0gate8_wid : \u2200 i \u2208 c0gate8.wires, i < 8 := by
  simp [c0gate8, G0c]
"""
t = t[:i] + lemmas + t[i:]

# 3. the misclassPF calls: the (by decide) (by simp) -> the c0 lemmas; the
#    length-lemma order: cert6s2_len (hunif) then p6_len (hplen)
old_call6 = "c0gate6 c0gate6_false (by decide) (by simp) cert6s2_len cert6s2_len p6_off"
new_call6 = "c0gate6 c0gate6_false c0gate6_supp c0gate6_wid cert6s2_len p6_len p6_off"
n6 = t.count(old_call6)
t = t.replace(old_call6, new_call6)
print("6s2 calls fixed:", n6)

old_call3 = "c0gate6 c0gate6_false (by decide) (by simp) p6_len cert6s2_len p6_off"
new_call3 = "c0gate6 c0gate6_false c0gate6_supp c0gate6_wid cert6s2_len p6_len p6_off"
n3 = t.count(old_call3)
t = t.replace(old_call3, new_call3)
print("6s3 calls fixed:", n3)

old_call8 = "c0gate8 c0gate8_false (by decide) (by simp) p8_len cert8s3_len p8_off"
new_call8 = "c0gate8 c0gate8_false c0gate8_supp c0gate8_wid cert8s3_len p8_len p8_off"
n8 = t.count(old_call8)
t = t.replace(old_call8, new_call8)
print("8s3 calls fixed:", n8)

# the 8s2 vacuous window's call (cert8s2_len p8_len? read the variant)
old_call82 = "c0gate8 c0gate8_false (by decide) (by simp) p8_len cert8s2_len p8_off"
new_call82 = "c0gate8 c0gate8_false c0gate8_supp c0gate8_wid cert8s2_len p8_len p8_off"
n82 = t.count(old_call82)
t = t.replace(old_call82, new_call82)
print("8s2 calls fixed:", n82)

open(p, "w", encoding="utf-8", newline="\n").write(t)
