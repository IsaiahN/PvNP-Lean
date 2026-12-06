import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Block5q.lean"
t = open(p, encoding="utf-8").read()

# 1. F6s2_all_bne: the all_eq_true form (no all_congr)
old = """theorem F6s2_all_bne : Fpairs6s2.all
    (fun pr => evalRich (pairCirc pr.1 pr.2) p6 != satOfBits p6) = true := by
  have h := F6s2_err_true
  unfold F6s2_err at h
  rw [p6_off]
  rw [List.all_congr (fun pr _ => @bne_false_iff (evalRich (pairCirc pr.1 pr.2) p6))]
  exact h"""
new = """theorem F6s2_all_bne : Fpairs6s2.all
    (fun pr => evalRich (pairCirc pr.1 pr.2) p6 != satOfBits p6) = true := by
  apply List.all_eq_true.mpr
  intro pr hpr
  have h := F6s2_err_true
  unfold F6s2_err at h
  have hsix := List.all_eq_true.mp h pr hpr
  rw [p6_off]
  rw [bne_false_iff]
  exact beq_iff_eq.mpr hsix"""
assert old in t, "F6s2_all_bne miss"
t = t.replace(old, new, 1)

# 2. routeB_window_step's hcorrect: the .all form -> the forall form
n = t.count("hcert1 cover6s2_ok.1 cover6s2_ok.2")
t = t.replace("hcert1 cover6s2_ok.1 cover6s2_ok.2",
              "hcert1 (List.all_eq_true.mp cover6s2_ok.1) cover6s2_ok.2")
print("cover6s2_ok.1 fixes:", n)

open(p, "w", encoding="utf-8", newline="\n").write(t)
