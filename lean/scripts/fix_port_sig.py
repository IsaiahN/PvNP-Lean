import sys
sys.stdout.reconfigure(encoding="utf-8")
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2PortE.lean"
t = open(p, encoding="utf-8").read()

i = t.find("theorem prodDodgeFree6s2_sig")
j = t.find("end B5Q", i)
body = t[i:j]

old = """  intro i j hi hj hcomp
  have hcov := all_atD (fun hs => hs \u2208 headSigGrp6) headSig6 [] headCov6_true i
    (by rw [headSig6_len]; exact hi)
  have rcov := all_atD (fun rs => rs \u2208 restSigGrp6s2) restSig6s2 [] restCov6s2_true j
    (by rw [restIdx6s2_len]; exact hj)
  have gs := B5L.all_extract
    (fun hs => restSigGrp6s2.all (fun rs => !(compatS hs rs) || pFireS hs rs))
    headSigGrp6 grpScan6s2_true (headSig6.getD i []) hcov
  rw [all_atD _ restSigGrp6s2 [] gs (restSig6s2.getD j []) rcov] at gs
  have hpf : pFire6 i j = true := by
    have hb : (!(compatS (headSig6.getD i []) (restSig6s2.getD j []))) = false := by
      show (!(compat6 i j)) = false
      rw [hcomp]
    rw [hb] at gs
    simp only [Bool.false_or] at gs
    unfold pFire6 pFireS
    exact gs
  exact hpf"""

new = """  intro i j hi hj hcomp
  have hcov := all_atD (fun hs => decide (hs \u2208 headSigGrp6) = true) headSig6 [] headCov6_true i
    (by rw [headSig6_len]; exact hi)
  have rcov := all_atD (fun rs => decide (rs \u2208 restSigGrp6s2) = true) restSig6s2 [] restCov6s2_true j
    (by rw [restSig6s2_len]; exact hj)
  have gs1 := B5L.all_extract
    (fun hs => restSigGrp6s2.all (fun rs => !(compatS hs rs) || pFireS hs rs))
    headSigGrp6 grpScan6s2_true (headSig6.getD i []) (of_decide_eq_true hcov)
  have gs2 := B5L.all_extract
    (fun rs => !(compatS (headSig6.getD i []) rs) || pFireS (headSig6.getD i []) rs)
    restSigGrp6s2 gs1 (restSig6s2.getD j []) (of_decide_eq_true rcov)
  have hpf : pFire6 i j = true := by
    have hb : (!(compatS (headSig6.getD i []) (restSig6s2.getD j []))) = false := by
      show (!(compat6 i j)) = false
      rw [hcomp]
    rw [hb] at gs2
    simp only [Bool.false_or] at gs2
    unfold pFire6 pFireS
    exact gs2
  exact hpf"""
assert old in t, "sig proof miss"
t = t.replace(old, new, 1)
t = t.replace("end B5Q\n\nend B5Q", "end B5Q")
open(p, "w", encoding="utf-8", newline="\n").write(t)
print("the sig theorem's proof rewritten (the decide-coercion bridges + the two-step extraction)")
