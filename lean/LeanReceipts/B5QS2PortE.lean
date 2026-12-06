import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QS2PortA

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem prodDodgeFree6s2_sig :
    ∀ i j, i < censusClass6.length → j < restIdx6s2.length →
      compat6 i j = true → pFire6 i j = true := by
  intro i j hi hj hcomp
  have hcov := all_atD (fun hs => decide (hs ∈ headSigGrp6) = true) headSig6 [] headCov6_true i
    (by rw [headSig6_len]; exact hi)
  have rcov := all_atD (fun rs => decide (rs ∈ restSigGrp6s2) = true) restSig6s2 [] restCov6s2_true j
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
      rfl
    rw [hb] at gs2
    simp only [Bool.false_or] at gs2
    unfold pFire6 pFireS
    exact gs2
  exact hpf

/-- **THE SIG BRIDGE (PROVEN):** a cert-correct census-product pair is
signature-compatible (the sigs ARE the evals — the verification lemmas above). -/
theorem compat6_bridge {g : MidRich} {rest : Ac0Rich} {i j : Nat}
    (hi : i < censusClass6.length) (hj : j < restIdx6s2.length)
    (hgi : atG censusClass6 i = g) (hrj : restOf6s2 (restIdx6s2.getD j (0, 0)) = rest)
    (hF : B5F.defPairF3 cert6s2 2 g rest) : compat6 i j = true := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := headSigOk6_extract i hi
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := restSigOk6s2_extract j hj
  rw [hgi] at s0 s1 s2 s3 s4 s5
  rw [hrj] at r0 r1 r2 r3 r4 r5
  have hlab0 := certLab6_at 0 (by norm_num)
  have hlab1 := certLab6_at 1 (by norm_num)
  have hlab2 := certLab6_at 2 (by norm_num)
  have hlab3 := certLab6_at 3 (by norm_num)
  have hlab4 := certLab6_at 4 (by norm_num)
  have hp0 : (midEvalR g (cert6s2.getD 0 []) || evalRich rest (cert6s2.getD 0 []))
      = satOfBits (cert6s2.getD 0 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 0 []) = satOfBits (cert6s2.getD 0 [])
    exact hF.2 _ (pt6_mem 0 (by norm_num))
  have hp1 : (midEvalR g (cert6s2.getD 1 []) || evalRich rest (cert6s2.getD 1 []))
      = satOfBits (cert6s2.getD 1 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 1 []) = satOfBits (cert6s2.getD 1 [])
    exact hF.2 _ (pt6_mem 1 (by norm_num))
  have hp2 : (midEvalR g (cert6s2.getD 2 []) || evalRich rest (cert6s2.getD 2 []))
      = satOfBits (cert6s2.getD 2 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 2 []) = satOfBits (cert6s2.getD 2 [])
    exact hF.2 _ (pt6_mem 2 (by norm_num))
  have hp3 : (midEvalR g (cert6s2.getD 3 []) || evalRich rest (cert6s2.getD 3 []))
      = satOfBits (cert6s2.getD 3 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 3 []) = satOfBits (cert6s2.getD 3 [])
    exact hF.2 _ (pt6_mem 3 (by norm_num))
  have hp4 : (midEvalR g (cert6s2.getD 4 []) || evalRich rest (cert6s2.getD 4 []))
      = satOfBits (cert6s2.getD 4 []) := by
    show evalRich (pairCirc g rest) (cert6s2.getD 4 []) = satOfBits (cert6s2.getD 4 [])
    exact hF.2 _ (pt6_mem 4 (by norm_num))
  unfold compat6 compatS
  rw [s0, r0, s1, r1, s2, r2, s3, r3, s4, r4, hp0, hp1, hp2, hp3, hp4,
    hlab0, hlab1, hlab2, hlab3, hlab4]
  simp

theorem pFire6_bridge {g : MidRich} {rest : Ac0Rich} {i j : Nat}
    (hi : i < censusClass6.length) (hj : j < restIdx6s2.length)
    (hgi : atG censusClass6 i = g) (hrj : restOf6s2 (restIdx6s2.getD j (0, 0)) = rest)
    (hcomp : compat6 i j = true) :
    evalRich (pairCirc g rest) p6 = true := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := headSigOk6_extract i hi
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := restSigOk6s2_extract j hj
  rw [hgi] at s5
  rw [hrj] at r5
  have hpf := prodDodgeFree6s2_sig i j hi hj hcomp
  unfold pFire6 pFireS at hpf
  rw [B5F.evalRich_pairCirc, ← s5, ← r5]
  exact hpf

/-- **THE PRODUCT DATUM AT n = 6 s = 2, THE EVAL LEVEL (PROVEN):** every
cert-correct census-product pair errs at the entering point — the kernel-checked
scan's lift to the actual circuits (the sigs ARE the evals). -/
theorem prodDodgeFree6s2_eval :
    ∀ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass6 → rest ∈ restClass6s2 →
      richSize rest = 2 → B5F.defeats3 cert6s2 (pairCirc g rest) →
      evalRich (pairCirc g rest) p6 ≠ satOfBits p6 := by
  intro g rest hg hrest _hsize hcorr
  obtain ⟨i, hi, hgi⟩ := mem_atG hg
  obtain ⟨j, hj, hrj⟩ := mem_restClass6s2 hrest
  have hcomp := compat6_bridge hi hj hgi hrj ⟨_hsize, hcorr⟩
  rw [pFire6_bridge hi hj hgi hrj hcomp, p6_off]
  exact fun hcon => Bool.noConfusion hcon
end B5Q
