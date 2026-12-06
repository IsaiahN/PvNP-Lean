import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.Block5q
import LeanReceipts.B5QS2PortA
import LeanReceipts.B5QWL62Mach
import LeanReceipts.B5QWL62RestCov

/-!
# B5QWL62Main — THE WINDOW-LIFT TRANSFER'S FIRST EXERCISE, COMPLETED AT THE SIG LEVEL

The transfer route: a cert-correct support-2 width-6 richSize-2 fragment pair
has the SAME six signature rows as some census-product pair (the gate half via
`gateSig6_complete`, the rest half via `restSigCov62`) — so the banked
kernel-checked census-product datum (`prodDodgeFree6s2_eval`) carries it, and
the fragment pair errs at p6. This REPRODUCES the projection route's datum
(B5QDatumW2Run.datumW2) through the WINDOW-LIFT ROUTE — the two routes agree.

HONEST SCOPE (named, never glossed): this is the transfer at the SIX signature
points (the five cert points + the entering point) — exactly what every banked
consumer reads. It is NOT the full 64-input `WindowLift` def: the rest half's
64-input OR-pair coverage would be the ~2·10^10-step decide, deliberately NOT
staged, and NOTHING banked consumes it — after B5QDatumW2Run the window lifts
at the (6,2) window are consumed nowhere. NO P VS NP CLAIM.
-/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The cert's membership → the getD normal form (the five literal points). -/
theorem cert6s2_getD_of_mem' {a : List Bool} (ha : a ∈ cert6s2) :
    ∃ t, t < 5 ∧ cert6s2.getD t [] = a := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨0, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨1, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨2, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨3, by norm_num, rfl⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨4, by norm_num, rfl⟩
  exact absurd ha List.not_mem_nil

/-! #### the row-extraction helpers (the sig rows ARE the evals, per position) -/

theorem headRow62 (i : Nat) (hi : i < censusClass6.length) (t : Nat) (ht : t < 5) :
    (headSig6.getD i []).getD t false
      = midEvalR (atG censusClass6 i) (cert6s2.getD t []) := by
  interval_cases t
  all_goals
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := headSigOk6_extract i hi
    first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4

theorem headRow62p (i : Nat) (hi : i < censusClass6.length) :
    (headSig6.getD i []).getD 5 false = midEvalR (atG censusClass6 i) p6 :=
  (headSigOk6_extract i hi).2.2.2.2.2.2

theorem restRow62 (j : Nat) (hj : j < restIdx6s2.length) (t : Nat) (ht : t < 5) :
    (restSig6s2.getD j []).getD t false
      = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) (cert6s2.getD t []) := by
  interval_cases t
  all_goals
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := restSigOk6s2_extract j hj
    first | exact r0 | exact r1 | exact r2 | exact r3 | exact r4

theorem restRow62p (j : Nat) (hj : j < restIdx6s2.length) :
    (restSig6s2.getD j []).getD 5 false
      = evalRich (restOf6s2 (restIdx6s2.getD j (0, 0))) p6 :=
  (restSigOk6s2_extract j hj).2.2.2.2.2.2

/-! #### THE PAIR-SIGNATURE TRANSFER -/

/-- **THE SIG-LEVEL WINDOW LIFT AT THE (6,2) WINDOW (PROVEN):** every
richSize-2 support-2 width-6 fragment pair has the same six signature rows as
some census-product pair — the gate half (`gateSig6_complete`, the 64-input
functional identity per gate) + the rest half (`restSigCov62`, the OR-pair
coverage at the sig level) + the banked sig-verification lemmas. -/
theorem pairSig62_transfer (g : MidRich) (rest : Ac0Rich)
    (hsize : richSize rest = 2)
    (hsupp : richSupportW (pairCirc g rest) 2)
    (hwidth : richWidth 6 (pairCirc g rest)) :
    ∃ h k, h < censusClass6.length ∧ k < restIdx6s2.length ∧
      (∀ t : Nat, t < 5 →
        evalRich (pairCirc g rest) (cert6s2.getD t [])
          = evalRich (pairCirc (atG censusClass6 h)
              (restOf6s2 (restIdx6s2.getD k (0, 0)))) (cert6s2.getD t [])) ∧
      (evalRich (pairCirc g rest) p6
          = evalRich (pairCirc (atG censusClass6 h)
              (restOf6s2 (restIdx6s2.getD k (0, 0)))) p6) := by
  obtain ⟨rs⟩ := rest
  have hrlen : rs.length = 2 := by
    rw [show richSize (Ac0Rich.mk rs) = rs.length from rfl]; exact hsize
  cases rs with
  | nil => simp only [List.length_nil] at hrlen; omega
  | cons r1 rs1 =>
    cases rs1 with
    | nil => simp only [List.length_cons] at hrlen; omega
    | cons r2 rs2 =>
      cases rs2 with
      | nil =>
        -- the three gates' census reps (the gate half, 64-input identities)
        obtain ⟨hg, hgl, hgf⟩ := gateSig6_complete g
          (hsupp g (by simp only [B5F.pairCirc, Ac0Rich.gates]
            exact List.mem_cons_self ..))
          (hwidth g (by simp only [B5F.pairCirc, Ac0Rich.gates]
            exact List.mem_cons_self ..))
        obtain ⟨hi1, hi1l, hi1f⟩ := gateSig6_complete r1
          (hsupp r1 (by simp only [B5F.pairCirc, Ac0Rich.gates]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (hwidth r1 (by simp only [B5F.pairCirc, Ac0Rich.gates]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        obtain ⟨hi2, hi2l, hi2f⟩ := gateSig6_complete r2
          (hsupp r2 (by simp only [B5F.pairCirc, Ac0Rich.gates]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          (hwidth r2 (by simp only [B5F.pairCirc, Ac0Rich.gates]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        -- the rest half: the OR-pair coverage
        obtain ⟨k, hkl, hcov⟩ := restSigCov62 hi1 hi1l hi2 hi2l
        refine ⟨hg, k, hgl, hkl, ?_, ?_⟩
        · intro t ht
          have hX : (cert6s2.getD t []).length = 6 := cert6s2_len _ (pt6_mem t ht)
          rw [B5F.evalRich_pairCirc, B5F.evalRich_pairCirc,
            show evalRich (Ac0Rich.mk [r1, r2]) (cert6s2.getD t [])
              = (midEvalR r1 (cert6s2.getD t []) || midEvalR r2 (cert6s2.getD t []))
              from rfl,
            hgf _ hX, hi1f _ hX, hi2f _ hX,
            ← restRow62 k hkl t ht, ← hcov t ht,
            headRow62 hi1 hi1l t ht, headRow62 hi2 hi2l t ht]
          rfl
        · have hX : p6.length = 6 := p6_len
          rw [B5F.evalRich_pairCirc, B5F.evalRich_pairCirc,
            show evalRich (Ac0Rich.mk [r1, r2]) p6
              = (midEvalR r1 p6 || midEvalR r2 p6) from rfl,
            hgf p6 hX, hi1f p6 hX, hi2f p6 hX,
            ← restRow62p k hkl, ← hcov 5 (by omega),
            headRow62p hi1 hi1l, headRow62p hi2 hi2l]
          rfl

/-! #### THE DATUM VIA THE TRANSFER ROUTE (the exercise's reproduction) -/

/-- **THE w = 2 FRAGMENT GATE VIA THE TRANSFER (PROVEN):** the same datum as
B5QDatumW2Run.datumW2, closed through the sig-level window lift at the (6,2)
window: the fragment pair's six signature rows equal a census product's, the
banked kernel-checked census-product datum errs that product at p6, and the
fragment pair errs with it. THE CROSS-CHECK: two independent routes (the
projection route and the transfer route) agree on the datum. -/
theorem datumW2_via_transfer : MisclassAtPF cert6s2 2 2 6 p6 := by
  intro g rest hsize hsupp hwidth hF hcontra
  rw [p6_off] at hcontra
  obtain ⟨h, k, hhl, hkl, hcert, hp6eq⟩ := pairSig62_transfer g rest hsize hsupp hwidth
  have hmemH : atG censusClass6 h ∈ censusClass6 := getD_mem censusClass6 G0 h hhl
  have hmemR : restOf6s2 (restIdx6s2.getD k (0, 0)) ∈ restClass6s2 :=
    List.mem_map.mpr ⟨restIdx6s2.getD k (0, 0),
      getD_mem restIdx6s2 (0, 0) k hkl, rfl⟩
  have hsizeR : richSize (restOf6s2 (restIdx6s2.getD k (0, 0))) = 2 :=
    richSize_restOf6s2 _
  have hcorr : B5F.defeats3 cert6s2
      (pairCirc (atG censusClass6 h) (restOf6s2 (restIdx6s2.getD k (0, 0)))) := by
    intro a ha
    obtain ⟨t, ht, hget⟩ := cert6s2_getD_of_mem' ha
    have hfrag := hF.2 _ (pt6_mem t ht)
    rw [hcert t ht] at hfrag
    rw [← hget, hfrag]
  have hp := prodDodgeFree6s2_eval (atG censusClass6 h)
    (restOf6s2 (restIdx6s2.getD k (0, 0))) hmemH hmemR hsizeR hcorr
  cases hbp : evalRich (pairCirc (atG censusClass6 h)
      (restOf6s2 (restIdx6s2.getD k (0, 0)))) p6
  · rw [hbp] at hp
    rw [p6_off] at hp
    simp at hp
  · rw [hp6eq] at hcontra
    rw [hbp] at hcontra
    exact Bool.noConfusion hcontra

end B5Q
