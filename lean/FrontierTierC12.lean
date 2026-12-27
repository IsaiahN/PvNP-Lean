/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC12 — attempt `TierC11ID G`:
  the class identification `G ↔ ProgClass` ALONE (Tier C last residue).

  VERDICT (kernel-checked here): REFUTED modulo one minimal named
  G-field. `TierC11ID G → ¬ G expEst` (`id_imp_not_exp`): for every
  abstract class `G`, the identification forces `G` to exclude
  `expEst n = 2^(n-1)`. Hence the named genuine-containment field
  `TierC12Exp G := G expEst` — the minimal exact remaining step, true
  of the genuine poly-time TM class (writing `2^(n-1)` in binary is
  `n` bit-writes) — refutes the identification outright
  (`exp_refutes_id`), and with it the whole TierC10 joint
  (`exp_refutes_joint`, via TierC11 `joint_iff_id`). Everything
  around the identification is discharged: the necessary-condition
  wiring (any identified `G` must be poly-valued on its members,
  `id_imp_polyValued`; must contain the sanity members, `id_imp_square` / `id_imp_id_prog`),
  the honesty witness (`expEst_bitLenPoly`: the excluded function has
  poly bit-length, so `ProgClass` is *not* bit-length-faithful, not
  merely value-faithful), and the full consumption chain `TierC11ID G →
  TierC10Joint G → DetAddTiedField ∧ trichotomy` (replaying tierc-11
  with `joint_iff_id` feeding the discharged SharpP).

  HONESTY CAVEAT: `TierC12Exp` is a named field, never inhabited here —
  the genuine class `G` is external. What is proved unconditionally
  is the contrapositive shape: no class `G` containing `2^(n-1)` can
  *be* `ProgClass`. For the genuine `G`, the identification is
  therefore false, and no sharpening of the exhibited program model
  inside this loop can repair it — a faithful model must permit
  exponential values at polynomial bit-length. This does not touch
  settled #P-hardness of circuit counting (Valiant/#SAT), which is
  about the genuine class, not about `ProgClass`.

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is
  edited. The external TM class `G` and the Mint56 cited fields are
  named, never inhabited.
-/
import FrontierTierC11

namespace FrontierTierC

namespace TierC12

open FrontierTierC.TierC10
open FrontierTierC.TierC11
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierTierC.TierC8
open FrontierB3bMint.Mint56

section ExpWitness

/-- The calibration witness: `n ↦ 2^(n-1)`, the trivially-computable
    function whose output bit-length is `n` — in genuine FP, but not
    in `ProgClass` (TierC11 `not_progClass_exp`, growth). -/
def expEst (n : Nat) : ℝ := ((2 ^ (n - 1) : Nat) : ℝ)

/-- THE ONE NAMED SUB-FIELD: the genuine-containment property `G`
    contains the trivially-computable witness `expEst`. (For the
    genuine poly-time TM class this is obvious — the machine writes
    `1` followed by `n-1` zeros — but `G` is external; the field is
    named, never inhabited here.) -/
def TierC12Exp (G : (Nat → ℝ) → Prop) : Prop :=
  G expEst

/-- Non-membership of the witness, replayed (TierC11's calibration). -/
theorem not_progClass_expEst : ¬ TierC10.ProgClass expEst :=
  TierC11.not_progClass_exp

/-- The witness has polynomial bit-length: `bitLenOf expEst n = n`
    for `n ≥ 1` and `1` for `n = 0` (log of a true power of two).
    So the exclusion from `ProgClass` is a *value* exclusion, not a
    bit-length exclusion — the exhibited class is not faithful about
    what poly-time machines can write. -/
theorem expEst_bitLenPoly : TierC4.BitLenPoly expEst := by
  refine ⟨1, 1, fun n => ?_⟩
  have hf : ⌊expEst n⌋₊ = 2 ^ (n - 1) := by
    show ⌊((2 ^ (n - 1) : Nat) : ℝ)⌋₊ = 2 ^ (n - 1)
    exact Nat.floor_natCast _
  have hlog : Nat.log 2 (2 ^ (n - 1)) ≤ n := by
    by_contra h
    push Not at h
    have h2 : (2 : ℕ) ^ (Nat.log 2 (2 ^ (n - 1))) ≤ 2 ^ (n - 1) :=
      Nat.pow_log_le_self 2 (by positivity : 2 ^ (n - 1) ≠ 0)
    have h3 : (2 : ℕ) ^ (n + 1) ≤ 2 ^ (n - 1) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) h) h2
    have h4 : (2 : ℕ) ^ (n - 1) < 2 ^ (n + 1) :=
      Nat.pow_lt_pow_right (by norm_num : (1 : ℕ) < 2) (by omega)
    omega
  unfold TierC4.bitLenOf
  rw [hf]
  simp only [pow_one, one_mul]
  omega

end ExpWitness

section IdNecessary

/-- NECESSARY CONDITION, discharged: the identification forces `G` to
    exclude the witness. (contrapositive: any `G` containing
    `2^(n-1)` is not `ProgClass`.) -/
theorem id_imp_not_exp (G : (Nat → ℝ) → Prop) (hID : TierC11.TierC11ID G) :
    ¬ G expEst := by
  intro hG
  exact not_progClass_expEst ((hID expEst).mp hG)

/-- COROLLARY: the one minimal named G-field refutes the
    identification. The genuine TM class satisfies `TierC12Exp G`;
    for it, `TierC11ID G` is false. -/
theorem exp_refutes_id (G : (Nat → ℝ) → Prop)
    (hExp : TierC12.TierC12Exp G) : ¬ TierC11.TierC11ID G :=
  fun hID => id_imp_not_exp G hID hExp

/-- … and hence refutes the whole joint (TierC11 `joint_iff_id`
    carries the discharged SharpP conjunct). For the genuine `G`,
    `TierC10Joint G` is false as well. -/
theorem exp_refutes_joint (G : (Nat → ℝ) → Prop)
    (hExp : TierC12.TierC12Exp G) : ¬ TierC10.TierC10Joint G := by
  intro hJoint
  exact exp_refutes_id G hExp ((TierC11.joint_iff_id G).mp hJoint)

/-- The identification's necessary condition on `G`'s shape: every
    `G`-member is poly-valued (floors polynomially bounded) — the
    model's signature, replayed from TierC11 `progClass_polyValued`
    through the identification. Thus a faithful `G` (poly bit-length,
    exponential values allowed) can never satisfy it. -/
theorem id_imp_polyValued (G : (Nat → ℝ) → Prop) (hID : TierC11.TierC11ID G) :
    ∀ est, G est → ∃ K c, ∀ n, ⌊est n⌋₊ ≤ c * (n + 1) ^ K :=
  fun est hG => TierC11.progClass_polyValued ((hID est).mp hG)

/-- … and `G` must contain the program-sanity members
    (`konst 0`, `id`, square) — the identification cannot cheat by
    shrinking `G` to avoid the witness; the refutation is sharp, on
    the value-bound alone, not on emptiness. -/
theorem id_imp_zero (G : (Nat → ℝ) → Prop) (hID : TierC11.TierC11ID G) :
    G (fun _ => (0 : ℝ)) := (hID _).mpr TierC10.progClass_zero

theorem id_imp_id_prog (G : (Nat → ℝ) → Prop) (hID : TierC11.TierC11ID G) :
    G (fun n => (n : ℝ)) := (hID _).mpr TierC10.progClass_id

theorem id_imp_square (G : (Nat → ℝ) → Prop) (hID : TierC11.TierC11ID G) :
    G (fun n => ((n * n : Nat) : ℝ)) := (hID _).mpr TierC10.progClass_square

end IdNecessary

section Composition

/-- The identification feeds the joint: `TierC11ID G → TierC10Joint G`
    (TierC11 `joint_iff_id`, modulo the discharged SharpP). -/
theorem id_consumption_joint (G : (Nat → ℝ) → Prop)
    (hID : TierC11.TierC11ID G) : TierC10.TierC10Joint G :=
  (TierC11.joint_iff_id G).mpr hID

/-- … and the joint's exploitation is discharged through it: the tied
    field at `ProgClass`. -/
theorem id_consumption_detAdd (K : Nat) (hK : 1 ≤ K) (G : (Nat → ℝ) → Prop)
    (hID : TierC11.TierC11ID G) :
    TierC8.DetAddTiedField K TierC10.ProgClass :=
  TierC11.id_consumption_detAdd K hK G hID

/-- The trichotomy composition at the exhibited class, consumed
    modulo the identification (SharpP discharged; the randomized and
    DET-ADD arms remain named hypotheses). -/
theorem trichotomy_of_id (K : Nat) (ε : Nat → ℝ) (G : (Nat → ℝ) → Prop)
    (_hID : TierC11.TierC11ID G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass TierC10.ProgClass) K) :=
  TierC11.trichotomy_progClass K ε hRand hDet

/-- Verdict record for TierC12: SharpP discharged + identification →
  joint → tied field + trichotomy, AND the conditional refutation
  (the identification is impossible for any class containing the
  witness). -/
theorem tierc12_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (G : (Nat → ℝ) → Prop) (hID : TierC11.TierC11ID G)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    TierC5.SharpPHardCircuitCountP TierC10.ProgClass ∧
      TierC10.TierC10Joint G ∧
      TierC8.DetAddTiedField K TierC10.ProgClass ∧
      FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass TierC10.ProgClass) K) ∧
      ¬ G expEst :=
  ⟨TierC11.sharpP_progClass, id_consumption_joint G hID,
   id_consumption_detAdd K hK G hID, trichotomy_of_id K ε G hID hRand hDet,
   id_imp_not_exp G hID⟩

#print axioms not_progClass_expEst
#print axioms expEst_bitLenPoly
#print axioms id_imp_not_exp
#print axioms exp_refutes_id
#print axioms exp_refutes_joint
#print axioms id_imp_polyValued
#print axioms id_imp_zero
#print axioms id_imp_id_prog
#print axioms id_imp_square
#print axioms id_consumption_joint
#print axioms id_consumption_detAdd
#print axioms trichotomy_of_id
#print axioms tierc12_verdict

end Composition

end TierC12

end FrontierTierC
