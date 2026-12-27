/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC9 — `DetAddTiedField K P`:
  the tied approximate hardness of `admCircuit` under `runtimeOfClass P`,
  attempted from the rounding side.

  VERDICT (kernel-checked here): PARTIAL, with the one named sub-field
  `DetAddTiedField K P` itself (TierC8's named remainder). Everything
  around it is discharged; the converse (SharpP ⇒ tied approximate
  hardness) is isolated to the single named hypothesis
  `RoundPatchClosure K P` (rounding a poly-tied approximation of the
  integer count to the exact count stays in `P` at the tied cost).

  1. THE HONEST TIED-COST WITNESS (discharged, TierC4 replayed): the
     binary runtime model `runtimeOfClass P` is honest
     (`runtimeOfClass_honest` — the charge always pays the output
     bit-length), charges exactly the poly bit-length for `P`-estimators
     (`runtimeOfClass_of_P`), and charges the exhaustive `2^n`
     (TierC1 `ieCost n`) for non-`P` estimators
     (`runtimeOfClass_ge_two_pow_of_notP`). The poly-charged branch is a
     `PolyTimeClass` member when the estimator has poly bit-length
     (`runtimeOfClass_poly_of_P`).
  2. THE ROUNDED ESTIMATOR EXHIBIT (discharged): `roundEst est` rounds
     an approximation of the integer count to the exact count:
     `⌊est n + 1/2⌋₊` for `n ≥ 2`, patched to `admCircuit n` for
     `n ≤ 1` (the only points where `epsPoly K n` can reach `1/2`: at
     `(n, K) = (0, _)` and `(1, 1)`). Exactness is discharged
     (`roundEst_eq_of_ge_two`, `roundEst_eq_adm`: from
     `epsPoly K n < 1/2` for `n ≥ 2`, `1 ≤ K`, the interval
     `[est n + 1/2]` lies in `[a, a+1)` over the integer count `a`).
     Its bit-length is poly (`roundEst_bitLenPoly`, by function
     equality with `admCircuit` + TierC4 `admCircuit_bitLenPoly`) and
     its tied cost is `≤ 1 * (n+1)^K` once it is in `P`
     (`roundEst_tiedCost_le`), so it is an exact tied counter the
     moment the class is closed under the rounding.
  3. THE CONVERSE, CONDITIONAL ON ROUNDING-CLOSURE (discharged):
     `RoundPatchClosure K P` — every `P`-estimator approximating
     `admCircuit` within `epsPoly K` rounds (with the finite patch) to
     an estimator still in `P` — gives
     `sharpP_roundClosure_imp_detAddTiedField`: SharpP implies the
     tied approximate field. The non-`P` branch is defeated by the
     `2^n` charge (`exists_pow_gt_mul`, as in TierC5's
     `tiedHardness_empty`); the `P` branch is rounded and fed to
     `SharpPHardCircuitCountP`. Hence the sharp index (discharged):
     under `RoundPatchClosure` and `1 ≤ K`,
     `DetAddTiedField K P ↔ SharpPHardCircuitCountP P`. The forward
     direction is TierC8's unconditional consumption; the backward
     direction is the new `RoundPatchClosure` consumption.
  4. CALIBRATION (discharged): the empty class satisfies the closure
     vacuously and the field itself is inhabited there
     (`detAddTiedField_empty`, via `sharpP_empty`); the universal
     class satisfies the closure trivially but fails SharpP
     (`roundClosure_univ`, `not_sharpP_univ`); the singleton class
     fails the tied field (`detAddTiedField_singleton_false`).
     Consumption into TierC2's restricted trichotomy
     (`detAddTiedField_trichotomy`) and the toy instance for every
     `K` (`toy_detAddTiedHardness_tierc9`, TierC8) are discharged.

  The minimal exact remaining step is therefore the joint named
  residue: "`P` is the genuine poly-time TM class (adequate AND
  rounding-closed)" ∧ `SharpPHardCircuitCountP P` — settled #P-hardness
  of circuit counting plus the class identification, cited never
  inhabited. No P=NP / P!=NP claim. No existing FrontierB3bMint
  artefact is edited.
-/
import FrontierTierC8

namespace FrontierTierC

namespace TierC9

open FrontierTierC.TierC8
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## 1. The honest tied-cost witness (TierC4, replayed) -/

/-- The honest tied-cost witness: the binary runtime model is honest —
    the charge always pays the output bit-length. -/
theorem honest_witness (P : (Nat → ℝ) → Prop) :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass P) :=
  TierC4.runtimeOfClass_honest P

/-- Honest lower bound: the charged runtime is always at least the
    binary output length. -/
theorem honest_ge_bitLenOf (P : (Nat → ℝ) → Prop) (est : Nat → ℝ) (n : Nat) :
    TierC4.bitLenOf est n ≤ TierC4.runtimeOfClass P est n :=
  TierC4.runtimeOfClass_ge_bitLenOf P est n

/-- Non-`P` estimators are charged at least the exhaustive `2^n`. -/
theorem honest_ge_two_pow_of_notP (P : (Nat → ℝ) → Prop) (est : Nat → ℝ)
    (hP : ¬ P est) (n : Nat) : 2 ^ n ≤ TierC4.runtimeOfClass P est n :=
  TierC4.runtimeOfClass_ge_two_pow_of_notP P est hP n

/-- Adequacy: `P`-estimators get exactly the poly bit-length charge
    (a `PolyTimeClass` member at the bit-length exponent). -/
theorem honest_poly_of_P (P : (Nat → ℝ) → Prop) (est : Nat → ℝ)
    (hP : P est) (hBit : TierC4.BitLenPoly est) :
    ∃ (K : Nat), TierC3.PolyTimeClass (TierC4.runtimeOfClass P) K est :=
  TierC4.runtimeOfClass_poly_of_P P est hP hBit

/-! ## 2. The rounded estimator exhibit -/

/-- The rounded estimator: `⌊est n + 1/2⌋₊` for `n ≥ 2`, patched to
    the exact count for `n ≤ 1` (the finitely many points where
    `epsPoly K n` can fail to be `< 1/2`: `n = 0` always, `n = 1, K = 1`). -/
noncomputable def roundEst (est : Nat → ℝ) : Nat → ℝ :=
  fun n => if n ≤ 1 then TierC4.admCircuit n else ((⌊est n + 1 / 2⌋₊ : ℕ) : ℝ)

/-- At `n ≤ 1` the rounded estimator is the exact count by definition
    (the finite patch — this is the patch `RoundPatchClosure` must
    keep inside `P`). -/
theorem roundEst_small (est : Nat → ℝ) {n : Nat} (hn : n ≤ 1) :
    roundEst est n = TierC4.admCircuit n := by
  unfold roundEst
  rw [if_pos hn]

/-- The error rate is below `1/2` outside the patched points. -/
theorem epsPoly_lt_half_of_ge_two {K n : Nat} (hK : 1 ≤ K) (hn : 2 ≤ n) :
    epsPoly K n < 1 / 2 := by
  have hbase : (3 : ℝ) ≤ ((n : ℝ) + 1) ^ K := by
    calc (3 : ℝ) ≤ ((n : ℝ) + 1) ^ 1 := by
          rw [pow_one]
          have hcast : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
          push_cast at hcast
          exact hcast
      _ ≤ ((n : ℝ) + 1) ^ K := pow_le_pow_right₀
          (by
            have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith) hK
  unfold epsPoly
  exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
    (lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) hbase)

/-- Rounding recovers the integer count for `n ≥ 2`: the approximation
    error `< 1/2` puts `est n + 1/2` in `[a, a+1)` over the integer
    count `a = bruteAccept (majPred n)`. -/
theorem roundEst_eq_of_ge_two {K : Nat} (hK : 1 ≤ K) (est : Nat → ℝ)
    (herr : ∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n)
    {n : Nat} (hn : 2 ≤ n) :
    roundEst est n = TierC4.admCircuit n := by
  have hlt := epsPoly_lt_half_of_ge_two hK hn
  have hbound := abs_le.mp (herr n)
  have hadm : TierC4.admCircuit n =
      ((FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred n) : ℕ) : ℝ) := rfl
  rw [hadm] at hbound
  have ha0 : (0 : ℝ) ≤ est n + 1 / 2 := by
    have hadm0 : (0 : ℝ) ≤ ((FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred n) : ℕ) : ℝ) := by
      positivity
    linarith [hbound.1, hlt, hadm0]
  have hfloor : ⌊est n + 1 / 2⌋₊ =
      FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred n) := by
    rw [Nat.floor_eq_iff ha0]
    constructor
    · linarith [hbound.1, hlt.le]
    · linarith [hbound.2, hlt]
  unfold roundEst
  rw [if_neg (by omega : ¬ n ≤ 1), hfloor, hadm]

/-- The rounded estimator is the exact count function, globally
    (patched points by definition, the rest by rounding). -/
theorem roundEst_eq_adm {K : Nat} (hK : 1 ≤ K) (est : Nat → ℝ)
    (herr : ∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n) :
    roundEst est = TierC4.admCircuit := by
  funext n
  by_cases hn : n ≤ 1
  · exact roundEst_small est hn
  · exact roundEst_eq_of_ge_two hK est herr (by omega)

/-- Its error is exactly 0, hence `≤ epsPoly` (positivity). -/
theorem roundEst_error_le {K : Nat} (hK : 1 ≤ K) (est : Nat → ℝ)
    (herr : ∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n) (n : Nat) :
    |roundEst est n - TierC4.admCircuit n| ≤ epsPoly K n := by
  rw [roundEst_eq_adm hK est herr, sub_self, abs_zero]
  unfold epsPoly
  positivity

/-- Its bit-length is poly — by function equality with the exhibit
    plus TierC4's discharged `admCircuit_bitLenPoly` (no magnitude
    argument of its own: the rounding is what keeps it poly). -/
theorem roundEst_bitLenPoly {K : Nat} (hK : 1 ≤ K) (est : Nat → ℝ)
    (herr : ∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n) :
    TierC4.BitLenPoly (roundEst est) := by
  rw [roundEst_eq_adm hK est herr]
  exact TierC4.admCircuit_bitLenPoly

/-- Its tied cost is `≤ 1 * (n+1)^K` once it is in `P`: the runtime is
    the bit-length, the bit-length is the exhibit's `≤ (n+1)^1`,
    padded to `K ≥ 1`. -/
theorem roundEst_tiedCost_le {K : Nat} (hK : 1 ≤ K) (P : (Nat → ℝ) → Prop)
    (est : Nat → ℝ)
    (herr : ∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n)
    (hPR : P (roundEst est)) (n : Nat) :
    TierC4.runtimeOfClass P (roundEst est) n ≤ 1 * (n + 1) ^ K := by
  rw [TierC4.runtimeOfClass_of_P P (roundEst est) hPR,
    roundEst_eq_adm hK est herr]
  have hb := TierC5.admCircuit_bitLen_le n
  have hpad : (n + 1) ^ 1 ≤ (n + 1) ^ K := Nat.pow_le_pow_right (Nat.le_add_left 1 n) hK
  omega

/-- Hence the rounded estimator is an exact tied counter the moment the
    class keeps it inside `P` (the `RoundPatchClosure` content for this
    one estimator). -/
theorem roundEst_exactTiedCounter {K : Nat} (hK : 1 ≤ K) (P : (Nat → ℝ) → Prop)
    (est : Nat → ℝ)
    (herr : ∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n)
    (hPR : P (roundEst est)) :
    TierC3.ExactPolyCountTied TierC4.admCircuit K (TierC4.runtimeOfClass P) :=
  ⟨roundEst est, 1, roundEst_tiedCost_le hK P est herr hPR, fun n => by
    rw [roundEst_eq_adm hK est herr]⟩

/-! ## 3. Rounding-closure: the single named hypothesis -/

/-- THE ONE NAMED HYPOTHESIS (never inhabited absolutely):
    `P` is closed under rounding (with the finite patch) — every
    `P`-estimator approximating the integer count within `epsPoly K`
    rounds (patched at `n ≤ 1`) to an estimator still in `P`. This is
    the rounding-closure TierC8 isolated as the converse's minimal
    remaining step, stated about the exhibited `roundEst` so the
    rounding mechanism is fully discharged and only the class
    membership is hypothesized. -/
def RoundPatchClosure (K : Nat) (P : (Nat → ℝ) → Prop) : Prop :=
  ∀ est, P est →
    (∀ n, |est n - TierC4.admCircuit n| ≤ epsPoly K n) →
    P (roundEst est)

/-- The empty class satisfies the closure vacuously — so the converse
    below is genuinely inhabited there (calibration, not a tautology:
    the universal class also satisfies the closure, which shows the
    closure alone does no hardness work; the hardness is in SharpP). -/
theorem roundClosure_empty (K : Nat) : RoundPatchClosure K TierC5.PEmpty :=
  fun _ hP _ => hP.elim

/-- The universal class satisfies the closure trivially. -/
theorem roundClosure_univ (K : Nat) :
    RoundPatchClosure K (fun _ => True) :=
  fun _ _ _ => True.intro

/-- … but the universal class fails SharpP, so closure + SharpP is the
    sharp joint (neither conjunct alone gives the field). -/
theorem not_sharpP_univ : ¬ TierC5.SharpPHardCircuitCountP (fun _ => True) :=
  fun h => h True.intro

/-! ## 4. The converse: SharpP + rounding-closure ⇒ tied approximate hardness -/

/-- THE CONVERSE (discharged modulo `RoundPatchClosure`): SharpP implies
    the tied approximate field. A tied witness `est` must be in `P`
    (else the `2^n` charge defeats the poly bound, as in TierC5); the
    class keeps `roundEst est` in `P`; `roundEst est = admCircuit`
    (discharged above), contradicting `SharpPHardCircuitCountP`. -/
theorem sharpP_roundClosure_imp_detAddTiedField (K : Nat) (hK : 1 ≤ K)
    (P : (Nat → ℝ) → Prop)
    (hSharp : TierC5.SharpPHardCircuitCountP P)
    (hRC : RoundPatchClosure K P) :
    TierC8.DetAddTiedField K P := by
  rintro ⟨est, c, hcost, herr⟩
  by_cases hP : P est
  · have hPR := hRC est hP herr
    rw [roundEst_eq_adm hK est herr] at hPR
    exact hSharp hPR
  · obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K c
    exact absurd (hcost n) (not_le.mpr (lt_of_lt_of_le hn
      (TierC4.runtimeOfClass_ge_two_pow_of_notP P est hP n)))

/-- TierC8's unconditional consumption, replayed: the field gives tied
    exact hardness, hence `CircuitCountTiedHardness`, hence (for
    `1 ≤ K`) `SharpPHardCircuitCountP`. -/
theorem detAddTiedField_consumption (K : Nat) (hK : 1 ≤ K) (P : (Nat → ℝ) → Prop)
    (hField : TierC8.DetAddTiedField K P) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K ∧
      TierC5.SharpPHardCircuitCountP P :=
  ⟨TierC8.detAddTiedField_imp_circuitCountTiedHardness K P hField,
    TierC8.detAddTiedField_imp_sharpP K hK P hField⟩

/-- THE SHARP INDEX (discharged iff): under rounding-closure and
    `1 ≤ K`, the tied approximate field IS settled #P-hardness of
    circuit counting — no less, no more. -/
theorem detAddTiedField_iff_sharpP_of_roundClosure (K : Nat) (hK : 1 ≤ K)
    (P : (Nat → ℝ) → Prop) (hRC : RoundPatchClosure K P) :
    TierC8.DetAddTiedField K P ↔ TierC5.SharpPHardCircuitCountP P :=
  ⟨fun hField => (detAddTiedField_consumption K hK P hField).2,
    fun hSharp => sharpP_roundClosure_imp_detAddTiedField K hK P hSharp hRC⟩

/-- Composition into the TierC2 restricted trichotomy (discharged):
    the field + randomized + detached DET-ADD arms give the restricted
    trichotomy over the runtime `PolyTimeClass`, via the SharpP
    consumption through TierC4 `trichotomy_runtime`. -/
theorem detAddTiedField_trichotomy (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (P : (Nat → ℝ) → Prop) (hField : TierC8.DetAddTiedField K P)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass P) K) :=
  TierC4.trichotomy_runtime K ε P
    (TierC8.detAddTiedField_imp_sharpP K hK P hField) hRand hDet

/-- The toy instance, for every `K` (TierC8 discharged; replayed so the
    toy/witness calibration travels with this loop). -/
theorem toy_detAddTiedHardness_tierc9 (K : Nat) :
    TierC8.DetAddTiedHardness TierC3.admAll K TierC3.toyCost :=
  TierC8.toy_detAddTiedHardness K

/-! ## 5. Calibration: the field holds exactly relative to `P` -/

/-- The field is inhabited at the empty class (vacuous closure +
    `sharpP_empty`): its content is entirely the identification of `P`. -/
theorem detAddTiedField_empty (K : Nat) (hK : 1 ≤ K) :
    TierC8.DetAddTiedField K TierC5.PEmpty :=
  sharpP_roundClosure_imp_detAddTiedField K hK TierC5.PEmpty TierC5.sharpP_empty
    (roundClosure_empty K)

/-- The singleton class fails the field (its SharpP failure, discharged): the field is a genuine restriction. -/
theorem detAddTiedField_singleton_false (K : Nat) (hK : 1 ≤ K) :
    ¬ TierC8.DetAddTiedField K (fun est => est = TierC4.admCircuit) :=
  fun hField => TierC5.not_sharpP_singleton
    (TierC8.detAddTiedField_imp_sharpP K hK _ hField)

/-- Verdict record for TierC9. -/
theorem tierc9_verdict (K : Nat) (hK : 1 ≤ K) (P : (Nat → ℝ) → Prop)
    (hRC : RoundPatchClosure K P) :
    (TierC8.DetAddTiedField K P ↔ TierC5.SharpPHardCircuitCountP P) ∧
      TierC8.DetAddTiedHardness TierC3.admAll K TierC3.toyCost ∧
      TierC8.DetAddTiedField K TierC5.PEmpty :=
  ⟨detAddTiedField_iff_sharpP_of_roundClosure K hK P hRC,
    toy_detAddTiedHardness_tierc9 K, detAddTiedField_empty K hK⟩

#print axioms honest_witness
#print axioms honest_ge_bitLenOf
#print axioms honest_ge_two_pow_of_notP
#print axioms honest_poly_of_P
#print axioms roundEst_small
#print axioms epsPoly_lt_half_of_ge_two
#print axioms roundEst_eq_of_ge_two
#print axioms roundEst_eq_adm
#print axioms roundEst_error_le
#print axioms roundEst_bitLenPoly
#print axioms roundEst_tiedCost_le
#print axioms roundEst_exactTiedCounter
#print axioms roundClosure_empty
#print axioms roundClosure_univ
#print axioms not_sharpP_univ
#print axioms sharpP_roundClosure_imp_detAddTiedField
#print axioms detAddTiedField_consumption
#print axioms detAddTiedField_iff_sharpP_of_roundClosure
#print axioms detAddTiedField_trichotomy
#print axioms toy_detAddTiedHardness_tierc9
#print axioms detAddTiedField_empty
#print axioms detAddTiedField_singleton_false
#print axioms tierc9_verdict

end TierC9

end FrontierTierC
