/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC2 — the EXACT arm, gated
  arbitrary-(c,K) hardness (`RemainingField_ExactDepth3Hardness adm K`).

  VERDICT (kernel-checked here): REFUTED as TierC1 stated it — and the
  refutation is one level deeper than TierC1's. TierC1 added a cost
  gate `cost n ≤ c·(n+1)^K` to Mint56's un-gated field, but the gate
  still does not bite: in `ExactPolyCount adm K` the `cost` function
  is existentially quantified *independently* of `est`. The witness
  `est := adm, cost := fun _ => 0, c := 0` satisfies both conjuncts
  for every `adm` and every `K` (`exactPolyCount_trivial`). Hence
  `ExactCountingHardCore adm K` (= `RemainingField_ExactDepth3Hardness`)
  is false for every `adm`, and TierC1's `TrichotomyGated` is
  uninhabitable (`gated_trichotomy_uninhabitable`). No cost bound on a
  detached `cost` function can express "no poly-time estimator
  computes `adm`", because Lean's `(Nat → ℝ) → Prop` quantifier
  ranges over all set-theoretic functions, computable or not.

  What is discharged here:

  1. SECOND REFUTATION: `tierc1_remainingField_refuted`,
     `tierc1_exactHardCore_refuted`, `gated_trichotomy_uninhabitable`.
  2. NON-INTERFERENCE: the TierC1 estimator exhibit (exact,
     cost `2^n` defeating `(n+1)^3` for `n ≥ 16`) coexists with the
     trivial counter (`witness_coexists_with_trivial_counter`):
     defeating one exhibited exact estimator's cost is not a
     hardness theorem for the class, since the trivial counter
     above is a second exact "estimator" inside the same
     definition. This discharges the reduction step: cost defeat of
     `ieEst` does not transport to `¬ ExactPolyCount`.
  3. VACUITY OF TIER-C1 WIRING: `trichotomy_tierc1`'s hypothesis is
     false, so the gated trichotomy it wires is uninhabitable;
     anything follows from it ex falso (`tierc1_wiring_vacuous`).
  4. MINIMAL REPAIR ISOLATED: the estimator must be restricted to a
     computability class `P : (Nat → ℝ) → Prop` (poly-time computable
     w.r.t. circuit encoding). `ExactPolyCountRestricted` carries
     `P est`; discharged: `P adm → ExactPolyCountRestricted`
     (`exactPolyCountRestricted_of_adm_in_class`), so restricted
     hardness implies `¬ P adm`
     (`restricted_hardness_imp_not_adm_in_class`). The genuine
     remaining hardness is `RemainingField_PolyTimeExactHardness
     adm K P` over such a `P` with `adm` a circuit count function —
     named, never inhabited here. The restricted trichotomy wiring
     (`trichotomy_restricted`) is discharged conditionally on it.
     The missing ingredient is thus a computability model for
     estimators + the settled #P-hardness over circuit encodings,
     NOT a cost bound. The `CnfCountingReductionChain` (Mint56)
     remains the cited external chain, consumed only as a hypothesis.

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC1

namespace FrontierTierC

namespace TierC2

open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## The TierC1 gated field is still trivially inhabited -/

/-- The TierC1 gate does not bite: `est := adm` with `cost := 0`,
    `c := 0` satisfies `ExactPolyCount adm K` for every `adm, K`.
    The cost function is quantified independently of the estimator,
    so bounding it bounds nothing. -/
theorem exactPolyCount_trivial (adm : Nat → ℝ) (K : Nat) :
    ExactPolyCount adm K :=
  ⟨adm, fun _ => 0, 0, fun _ => Nat.zero_le _, fun _ => rfl⟩

/-- SECOND REFUTATION: TierC1's named remaining field is false for
    every `adm, K` — as stated it cannot be the genuine hardness arm. -/
theorem tierc1_remainingField_refuted (adm : Nat → ℝ) (K : Nat) :
    ¬ RemainingField_ExactDepth3Hardness adm K := by
  unfold RemainingField_ExactDepth3Hardness ExactCountingHardCore
  intro h
  exact h (exactPolyCount_trivial adm K)

/-- Corollary: the TierC1 hard core is false for every `adm, K`. -/
theorem tierc1_exactHardCore_refuted (adm : Nat → ℝ) (K : Nat) :
    ¬ ExactCountingHardCore adm K := by
  unfold ExactCountingHardCore
  intro h
  exact h (exactPolyCount_trivial adm K)

/-- Corollary: TierC1's gated trichotomy is uninhabitable (its exact
    arm is false), whatever the other two arms do. -/
theorem gated_trichotomy_uninhabitable (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ) :
    ¬ TrichotomyGated adm K ε := by
  unfold TrichotomyGated
  intro h
  exact tierc1_exactHardCore_refuted adm K h.1

/-! ## Cost defeat of one exhibit does not imply hardness -/

/-- The TierC1 witness-scale cost defeat (`ieCost` defeats `(n+1)^3`)
    and the trivial exact counter coexist: the conjunction is
    inhabited. Defeating `ieEst`'s cost therefore does not, by
    itself, establish `¬ ExactPolyCount` — the reduction step from
    exhibit defeat to class hardness is discharged as *non*-transport. -/
theorem witness_coexists_with_trivial_counter (adm : Nat → ℝ) (K : Nat) (n : Nat)
    (hn : 16 ≤ n) :
    ieCost n > (n + 1) ^ 3 ∧ ExactPolyCount adm K :=
  ⟨ie_cost_defeats_poly3 n hn, exactPolyCount_trivial adm K⟩

/-- The TierC1 conjunction-decomposition estimator is exact at every
    `n` (error 0), yet `ExactPolyCount` still holds via the trivial
    counter: exactness of the exhibit plus cost defeat of the exhibit
    is compatible with poly-cost exact counting in the definition. -/
theorem ieEst_exact_yet_trivial_counter (adm : Nat → ℝ) (K n : Nat)
    (C : Cube n → Bool) :
    |ieEst n C - accProb n C| ≤ epsPoly K n ∧ ExactPolyCount adm K :=
  ⟨ie_error_zero n K C, exactPolyCount_trivial adm K⟩

/-! ## TierC1 wiring is vacuous -/

/-- TierC1's `trichotomy_tierc1` hypothesis is false, so its wiring
    target is empty: from the (false) exact arm anything follows,
    including the gated trichotomy together with `False`. -/
theorem tierc1_wiring_vacuous (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ)
    (hHard : RemainingField_ExactDepth3Hardness adm K) :
    TrichotomyGated adm K ε ∧ False :=
  ⟨⟨hHard, (tierc1_remainingField_refuted adm K hHard).elim⟩,
   tierc1_remainingField_refuted adm K hHard⟩

/-! ## Minimal repair: restrict the estimator to a computability class -/

/-- Gated exact counting with the estimator restricted to a
    computability class `P` (intended: poly-time computable w.r.t.
    the circuit encoding). The extra conjunct `P est` is the link
    TierC1's cost gate lacked. -/
def ExactPolyCountRestricted (adm : Nat → ℝ) (K : Nat)
    (P : (Nat → ℝ) → Prop) : Prop :=
  ∃ (est : Nat → ℝ) (cost : Nat → Nat) (c : Nat),
    P est ∧ (∀ n, cost n ≤ c * (n + 1) ^ K) ∧ (∀ n, est n = adm n)

/-- Genuine restricted exact hardness: no `P`-admissible estimator
    computes `adm` with poly cost. -/
def GenuineExactHardness (adm : Nat → ℝ) (K : Nat) (P : (Nat → ℝ) → Prop) : Prop :=
  ¬ ExactPolyCountRestricted adm K P

/-- If the oracle `adm` itself is admissible (`P adm`), the
    restricted counter is inhabited — so restricted hardness can
    only hold when `adm` lies outside the admissible class. This is
    where #P-hardness actually lives (circuit count functions are
    not poly-time computable), and it is the content the cost gate
    cannot express. -/
theorem exactPolyCountRestricted_of_adm_in_class (adm : Nat → ℝ) (K : Nat)
    (P : (Nat → ℝ) → Prop) (hP : P adm) :
    ExactPolyCountRestricted adm K P :=
  ⟨adm, fun _ => 0, 0, hP, fun _ => Nat.zero_le _, fun _ => rfl⟩

/-- Any admissible class containing `adm` as oracle refutes restricted
    hardness: `GenuineExactHardness adm K P → ¬ P adm`. -/
theorem restricted_hardness_imp_not_adm_in_class (adm : Nat → ℝ) (K : Nat)
    (P : (Nat → ℝ) → Prop) (hHard : GenuineExactHardness adm K P) :
    ¬ P adm :=
  fun hP => hHard (exactPolyCountRestricted_of_adm_in_class adm K P hP)

/-- TierC1's definition is the restricted definition at `P := fun _ => True`:
    the trivial counter inhabits it, which is exactly the TierC2 refutation. -/
theorem tierc1_is_unrestricted_restricted (adm : Nat → ℝ) (K : Nat) :
    ExactPolyCountRestricted adm K (fun _ => True) :=
  exactPolyCountRestricted_of_adm_in_class adm K _ trivial

/-- THE MINIMAL NAMED REMAINING STEP (TierC2): genuine arbitrary-(c,K)
    exact hardness of depth-3 counting, over a computability class
    `P` (poly-time w.r.t. circuit encoding) and `adm` a circuit count
    function. Named, never inhabited here; the `CnfCountingReductionChain`
    (Mint56) and the #P-hardness of #SAT are its cited external content,
    consumed only as hypotheses. NOT a cost-gate statement. -/
def RemainingField_PolyTimeExactHardness (adm : Nat → ℝ) (K : Nat)
    (P : (Nat → ℝ) → Prop) : Prop :=
  GenuineExactHardness adm K P

/-- Restricted trichotomy shape: genuine (restricted) exact hardness
    + randomized arm + DET-ADD open arm. -/
def TrichotomyRestricted (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ)
    (P : (Nat → ℝ) → Prop) : Prop :=
  RemainingField_PolyTimeExactHardness adm K P ∧ RAND_ADD_COUNT ε ∧ DET_ADD_COUNT adm K

/-- RESTRICTED TRICHOTOMY WIRING (discharged conditionally): the named
    genuine hardness field + randomized arm + DET-ADD open arm give the
    restricted trichotomy. No True-trivial field is consumed. -/
theorem trichotomy_restricted (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ)
    (P : (Nat → ℝ) → Prop)
    (hHard : RemainingField_PolyTimeExactHardness adm K P)
    (hRand : RAND_ADD_COUNT ε) (hDet : DET_ADD_COUNT adm K) :
    TrichotomyRestricted adm K ε P :=
  ⟨hHard, hRand, hDet⟩

/-- Consumption site for the cited reduction chain: given Mint56's
    `CnfCountingReductionChain` and the genuine restricted hardness,
    both are carried together; no instance of either is claimed. -/
theorem restrictedArm_consume_chain (adm : Nat → ℝ) (K : Nat)
    (P : (Nat → ℝ) → Prop) (hChain : CnfCountingReductionChain)
    (hHard : RemainingField_PolyTimeExactHardness adm K P) :
    RemainingField_PolyTimeExactHardness adm K P ∧ CnfCountingReductionChain :=
  ⟨hHard, hChain⟩

/-- Verdict record for TierC2 (non-trivial: the second refutation). -/
theorem tierc2_verdict (adm : Nat → ℝ) (K : Nat) :
    ¬ RemainingField_ExactDepth3Hardness adm K ∧
    ¬ TrichotomyGated adm K (fun _ => (1 : ℝ)) :=
  ⟨tierc1_remainingField_refuted adm K, gated_trichotomy_uninhabitable adm K _⟩

#print axioms exactPolyCount_trivial
#print axioms tierc1_remainingField_refuted
#print axioms tierc1_exactHardCore_refuted
#print axioms gated_trichotomy_uninhabitable
#print axioms witness_coexists_with_trivial_counter
#print axioms ieEst_exact_yet_trivial_counter
#print axioms tierc1_wiring_vacuous
#print axioms exactPolyCountRestricted_of_adm_in_class
#print axioms restricted_hardness_imp_not_adm_in_class
#print axioms tierc1_is_unrestricted_restricted
#print axioms trichotomy_restricted
#print axioms restrictedArm_consume_chain
#print axioms tierc2_verdict

end TierC2

end FrontierTierC
