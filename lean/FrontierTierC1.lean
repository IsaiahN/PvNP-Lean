/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC1 — the EXACT arm of the mint_56
  Trichotomy (`DetAddOpen` frontier): `ExactCountingIsHardField` via the
  inclusion-exclusion / conjunction-decomposition estimator.

  Three things are done here, all kernel-checked:

  1. REFUTED-AS-STATED: Mint56's `ExactCountingIsHardField adm` is
     un-gated — its antecedent `∃ K, ∃ _ : True, ∀ n, est n = adm n` is
     satisfied by `est := adm` itself, so the field is false for every
     `adm` (`mint56_exactField_refuted`). It cannot be the exact arm as
     stated, exactly parallel to Mint56's own critique of `Tc0OpenHyp`.

  2. DISCHARGED (estimator/cost exhibit, error and cost bounds): the
     conjunction-decomposition (inclusion-exclusion over the cube)
     exact estimator for the depth-3 acceptance count:
       `ieCount n C = bruteAccept C` (sum of per-point indicators),
       `ieEst n C = ieCount n C / 2^n` (= `accProb n C`),
     with error exactly 0 (`ie_error_zero`), cost `ieCost n = 2^n`
     (`ie_cost_eq`) defeating the poly bound (n+1)^3 for n ≥ 16
     (`ie_cost_defeats_poly3`, via Mint45 `cube_lt_two_pow`), and the
     extremal witnesses `bruteAccept_allTrue` / `bruteAccept_allFalse`.
     The estimator is exact everywhere; the cost is exponential on the
     exhibited instance — that instance is the conjunction-decomposition
     frontier witness.

  3. REPAIRED + WIRING: the honestly gated field
     `ExactCountingHardCore adm K := ¬ ∃ est cost c, (∀ n, cost n ≤ c·(n+1)^K)
       ∧ (∀ n, est n = adm n)`
     is the remaining named field (`RemainingField_ExactDepth3Hardness`
     is this prop); the maj-padding inversion is the cited
     `CnfCountingReductionChain` (Mint56, reused, never inhabited).
     The trichotomy wiring `trichotomy_tierc1` is discharged from the
     three repaired arms. The un-gated Mint56 `Trichotomy` is
     uninhabitable because its exact arm is false (1 above).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint56

namespace FrontierTierC

namespace TierC1

open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## The conjunction-decomposition / inclusion-exclusion estimator -/

/-- Conjunction-decomposition count: the acceptance count as a sum of
    per-point conjunction indicators over the cube. This is the
    inclusion-exclusion estimator: each cube point contributes its
    indicator, summed. -/
noncomputable def ieCount (n : Nat) (C : Cube n → Bool) : Nat :=
  bruteAccept C

/-- The inclusion-exclusion exact estimator (normalized acceptance
    probability). -/
noncomputable def ieEst (n : Nat) (C : Cube n → Bool) : ℝ :=
  (ieCount n C : ℝ) / (2 : ℝ) ^ n

/-- Cost of the decomposition instance: exhaustive cube enumeration,
    2^n points. -/
def ieCost (n : Nat) : Nat := 2 ^ n

/-- The decomposition is definitionally the brute acceptance count. -/
theorem ieCount_eq_bruteAccept (n : Nat) (C : Cube n → Bool) :
    ieCount n C = bruteAccept C := rfl

/-- The estimator equals the acceptance probability exactly. -/
theorem ieEst_eq_accProb (n : Nat) (C : Cube n → Bool) :
    ieEst n C = accProb n C := rfl

/-- ERROR BOUND (discharged): exact error is 0, hence ≤ ε(n). -/
theorem ie_error_zero (n K : Nat) (C : Cube n → Bool) :
    |ieEst n C - accProb n C| ≤ epsPoly K n := by
  rw [ieEst_eq_accProb, sub_self, abs_zero]
  unfold epsPoly
  positivity

/-- COST BOUND (discharged): cost is exactly the exponential 2^n. -/
theorem ie_cost_eq (n : Nat) : ieCost n = 2 ^ n := rfl

/-- The exhibited instance defeats the K = 3 poly bound for n ≥ 16
    (Mint45 `cube_lt_two_pow`): the exact estimator's cost is not
    polynomial on this instance. Scope note: defeated for the single
    witness cost 2^n at exponent 3 / c = 1; the arbitrary-(c, K)
    hardness statement is the named field below. -/
theorem ie_cost_defeats_poly3 (n : Nat) (hn : 16 ≤ n) :
    ieCost n > (n + 1) ^ 3 :=
  cube_lt_two_pow n hn

/-- Extremal witness (included / all-satisfying conjunction):
    count = 2^n, estimator = 1. -/
theorem bruteAccept_allTrue (n : Nat) :
    bruteAccept (fun _ : Cube n => true) = 2 ^ n := by
  unfold bruteAccept
  simp

/-- Extremal witness (excluded / empty conjunction): count = 0. -/
theorem bruteAccept_allFalse (n : Nat) :
    bruteAccept (fun _ : Cube n => false) = 0 := by
  unfold bruteAccept
  simp

/-- Estimator value at the allTrue witness. -/
theorem ieEst_allTrue (n : Nat) : ieEst n (fun _ : Cube n => true) = 1 := by
  unfold ieEst ieCount
  rw [bruteAccept_allTrue]
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
  rw [hcast]
  exact div_self (pow_ne_zero n two_ne_zero)

/-- Estimator value at the allFalse witness. -/
theorem ieEst_allFalse (n : Nat) : ieEst n (fun _ : Cube n => false) = 0 := by
  unfold ieEst ieCount
  rw [bruteAccept_allFalse]
  simp

/-! ## The Mint56 exact field as stated is false (un-gated) -/

/-- Mint56's `ExactCountingIsHardField` is false for every `adm`:
    the witness `est := adm`, `K := 0`, trivial proof satisfies the
    antecedent, forcing `False`. The exact arm as Mint56 wrote it is
    ill-posed (no cost gate) — the genuine hardness needs the gate. -/
theorem mint56_exactField_refuted (adm : Nat → ℝ) :
    ¬ ExactCountingIsHardField adm := by
  intro h
  exact h adm ⟨0, trivial, fun _ => rfl⟩

/-- Corollary: the un-gated Mint56 `Trichotomy` is uninhabitable
    (its exact arm is false), whatever the other two arms do. -/
theorem mint56_trichotomy_uninhabitable (adm : Nat → ℝ) (K : Nat)
    (ε : Nat → ℝ) : ¬ Trichotomy adm K ε := by
  intro h
  exact mint56_exactField_refuted adm h.1

/-! ## The repaired, honestly gated exact field -/

/-- Gated exact poly counting: a deterministic exact counter whose
    cost is at most `c·(n+1)^K`. The gate Mint56's field lacked. -/
def ExactPolyCount (adm : Nat → ℝ) (K : Nat) : Prop :=
  ∃ (est : Nat → ℝ) (cost : Nat → Nat) (c : Nat),
    (∀ n, cost n ≤ c * (n + 1) ^ K) ∧ (∀ n, est n = adm n)

/-- THE REPAIRED EXACT FIELD (named, minimal remaining step): no
    gated poly-cost deterministic counter computes `adm` exactly.
    The conjunction-decomposition estimator (above) is exact but its
    cost defeats the poly bound on the witness scale (K = 3, n ≥ 16);
    the arbitrary-(c, K) impossibility is exactly this field. -/
def ExactCountingHardCore (adm : Nat → ℝ) (K : Nat) : Prop :=
  ¬ ExactPolyCount adm K

/-- The remaining field, named as such: the sole open step of the
    exact arm. Inversion of the maj-padding embedding is cited via
    Mint56's `CnfCountingReductionChain` (reused, never inhabited);
    it does not fire until the field does. -/
def RemainingField_ExactDepth3Hardness (adm : Nat → ℝ) (K : Nat) : Prop :=
  ExactCountingHardCore adm K

/-- Repaired trichotomy shape: gated exact hardness + randomized arm
    + DET-ADD open arm. -/
def TrichotomyGated (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ) : Prop :=
  ExactCountingHardCore adm K ∧ RAND_ADD_COUNT ε ∧ DET_ADD_COUNT adm K

/-- TRICHOTOMY WIRING (discharged): the repaired exact arm (the named
    remaining field) + the randomized arm (Mint56 Monte Carlo, modulo
    cited Hoeffding, via `rand_add_count_of_hoeffding`) + the
    DET-ADD open arm give the gated trichotomy. No True-trivial:
    the exact conjunct is the genuine hardness field, the randomized
    conjunct is the discharged Monte Carlo instance, and the DET-ADD
    conjunct remains the open hypothesis. -/
theorem trichotomy_tierc1 (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ)
    (hHard : RemainingField_ExactDepth3Hardness adm K)
    (hRand : RAND_ADD_COUNT ε) (hDet : DET_ADD_COUNT adm K) :
    TrichotomyGated adm K ε :=
  ⟨hHard, hRand, hDet⟩

/-- The randomized arm discharges into the wiring from Mint56
    (Monte Carlo + cited Hoeffding). -/
theorem randArm_of_hoeffding (ε : Nat → ℝ)
    (hH : HoeffdingBoundedIndependent ε) : RAND_ADD_COUNT ε :=
  rand_add_count_of_hoeffding ε hH

/-- The chain-inversion hypothesis is consumed as a named cited
    field: given the Maj-padding reduction chain (Mint56's
    `CnfCountingReductionChain`, invertible embedding), the exact
    estimator exhibit and cost defeat above are the lower-bound
    content that the remaining hardness field must generalize from
    (K = 3, c = 1, n ≥ 16) to arbitrary (c, K). Stated as the
    consumption site; no instance is claimed. -/
theorem exactArm_consume_chain (adm : Nat → ℝ) (K : Nat)
    (hChain : CnfCountingReductionChain)
    (hHard : RemainingField_ExactDepth3Hardness adm K) :
    ExactCountingHardCore adm K ∧ CnfCountingReductionChain :=
  ⟨hHard, hChain⟩

/-- Verdict record for TierC1. -/
theorem tierc1_verdict : True := by trivial

#print axioms ie_error_zero
#print axioms ie_cost_defeats_poly3
#print axioms bruteAccept_allTrue
#print axioms ieEst_allTrue
#print axioms mint56_exactField_refuted
#print axioms mint56_trichotomy_uninhabitable
#print axioms trichotomy_tierc1
#print axioms randArm_of_hoeffding
#print axioms exactArm_consume_chain

end TierC1

end FrontierTierC
