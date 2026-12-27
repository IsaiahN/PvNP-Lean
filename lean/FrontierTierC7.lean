/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC7 — the joint at a genuinely
  #P-complete family: REFUTED for every poly-time exponent K ≥ 1.

  VERDICT (kernel-checked here): REFUTED. The TierC6 residue
  `JointSharpField G K admSharp := (∀ est, G est ↔ StepClass est) ∧
  ¬ StepClassK K admSharp` cannot be inhabited at any K ≥ 1 for any
  genuinely #P-complete cube-count family `admSharp`, because the
  second conjunct is false for EVERY cube-count family: its
  StepClassK membership needs only a poly bit-length (the steps
  witness is the bit-length itself), not computability. The
  exhibited `StepClassK` is too big: it contains every count
  function whose outputs fit in `2^n`, including any #P-complete
  family. The class identification swallows the hardness; no
  choice of `G` rescues the joint, and the Mint56 reduction chain
  does not fire (the hardness half is model-false, not merely
  unproved).

  What is discharged here:
  1. THE SWALLOW (discharged): for any integer count `cnt`
     with `cnt n ≤ 2^n`, the cast function `(cnt n : ℝ)` lies in
     `StepClassK 1` (`stepClassK_one_of_count`). Hence every
     cube-predicate-count family lies in `StepClassK 1`
     (`stepClassK_one_admSharp`), and by exponent monotonicity in
     every `StepClassK K` with `K ≥ 1` (`stepClassK_K_admSharp`).
  2. THE REFUTATION (discharged): `JointSharpField G K admSharp`
     is false at `K ≥ 1` for any `G` (`not_jointSharpField`),
     even under the cited Mint56 `CnfCountingReductionChain`
     (`not_jointSharpField_under_chain`). Via the TierC6 sharp
     iff, tied exact hardness is likewise false
     (`not_tiedHardness_admSharp`) — there is nothing for the
     joint to consume.
  3. THE CANDIDATE (named, not hardness-inhabited): `admSharp C`
     is the acceptance-count family of an arbitrary cube-predicate
     family `C`, the shape of a genuinely #P-complete family (e.g.
     the Maj-padding image of #SAT via `CnfCountingReductionChain`).
     Its settled #P-hardness is NEVER assumed or inhabited; the
     point is that the theorem holds for every such `C`, so no
     hardness input can change the membership verdict.
  4. DEGENERATE `K = 0` (discharged, excluded): `admAll` lies
     outside `StepClassK 0` (`not_stepClassK_zero_admAll`), so
     tied hardness at `K = 0` holds trivially — automatic from
     the exponent, not from #P. `K = 0` is not a poly-time
     exponent and is excluded from the joint's scope.

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is
  edited.
-/
import FrontierTierC6

namespace FrontierTierC

namespace TierC7

open FrontierTierC.TierC6
open FrontierTierC.TierC3
open FrontierTierC.TierC4
open FrontierTierC.TierC5
open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section Swallow

/-- Binary length bound from the cube bound: `m ≤ 2^n` implies
    `log₂ m ≤ n`. -/
theorem log_le_of_le_two_pow {m n : Nat} (h : m ≤ 2 ^ n) :
    Nat.log 2 m ≤ n := by
  have h1 : Nat.log 2 m ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right h
  have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
  rwa [h2] at h1

/-- THE SWALLOW (discharged): every `2^n`-bounded integer model
    lies in `StepClassK 1`. The witness steps are the bit-length
    itself (`n + 1`); no computability hypothesis is needed.
    This is the sense in which the exhibited step class is too
    big: membership is poly output bit-length, not poly-time
    computation. -/
theorem stepClassK_one_of_count {cnt : Nat → Nat}
    (h : ∀ n, cnt n ≤ 2 ^ n) :
    TierC6.StepClassK 1 (fun n => (cnt n : ℝ)) := by
  refine ⟨cnt, fun n => n + 1, 1, fun n => rfl, fun n => ?_, fun n => ?_⟩
  · have hle : Nat.log 2 (cnt n) ≤ n := log_le_of_le_two_pow (h n)
    show Nat.log 2 (cnt n) + 1 ≤ n + 1
    omega
  · show n + 1 ≤ 1 * (n + 1) ^ 1
    simp

/-- Exponent monotonicity (discharged): `StepClassK 1` projects
    into `StepClassK K` for `1 ≤ K` (same steps, weaker bound). -/
theorem stepClassK_one_imp_K {K : Nat} (hK : 1 ≤ K)
    (est : Nat → ℝ) (h : TierC6.StepClassK 1 est) :
    TierC6.StepClassK K est := by
  obtain ⟨f, steps, c, hest, hpay, hpoly⟩ := h
  refine ⟨f, steps, c, hest, hpay, fun n => ?_⟩
  have h1 : steps n ≤ c * (n + 1) ^ 1 := hpoly n
  have h2 : (n + 1 : Nat) ≤ (n + 1) ^ K := by
    have h2' : (n + 1 : Nat) ^ 1 ≤ (n + 1) ^ K :=
      Nat.pow_le_pow_right (by omega) hK
    rwa [pow_one] at h2'
  rw [pow_one] at h1
  calc steps n ≤ c * (n + 1) := h1
    _ ≤ c * (n + 1) ^ K := Nat.mul_le_mul (le_refl c) h2

end Swallow

/-! ## The genuinely #P-complete candidate shape -/

/-- CANDIDATE FAMILY (named shape, hardness never inhabited):
    the acceptance-count function of an arbitrary cube-predicate
    family `C := ∀ n, Cube n → Bool`. A genuinely #P-complete
    counting family (e.g. #SAT or its Maj-padding image via the
    Mint56 `CnfCountingReductionChain`) has exactly this shape:
    `admSharp C n` counts the cube points accepted by `C n`.
    No predicate family is declared #P-complete here; the
    theorems below hold for every `C`. -/
noncomputable def admSharp (C : ∀ n, Cube n → Bool) (n : Nat) : ℝ :=
  ((bruteAccept (C n) : ℕ) : ℝ)

/-- Counts fit in the cube: the `2^n` bound that fuels the swallow. -/
theorem sharpCount_le (C : ∀ n, Cube n → Bool) (n : Nat) :
    bruteAccept (C n) ≤ 2 ^ n :=
  TierC4.bruteAccept_le_two_pow n (C n)

/-- THE CANDIDATE LIES IN THE STEP CLASS (discharged): every
    cube-count family is a member at exponent 1, whatever its
    computability. -/
theorem stepClassK_one_admSharp (C : ∀ n, Cube n → Bool) :
    TierC6.StepClassK 1 (admSharp C) := by
  have h := stepClassK_one_of_count (cnt := fun n => bruteAccept (C n))
    (fun n => sharpCount_le C n)
  have hfun : (fun n => ((bruteAccept (C n) : ℕ) : ℝ)) = admSharp C := rfl
  rw [hfun] at h
  exact h

/-- …and hence in every `StepClassK K` with `K ≥ 1`. -/
theorem stepClassK_K_admSharp (C : ∀ n, Cube n → Bool)
    {K : Nat} (hK : 1 ≤ K) :
    TierC6.StepClassK K (admSharp C) :=
  stepClassK_one_imp_K hK _ (stepClassK_one_admSharp C)

/-! ## The refutation -/

/-- REFUTATION (discharged): the TierC6 joint is false for the
    genuinely #P-complete shape at every poly-time exponent,
    whatever the putative genuine class `G` is. The hardness
    conjunct is model-false, not merely unproved. -/
theorem not_jointSharpField (G : (Nat → ℝ) → Prop)
    (C : ∀ n, Cube n → Bool) {K : Nat} (hK : 1 ≤ K) :
    ¬ TierC6.JointSharpField G K (admSharp C) := by
  intro hJoint
  exact hJoint.2 (stepClassK_K_admSharp C hK)

/-- The Mint56 chain does not rescue the joint: even given the
    Maj-padding reduction chain as a hypothesis, the joint stays
    false (the chain feeds hardness, and the hardness half is
    the conjunct refuted above). -/
theorem not_jointSharpField_under_chain (G : (Nat → ℝ) → Prop)
    (C : ∀ n, Cube n → Bool) {K : Nat} (hK : 1 ≤ K)
    (_hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    ¬ TierC6.JointSharpField G K (admSharp C) :=
  not_jointSharpField G C hK

/-- Consumption collapse (discharged): via the TierC6 sharp iff,
    tied exact hardness of the candidate family at the genuine
    runtime is false — there is no hardness for the joint to
    wire into `CircuitCountTiedHardness` or the restricted
    trichotomy. -/
theorem not_tiedHardness_admSharp (C : ∀ n, Cube n → Bool)
    {K : Nat} (hK : 1 ≤ K) :
    ¬ TierC3.TiedExactHardness (admSharp C) K
      (TierC6.genuineRuntimeK K) := by
  intro hHard
  exact (TierC6.sharpStep_iff_tiedHardness K (admSharp C)).mpr hHard
    (stepClassK_K_admSharp C hK)

/-- The joint residue, stated so its corpse is explicit: the
    joint `JointSharpField G 1 (admSharp C)` is refuted for
    every `C`, so the tierc-6 residue is CLOSED as a statement —
    the step-class identification cannot witness settled
    #P-hardness, because it contains every cube-count function. -/
theorem tierc7_verdict (G : (Nat → ℝ) → Prop)
    (C : ∀ n, Cube n → Bool) :
    ¬ TierC6.JointSharpField G 1 (admSharp C) :=
  not_jointSharpField G C (by omega)

/-! ## The degenerate exponent K = 0 (discharged, excluded) -/

/-- `K = 0` is degenerate (discharged): `admAll` lies outside
    `StepClassK 0`, since its bit-length `n + 1` exceeds any
    constant `c`. Hence tied hardness at `K = 0` holds
    automatically for growing counts — an exponent artifact,
    not a complexity fact. The joint is scoped to `K ≥ 1`. -/
theorem not_stepClassK_zero_admAll :
    ¬ TierC6.StepClassK 0 TierC3.admAll := by
  intro h
  obtain ⟨f, steps, c, hest, hpay, hpoly⟩ := h
  have hfloor : ∀ n, f n = 2 ^ n := by
    intro n
    have h1 : ((f n : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      rw [← hest n]
      rfl
    exact_mod_cast h1
  have hlog : ∀ n, Nat.log 2 (f n) = n := by
    intro n
    rw [hfloor n]
    exact Nat.log_pow (by norm_num) n
  have hbound : ∀ n, n + 1 ≤ c := by
    intro n
    have h1 : Nat.log 2 (f n) + 1 ≤ steps n := hpay n
    have h2 : steps n ≤ c * (n + 1) ^ 0 := hpoly n
    rw [hlog n] at h1
    rw [pow_zero, Nat.mul_one] at h2
    exact h1.trans h2
  have hc := hbound (c + 1)
  omega

#print axioms log_le_of_le_two_pow
#print axioms stepClassK_one_of_count
#print axioms stepClassK_one_imp_K
#print axioms sharpCount_le
#print axioms stepClassK_one_admSharp
#print axioms stepClassK_K_admSharp
#print axioms not_jointSharpField
#print axioms not_jointSharpField_under_chain
#print axioms not_tiedHardness_admSharp
#print axioms tierc7_verdict
#print axioms not_stepClassK_zero_admAll

end TierC7

end FrontierTierC
