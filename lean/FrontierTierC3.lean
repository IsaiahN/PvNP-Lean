/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC3 — the tie repaired: cost is a
  FUNCTIONAL OF the estimator, not a detached existential
  (`RemainingField_PolyTimeExactHardness adm K P`, Tier C EXACT arm,
  Tier C EXACT arm repaired once more).

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field.
  TierC2 left genuine restricted hardness over a computability class `P`
  as the minimal remaining step, but TierC2's model still quantifies the
  estimator as an arbitrary set-theoretic `(Nat → ℝ)` function with a
  detached `cost` function: the link `P est` is a bare Prop with no cost
  semantics of its own. (TierC2's own `exactPolyCountRestricted_of_adm_in_class`
  uses `cost := fun _ => 0` even for admissible `est` — the cost conjunct
  is still doing no work.) This file ties the cost to the estimator
  itself: `tiedCost : (Nat → ℝ) → Nat → Nat` is a cost FUNCTIONAL, the
  poly bound must hold for `tiedCost est` with the same `est` that is
  exact, and no separate `cost` witness is existentially quantified.

  What is discharged here:

  1. MODEL: `ExactPolyCountTied adm K tiedCost`
     (`∃ est c, (∀ n, tiedCost est n ≤ c·(n+1)^K) ∧ (∀ n, est n = adm n)`),
     `TiedExactHardness` (its negation), and the derived poly-time class
     `PolyTimeClass tiedCost K` (estimators whose tied cost is poly-bounded).
  2. REDUCTIONS (all discharged): tied → TierC1 detached
     (`tied_imp_detached`), tied → TierC2 restricted
     (`tied_imp_restricted`), tied hardness ⟺ TierC2 restricted hardness
     over the derived class (`tied_hardness_iff_restricted`), hence tied
     hardness implies `¬ PolyTimeClass tiedCost K adm`
     (`tied_hardness_imp_not_adm_in_class`), and the chain-consumption
     site (`tiedArm_consume_chain`, Mint56 `CnfCountingReductionChain`
     as hypothesis).
  3. THE TIE BITES (discharged non-transport): for the toy cost
     functional `toyCost est n = ⌊est n⌋₊` (tied cost = output magnitude)
     and the all-accept count `admAll n = 2^n`, the TierC2 trivial counter
     still inhabits the detached definition (`toy_detached_holds`) but
     cannot inhabit the tied one: exactness forces `est = admAll`, so the
     tied cost is forced to be `2^n` (exactly `ieCost n`), defeating every
     `c·(n+1)^K` (`toy_tied_hardness`, via the discharged domination
     lemma `exists_pow_gt_mul`). The conjunct `toy_tied_nontransport`
     (~ "detached count ∧ tied hardness") is inhabited: detaching the cost
     is precisely what made TierC1/TierC2's fields false, and tying it is
     what makes hardness expressible at all.
  4. HONESTY + COMPOSITION: `TiedCostHonest tiedCost` (tied cost at least
     the output bit-length: `⌊est n⌋₊ ≤ 2^(tiedCost est n)`), discharged
     for `toyCost` (`toyCost_honest`); the remaining field is honest-cost
     ∧ tied hardness (`RemainingField_PolyTimeExactHardness adm K tiedCost`,
     TierC3's own name in this namespace), inhabited at the toy INSTANCE
     (`toy_field_instance`) and wired into the restricted trichotomy
     (`trichotomy_tied`). The general field over honest cost functionals
     is the minimal named sub-field `CircuitCountTiedHardness`
     (`∃ tiedCost, RemainingField_PolyTimeExactHardness adm K tiedCost`):
     the genuine content is (a) an honest tied-cost model for poly-time
     estimator runtime (binary output) and (b) settled #P-hardness of
     circuit count functions, both consumed as named hypotheses. The toy
     instance does NOT discharge (a) or (b): `toyCost` charges output
     magnitude (unary-output scale), so its hardness is a model-logic
     artifact, not a circuit-count theorem — the file says so explicitly
     (`toy_field_instance` is "INSTANCE" in the name).

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC2

namespace FrontierTierC

namespace TierC3

open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## The tie: cost as a functional of the estimator -/

/-- A cost functional: the cost of an estimator, determined by the
    estimator itself. No detached `cost` function is ever quantified. -/
abbrev TiedCost := (Nat → ℝ) → Nat → Nat

/-- Tied exact poly counting: the estimator must be exact AND its own
    tied cost must be poly-bounded. The existential ranges only over
    `est` and `c`; `tiedCost est` is computed from the witness. -/
def ExactPolyCountTied (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost) : Prop :=
  ∃ (est : Nat → ℝ) (c : Nat),
    (∀ n, tiedCost est n ≤ c * (n + 1) ^ K) ∧ (∀ n, est n = adm n)

/-- Genuine tied exact hardness: no exact estimator has poly tied cost. -/
def TiedExactHardness (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost) : Prop :=
  ¬ ExactPolyCountTied adm K tiedCost

/-- The derived poly-time computability class: estimators whose tied cost
    is poly-bounded. This is TierC2's `P`, with cost semantics supplied
    by the functional rather than asserted as a bare Prop. -/
def PolyTimeClass (tiedCost : TiedCost) (K : Nat) : (Nat → ℝ) → Prop :=
  fun est => ∃ c, ∀ n, tiedCost est n ≤ c * (n + 1) ^ K

/-! ## Reductions between the tied, detached and restricted forms -/

/-- Tied → detached: the detached `cost` witness can be taken to be
    `tiedCost est` itself. -/
theorem tied_imp_detached (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost)
    (h : ExactPolyCountTied adm K tiedCost) : ExactPolyCount adm K := by
  obtain ⟨est, c, hcost, hexact⟩ := h
  exact ⟨est, tiedCost est, c, hcost, hexact⟩

/-- Tied → restricted over the derived class. -/
theorem tied_imp_restricted (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost)
    (h : ExactPolyCountTied adm K tiedCost) :
    TierC2.ExactPolyCountRestricted adm K (PolyTimeClass tiedCost K) := by
  obtain ⟨est, c, hcost, hexact⟩ := h
  exact ⟨est, tiedCost est, c, ⟨c, hcost⟩, hcost, hexact⟩

/-- Tied hardness ⟺ TierC2 restricted hardness over the derived class:
    the two formulations of "no poly-time exact estimator" coincide once
    the class carries the tied-cost semantics. -/
theorem tied_hardness_iff_restricted (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost) :
    TiedExactHardness adm K tiedCost ↔
      TierC2.RemainingField_PolyTimeExactHardness adm K (PolyTimeClass tiedCost K) := by
  constructor
  · intro hHard h
    apply hHard
    obtain ⟨est, _cost, c, hP, _hcost, hexact⟩ := h
    obtain ⟨d, hd⟩ := hP
    exact ⟨est, d, hd, hexact⟩
  · intro hHard h
    apply hHard
    exact tied_imp_restricted adm K tiedCost h

/-- Tied hardness implies `adm` lies outside its own derived poly class. -/
theorem tied_hardness_imp_not_adm_in_class (adm : Nat → ℝ) (K : Nat)
    (tiedCost : TiedCost) (hHard : TiedExactHardness adm K tiedCost) :
    ¬ PolyTimeClass tiedCost K adm :=
  TierC2.restricted_hardness_imp_not_adm_in_class adm K (PolyTimeClass tiedCost K)
    ((tied_hardness_iff_restricted adm K tiedCost).mp hHard)

/-- Consumption site for the cited reduction chain (Mint56): the tied
    field and the Maj-padding chain are carried together; no instance of
    either is claimed. -/
theorem tiedArm_consume_chain (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost)
    (hChain : CnfCountingReductionChain)
    (hField : TiedExactHardness adm K tiedCost) :
    TiedExactHardness adm K tiedCost ∧ CnfCountingReductionChain :=
  ⟨hField, hChain⟩

/-! ## Domination lemma: 2^n defeats every c·(n+1)^K (discharged) -/

/-- Exponential dominates polynomial over ℕ: for every fixed `K, c` some
    `n` has `c·(n+1)^K < 2^n` (Mathlib `n^K =o 2^n`, applied at `n+1`). -/
theorem exists_pow_gt_mul (K c : Nat) : ∃ n, c * (n + 1) ^ K < 2 ^ n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K (r := (2 : ℝ)) one_lt_two
  have hε : (0 : ℝ) < 1 / (2 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨m, hm, hm1⟩ := ((h hε).and (Filter.eventually_ge_atTop 1)).exists
  have hm' : (m : ℝ) ^ K ≤ 1 / (2 * ((c : ℝ) + 1)) * (2 : ℝ) ^ m := by
    have h1 := Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) K)
    have h2 := Real.norm_of_nonneg (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) m)
    simpa [h1, h2] using hm
  refine ⟨m - 1, ?_⟩
  have hcast : ((c * ((m - 1) + 1) ^ K : ℕ) : ℝ) = (c : ℝ) * (m : ℝ) ^ K := by
    rw [Nat.sub_add_cancel hm1]; push_cast; ring
  have hlt : (c : ℝ) * (m : ℝ) ^ K < (2 : ℝ) ^ (m - 1) := by
    have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have hc1ne : ((c : ℝ) + 1) ≠ 0 := ne_of_gt hc1
    have h2pow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm1).symm, pow_succ]
      ring
    calc (c : ℝ) * (m : ℝ) ^ K ≤ (c : ℝ) * (1 / (2 * ((c : ℝ) + 1)) * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hm' hc
      _ = ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (m - 1) := by
          rw [h2pow]; field_simp
      _ < (2 : ℝ) ^ (m - 1) := by
          have hratio : (c : ℝ) / ((c : ℝ) + 1) < 1 := by
            rw [div_lt_one hc1]; linarith
          calc ((c : ℝ) / ((c : ℝ) + 1)) * (2 : ℝ) ^ (m - 1)
              < 1 * (2 : ℝ) ^ (m - 1) := mul_lt_mul_of_pos_right hratio (by positivity)
            _ = (2 : ℝ) ^ (m - 1) := one_mul _
  have hlt2 : ((c * ((m - 1) + 1) ^ K : ℕ) : ℝ) < ((2 ^ (m - 1) : ℕ) : ℝ) := by
    rw [hcast]; exact_mod_cast hlt
  exact_mod_cast hlt2

/-! ## Toy tied-cost model: output-magnitude cost, all-accept count -/

/-- Toy cost functional: the cost of an estimator is its output magnitude
    (`⌊est n⌋₊`, i.e. unary-output scale — honest about model logic,
    NOT about binary poly-time; see `TiedCostHonest` and the verdict). -/
noncomputable def toyCost : TiedCost := fun est n => ⌊est n⌋₊

/-- All-accept count function (unnormalized): `2^n` at every `n`. -/
noncomputable def admAll : Nat → ℝ := fun n => ((2 ^ n : ℕ) : ℝ)

/-- `admAll` is the TierC1 all-true witness count, cast to ℝ. -/
theorem admAll_eq_bruteAccept_allTrue (n : Nat) :
    admAll n = (bruteAccept (fun _ : Cube n => true) : ℝ) := by
  unfold admAll; rw [bruteAccept_allTrue]

/-- The toy tied cost of the all-accept count is exactly `2^n`. -/
theorem toyCost_admAll (n : Nat) : toyCost admAll n = 2 ^ n := Nat.floor_natCast _

/-- ...which is exactly the TierC1 inclusion-exclusion witness cost
    `ieCost n = 2^n`: the tied model makes the exhibit's cost the forced
    cost of any exact estimator of `admAll`. -/
theorem toyCost_admAll_eq_ieCost (n : Nat) : toyCost admAll n = ieCost n := by
  rw [toyCost_admAll, ie_cost_eq]

/-- THE TIE BITES: the detached Definition is inhabited by the TierC2
    trivial counter, but tied hardness holds for the same `admAll`
    (exactness forces the tied cost `2^n`, defeating every poly bound). -/
theorem toy_tied_nontransport (K : Nat) :
    ExactPolyCount admAll K ∧ TiedExactHardness admAll K toyCost := by
  refine ⟨TierC2.exactPolyCount_trivial admAll K, ?_⟩
  rintro ⟨est, c, hcost, hexact⟩
  obtain ⟨n, hn⟩ := exists_pow_gt_mul K c
  have h1 := hcost n
  have hest : est = admAll := funext hexact
  rw [hest, toyCost_admAll] at h1
  omega

/-! ## Honesty of the cost functional -/

/-- Honesty axiom for a tied-cost functional: the tied cost is at least
    the output bit-length (cost must pay for writing the output). -/
def TiedCostHonest (tiedCost : TiedCost) : Prop :=
  ∀ (est : Nat → ℝ) (n : Nat), ⌊est n⌋₊ ≤ 2 ^ (tiedCost est n)

/-- `m < 2^m` for every `m` (self-proved; used for toy honesty). -/
theorem nat_lt_two_pow_self (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 ≤ 2 ^ k := ih
      _ < 2 ^ k + 2 ^ k := by have := pow_pos (by norm_num : (0 : ℕ) < 2) k; omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- The toy functional is honest in the bit-length sense (its cost is the
    output magnitude, which dominates its own bit-length). -/
theorem toyCost_honest : TiedCostHonest toyCost := by
  intro est n
  unfold toyCost
  exact (nat_lt_two_pow_self ⌊est n⌋₊).le

/-! ## The remaining field (TierC3's own) and its composition -/

/-- THE REMAINING FIELD (TierC3): honest tied-cost model + tied hardness.
    For a circuit count function `adm`, the genuine content is the named
    sub-field `CircuitCountTiedHardness` below: an honest functional
    modeling poly-time runtime plus settled #P-hardness. Never inhabited
    for a circuit count `adm` here; inhabited at the toy instance only
    (`toy_field_instance`), which proves the model logic, not the
    circuit-count theorem. -/
def RemainingField_PolyTimeExactHardness (adm : Nat → ℝ) (K : Nat)
    (tiedCost : TiedCost) : Prop :=
  TiedCostHonest tiedCost ∧ TiedExactHardness adm K tiedCost

/-- TierC3 field ⟺ honest cost + TierC2's field over the derived class. -/
theorem remaining_eq_tierc2 (adm : Nat → ℝ) (K : Nat) (tiedCost : TiedCost) :
    RemainingField_PolyTimeExactHardness adm K tiedCost ↔
      TiedCostHonest tiedCost ∧
        TierC2.RemainingField_PolyTimeExactHardness adm K (PolyTimeClass tiedCost K) :=
  ⟨fun h => ⟨h.1, (tied_hardness_iff_restricted adm K tiedCost).mp h.2⟩,
   fun h => ⟨h.1, (tied_hardness_iff_restricted adm K tiedCost).mpr h.2⟩⟩

/-- THE MINIMAL NAMED SUB-FIELD: some honest tied-cost functional
    witnesses hardness for `adm`. Its genuine instance is `adm` a depth-3
    circuit count function; neither the honesty witness for binary
    poly-time runtime nor the #P-hardness input is discharged here. -/
def CircuitCountTiedHardness (adm : Nat → ℝ) (K : Nat) : Prop :=
  ∃ (tiedCost : TiedCost), RemainingField_PolyTimeExactHardness adm K tiedCost

/-- Toy instance of the field (discharged): honest toy cost + tied
    hardness for `admAll`. This is the model-logic witness only. -/
theorem toy_field_instance (K : Nat) :
    RemainingField_PolyTimeExactHardness admAll K toyCost :=
  ⟨toyCost_honest, (toy_tied_nontransport K).2⟩

/-- Toy instance of the minimal sub-field (discharged). -/
theorem toy_circuitCount_instance (K : Nat) : CircuitCountTiedHardness admAll K :=
  ⟨toyCost, toy_field_instance K⟩

/-- Restricted trichotomy composition from the TierC3 field (discharged
    conditionally): TierC3 field + randomized arm + DET-ADD open arm give
    the restricted trichotomy over the derived class. -/
theorem trichotomy_tied (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ) (tiedCost : TiedCost)
    (hField : RemainingField_PolyTimeExactHardness adm K tiedCost)
    (hRand : RAND_ADD_COUNT ε) (hDet : DET_ADD_COUNT adm K) :
    TierC2.TrichotomyRestricted adm K ε (PolyTimeClass tiedCost K) :=
  TierC2.trichotomy_restricted adm K ε (PolyTimeClass tiedCost K)
    ((tied_hardness_iff_restricted adm K tiedCost).mp hField.2) hRand hDet

/-- Toy trichotomy instance (discharged conditionally on the two arms). -/
theorem toy_trichotomy (K : Nat) (ε : Nat → ℝ)
    (hRand : RAND_ADD_COUNT ε) (hDet : DET_ADD_COUNT admAll K) :
    TierC2.TrichotomyRestricted admAll K ε (PolyTimeClass toyCost K) :=
  trichotomy_tied admAll K ε toyCost (toy_field_instance K) hRand hDet

/-- Verdict record for TierC3: detached holds + tied hardness
    (non-transport), so TierC2's obstruction does not reach the tied
    model; the genuine circuit-count field stays a named sub-field. -/
theorem tierc3_verdict (K : Nat) :
    ExactPolyCount admAll K ∧ TiedExactHardness admAll K toyCost ∧
      CircuitCountTiedHardness admAll K :=
  ⟨(toy_tied_nontransport K).1, (toy_tied_nontransport K).2, toy_circuitCount_instance K⟩

#print axioms exists_pow_gt_mul
#print axioms tied_imp_detached
#print axioms tied_imp_restricted
#print axioms tied_hardness_iff_restricted
#print axioms tied_hardness_imp_not_adm_in_class
#print axioms tiedArm_consume_chain
#print axioms admAll_eq_bruteAccept_allTrue
#print axioms toyCost_admAll
#print axioms toyCost_admAll_eq_ieCost
#print axioms toy_tied_nontransport
#print axioms nat_lt_two_pow_self
#print axioms toyCost_honest
#print axioms remaining_eq_tierc2
#print axioms toy_field_instance
#print axioms toy_circuitCount_instance
#print axioms trichotomy_tied
#print axioms toy_trichotomy
#print axioms tierc3_verdict

end TierC3

end FrontierTierC
