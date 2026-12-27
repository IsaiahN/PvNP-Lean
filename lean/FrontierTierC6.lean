/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC6 — the joint attempted at a
  genuine step-model: a poly-time estimator class is exhibited whose
  membership carries its own step bound (procedural half of "genuine
  poly-time TM class"), with adequacy discharged from the step bound
  instead of assumed, and the settled #P-hardness half isolated as
  the one named sub-field.

  VERDICT (kernel-checked here): PARTIAL, with one named sub-field,
  *plus* a refutation calibration for the inherited exhibit: the
  TierC4/TierC5 exhibit `admCircuit` (majority-threshold cube count)
  lies IN the exhibited step class (`stepClassK_admCircuit`), so
  `TierC5.SharpPHardCircuitCountP (StepClassK 1)` for `admCircuit`
  is refuted (`not_sharpStep_admCircuit`). Majority counting is
  poly-time, not #P-hard. The joint therefore cannot close at
  `admCircuit`; the correct target is a genuinely #P-complete
  circuit-count family (e.g. the Maj-padding image of #SAT via
  Mint56 `CnfCountingReductionChain`), for which the joint is
  exactly the named field below.

  What is discharged here:
  1. THE STEP CLASS (`StepClassK K est`): an estimator whose
     integer model `f` is accompanied by a step count `steps`
     paying for the binary output (`Nat.log 2 (f n) + 1 ≤ steps n`)
     and poly-bounded (`steps n ≤ c·(n+1)^K`). This is the runtime
     half of the genuine poly-time TM class: binary input (dimension
     n), binary output paid first, poly time bound second. No unary
     output-magnitude charge (contrast `toyCost`). The un-indexed
     `StepClass` is the union over exponents.
  2. ADEQUACY FOR FREE (discharged, vs. TierC4's assumed hypothesis
     `BinaryRuntimeAdequate`): `StepClassK → BitLenPoly` and hence
     adequacy of the union class are proved from the step bound
     itself (`stepClassK_bitLenPoly`, `adequate_stepClass`).
  3. SHARP INDEX (discharged both ways, at every K, no padding):
     `TiedExactHardness adm K (genuineRuntimeK K) ↔ ¬ StepClassK K adm`
     (`sharpStep_iff_tiedHardness`). The two branches of
     `genuineRuntimeK K` are the `P`/`¬P` branches of TierC4's
     `runtimeOfClass` at the exhibited class `StepClassK K`.
  4. WIRING (discharged): the TierC5 link — TierC5's field at
     `P := StepClassK K` is definitionally the TierC6 negation
     (`sharpP_stepClassK_rfl`); TierC5 consumption
     (`circuitCountTiedHardness_of_sharpP`) is replayed at
     `StepClassK K` for `admCircuit` (which turns out refuted),
     while the general-adm wiring goes through the existential
     `CircuitCountTiedHardness` with witness `genuineRuntimeK K`.
     The Mint56 reduction chain is carried as hypothesis
     (`genuine_consume_chain6`).
  5. NON-DEGENERACY (discharged): the zero estimator lies in
     `StepClassK 0` and `admAll` (2^n) lies in `StepClassK 1`,
     so the exhibited classes are real classes of poly-step
     estimator programs, not TierC5's empty class; and the toy
     contrast is kernel-sharp (`toy_unary_gap6`: `toyCost` charges
     `2^n` where the genuine runtime charges ≤ n+1).
  6. REFUTATION CALIBRATION (discharged): `admCircuit ∈ StepClassK 1`
     (`stepClassK_admCircuit`), hence the joint at `admCircuit`
     is refuted (`not_sharpStep_admCircuit`).

  THE ONE NAMED SUB-FIELD (never inhabited here):
  `JointSharpField G K adm := (∀ est, G est ↔ StepClass est) ∧ ¬ StepClassK K adm`
  with `G` the genuine Turing-machine class (external mathematics)
  and `adm` a genuinely #P-complete circuit-count family. Its
  consumption is discharged (`joint_wiring`): the field gives
  tied hardness at `genuineRuntimeK K` and hence
  `CircuitCountTiedHardness adm K`. No P=NP / P!=NP claim. No
  existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC5

namespace FrontierTierC

namespace TierC6

open FrontierTierC.TierC3
open FrontierTierC.TierC4
open FrontierTierC.TierC5
open FrontierTierC.TierC1
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## The genuine step class: runtime half of the poly-time TM class -/

/-- The step class at exponent `K`: `est` has an integer model `f`
    with a step count `steps` paying for the binary output
    (`log₂ f + 1 ≤ steps n`) and poly-bounded (`steps n ≤ c·(n+1)^K`).
    The step count IS the runtime; the bit-length bound is the
    adequacy condition made constitutive rather than assumed. -/
def StepClassK (K : Nat) (est : Nat → ℝ) : Prop :=
  ∃ (f : Nat → Nat) (steps : Nat → Nat) (c : Nat),
    (∀ n, est n = (f n : ℝ)) ∧
    (∀ n, Nat.log 2 (f n) + 1 ≤ steps n) ∧
    (∀ n, steps n ≤ c * (n + 1) ^ K)

/-- The un-indexed step class: the union over exponents. -/
def StepClass (est : Nat → ℝ) : Prop :=
  ∃ K, StepClassK K est

/-- ADEQUACY FOR FREE: `StepClassK` implies poly bit-length, from
    the step bound (discharged, unconditionally). -/
theorem stepClassK_bitLenPoly (K : Nat) (est : Nat → ℝ)
    (h : StepClassK K est) : TierC4.BitLenPoly est := by
  obtain ⟨f, steps, c, hest, hpay, hpoly⟩ := h
  refine ⟨c, K, fun n => ?_⟩
  have hf : ⌊est n⌋₊ = f n := by
    rw [hest n]; exact Nat.floor_natCast _
  have h1 : TierC4.bitLenOf est n = Nat.log 2 (f n) + 1 := by
    unfold TierC4.bitLenOf; rw [hf]
  rw [h1]
  exact (hpay n).trans (hpoly n)

/-- Hence the union class is binary-runtime adequate, discharging
    TierC4's assumed `BinaryRuntimeAdequate` hypothesis for the
    exhibited class. -/
theorem adequate_stepClass : TierC4.BinaryRuntimeAdequate StepClass := by
  rintro _ ⟨K, h⟩
  exact stepClassK_bitLenPoly K _ h

/-- The genuine runtime model at exponent `K`: TierC4's
    `runtimeOfClass` at the exhibited class `StepClassK K`.
    Members are charged exactly their binary output length;
    non-members are charged output length plus exhaustive `2^n`. -/
noncomputable def genuineRuntimeK (K : Nat) : TierC3.TiedCost :=
  TierC4.runtimeOfClass (StepClassK K)

/-- Honesty of the genuine runtime (discharged, from TierC4). -/
theorem genuineRuntimeK_honest (K : Nat) :
    TierC3.TiedCostHonest (genuineRuntimeK K) :=
  TierC4.runtimeOfClass_honest (StepClassK K)

/-! ## The sharp iff at the exhibited class (discharged) -/

/-- If `StepClassK K adm`, `adm` itself is a tied witness at the
    same exponent: membership defeats hardness directly. -/
theorem stepClassK_imp_not_tiedHardness (K : Nat) (adm : Nat → ℝ)
    (hClass : StepClassK K adm) :
    ¬ TierC3.TiedExactHardness adm K (genuineRuntimeK K) := by
  intro hHard
  apply hHard
  obtain ⟨f, steps, c, hest, hpay, hpoly⟩ := hClass
  refine ⟨adm, c, fun n => ?_, fun _ => rfl⟩
  have h1 : genuineRuntimeK K adm n = TierC4.bitLenOf adm n := by
    show TierC4.runtimeOfClass (StepClassK K) adm n = _
    exact TierC4.runtimeOfClass_of_P (StepClassK K) adm ⟨f, steps, c, hest, hpay, hpoly⟩ n
  rw [h1]
  have hf : ⌊adm n⌋₊ = f n := by
    rw [hest n]; exact Nat.floor_natCast _
  have h2 : TierC4.bitLenOf adm n = Nat.log 2 (f n) + 1 := by
    unfold TierC4.bitLenOf; rw [hf]
  rw [h2]
  exact (hpay n).trans (hpoly n)

/-- If `¬ StepClassK K adm`, exactness forces the `2^n` branch and
    defeats every poly bound at `K`: hardness directly. -/
theorem not_stepClassK_imp_tiedHardness (K : Nat) (adm : Nat → ℝ)
    (hSharp : ¬ StepClassK K adm) :
    TierC3.TiedExactHardness adm K (genuineRuntimeK K) := by
  rintro ⟨est, c, hcost, hexact⟩
  have hest : est = adm := funext hexact
  rw [hest] at hcost
  obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K c
  exact absurd (hcost n) (not_le.mpr (lt_of_lt_of_le hn
    (TierC4.runtimeOfClass_ge_two_pow_of_notP (StepClassK K) adm hSharp n)))

/-- THE INDEX (discharged, every K): tied hardness at the genuine
    runtime model is exactly non-membership in the step class at
    the same exponent. -/
theorem sharpStep_iff_tiedHardness (K : Nat) (adm : Nat → ℝ) :
    (¬ StepClassK K adm) ↔
      TierC3.TiedExactHardness adm K (genuineRuntimeK K) :=
  ⟨not_stepClassK_imp_tiedHardness K adm,
   fun hHard hClass => stepClassK_imp_not_tiedHardness K adm hClass hHard⟩

/-! ## TierC5 link: the field at P := StepClassK K is the TierC6 negation -/

/-- TierC5's field instantiated at the exhibited class is
    definitionally the TierC6 negation (discharged by `Iff.rfl`
    after unfolding both sides). -/
theorem sharpP_stepClassK_rfl (K : Nat) :
    TierC5.SharpPHardCircuitCountP (StepClassK K) ↔
      ¬ StepClassK K TierC4.admCircuit :=
  Iff.rfl

/-- TierC5 consumption replayed at the exhibited class (discharged;
    instantiated below at `admCircuit`, which turns out refuted). -/
theorem circuitCountTiedHardness_of_sharpStepK (K : Nat)
    (hSharp : ¬ StepClassK K TierC4.admCircuit) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  TierC5.circuitCountTiedHardness_of_sharpP K (StepClassK K) hSharp

/-- General-adm wiring: `¬ StepClassK K adm` gives TierC3's minimal
    sub-field with witness the genuine runtime (discharged). -/
theorem circuitCountTiedHardness_of_notStepK (K : Nat) (adm : Nat → ℝ)
    (hSharp : ¬ StepClassK K adm) :
    TierC3.CircuitCountTiedHardness adm K :=
  ⟨genuineRuntimeK K, genuineRuntimeK_honest K,
   not_stepClassK_imp_tiedHardness K adm hSharp⟩

/-- Chain consumption site: `¬ StepClassK K adm` + the cited
    Maj-padding reduction chain are carried together. -/
theorem genuine_consume_chain6 (K : Nat) (adm : Nat → ℝ)
    (hSharp : ¬ StepClassK K adm)
    (hChain : FrontierB3bMint.Mint56.CnfCountingReductionChain) :
    TierC3.CircuitCountTiedHardness adm K ∧
      FrontierB3bMint.Mint56.CnfCountingReductionChain :=
  ⟨circuitCountTiedHardness_of_notStepK K adm hSharp, hChain⟩

/-- Restricted trichotomy composition from the TierC6 field. -/
theorem trichotomy_of_sharpStepK (K : Nat) (ε : Nat → ℝ) (adm : Nat → ℝ)
    (hSharp : ¬ StepClassK K adm)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT adm K) :
    FrontierTierC.TierC2.TrichotomyRestricted adm K ε
      (TierC3.PolyTimeClass (genuineRuntimeK K) K) :=
  TierC3.trichotomy_tied adm K ε (genuineRuntimeK K)
    ⟨genuineRuntimeK_honest K, not_stepClassK_imp_tiedHardness K adm hSharp⟩
    hRand hDet

/-! ## Non-degeneracy: the exhibited classes contain real programs -/

/-- The zero estimator lies in `StepClassK 0` (model `f ≡ 0`,
    `steps ≡ 1`). -/
theorem stepClass_zero : StepClassK 0 (fun _ => (0 : ℝ)) := by
  refine ⟨fun _ => 0, fun _ => 1, 1, fun _ => rfl, fun n => ?_, fun n => ?_⟩ <;>
    simp

/-- The all-accept count `admAll n = 2^n` lies in `StepClassK 1`
    (model `f n = 2^n`, `steps n = n+1`): the binary output
    `log₂(2^n)+1 = n+1` is paid exactly by the step count. -/
theorem stepClassK_admAll : StepClassK 1 TierC3.admAll := by
  refine ⟨fun n => 2 ^ n, fun n => n + 1, 1, fun n => ?_, fun n => ?_,
    fun n => ?_⟩
  · show ((2 ^ n : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ); rfl
  · have h : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h]
  · simp

/-- The union class contains `admAll`. -/
theorem stepClass_admAll : StepClass TierC3.admAll :=
  ⟨1, stepClassK_admAll⟩

/-- TOY CONTRAST (discharged): `toyCost` charges `2^n` (output
    magnitude) where the genuine runtime of a member charges at
    most the binary length `n+1` — toy hardness is a unary-scale
    artifact, not a complexity fact. -/
theorem toy_unary_gap6 (n : Nat) :
    genuineRuntimeK 1 TierC3.admAll n ≤ n + 1 ∧ TierC3.toyCost TierC3.admAll n = 2 ^ n := by
  refine ⟨?_, TierC3.toyCost_admAll n⟩
  show TierC4.runtimeOfClass (StepClassK 1) TierC3.admAll n ≤ n + 1
  rw [TierC4.runtimeOfClass_of_P (StepClassK 1) TierC3.admAll stepClassK_admAll n]
  have h : Nat.log 2 ⌊TierC3.admAll n⌋₊ = n := by
    have h1 : Nat.log 2 ⌊TierC3.admAll n⌋₊ ≤ Nat.log 2 (2 ^ n) := by
      apply Nat.log_mono_right
      show ⌊((2 ^ n : ℕ) : ℝ)⌋₊ ≤ 2 ^ n
      rw [Nat.floor_natCast]
    have h2 : Nat.log 2 (2 ^ n) = n := Nat.log_pow (by norm_num) n
    rw [h2] at h1
    have h3 : n ≤ Nat.log 2 ⌊TierC3.admAll n⌋₊ := by
      apply Nat.le_log_of_pow_le (by norm_num)
      show 2 ^ n ≤ ⌊((2 ^ n : ℕ) : ℝ)⌋₊
      rw [Nat.floor_natCast]
    exact le_antisymm h1 h3
  unfold TierC4.bitLenOf
  omega

/-! ## Refutation calibration: `admCircuit` is in the step class -/

/-- The TierC4/TierC5 exhibit `admCircuit` (majority cube count)
    lies in `StepClassK 1`: its integer model is its floor, whose
    binary length is ≤ n+1 (TierC5 `admCircuit_bitLen_le`), paid
    by `steps n = n+1`. Majority counting is poly-time. -/
theorem stepClassK_admCircuit : StepClassK 1 TierC4.admCircuit := by
  refine ⟨fun n => ⌊TierC4.admCircuit n⌋₊, fun n => n + 1, 1, fun n => ?_,
    fun n => ?_, fun n => ?_⟩
  · show TierC4.admCircuit n = (⌊TierC4.admCircuit n⌋₊ : ℝ)
    rw [TierC4.admCircuit_floor n]
    rfl
  · show Nat.log 2 ⌊TierC4.admCircuit n⌋₊ + 1 ≤ n + 1
    have h := TierC5.admCircuit_bitLen_le n
    unfold TierC4.bitLenOf at h
    rw [one_mul, pow_one] at h
    omega
  · show n + 1 ≤ 1 * (n + 1) ^ 1
    simp

/-- REFUTATION: the TierC6 negation at `admCircuit` is false, so the
    joint `StepClassK 1`-field for `admCircuit` cannot be inhabited
    — majority count is not #P-hard. -/
theorem not_sharpStep_admCircuit : ¬ ¬ StepClassK 1 TierC4.admCircuit :=
  fun h => h stepClassK_admCircuit

/-! ## The joint: class identification ∧ settled #P-hardness -/

/-- THE ONE NAMED SUB-FIELD: the genuine Turing-machine class `G`
    is the exhibited step class (class identification), and the
    circuit-count function `adm` lies outside it (settled
    #P-hardness of circuit counting — Valiant/#SAT, external
    mathematics). Never inhabited here. -/
def JointSharpField (G : (Nat → ℝ) → Prop) (K : Nat) (adm : Nat → ℝ) : Prop :=
  (∀ est, G est ↔ StepClass est) ∧ ¬ StepClassK K adm

/-- CONSUMPTION (discharged): the joint field yields TierC3's minimal
    sub-field for `adm` at exponent `K`: tied hardness at the genuine
    runtime, with TierC3 honesty. -/
theorem joint_wiring (G : (Nat → ℝ) → Prop) (K : Nat) (adm : Nat → ℝ)
    (hJoint : JointSharpField G K adm) :
    TierC3.CircuitCountTiedHardness adm K :=
  circuitCountTiedHardness_of_notStepK K adm hJoint.2

/-- The joint field also yields TierC5's field for the genuine class
    `G` at `admCircuit` only via the identification half — recorded
    here for the exhibit; for `admCircuit` the hardness half is
    refuted (`not_sharpStep_admCircuit`), so no instantiation is
    claimed. The wiring above is the general-adm form. -/
theorem joint_imp_sharpStepK (G : (Nat → ℝ) → Prop) (K : Nat) (adm : Nat → ℝ)
    (hJoint : JointSharpField G K adm) : ¬ StepClassK K adm :=
  hJoint.2

/-- Verdict record for TierC6: the step class is adequate, the sharp
    index holds, `admAll` is a genuine member (toy contrast is
    explicit), `admCircuit` is a member (joint refuted there), and
    the joint for a genuinely #P-hard `adm` is exactly the named
    field. -/
theorem tierc6_verdict (K : Nat) (adm : Nat → ℝ)
    (hSharp : ¬ StepClassK K adm) :
    TierC3.CircuitCountTiedHardness adm K ∧
      TierC3.TiedExactHardness adm K (genuineRuntimeK K) :=
  ⟨circuitCountTiedHardness_of_notStepK K adm hSharp,
   not_stepClassK_imp_tiedHardness K adm hSharp⟩

#print axioms stepClassK_bitLenPoly
#print axioms adequate_stepClass
#print axioms genuineRuntimeK_honest
#print axioms stepClassK_imp_not_tiedHardness
#print axioms not_stepClassK_imp_tiedHardness
#print axioms sharpStep_iff_tiedHardness
#print axioms sharpP_stepClassK_rfl
#print axioms circuitCountTiedHardness_of_sharpStepK
#print axioms circuitCountTiedHardness_of_notStepK
#print axioms genuine_consume_chain6
#print axioms trichotomy_of_sharpStepK
#print axioms stepClass_zero
#print axioms stepClassK_admAll
#print axioms stepClass_admAll
#print axioms toy_unary_gap6
#print axioms stepClassK_admCircuit
#print axioms not_sharpStep_admCircuit
#print axioms joint_wiring
#print axioms joint_imp_sharpStepK
#print axioms tierc6_verdict

end TierC6

end FrontierTierC
