/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC8 — `DetAddOpen`: the poly-rate
  deterministic adder, attempted as a tied-cost problem.

  VERDICT (kernel-checked here): REFUTED as stated (TierC7-style collapse,
  one level down), with one genuine tied sub-field remaining.

  1. THE DETACHED COLLAPSE (discharged): Mint56's `DET_ADD_COUNT adm K`
     quantifies `est` and `cost` as *independent* existentials — there is
     no hypothesis linking `cost` to `est`. Hence `DET_ADD_COUNT` is
     inhabited for every `adm` and `K` by `est := adm`, `cost := 0`
     (`det_add_trivial`, `detAddOpen_trivial`). `DetAddOpen` is therefore
     not open: as formalized it is unconditionally true, exactly parallel
     to Mint56's own `Tc0OpenHyp` critique and to TierC1/TierC2's detached
     exact arm. The same collapse hits TierC1's gated exact arm:
     `ExactPolyCount` is likewise trivially inhabited, so
     `ExactCountingHardCore` is *false* (`exactHardCore_false`) and
     TierC1's `TrichotomyGated` is uninhabitable
     (`trichotomyGated_false`) — not open, refuted.
  2. THE TIE, REPAIRED FOR THE APPROXIMATE ARM (discharged): `DetAddTied
     adm K tiedCost` — `est` must itself pay `tiedCost est` within the
     poly bound and approximate `adm` within `epsPoly K`. Exact tied
     counting implies tied approximate counting
     (`exactTied_imp_detAddTied`), so tied approximate hardness implies
     tied exact hardness (`detAddTiedHardness_imp_tiedExactHardness`).
  3. THE TIE BITES AT THE TOY INSTANCE (discharged): at `toyCost`
     (output magnitude) and `admAll n = 2^n`, no poly-tied approximate
     estimator exists at any `K` (`toy_detAddTiedHardness`): an `epsPoly`
     (≤ 1) approximation to `2^n` still forces `⌊est n⌋₊ ≥ 2^n - 1`,
     which defeats every `c·(n+1)^K`. The arbitrary `(c, K)` defeat comes
     from TierC3's `exists_pow_gt_mul`, not from the TierC7 StepClass
     bit-length collapse (which only says binary length `≤ n+1` — a
     magnitude, not a magnitude-floor, fact; the StepClass swallow does
     not by itself give or refute a *tied* approximate counter).
  4. THE GENUINE REMAINING FIELD (named, PARTIAL remainder):
     `DetAddTiedHardness admCircuit K (runtimeOfClass P)` — no
     poly-tied (binary-runtime) deterministic adder approximates the
     circuit-count exhibit within `epsPoly K`. It is strictly stronger
     than TierC5's `SharpPHardCircuitCountP` (it implies tied exact
     hardness, hence — for `1 ≤ K` — the TierC5 field, via TierC5's
     reflection). The converse (SharpP ⇒ tied approximate hardness)
     would need rounding-closure of `P`, which is not discharged: that
     is the minimal exact remaining step. The TierC1 `ieEst` exhibit
     (error 0, cost `2^n` defeating `(n+1)^3` for `n ≥ 16`) is the
     estimator/cost exhibit the field must generalize from, in tied
     form.

  No P=NP / P!=NP claim. No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC7

namespace FrontierTierC

namespace TierC8

open FrontierTierC.TierC6
open FrontierTierC.TierC3
open FrontierTierC.TierC4
open FrontierTierC.TierC5
open FrontierTierC.TierC1
open FrontierTierC.TierC7
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

/-! ## 1. The detached collapse: `DET_ADD_COUNT` is unconditionally true -/

/-- The detached DET-ADD arm is trivially inhabited for every `adm`
    and `K`: take `est := adm` (error exactly 0) and `cost := 0`. The
    `cost` witness is never tied to the `est` witness, so the poly
    bound does no work. -/
theorem det_add_trivial (adm : Nat → ℝ) (K : Nat) :
    FrontierB3bMint.Mint56.DET_ADD_COUNT adm K := by
  refine ⟨adm, fun _ => 0, 0, fun n => by simp, fun n => ?_⟩
  rw [sub_self, abs_zero]
  unfold epsPoly
  positivity

/-- `DetAddOpen` (Mint56's alias for `DET_ADD_COUNT`) is unconditionally
    true: the open arm is refuted as an open problem — as formalized it
    is a theorem for every `adm`, including every genuinely #P-complete
    cube-count family. -/
theorem detAddOpen_trivial (adm : Nat → ℝ) (K : Nat) :
    FrontierB3bMint.Mint56.DetAddOpen adm K :=
  det_add_trivial adm K

/-- The StepClass swallow (TierC7) committed no additional error here:
    even where `StepClassK` membership is refuted as hardness, the
    detached DET-ADD arm was already true for unrelated (detachment)
    reasons. Recorded so the two collapses are not conflated. -/
theorem detAddOpen_trivial_despite_stepClass
    (C : ∀ n, Cube n → Bool) (K : Nat) :
    FrontierB3bMint.Mint56.DetAddOpen (TierC7.admSharp C) K :=
  detAddOpen_trivial _ K

/-- The detached exact arm collapses identically: `ExactPolyCount` is
    inhabited by `est := adm`, `cost := 0`. -/
theorem exactPolyCount_trivial (adm : Nat → ℝ) (K : Nat) :
    TierC1.ExactPolyCount adm K :=
  ⟨adm, fun _ => 0, 0, fun n => by simp, fun _ => rfl⟩

/-- Hence TierC1's gated exact field is *false*, not merely unproved:
    its negation is refuted by the trivial counter. -/
theorem exactHardCore_false (adm : Nat → ℝ) (K : Nat) :
    ¬ TierC1.ExactCountingHardCore adm K :=
  fun h => h (exactPolyCount_trivial adm K)

/-- TierC1's gated trichotomy is therefore uninhabitable: its first
    conjunct is false, whatever the randomized and DET-ADD conjuncts
    do. The gated trichotomy as stated is refuted, not open. -/
theorem trichotomyGated_false (adm : Nat → ℝ) (K : Nat) (ε : Nat → ℝ) :
    ¬ TierC1.TrichotomyGated adm K ε :=
  fun h => exactHardCore_false adm K h.1

/-- Mint56's trichotomy, by contrast, has a false *first* arm (the
    un-gated `ExactCountingIsHardField`, TierC1 `mint56_exactField_refuted`)
    and a true *third* arm (`det_add_trivial`): it is uninhabitable
    while its DET-ADD arm is vacuous. -/
theorem mint56_trichotomy_uninhabitable_tierc8 (adm : Nat → ℝ) (K : Nat)
    (ε : Nat → ℝ) : ¬ Trichotomy adm K ε :=
  TierC1.mint56_trichotomy_uninhabitable adm K ε

/-! ## The inclusion-exclusion exhibit in tied form (TierC1, replayed) -/

/-- The TierC1 estimator is exact (error 0, hence ≤ `epsPoly`). -/
theorem ie_error_le_epsPoly (n K : Nat) (C : Cube n → Bool) :
    |ieEst n C - accProb n C| ≤ epsPoly K n :=
  TierC1.ie_error_zero n K C

/-- Its tied cost is exactly the exponential `2^n`. -/
theorem ie_tiedCost_eq (n : Nat) : ieCost n = 2 ^ n :=
  TierC1.ie_cost_eq n

/-- Its cost defeats the `(n+1)^3` poly bound for `n ≥ 16` (TierC1,
    via Mint45): the exhibited instance is the frontier witness the
    genuine tied field must generalize from `(K = 3, c = 1)` to
    arbitrary `(c, K)`. -/
theorem ie_cost_defeats_poly3_tierc8 (n : Nat) (hn : 16 ≤ n) :
    ieCost n > (n + 1) ^ 3 :=
  TierC1.ie_cost_defeats_poly3 n hn

/-! ## 2. The tie repaired for the approximate arm -/

/-- Tied DET-ADD counting: `est` must itself pay the tied cost within
    the poly bound, and approximate `adm` within `epsPoly K`. No
    detached `cost` witness is quantified. -/
def DetAddTied (adm : Nat → ℝ) (K : Nat) (tiedCost : TierC3.TiedCost) : Prop :=
  ∃ (est : Nat → ℝ) (c : Nat),
    (∀ n, tiedCost est n ≤ c * (n + 1) ^ K) ∧
    (∀ n, |est n - adm n| ≤ epsPoly K n)

/-- Genuine tied approximate hardness: no poly-tied deterministic adder
    approximates `adm` within `epsPoly K`. -/
def DetAddTiedHardness (adm : Nat → ℝ) (K : Nat) (tiedCost : TierC3.TiedCost) : Prop :=
  ¬ DetAddTied adm K tiedCost

/-- Exact tied counting implies tied approximate counting (error 0
    ≤ `epsPoly`). -/
theorem exactTied_imp_detAddTied (adm : Nat → ℝ) (K : Nat)
    (tiedCost : TierC3.TiedCost)
    (h : TierC3.ExactPolyCountTied adm K tiedCost) :
    DetAddTied adm K tiedCost := by
  obtain ⟨est, c, hcost, hexact⟩ := h
  refine ⟨est, c, hcost, fun n => ?_⟩
  rw [hexact n, sub_self, abs_zero]
  unfold epsPoly
  positivity

/-- Tied approximate hardness implies tied exact hardness
    (contrapositive of the above): the tied approximate field is the
    stronger, hence the minimal, form of the adder question. -/
theorem detAddTiedHardness_imp_tiedExactHardness (adm : Nat → ℝ) (K : Nat)
    (tiedCost : TierC3.TiedCost)
    (hHard : DetAddTiedHardness adm K tiedCost) :
    TierC3.TiedExactHardness adm K tiedCost :=
  fun hExact => hHard (exactTied_imp_detAddTied adm K tiedCost hExact)

/-- Detached → tied is *false* in general (the detachment is exactly
    what `det_add_trivial` exploits): the trivial detached counter
    (`est := adm`, `cost := 0`) does not yield a tied counter for
    `toyCost` at `admAll`, since the toy tied hardness below holds.
    Recorded as the non-transport direction. -/
theorem detached_not_tied (K : Nat) :
    FrontierB3bMint.Mint56.DET_ADD_COUNT TierC3.admAll K ∧
      DetAddTiedHardness TierC3.admAll K TierC3.toyCost :=
  ⟨det_add_trivial _ K, by
    rintro ⟨est, c, hcost, herr⟩
    obtain ⟨n, hn⟩ := TierC3.exists_pow_gt_mul K (c + 1)
    have hcostn := hcost n
    have herrn := herr n
    have heps : epsPoly K n ≤ 1 := epsPoly_le_one K n
    have hadm : TierC3.admAll n = ((2 ^ n : ℕ) : ℝ) := rfl
    rw [hadm] at herrn
    rw [abs_le] at herrn
    have htwo : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
    have hge : ((2 ^ n : ℕ) : ℝ) - 1 ≤ est n := by linarith [herrn.1, heps]
    have hfloor : 2 ^ n - 1 ≤ ⌊est n⌋₊ := by
      apply Nat.le_floor
      have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub htwo]; norm_num
      rw [hcast]; exact hge
    have hcost' : ⌊est n⌋₊ ≤ c * (n + 1) ^ K := hcostn
    have hpow : (1 : ℕ) ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) (by omega)
    have hexpand : (c + 1) * (n + 1) ^ K = c * (n + 1) ^ K + (n + 1) ^ K := by ring
    omega⟩

/-! ## 3. The tie bites: tied approximate hardness at the toy instance -/

/-- THE TIE BITES FOR THE ADDER (discharged): at `toyCost` and
    `admAll`, no poly-tied deterministic adder approximates within
    `epsPoly K`, at any `K` (any `c`): an additive `≤ 1` approximation
    to `2^n` still forces output magnitude `≥ 2^n - 1`. -/
theorem toy_detAddTiedHardness (K : Nat) :
    DetAddTiedHardness TierC3.admAll K TierC3.toyCost :=
  (detached_not_tied K).2

/-- TierC7 calibration (not conflated): `admAll` lies in `StepClassK 1`
    (binary length `≤ n+1`), yet tied *approximate* hardness holds at
    `toyCost` — StepClass membership (bit-length) is neither the tied
    cost nor a counter to it. The two collapses are independent. -/
theorem toy_stepClassK_one : TierC6.StepClassK 1 TierC3.admAll :=
  TierC6.stepClassK_admAll

/-! ## 4. The genuine remaining field (named) and its consumption -/

/-- THE ONE NAMED SUB-FIELD (never inhabited here): tied approximate
    hardness of the circuit-count exhibit under the binary runtime
    model of TierC4/TierC5 — no poly-tied deterministic adder within
    `epsPoly K`. This is the poly-rate adder question with the cost
    honestly tied; its converse from SharpP would need rounding-closure
    of `P`, not discharged. -/
def DetAddTiedField (K : Nat) (P : (Nat → ℝ) → Prop) : Prop :=
  DetAddTiedHardness TierC4.admCircuit K (TierC4.runtimeOfClass P)

/-- Consumption: the tied approximate field gives tied exact hardness
    of the exhibit (discharged). -/
theorem detAddTiedField_imp_tiedExactHardness (K : Nat) (P : (Nat → ℝ) → Prop)
    (hField : DetAddTiedField K P) :
    TierC3.TiedExactHardness TierC4.admCircuit K (TierC4.runtimeOfClass P) :=
  detAddTiedHardness_imp_tiedExactHardness _ K _ hField

/-- Consumption, TierC3 form: the field plus honesty of the binary
    runtime model give TierC3's `CircuitCountTiedHardness` for the
    exhibit (discharged). -/
theorem detAddTiedField_imp_circuitCountTiedHardness (K : Nat)
    (P : (Nat → ℝ) → Prop) (hField : DetAddTiedField K P) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  ⟨TierC4.runtimeOfClass P, TierC4.runtimeOfClass_honest P,
    detAddTiedField_imp_tiedExactHardness K P hField⟩

/-- Consumption, TierC5 form (for `1 ≤ K`): the field reflects TierC5's
    `SharpPHardCircuitCountP` via TierC5's discharged reflection —
    i.e. the tied approximate field *implies* settled #P-hardness of
    circuit counting (the converse needs rounding-closure of `P`). -/
theorem detAddTiedField_imp_sharpP (K : Nat) (hK : 1 ≤ K)
    (P : (Nat → ℝ) → Prop) (hField : DetAddTiedField K P) :
    TierC5.SharpPHardCircuitCountP P :=
  (TierC5.sharpP_iff_tiedHardness K hK P).mpr
    (detAddTiedField_imp_tiedExactHardness K P hField)

/-- Verdict record for TierC8. -/
theorem tierc8_verdict (K : Nat) (adm : Nat → ℝ) :
    FrontierB3bMint.Mint56.DetAddOpen adm K ∧
      DetAddTiedHardness TierC3.admAll K TierC3.toyCost :=
  ⟨detAddOpen_trivial adm K, toy_detAddTiedHardness K⟩

#print axioms det_add_trivial
#print axioms detAddOpen_trivial
#print axioms detAddOpen_trivial_despite_stepClass
#print axioms exactPolyCount_trivial
#print axioms exactHardCore_false
#print axioms trichotomyGated_false
#print axioms mint56_trichotomy_uninhabitable_tierc8
#print axioms ie_error_le_epsPoly
#print axioms ie_tiedCost_eq
#print axioms ie_cost_defeats_poly3_tierc8
#print axioms exactTied_imp_detAddTied
#print axioms detAddTiedHardness_imp_tiedExactHardness
#print axioms detached_not_tied
#print axioms toy_detAddTiedHardness
#print axioms toy_stepClassK_one
#print axioms detAddTiedField_imp_tiedExactHardness
#print axioms detAddTiedField_imp_circuitCountTiedHardness
#print axioms detAddTiedField_imp_sharpP
#print axioms tierc8_verdict

end TierC8

end FrontierTierC
