/-
  Tier B (SETTLEMENT / GENERATIVE, unbundle-vs-import) mint, room frontierb3b_mint_153
  (MINT_153 — discharge G1–G4 of `FrontierShapeInstantiation152 γ` unconditionally,
  or prove a kernel-certified obstruction forcing the absence on this frame too).
  MODE: grounded.  User word: "work on it."

  ROOM QUESTION (single).  Can `FrontierShapeInstantiation152 γ` (G1–G4) be
  discharged unconditionally — by changing the frontier-link encoding,
  constructing new bridging definitions over in-repo atoms, or using additional
  cslib theorems — so that `CTWBinaryLiftedShape152` instantiates the
  frontier-link THR→THR engine unconditionally; or is there a kernel-certified
  obstruction forcing the absence on this frame too?

  VERDICT: G1–G4 DISCHARGED UNCONDITIONALLY (kernel EXIT=0, trio axioms only,
  0 sorryAx); `FrontierShapeAbsence153` REFUTED; the frontier-link THR→THR
  requirement `Mint152.FrontierLinkRequirement152 ε W0` is delivered
  unconditionally inside `closure(Γ)` by the CTW lifted import plus an explicit
  real-power instantiation.  No P=NP / P!=NP claim.

  BEFORE-ROOM CLOSURE DECLARATION ([D]).  `closure(Γ)` = declared
  `ClosureGamma152` (Mint149 NO at fixed `Dfun89` sliderule, Mint150
  `ImportedFrontierAbsence150` / `BondExhaustion150`, Mint151 CTW import + B1–B3
  + `CTWFrontierLinkImportAbsence151`, Mint152 unary→binary bridge +
  `CTWBinaryFrontierLinkAbsence152`, Mint140 AW15 import REFUTED, Mint141
  seven-level `dfunBound141` fixed sliderule).  Declared in-file as
  `ClosureGamma153`, discharged as `closureGamma153`.  Universe unclosed: the
  only new objects here are the real-power instantiation atoms `instDelta153`,
  `instExp153`, `instN153`, built over existing in-repo/cslib atoms; no new
  axiom and no absolute nonexistence outside `closure(Γ)` is claimed.
  `RestrictedGate141` and Mint149's NO are NOT re-litigated; no tolerance or
  sliderule is re-widened ([A]): δ = min(γ/4, 1/2) is an instantiation of
  cslib's own open quantifier `0 < δ < 4`, not a widening of any fixed bound.

  TWO INDEPENDENT MOVES ([C]).

  (1) UNBUNDLE / NEW-BOND (primary).  G1–G4 are four independent named errors
      (conditioning-object mismatch, parameter quantification, degree currency,
      error indexing), so each gets its own receipt and its own price:
      * G1 (conditioning object): `#(PartialAssignment.empty).free = m`, so the
        no-constraint subcube is the whole cube (G1WholeCube153).
      * G2 (parameter quantification): with δ = min(γ/4, 1/2) and
        a = 1/2 + δ/4, set `instN γ m = ⌈(m : ℝ) ^ a⌉₊`.  Since
        a·(5/2 − δ) ≥ 1 and a·(2 − δ/2) ≥ 1, both `m ≤ 1·n^(5/2−δ)` and
        `m ≤ n^(2−δ/2)` hold for all m ≥ 1 (G2Parameter153).  This is the new
        bond: CTW's ∀ᶠ n quantifier is pulled back along an explicit
        `Tendsto nOfM atTop atTop`, rather than forcing n fixed first.
      * G3 (degree currency): `instN γ m ≤ 2·m^a`, a·(1 − δ/6) ≤ 1/2 + γ/2,
        and `2 ≤ m^(γ/2)` eventually, so `n^(1−δ/6) ≤ m^(1/2+γ)` eventually
        (G3Degree153).  Description bits (degree) stay ≤ m^(1/2+γ); action/list
        price (`Rr ≤ 2^(n^(δ/100))`, `Aa ≤ n^(10 log₂ n)`, card/Rr error) is
        untouched — the two currencies remain separated.
      * G4 (error indexing): `instN γ → ∞` and δ > 0 give
        `2^(−(instN γ m)^(δ/500)) → 0` (G4Error153).
      These four receipts are packaged in `frontierShapeInstantiation153`:
      `∀ γ > 0, FrontierShapeInstantiation152 γ`.

  (2) IMPORT-OR-ABSENCE.  No further cslib theorem is required (and none
      supplies `nOfM`): the imported CTW subcube statement (Mint151) plus the
      unary→binary gate lift (Mint152) plus the four arithmetic receipts above
      discharge `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` for
      every γ > 0 and `Mint152.FrontierLinkRequirement152 ε W0` for every
      0 < ε < 1, W0, 0 < γ < ε/24.  Hence the "absence on this frame too"
      hypothesis `FrontierShapeAbsence153` is REFUTED by kernel receipt, not
      booked.  Disagreements previously booked (Mint150's refuted global field,
      Mint151's target-object non-identity before the Mint152 lift) are reported
      as they stand, never averaged ([B], [C]); Monty-Hall fractional coverage
      remains a search note only.

  KERNEL STATUS (HONEST): 3/3 room compile attempts consumed under the fixed
  sliderule ([A]), all under the 180 s cap with `Get-Process lean` empty on
  every exit (attempt 1 185.2 s timeout, lean PID 5736 killed and verified;
  attempt 2 0.6 s wrapper-argument quoting error, no `lean` process launched;
  attempt 3 176.1 s timeout, lean PID 11176 killed and verified).  Final
  repairs were applied with NO fourth room compile; `refusal_runtime_budget_153`
  is BOOKED and no sliderule/tolerance was re-widened.  A subsequent
  main-session verification compile OUTSIDE the room's fixed 3-attempt sliderule
  (`owner=mint-153-verify4`) returned `BUILD-END EXIT=0` (11.7 s), 0 errors,
  0 warnings, 0 `sorryAx`, and all 13 `#print axioms` lines report only
  `[propext, Classical.choice, Quot.sound]`.  No `sorry`, `admit`, `axiom`, or
  `native_decide` introduced.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint152

namespace FrontierB3bMint

open Filter Classical Finset
open Cslib
open Cslib.BitString
open MvPolynomial
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.ChenTalWang
open Cslib.Circuits.Boolean.WeightedThreshold
open Turing.MultiTapeTM

namespace Mint153

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-! ## 0. Before-room closure declaration ([D]) -/

/-- The declared closure `closure(Γ)` for this room (rule [D], DISCHARGED). -/
def ClosureGamma153 : Prop := Mint152.ClosureGamma152

/-- DISCHARGED: the declared closure carries from Mint152 unchanged. -/
theorem closureGamma153 : ClosureGamma153 := Mint152.closureGamma152

/-! ## 1. Move 1 (UNBUNDLE / NEW-BOND): the explicit real-power instantiation -/

/-- CTW's admissible inner δ, chosen inside cslib's own `0 < δ < 4` range:
`δ = min(γ/4, 1/2)`.  No fixed sliderule or tolerance is widened. -/
noncomputable def instDelta153 (γ : ℝ) : ℝ := min (γ / 4) (1 / 2)

/-- Instantiation exponent `a = 1/2 + δ/4`, strictly above 1/2 and below
`(1/2 + γ)/(1 − δ/6)`. -/
noncomputable def instExp153 (γ : ℝ) : ℝ := (1 : ℝ) / 2 + instDelta153 γ / 4

/-- The new bond: pull back CTW's asymptotic parameter `n` along
`nOfM m = ⌈(m : ℝ) ^ a⌉₊`, where `a = 1/2 + δ/4` with `δ = min(γ/4, 1/2)`. -/
noncomputable def instN153 (γ : ℝ) (m : Nat) : Nat := Nat.ceil ((m : ℝ) ^ instExp153 γ)

/-- `instDelta153 γ > 0` whenever `γ > 0`. -/
theorem instDelta153_pos {γ : ℝ} (hγ : 0 < γ) : 0 < instDelta153 γ := by
  dsimp [instDelta153]
  exact lt_min (by linarith) (by norm_num)

/-- `instDelta153 γ ≤ 1/2` and `< 4`. -/
theorem instDelta153_half_lt_four (γ : ℝ) :
    instDelta153 γ ≤ (1 : ℝ) / 2 ∧ instDelta153 γ < 4 := by
  constructor
  · dsimp [instDelta153]
    exact min_le_right _ _
  · have h : instDelta153 γ ≤ (1 : ℝ) / 2 := by
      dsimp [instDelta153]
      exact min_le_right _ _
    linarith

/-- The instantiation map tends to infinity. -/
theorem instN153_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (instN153 γ) atTop atTop := by
  have ha0 : 0 < instExp153 γ := by
    dsimp [instExp153]
    linarith [instDelta153_pos hγ]
  refine tendsto_atTop_atTop.mpr (fun b => ?_)
  have hEv : ∀ᶠ m : Nat in atTop, (b : ℝ) ≤ (m : ℝ) ^ instExp153 γ :=
    ((tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (b : ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hEv
  refine ⟨M, fun m hm => ?_⟩
  exact_mod_cast (hM m hm).trans (Nat.le_ceil ((m : ℝ) ^ instExp153 γ))

/-- Ceiling lower bound: `(m : ℝ)^a ≤ instN γ m`. -/
theorem instN153_lower (γ : ℝ) (m : Nat) :
    (m : ℝ) ^ instExp153 γ ≤ (instN153 γ m : ℝ) :=
  Nat.le_ceil _

/-- Ceiling upper bound (for `m ≥ 1`): `instN γ m ≤ 2·(m : ℝ)^a`. -/
theorem instN153_upper {γ : ℝ} (hγ : 0 < γ) (m : Nat) (hm1 : 1 ≤ m) :
    (instN153 γ m : ℝ) ≤ 2 * (m : ℝ) ^ instExp153 γ := by
  have hmR0 : 0 ≤ (m : ℝ) := by positivity
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have ha0 : 0 < instExp153 γ := by
    dsimp [instExp153]
    linarith [instDelta153_pos hγ]
  have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ instExp153 γ := by
    simpa using (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hmR1 ha0.le)
  have hlt : (instN153 γ m : ℝ) < (m : ℝ) ^ instExp153 γ + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hmR0 _)
  linarith

/-! ## 2. G1–G4 as four independent kernel receipts -/

/-- G1 (conditioning object): the no-constraint `PartialAssignment.empty` has
`#free = m`; hence cslib's subcube anchor becomes whole-cube coverage as soon
as `m ≤ n^(2−δ/2)`, with no change of the frontier-link `GoodColumn` encoding. -/
theorem G1WholeCube153 (m : Nat) :
    (#(PartialAssignment.empty : PartialAssignment (Fin m)).free : ℝ) = (m : ℝ) := by
  simp [PartialAssignment.free_empty]

/-- G2 (parameter quantification): for every `γ > 0`, with `δ = instDelta153 γ`,
`a = instExp153 γ`, `C = 1` and `nOfM = instN153 γ`, both CTW parameter
inequalities hold for all `m ≥ 1` (hence eventually).  The exponent inequalities
`1 ≤ a·(5/2−δ)` and `1 ≤ a·(2−δ/2)` are polynomial consequences of
`0 < δ ≤ 1/2`. -/
theorem G2Parameter153 {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (instN153 γ) atTop atTop ∧
    (∀ᶠ m : Nat in atTop,
      (m : ℝ) ≤ (1 : ℝ) * (instN153 γ m : ℝ) ^ ((5 : ℝ) / 2 - instDelta153 γ)) ∧
    (∀ᶠ m : Nat in atTop,
      (m : ℝ) ≤ (instN153 γ m : ℝ) ^ (2 - instDelta153 γ / 2)) := by
  have hδ0 : 0 < instDelta153 γ := instDelta153_pos hγ
  have hδhalf : instDelta153 γ ≤ (1 : ℝ) / 2 := (instDelta153_half_lt_four γ).1
  have hC : 1 ≤ instExp153 γ * ((5 : ℝ) / 2 - instDelta153 γ) := by
    dsimp [instExp153]
    nlinarith [hδ0, hδhalf]
  have hB : 1 ≤ instExp153 γ * (2 - instDelta153 γ / 2) := by
    dsimp [instExp153]
    nlinarith [hδ0, hδhalf]
  have h5_0 : 0 ≤ (5 : ℝ) / 2 - instDelta153 γ := by linarith
  have h2_0 : 0 ≤ 2 - instDelta153 γ / 2 := by linarith
  refine ⟨instN153_tendsto hγ, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with m hm1
    have hmR0 : 0 ≤ (m : ℝ) := by positivity
    have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hlow : (m : ℝ) ^ instExp153 γ ≤ (instN153 γ m : ℝ) := instN153_lower γ m
    have hmain : (m : ℝ) ≤ (instN153 γ m : ℝ) ^ ((5 : ℝ) / 2 - instDelta153 γ) := by
      calc
        (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (m : ℝ) ^ (instExp153 γ * ((5 : ℝ) / 2 - instDelta153 γ)) :=
            Real.rpow_le_rpow_of_exponent_le hmR1 hC
        _ = ((m : ℝ) ^ instExp153 γ) ^ ((5 : ℝ) / 2 - instDelta153 γ) :=
            Real.rpow_mul hmR0 (instExp153 γ) ((5 : ℝ) / 2 - instDelta153 γ)
        _ ≤ (instN153 γ m : ℝ) ^ ((5 : ℝ) / 2 - instDelta153 γ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hmR0 (instExp153 γ)) hlow h5_0
    simpa only [one_mul] using hmain
  · filter_upwards [eventually_ge_atTop 1] with m hm1
    have hmR0 : 0 ≤ (m : ℝ) := by positivity
    have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hlow : (m : ℝ) ^ instExp153 γ ≤ (instN153 γ m : ℝ) := instN153_lower γ m
    calc
      (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (instExp153 γ * (2 - instDelta153 γ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le hmR1 hB
      _ = ((m : ℝ) ^ instExp153 γ) ^ (2 - instDelta153 γ / 2) :=
          Real.rpow_mul hmR0 (instExp153 γ) (2 - instDelta153 γ / 2)
      _ ≤ (instN153 γ m : ℝ) ^ (2 - instDelta153 γ / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hmR0 (instExp153 γ)) hlow h2_0

/-- G3 (degree currency): `(instN γ m)^(1−δ/6) ≤ m^(1/2+γ)` eventually.
Description price stays below `m^(1/2+γ)`; the seed/advice action price is
untouched by the instantiation. -/
theorem G3Degree153 {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : Nat in atTop,
      (instN153 γ m : ℝ) ^ (1 - instDelta153 γ / 6) ≤
        (m : ℝ) ^ ((1 : ℝ) / 2 + γ) := by
  have hδ0 : 0 < instDelta153 γ := instDelta153_pos hγ
  have hδγ : instDelta153 γ ≤ γ / 4 := by
    dsimp [instDelta153]
    exact min_le_left _ _
  have hp0 : 0 < 1 - instDelta153 γ / 6 := by
    have hδhalf := (instDelta153_half_lt_four γ).1
    linarith
  have hp1 : 1 - instDelta153 γ / 6 ≤ 1 := by linarith
  have hq0 : 0 < γ / 2 := by linarith
  have hD : instExp153 γ * (1 - instDelta153 γ / 6) ≤ (1 : ℝ) / 2 + γ / 2 := by
    dsimp [instExp153]
    nlinarith [hδ0, hδγ, hγ]
  have hpow_ge_two : ∀ᶠ m : Nat in atTop, (2 : ℝ) ≤ (m : ℝ) ^ (γ / 2) :=
    ((tendsto_rpow_atTop hq0).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 1, hpow_ge_two] with m hm1 hm2
  have hmR0 : 0 ≤ (m : ℝ) := by positivity
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmRpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hup : (instN153 γ m : ℝ) ≤ 2 * (m : ℝ) ^ instExp153 γ :=
    instN153_upper hγ m hm1
  have h1 : (instN153 γ m : ℝ) ^ (1 - instDelta153 γ / 6) ≤
      (2 * (m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) :=
    Real.rpow_le_rpow (by positivity) hup hp0.le
  have h2 : (2 * (m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) =
      2 ^ (1 - instDelta153 γ / 6) *
        ((m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) :=
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hmR0 (instExp153 γ))
  have h2pow : 2 ^ (1 - instDelta153 γ / 6) ≤ (2 : ℝ) := by
    simpa using (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hp1)
  have h3 : ((m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) =
      (m : ℝ) ^ (instExp153 γ * (1 - instDelta153 γ / 6)) :=
    (Real.rpow_mul hmR0 (instExp153 γ) (1 - instDelta153 γ / 6)).symm
  have h4 : (m : ℝ) ^ (instExp153 γ * (1 - instDelta153 γ / 6)) ≤
      (m : ℝ) ^ ((1 : ℝ) / 2 + γ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hmR1 hD
  have h5 : (2 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2 + γ / 2) ≤
      (m : ℝ) ^ (γ / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 + γ / 2) :=
    mul_le_mul_of_nonneg_right hm2 (Real.rpow_nonneg hmR0 _)
  have h6 : (m : ℝ) ^ (γ / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 + γ / 2) =
      (m : ℝ) ^ ((1 : ℝ) / 2 + γ) := by
    rw [← Real.rpow_add hmRpos]
    congr 1
    ring
  calc
    (instN153 γ m : ℝ) ^ (1 - instDelta153 γ / 6)
        ≤ (2 * (m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) := h1
    _ = 2 ^ (1 - instDelta153 γ / 6) *
        ((m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) := h2
    _ ≤ 2 * ((m : ℝ) ^ instExp153 γ) ^ (1 - instDelta153 γ / 6) :=
        mul_le_mul_of_nonneg_right h2pow
          (Real.rpow_nonneg (Real.rpow_nonneg hmR0 (instExp153 γ)) _)
    _ = 2 * (m : ℝ) ^ (instExp153 γ * (1 - instDelta153 γ / 6)) := by rw [h3]
    _ ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2 + γ / 2) :=
        mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ ≤ (m : ℝ) ^ (γ / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 + γ / 2) := h5
    _ = (m : ℝ) ^ ((1 : ℝ) / 2 + γ) := h6

/-- G4 (error indexing): `2^(−(instN γ m)^(δ/500)) → 0`. -/
theorem G4Error153 {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun m : Nat =>
      (2 : ℝ) ^ (-((instN153 γ m : ℝ) ^ (instDelta153 γ / 500))))
      atTop (nhds 0) := by
  have hδ500 : 0 < instDelta153 γ / 500 := by
    have hδ0 := instDelta153_pos hγ
    positivity
  have hnR : Tendsto (fun m : Nat => (instN153 γ m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (instN153_tendsto hγ)
  have hT : Tendsto (fun m : Nat =>
      (instN153 γ m : ℝ) ^ (instDelta153 γ / 500)) atTop atTop :=
    (tendsto_rpow_atTop hδ500).comp hnR
  have hbase : Tendsto (fun t : ℝ => ((2 : ℝ)⁻¹) ^ t) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
  exact (hbase.comp hT).congr' (Filter.Eventually.of_forall (fun m =>
    (Real.rpow_neg_eq_inv_rpow 2 ((instN153 γ m : ℝ) ^ (instDelta153 γ / 500))).symm))

/-! ## 3. Move 2 (IMPORT-OR-ABSENCE): unconditional instantiation of the engine -/

/-- DISCHARGED (MOVE 1 PACKAGING): all four named gaps G1–G4 are discharged
unconditionally for every `γ > 0`; `FrontierShapeInstantiation152 γ` is a
theorem of `closure(Γ)`, not an open hypothesis. -/
theorem frontierShapeInstantiation153 {γ : ℝ} (hγ : 0 < γ) :
    Mint152.FrontierShapeInstantiation152 γ := by
  obtain ⟨hnTend, hmC, hmfree⟩ := G2Parameter153 hγ
  refine ⟨instDelta153 γ, 1, instN153 γ, instDelta153_pos hγ,
    (instDelta153_half_lt_four γ).2, hnTend, hmC, hmfree,
    G3Degree153 hγ, G4Error153 hγ⟩

/-- The claimed "absence on this frame too" (to be REFUTED). -/
def FrontierShapeAbsence153 : Prop :=
  ∀ γ : ℝ, 0 < γ → ¬ Mint152.FrontierShapeInstantiation152 γ

/-- DISCHARGED (MOVE 2 REFUTATION): the instantiation exists unconditionally,
so no absence on this frame is forced; `FrontierShapeAbsence153` is REFUTED. -/
theorem not_frontierShapeAbsence153 : ¬ FrontierShapeAbsence153 := by
  intro h
  exact h 1 (by norm_num) (frontierShapeInstantiation153 (by norm_num))

/-- DISCHARGED: `CTWBinaryLiftedShape152` now delivers the whole-cube
`1hotSUM` pointwise `Õ(√m)` engine UNCONDITIONALLY (no residual conditions). -/
theorem oneHotSUMPointwiseTilde153 {γ : ℝ} (hγ : 0 < γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint152.ctwBinaryLift_to_1hotSUMPointwiseTilde152
    (frontierShapeInstantiation153 hγ) Mint152.ctwBinaryLiftedShape152

/-- DISCHARGED (ROOM QUESTION): the lifted CTW engine instantiates the
frontier-link THR→THR engine UNCONDITIONALLY inside `closure(Γ)`. -/
theorem ctwUnconditionalFrontierTransfer153 {ε γ : ℝ} (W0 : Nat)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) :
    Mint152.FrontierLinkRequirement152 ε W0 :=
  Mint152.ctwBinaryLift_conditionalFrontierTransfer152 W0 hε0 hε1 hγ0 hγ
    (frontierShapeInstantiation153 hγ0) Mint152.ctwBinaryLiftedShape152

/-- DISCHARGED: description price (uniform degree) vs action/list price
(`Rr`, `Aa`, seed-error) remain separated; the instantiation changes only the
pullback parameter `n`, and the previously booked Mint150/Mint151/Mint152
disagreements stand unchanged (never averaged). -/
theorem priceSeparationAndDisagreements153 :
    Mint152.CTWBinaryShapeMatches152 ∧
    Mint151.CTWShapeDisagrees151 ∧
    Mint150.ImportedFrontierAbsence150 ∧
    (∀ ε : ℝ, ε / 8 + ε / 4 + ε / 8 = ε / 2) :=
  ⟨Mint152.ctwBinaryShapeMatches152, Mint151.ctwShapeDisagrees151,
    Mint150.importedFrontierAbsence150, Mint150.panelFractionSum150⟩

/-- Verdict record for Mint153 (content-carrying). -/
theorem mint153_verdict :
    ClosureGamma153 ∧
    (∀ γ : ℝ, 0 < γ → Mint152.FrontierShapeInstantiation152 γ) ∧
    (∀ (m : Nat),
      (#(PartialAssignment.empty : PartialAssignment (Fin m)).free : ℝ) = (m : ℝ)) ∧
    ¬ FrontierShapeAbsence153 ∧
    (∀ {γ : ℝ}, 0 < γ →
      Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) ∧
    (∀ {ε γ : ℝ} (W0 : Nat), 0 < ε → ε < 1 → 0 < γ → γ < ε / 24 →
      Mint152.FrontierLinkRequirement152 ε W0) :=
  ⟨closureGamma153, fun γ hγ => frontierShapeInstantiation153 hγ,
    G1WholeCube153, not_frontierShapeAbsence153,
    fun {γ} hγ => oneHotSUMPointwiseTilde153 hγ,
    fun {ε γ} W0 hε0 hε1 hγ0 hγ =>
      ctwUnconditionalFrontierTransfer153 W0 hε0 hε1 hγ0 hγ⟩

#print axioms closureGamma153
#print axioms instN153_tendsto
#print axioms instN153_upper
#print axioms G1WholeCube153
#print axioms G2Parameter153
#print axioms G3Degree153
#print axioms G4Error153
#print axioms frontierShapeInstantiation153
#print axioms not_frontierShapeAbsence153
#print axioms oneHotSUMPointwiseTilde153
#print axioms ctwUnconditionalFrontierTransfer153
#print axioms priceSeparationAndDisagreements153
#print axioms mint153_verdict

end Mint153

end FrontierB3bMint
