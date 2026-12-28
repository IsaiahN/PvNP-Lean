/-
  Tier B (SETTLEMENT / GENERATIVE) mint, room frontierb3b_mint_145
  (convert Mint144's NEW atom `ToleranceInflationGap144` into a
  `Dfun89`-bounded gate at the inflation witness; the inference
  "inflation ⇒ degree > Dfun89 600 (1/8) for some j" is REFUTED on
  the witness coin, and the global canonical panel stays the single
  named absence in `closure(Γ)`):

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` =
  `ClosureGamma144` (declared and discharged in Mint144: Mint126
  canonical cover, Mint139 numeric width REFUTED, Mint140 AW15 import
  REFUTED, Mint141 seven-level `dfunBound141` fixed sliderule,
  Mint142/143 `CanonicalPanel143`/`CoinTransport143`, Mint144
  `ToleranceInflationGap144`, `not_halfWindowMonotonicityRefusal144`,
  `ExactHalfGateAbsence144` with kernel witness `(600,1/8)`).
  The universe is unclosed: every atom below is declared with this
  closure condition, and no absolute nonexistence outside `closure(Γ)`
  is claimed.  In particular the global `ExactHalfGateAbsence144`
  (all canonical coins simultaneously) is NOT claimed refuted here;
  only the witness coin `rWitness144` is settled.

  ROOM QUESTION.  Does Mint144's inflated `ε/2` window at
  `(n, ε) = (600, 1/8)` force a degree strictly greater than the FIXED
  `Dfun89 600 (1/8)` for some threshold `j`, or is there an in-budget
  `Dfun89`-bounded gate on it?  VERDICT: in-budget gate (YES), degree
  `≤ 135 ≤ Dfun89 600 (1/8)`; the dual-certificate obstruction
  `EpsilonWindowDegreeObstruction145` is therefore REFUTED at the
  witness coin.

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE, NEW ATOM `InflatedWindowInBudgetGate145`
  (DISCHARGED).  Mint144's witness coin `rWitness144` carries the
  constant-599 sample `sigmaWitness144`; hence `sampleWeight` is 0 on
  `x 599 = false` and 60 on `x 599 = true`.  Since
  `windowDev 600 (1/16)² = ln 16 / 60 ≤ 1/20` (from Mint139's
  `ln 2 ≤ 3/4`), `WindowGood112 600 x (1/16) rWitness144` forces
  `weight x ≤ 134` when `x 599 = false` and `weight x ≥ 466` when
  `x 599 = true` (both by squaring: `135²/600² > 1/20`).  Two
  unrestricted interpolation gates of width 135
  (`Mint88.interpUnrestricted88`, degree `< 135`) read `thrBit j` on
  `[0, 135)` and `[466, 601)` respectively; selecting between them by
  the degree-1 one-hot bit `(599, 1)` gives a gate of degree
  `≤ 135 ≤ Dfun89 600 (1/8)` for every threshold `j ≤ 600`.  So the
  inflation witness does NOT force a degree obstruction; it admits an
  in-budget gate.  The exact finite dual-certificate shape of a degree
  obstruction is isolated as `EpsilonWindowDegreeObstruction145`
  (finite `W ⊆ WindowGood`, `λ : W → ZMod 2`, `Σ λ_x·m(x) = 0` for
  every degree-`≤ D` monomial and `Σ λ_x·thrBit_j(x) = 1`), and
  `no_epsilonWindowDegreeObstruction_of_gate` refutes it generically
  whenever an in-budget gate exists; at the witness this is
  `not_epsilonWindowDegreeObstruction145`.  This is a genuine new
  atom: it uses the fixed sliderule, adds no `Dfun89` level, and is
  not a relabel of `CanonicalPanel143` (it is a single-coin
  construction at one numeral instance, not the uniform family over
  all canonical coins).

  NEW NAMED REFUSALS (REFUTED in-file):
  `InflationDegreeObstructionRefusal145` — the claim that Mint144's
  inflation witness forces some `j ≤ 600` with no `Dfun89 600 (1/8)`-
  bounded gate on its `ε/2` window; and
  `EpsilonWindowDegreeObstruction145` at the witness — the finite
  dual certificate that would witness such an obstruction.
  Both are refuted by the explicit degree-135 gate.  Fixed sliderule
  ([A]) untouched; fractional coverage `ε/8 + ε/4 + ε/8 = ε/2`
  remains a Monty-Hall search note only ([B]).

  (2) IMPORT-OR-ABSENCE: Mint140's AW15 import stays REFUTED
  (`importedPrefix145` holds; `FamiliesClause140` is not imported).
  No external frame with effect-terms characterisation + shadow test
  is admitted this loop.  The global absence `ExactHalfGateAbsence144`
  remains booked in `closure(Γ)` with a NARROWED residual: the
  Mint144 witness coin cannot be the source of a degree obstruction,
  so any such obstruction must come from a different coin or from
  uniform x-dependence across the whole canonical family.  The
  panel-reconciliation route is ROOM-SPENT and is not re-opened.
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint144
import FrontierB3bMint143
import FrontierB3bMint142
import FrontierB3bMint141
import FrontierB3bMint140
import FrontierB3bMint139
import FrontierB3bMint89

namespace FrontierB3bMint

open Filter Classical

namespace Mint145

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

/-- The last coordinate of `Fin 600`, i.e. the unique point of
Mint144's constant-599 sample. -/
def lastCoord145 : Fin 600 := ⟨599, by omega⟩

/-- DISCHARGED: Mint144's sample is constant at `lastCoord145`. -/
theorem sigmaWitness144_eq_last145 (i : Fin (Mint57.ceilDiv10 600)) :
    Mint144.sigmaWitness144 i = lastCoord145 := by
  apply Fin.ext
  rfl

/-! ## The declared closure `closure(Γ)` (rule [D], DISCHARGED) -/

/-- The searched closure, declared before the loop: Mint144's declared
and discharged closure plus its new atom and refuted monotone-transfer
route.  No claim is made outside this closure. -/
def ClosureGamma145 : Prop :=
  Mint144.ClosureGamma144 ∧
  Mint144.ToleranceInflationGap144 ∧
  (¬ Mint144.HalfWindowMonotonicityRefusal144)

/-- DISCHARGED: the declared closure holds by application, with no new
closure assumption. -/
theorem closureGamma145 : ClosureGamma145 :=
  ⟨Mint144.closureGamma144,
   Mint144.toleranceInflationGap144,
   Mint144.not_halfWindowMonotonicityRefusal144⟩

/-! ## Elementary arithmetic at the Mint144 witness `(600, 1/8)` -/

/-- DISCHARGED: `ceilDiv10 600 = 60` (carried from Mint144). -/
theorem ceilDiv10_600_145 : Mint57.ceilDiv10 600 = 60 :=
  Mint144.ceilDiv10_600_144

/-- DISCHARGED: `ln 16 ≤ 3`, from `ln 2 ≤ 3/4` (Mint139). -/
theorem log_sixteen_le_three145 : Real.log 16 ≤ 3 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
  nlinarith only [Mint139.log_two_le_threequarters]

/-- DISCHARGED: `windowDev 600 (1/16)² ≤ 1/20`. -/
theorem windowDev_sq_le_one_twentieth145 :
    (Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ^ 2 ≤ 1 / 20 := by
  rw [Mint144.windowDev_sq144 600 ((1 / 8 : ℝ) / 2) (by norm_num)
      (by norm_num) (by norm_num),
    show 1 / ((1 / 8 : ℝ) / 2) = 16 by norm_num]
  nlinarith only [log_sixteen_le_three145]

/-- DISCHARGED: the constant-599 sample of Mint144's witness coin
weights `x 599` exactly 60 times. -/
theorem sampleWeight_sigmaWitness145 (x : Fin 600 → Bool) :
    Mint46.sampleWeight x Mint144.sigmaWitness144 =
      if x lastCoord145 then 60 else 0 := by
  unfold Mint46.sampleWeight
  calc
    (∑ i : Fin (Mint57.ceilDiv10 600),
        (if x (Mint144.sigmaWitness144 i) then 1 else 0))
        = ∑ _i : Fin (Mint57.ceilDiv10 600),
            (if x lastCoord145 then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [sigmaWitness144_eq_last145 i]
    _ = (Finset.univ : Finset (Fin (Mint57.ceilDiv10 600))).card •
          (if x lastCoord145 then 1 else 0) := by
            rw [Finset.sum_const]
    _ = if x lastCoord145 then 60 else 0 := by
          rw [Finset.card_univ, Fintype.card_fin, ceilDiv10_600_145]
          by_cases h : x lastCoord145 = true
          · simp [h]
          · have hf : x lastCoord145 = false := by
              cases hx : x lastCoord145 <;> simp_all
            simp [hf]

/-- DISCHARGED: at the inflated tolerance `ε/2 = 1/16`, every
window-good input for Mint144's witness coin has weight `≤ 134` on
the `x 599 = false` branch and weight `≥ 466` on the `x 599 = true`
branch.  Both bounds come from `135²/600² > 1/20 ≥ dev²`. -/
theorem windowGood_witness_bounds145 (x : Fin 600 → Bool)
    (hgood : Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) Mint144.rWitness144) :
    (x lastCoord145 = false → Mint43.weight x ≤ 134) ∧
    (x lastCoord145 = true → 466 ≤ Mint43.weight x) := by
  have hσ := Mint144.sigmaWitness144_spec
  have hc := ceilDiv10_600_145
  have hdevsq := windowDev_sq_le_one_twentieth145
  have hdev_nonneg : 0 ≤ Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := by
    unfold Mint65.windowDev
    positivity
  have hwle600 : (Mint43.weight x : ℝ) ≤ 600 := by
    exact Nat.cast_le.mpr (Mint78.weight_le78 x)
  constructor
  · intro h599
    have hsw0 : Mint46.sampleWeight x Mint144.sigmaWitness144 = 0 := by
      rw [sampleWeight_sigmaWitness145, h599]
      norm_num
    have hsamp : ¬ Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) ≤
        (Mint43.weight x : ℝ) / 600 := by
      intro hbad
      apply hgood.1
      rw [hσ, Mint144.sampleBad_iff_windowDev_ge144, hsw0, hc]
      simp only [Nat.cast_zero, zero_div, sub_zero]
      exact hbad
    have hlt : (Mint43.weight x : ℝ) / 600 <
        Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := not_le.mp hsamp
    have hw_nonneg : 0 ≤ (Mint43.weight x : ℝ) / 600 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    by_contra hnot
    have hw135 : 135 ≤ Mint43.weight x := by omega
    have hw135R : (135 : ℝ) ≤ (Mint43.weight x : ℝ) := Nat.cast_le.mpr hw135
    have h135_nonneg : (0 : ℝ) ≤ (135 : ℝ) / 600 := by norm_num
    have hsqge : ((135 : ℝ) / 600) ^ 2 ≤
        ((Mint43.weight x : ℝ) / 600) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg h135_nonneg, abs_of_nonneg hw_nonneg]
      exact div_le_div_of_nonneg_right hw135R (by norm_num)
    have hsqdev : ((Mint43.weight x : ℝ) / 600) ^ 2 <
        (Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg hw_nonneg, abs_of_nonneg hdev_nonneg]
      exact hlt
    nlinarith only [hdevsq, hsqge, hsqdev]
  · intro h599
    have hsw60 : Mint46.sampleWeight x Mint144.sigmaWitness144 = 60 := by
      rw [sampleWeight_sigmaWitness145, h599]
      norm_num
    have hupper := hgood.2
    unfold Mint112.UpperBad112 at hupper
    rw [hσ, hsw60, hc] at hupper
    have hdiv60 : ((60 : Nat) : ℝ) / ((60 : Nat) : ℝ) = 1 := by norm_num
    rw [hdiv60] at hupper
    have hgt : (1 : ℝ) < (Mint43.weight x : ℝ) / 600 +
        Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := not_le.mp hupper
    have hlt : ((600 : ℝ) - (Mint43.weight x : ℝ)) / 600 <
        Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := by
      have hrewrite : ((600 : ℝ) - (Mint43.weight x : ℝ)) / 600 =
          1 - (Mint43.weight x : ℝ) / 600 := by ring
      rw [hrewrite]
      linarith only [hgt]
    have hdiff_nonneg : 0 ≤ ((600 : ℝ) - (Mint43.weight x : ℝ)) / 600 :=
      div_nonneg (sub_nonneg.mpr hwle600) (by norm_num)
    have h135_nonneg : (0 : ℝ) ≤ (135 : ℝ) / 600 := by norm_num
    by_contra hnot
    have hw465 : Mint43.weight x ≤ 465 := by omega
    have hw465R : (Mint43.weight x : ℝ) ≤ 465 := Nat.cast_le.mpr hw465
    have h135le : (135 : ℝ) / 600 ≤
        ((600 : ℝ) - (Mint43.weight x : ℝ)) / 600 := by
      linarith only [hw465R]
    have hsqge : ((135 : ℝ) / 600) ^ 2 ≤
        (((600 : ℝ) - (Mint43.weight x : ℝ)) / 600) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg h135_nonneg, abs_of_nonneg hdiff_nonneg]
      exact h135le
    have hsqdev : (((600 : ℝ) - (Mint43.weight x : ℝ)) / 600) ^ 2 <
        (Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ^ 2 := by
      rw [sq_lt_sq, abs_of_nonneg hdiff_nonneg, abs_of_nonneg hdev_nonneg]
      exact hlt
    nlinarith only [hdevsq, hsqge, hsqdev]

/-! ## The fixed `Dfun89` sliderule at `(600, 1/8)` -/

/-- DISCHARGED (fixed sliderule, [A]): `Dfun89 600 (1/8) ≤ 329`,
from `ln 2 ≤ 3/4` and `ln 8 ≤ 9/4` (Mint139).  No 8th level and no
re-widening of the sliderule: two steps of the existing recursion. -/
theorem dfunBound_600_eighth_145 : Mint89.Dfun89 600 (1 / 8 : ℝ) ≤ 329 := by
  rw [Mint89.Dfun89_eq_ge 600 (1 / 8) (by norm_num)]
  rw [show 600 / 10 = 60 by norm_num,
    show 1 / (1 / 8 : ℝ) = 8 by norm_num]
  rw [Mint89.Dfun89_eq_ge 60 ((1 / 8 : ℝ) / 4) (by norm_num)]
  rw [show 60 / 10 = 6 by norm_num,
    show 1 / ((1 / 8 : ℝ) / 4) = 32 by norm_num]
  rw [Mint89.Dfun89_eq_lt 6 (((1 / 8 : ℝ) / 4) / 4) (by norm_num)]
  have hlog32 : Real.log 32 ≤ 15 / 4 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
    nlinarith only [Mint139.log_two_le_threequarters]
  have hc45 : Nat.ceil (Real.sqrt (((60 : Nat) : ℝ) * (Real.log 32 + 30))) ≤ 45 := by
    apply Nat.ceil_le.mpr
    refine (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 45)).mpr ?_
    norm_num
    nlinarith only [hlog32]
  have hc140 : Nat.ceil (Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30))) ≤ 140 := by
    apply Nat.ceil_le.mpr
    refine (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 140)).mpr ?_
    norm_num
    nlinarith only [Mint139.log_eight_le]
  omega

/-- DISCHARGED (fixed sliderule): `135 ≤ Dfun89 600 (1/8)`, from the
seven-level lower bound `dfunBound141` (Mint141) and its `√`-budget
component (`134² = 17956 < 18000 ≤ 600·(ln 8 + 30)`). -/
theorem dfunLower_600_eighth_145 : 135 ≤ Mint89.Dfun89 600 (1 / 8 : ℝ) := by
  have hsqrt_gt : (134 : ℝ) <
      Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30)) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hlog : 0 < Real.log 8 := Real.log_pos (by norm_num)
    norm_num
    nlinarith only [hlog]
  have hceil_ge : Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30)) ≤
      ((Nat.ceil (Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30))) : Nat) : ℝ) :=
    Nat.le_ceil _
  have hcast : (134 : ℝ) <
      ((Nat.ceil (Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30))) : Nat) : ℝ) :=
    lt_of_lt_of_le hsqrt_gt hceil_ge
  have hnat : 134 <
      Nat.ceil (Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30))) := by
    exact_mod_cast hcast
  have h135 : 135 ≤
      Nat.ceil (Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30))) := by
    omega
  have hge_sqrt :
      Nat.ceil (Real.sqrt (((600 : Nat) : ℝ) * (Real.log 8 + 30))) ≤
        Mint141.dfunBound141 600 (1 / 8 : ℝ) := by
    simpa [show 1 / (1 / 8 : ℝ) = 8 by norm_num] using
      Mint141.dfunBound141_ge_sqrt 600 (1 / 8 : ℝ)
  have h2 : Mint141.dfunBound141 600 (1 / 8 : ℝ) ≤
      Mint89.Dfun89 600 (1 / 8 : ℝ) :=
    Mint141.dfunLower141 600 (1 / 8) (by norm_num)
  exact le_trans h135 (le_trans hge_sqrt h2)

/-! ## NEW ATOM: an in-budget gate on the inflated witness window -/

/-- THE NEW ATOM `InflatedWindowInBudgetGate145`: at the Mint144
inflation witness `(600, 1/8, rWitness144)`, the inflated `ε/2 = 1/16`
window admits a single `Dfun89 600 (1/8)`-bounded gate for every
threshold `j ≤ 600` (degree `≤ 135`).  Not a relabel of
`CanonicalPanel143` (single coin at one numeral instance, not the
uniform family over all canonical coins) and no `Dfun89` level added. -/
def InflatedWindowInBudgetGate145 : Prop :=
  ∀ (j : Nat), j ≤ 600 →
    ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) Mint144.rWitness144 →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the new atom holds.  Two Mint88 interpolation gates of
width 135 cover the two weight branches `≤ 134` and `≥ 466` forced by
`windowGood_witness_bounds145`, selected by the degree-1 one-hot bit
at coordinate `599`; the resulting degree is `≤ 135 ≤
Dfun89 600 (1/8)`. -/
theorem inflatedWindowInBudgetGate145 : InflatedWindowInBudgetGate145 := by
  intro j hj
  obtain ⟨g0, hg0deg, hg0val⟩ :=
    Mint88.interpUnrestricted88 (n := 600) (r := 135) (k := 0) (by norm_num)
      (fun i : Fin 135 => (if j ≤ i.val then (1 : ZMod 2) else 0))
  obtain ⟨g1, hg1deg, hg1val⟩ :=
    Mint88.interpUnrestricted88 (n := 600) (r := 135) (k := 466) (by norm_num)
      (fun i : Fin 135 => (if j ≤ 466 + i.val then (1 : ZMod 2) else 0))
  let B : PolyF2Gate (Fin 600 × Fin 2) :=
    Mint27.gateVar (lastCoord145, 1)
  let P : PolyF2Gate (Fin 600 × Fin 2) :=
    Mint27.gateAdd g0 (Mint27.gateMul B (Mint27.gateAdd g0 g1))
  refine ⟨P, ?_, ?_⟩
  · have hg0 : g0.DegreeBound 134 := fun s hs => by have := hg0deg s hs; omega
    have hg1 : g1.DegreeBound 134 := fun s hs => by have := hg1deg s hs; omega
    have hsum : (Mint27.gateAdd g0 g1).DegreeBound 134 := by
      have h := Mint27.deg_gateAdd hg0 hg1
      simpa using h
    have hB : B.DegreeBound 1 := Mint27.deg_gateVar _ (by norm_num)
    have hmul : (Mint27.gateMul B (Mint27.gateAdd g0 g1)).DegreeBound 135 := by
      have h := Mint27.deg_gateMul hB hsum
      simpa using h
    have hP : P.DegreeBound 135 := by
      have h := Mint27.deg_gateAdd hg0 hmul
      simpa [max_eq_right (by norm_num : 134 ≤ 135)] using h
    intro s hs
    exact (hP s hs).trans dfunLower_600_eighth_145
  · intro x hgood
    have hbnd := windowGood_witness_bounds145 x hgood
    have hBval : B.eval (oneHotVec x) =
        (if x lastCoord145 then (1 : ZMod 2) else 0) := by
      rw [show B = Mint27.gateVar (lastCoord145, 1) by rfl,
        Mint27.eval_gateVar, oneHotVec_snd_one]
    have hPval : P.eval (oneHotVec x) =
        g0.eval (oneHotVec x) + B.eval (oneHotVec x) *
          (g0.eval (oneHotVec x) + g1.eval (oneHotVec x)) := by
      simp [P, Mint27.eval_gateAdd, Mint27.eval_gateMul]
    by_cases h599 : x lastCoord145 = true
    · have hb1 : B.eval (oneHotVec x) = 1 := by
        rw [hBval]
        simp [h599]
      have hwge : 466 ≤ Mint43.weight x := hbnd.2 h599
      have hwle : Mint43.weight x ≤ 600 := Mint78.weight_le78 x
      let i : Fin 135 := ⟨Mint43.weight x - 466, by omega⟩
      have hwi : Mint43.weight x = 466 + i.val := by
        dsimp [i]
        omega
      have hg1v := hg1val x i hwi
      have hP1 : P.eval (oneHotVec x) = g1.eval (oneHotVec x) := by
        rw [hPval, hb1]
        calc
          g0.eval (oneHotVec x) + 1 *
              (g0.eval (oneHotVec x) + g1.eval (oneHotVec x))
              = (g0.eval (oneHotVec x) + g0.eval (oneHotVec x)) +
                  g1.eval (oneHotVec x) := by ring
          _ = g1.eval (oneHotVec x) := by
            rw [CharTwo.add_self_eq_zero, zero_add]
      rw [hP1, hg1v]
      unfold Mint43.thrBit
      rw [hwi]
    · have h599f : x lastCoord145 = false := by
        cases hx : x lastCoord145 <;> simp_all
      have hb0 : B.eval (oneHotVec x) = 0 := by
        rw [hBval]
        simp [h599f]
      have hwle : Mint43.weight x ≤ 134 := hbnd.1 h599f
      let i : Fin 135 := ⟨Mint43.weight x, by omega⟩
      have hwi : Mint43.weight x = 0 + i.val := by
        dsimp [i]
        omega
      have hg0v := hg0val x i hwi
      have hP0 : P.eval (oneHotVec x) = g0.eval (oneHotVec x) := by
        rw [hPval, hb0]
        simp
      rw [hP0, hg0v]
      unfold Mint43.thrBit
      simp [hwi]

/-! ## The exact finite dual-certificate obstruction shape (named field) -/

/-- `EpsilonWindowDegreeObstruction145` — the exact finite
dual-certificate shape of a degree obstruction at tolerance `ε` and
degree cap `D`: a finite set `W` of window-good inputs and a functional
`lam : W → ZMod 2` annihilating every degree-`≤ D` monomial (in one-hot
form) while evaluating `thrBit j` to `1`.  Any such certificate proves
that no degree-`≤ D` one-hot polynomial can read `thrBit j` on `W`. -/
def EpsilonWindowDegreeObstruction145 (n D j : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) : Prop :=
  ∃ (W : Finset (Fin n → Bool)),
    (∀ x ∈ W, Mint112.WindowGood112 n x ε r) ∧
    ∃ (lam : (Fin n → Bool) → ZMod 2),
      (∀ s : Finset (Fin n × Fin 2), s.card ≤ D →
        ∑ x ∈ W, lam x * (∏ i ∈ s, oneHotVec x i) = 0) ∧
      (∑ x ∈ W, lam x * Mint43.thrBit j x = 1)

/-- DISCHARGED (generic dual refutation): an in-budget gate reading
`thrBit j` on the whole window rules out every finite dual certificate
of `EpsilonWindowDegreeObstruction145`.  Kernel-cheap: finite-sum
reindexing only, no expansion of `Fin n`. -/
theorem no_epsilonWindowDegreeObstruction_of_gate {n D j : Nat} {ε : ℝ}
    {r : Fin (Mint111.RrCanon n)}
    (P : PolyF2Gate (Fin n × Fin 2)) (hdeg : P.DegreeBound D)
    (hread : ∀ x : Fin n → Bool, Mint112.WindowGood112 n x ε r →
      P.eval (oneHotVec x) = Mint43.thrBit j x) :
    ¬ EpsilonWindowDegreeObstruction145 n D j ε r := by
  rintro ⟨W, hW, lam, hlam, hsum⟩
  have hzero : (∑ x ∈ W, lam x * Mint43.thrBit j x) = 0 := by
    calc
      ∑ x ∈ W, lam x * Mint43.thrBit j x
          = ∑ x ∈ W, lam x * P.eval (oneHotVec x) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hread x (hW x hx)]
      _ = ∑ x ∈ W, ∑ s ∈ P.mons, lam x * (∏ i ∈ s, oneHotVec x i) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [PolyF2Gate.eval, Finset.mul_sum]
      _ = ∑ s ∈ P.mons, ∑ x ∈ W, lam x * (∏ i ∈ s, oneHotVec x i) := by
              rw [Finset.sum_comm]
      _ = 0 := by
              apply Finset.sum_eq_zero
              intro s hs
              exact hlam s (hdeg s hs)
  rw [hzero] at hsum
  exact zero_ne_one hsum

/-! ## NEW NAMED REFUSALS: the inflation-obstruction inferences are REFUTED -/

/-- NAMED REFUSAL `InflationDegreeObstructionRefusal145`: the claim
that Mint144's inflated `ε/2` window at `(600, 1/8, rWitness144)`
forces some threshold `j ≤ 600` with NO `Dfun89 600 (1/8)`-bounded
gate reading `thrBit j`. -/
def InflationDegreeObstructionRefusal145 : Prop :=
  ∃ (j : Nat), j ≤ 600 ∧
    ¬ ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) Mint144.rWitness144 →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (REFUTATION, NEW in this mint): the inflation witness
does not force a degree above the fixed `Dfun89 600 (1/8)` cap; the
degree-135 gate above settles every threshold on that coin.  Hence any
degree obstruction for `CanonicalPanel143` must come from a different
canonical coin or from uniform x-dependence across the whole family. -/
theorem not_inflationDegreeObstruction145 :
    ¬ InflationDegreeObstructionRefusal145 := by
  rintro ⟨j, hj, hno⟩
  exact hno (inflatedWindowInBudgetGate145 j hj)

/-- DISCHARGED (REFUTATION, NEW in this mint): at the inflation witness
there is no finite dual certificate of a degree obstruction at the
fixed `Dfun89 600 (1/8)` cap, for any threshold `j ≤ 600`. -/
theorem not_epsilonWindowDegreeObstruction145 (j : Nat) (hj : j ≤ 600) :
    ¬ EpsilonWindowDegreeObstruction145 600 (Mint89.Dfun89 600 (1 / 8)) j
        ((1 / 8 : ℝ) / 2) Mint144.rWitness144 := by
  obtain ⟨P, hdeg, hread⟩ := inflatedWindowInBudgetGate145 j hj
  exact no_epsilonWindowDegreeObstruction_of_gate P hdeg hread

/-! ## Move 2: IMPORT-OR-ABSENCE (Mint140 ledger stands, no new frame) -/

/-- DISCHARGED: the Mint140 import prefix still holds unconditionally;
the AW15 import itself remains REFUTED (no ∀ᶠ families clause).
No external frame with effect-terms characterisation + shadow test is
admitted in this loop. -/
theorem importedPrefix145 : Mint140.ImportedPrefix140 :=
  Mint140.importedPrefix140

/-- NAMED ABSENCE carried (NOT discharged, NOT refuted): the global
exact `ε/2` per-canonical-coin gate `ExactHalfGateAbsence144`
(= `CanonicalPanel143`), relative to `closure(Γ)` only.  Mint145
narrows its residual: the Mint144 witness coin is now a discharged
in-budget case, not a candidate obstruction. -/
def GlobalPanelAbsence145 : Prop :=
  Mint144.ExactHalfGateAbsence144

/-- DISCHARGED: the carried absence is Mint144's. -/
theorem globalPanelAbsence145_iff :
    GlobalPanelAbsence145 ↔ Mint144.ExactHalfGateAbsence144 :=
  Iff.rfl

/-- DISCHARGED: the carried absence still wires Mint140's import-ledger
families clause. -/
theorem familiesClause145_of_absence (h : GlobalPanelAbsence145) :
    Mint140.FamiliesClause140 :=
  Mint144.familiesClause144_of_absence h

/-! ## Fixed sliderule, carried refutations, and composition (DISCHARGED) -/

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound (Mint141/144). -/
theorem dfunLower145 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint144.dfunLower144 n ε hn

/-- DISCHARGED: canonical cover (Mint126/143/144), bad `≤ ε/4`. -/
theorem canonCover145 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint144.canonCover144 n hn x ε hε0 hε4

/-- DISCHARGED (Mint143 tolerance bookkeeping): `ε − ε/2 = ε/2`. -/
theorem tolGap145 (ε : ℝ) : ε - ε / 2 = ε / 2 :=
  Mint144.tolGap144 ε

/-- DISCHARGED (Monty-Hall search note only, [B]): the panel's
fractional bad bounds sum to `ε/2`; NOT a proof obligation. -/
theorem panelFractionSum145 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint144.panelFractionSum144 ε

/-- DISCHARGED (fixed sliderule): the seven-level budget regime closes
the per-coin gate wherever `n ≤ dfunBound141 n ε`. -/
theorem perCoinGate145_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint141.dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint144.perCoinGate144_of_budget n hn ε hD

/-- DISCHARGED (Mint116 by application): the catalog-route per-coin
selector is FALSE. -/
theorem not_perCoinSelector145 : ¬ Mint126.PerCoinSelector126 :=
  Mint144.not_perCoinSelector144

/-- DISCHARGED (Mint123 by application): the full-range route
overshoots the `Dfun89` budget in general. -/
theorem not_fullRange145 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint144.not_fullRange144

/-- DISCHARGED (Mint139 by application): numeric width REFUTED at
`(10, 1/8)`. -/
theorem not_windowWidth145 : ¬ Mint113.WindowWidth113 :=
  Mint144.not_windowWidth144

/-- DISCHARGED (Mint144 by application): exact squared inflation
`10·ln2/n`, strict anti-monotone inclusion, and `(600,1/8)` witness. -/
theorem toleranceInflationGap145 : Mint144.ToleranceInflationGap144 :=
  Mint144.toleranceInflationGap144

/-- DISCHARGED (Mint144 by application): monotone transfer REFUTED. -/
theorem not_halfWindowMonotonicity145 :
    ¬ Mint144.HalfWindowMonotonicityRefusal144 :=
  Mint144.not_halfWindowMonotonicityRefusal144

/-! ## Verdict record -/

/-- Verdict record for Mint145 (content-carrying): the declared closure
holds (`closureGamma145`); the NEW ATOM
`InflatedWindowInBudgetGate145` is discharged (degree `≤ 135 ≤
Dfun89 600 (1/8)` on Mint144's inflated `ε/2` window for the witness
coin `rWitness144` and every `j ≤ 600`); both the obstruction
`InflationDegreeObstructionRefusal145` and its exact finite
dual-certificate form `EpsilonWindowDegreeObstruction145` at the
witness are REFUTED; the fixed sliderule bounds
`135 ≤ Dfun89 600 (1/8) ≤ 329` hold; Mint140's import ledger
prefix and all carried refutations stand; the global absence
`ExactHalfGateAbsence144` remains booked with a narrowed residual. -/
theorem mint145_verdict :
    ClosureGamma145 ∧
    InflatedWindowInBudgetGate145 ∧
    (¬ InflationDegreeObstructionRefusal145) ∧
    (∀ j : Nat, j ≤ 600 →
      ¬ EpsilonWindowDegreeObstruction145 600 (Mint89.Dfun89 600 (1 / 8)) j
          ((1 / 8 : ℝ) / 2) Mint144.rWitness144) ∧
    135 ≤ Mint89.Dfun89 600 (1 / 8 : ℝ) ∧
    Mint89.Dfun89 600 (1 / 8 : ℝ) ≤ 329 ∧
    Mint140.ImportedPrefix140 ∧
    (GlobalPanelAbsence145 → Mint140.FamiliesClause140) ∧
    (∀ (ε : ℝ), ε - ε / 2 = ε / 2) ∧
    (¬ Mint144.HalfWindowMonotonicityRefusal144) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) :=
  ⟨closureGamma145,
   inflatedWindowInBudgetGate145,
   not_inflationDegreeObstruction145,
   not_epsilonWindowDegreeObstruction145,
   dfunLower_600_eighth_145,
   dfunBound_600_eighth_145,
   importedPrefix145,
   familiesClause145_of_absence,
   tolGap145,
   not_halfWindowMonotonicity145,
   not_perCoinSelector145,
   not_fullRange145,
   not_windowWidth145⟩

#print axioms closureGamma145
#print axioms sigmaWitness144_eq_last145
#print axioms ceilDiv10_600_145
#print axioms log_sixteen_le_three145
#print axioms windowDev_sq_le_one_twentieth145
#print axioms sampleWeight_sigmaWitness145
#print axioms windowGood_witness_bounds145
#print axioms dfunBound_600_eighth_145
#print axioms dfunLower_600_eighth_145
#print axioms inflatedWindowInBudgetGate145
#print axioms no_epsilonWindowDegreeObstruction_of_gate
#print axioms not_inflationDegreeObstruction145
#print axioms not_epsilonWindowDegreeObstruction145
#print axioms importedPrefix145
#print axioms globalPanelAbsence145_iff
#print axioms familiesClause145_of_absence
#print axioms dfunLower145
#print axioms canonCover145
#print axioms tolGap145
#print axioms panelFractionSum145
#print axioms perCoinGate145_of_budget
#print axioms not_perCoinSelector145
#print axioms not_fullRange145
#print axioms not_windowWidth145
#print axioms toleranceInflationGap145
#print axioms not_halfWindowMonotonicity145
#print axioms mint145_verdict

end Mint145

end FrontierB3bMint
