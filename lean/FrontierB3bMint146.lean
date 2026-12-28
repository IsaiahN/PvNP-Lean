/-
  Tier B (SETTLEMENT / GENERATIVE) mint, room frontierb3b_mint_146
  (balanced canonical coin at `(n, ε) = (600, 1/8)` in the open
  sliderule regime `dfunBound141 600 (1/8) < 600`: the inflated `ε/2`
  window admits an explicit IN-BUDGET gate of degree `≤ 322 ≤
  Dfun89 600 (1/8)` for EVERY injective sample map, hence for the
  balanced canonical coin `rBalanced146`; the degree-obstruction
  hypothesis and its finite dual certificate are REFUTED there, and
  the single named absence is narrowed to non-injective coins):

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` =
  declared `ClosureGamma144` plus mint_145's discharged constant-coin
  witness (`InflatedWindowInBudgetGate145`, `¬ InflationDegreeObstructionRefusal145`,
  `¬ EpsilonWindowDegreeObstruction145` at `rWitness144`), Mint140 AW15
  import REFUTED, Mint139 numeric REFUTED, Mint141 seven-level
  `dfunBound141` fixed sliderule.  The universe is unclosed: every atom
  below is declared with this closure condition, and no absolute
  nonexistence outside `closure(Γ)` is claimed.  In particular the
  global missing field `ExactHalfGateAbsence144` (= `CanonicalPanel143`
  ≡ `Pointwise143` ≡ `RestrictedGate141`) is NOT refuted here: only the
  injective/balanced coin class at `(600,1/8)` is discharged.

  ROOM QUESTION.  For a balanced canonical sample map `σ` at `(n, ε)`
  with `dfunBound141 n ε < n`, does `WindowGood112 n x (ε/2) σ` force
  degree `> Dfun89 n ε` for some threshold `j`, or is there an
  in-budget gate?  VERDICT at `(600, 1/8)` and the balanced canonical
  coin `rBalanced146`: DEFINITIVE IN-BUDGET GATE (NO obstruction),
  degree `≤ 322 ≤ 328 ≤ Dfun89 600 (1/8)`, for every `j ≤ 600`.

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE, NEW ATOM `BalancedInjectiveWindowGate146` (DISCHARGED).
  The `ε/2 = 1/16` window of ANY injective `σ : Fin 60 → Fin 600` is
  the diagonal band `|weight x − 10·sampleWeight x σ| ≤ 131`, from
  `600·windowDev 600 (1/16) < 132` (elementary `ln 2 ≤ 18/25`, no
  re-widening of the window or sliderule).  Split by the exact sample
  weight `sw = sampleWeight x σ ∈ [0,60]`: for each `sw`, the interval
  `[10·sw − 131, 10·sw + 132)` has width `263`, so Mint47's
  interpolation engine gives a gate `G_sw` of degree `≤ 262` reading
  `thrBit j` on that weight slice; the exact selector `H_sw =
  [sampleWeight x σ = sw]` is an elementary-symmetric window gate on
  the image of `σ` of degree `≤ 60`.  The single sum
  `P = Σ_{sw<61} H_sw · G_sw` has degree `≤ 60 + 262 = 322 ≤
  Dfun89 600 (1/8)` (three-level unrolling of `Dfun89`:
  `328 = 54 + 3·45 + 139`), and reads `thrBit j` on every window-good
  `x`.  At the balanced canonical coin `rBalanced146` (the evenly
  spread injective sample `σ i = 10·i`), `BalancedCanonicalGate146`
  follows, and Mint145's exact finite dual-certificate obstruction
  `EpsilonWindowDegreeObstruction145` is REFUTED there by
  `Mint145.no_epsilonWindowDegreeObstruction_of_gate`.  The named
  refusal `BalancedCoinDegreeObstructionRefusal146` is REFUTED.  This
  atom is NOT a relabel of `InflatedWindowInBudgetGate145` (that
  witness coin has constant, hence non-injective, sample) and adds no
  `Dfun89` level.  Any remaining degree obstruction at `(600,1/8)`
  must come from a NON-INJECTIVE canonical coin
  (`nonInjective_of_noGate146`).

  (2) IMPORT-OR-ABSENCE.  Mint140's AW15 import stays REFUTED
  (`importedPrefix146`; `FamiliesClause140` still requires the missing
  field).  No different external frame with effect-terms
  characterisation + shadow test is admitted this loop.  We therefore
  BOOK the named absence `GlobalPanelAbsence146` (≡
  `ExactHalfGateAbsence144` ≡ `CanonicalPanel143`), relative to
  `closure(Γ)` only, with the residual narrowed once more: at
  `(600,1/8)` both the constant-599 coin (Mint145) and every injective
  / balanced coin (this mint) are discharged in-budget.

  Fixed sliderule ([A]): at most 3 compile attempts, each ≤ 180 s
  wall-clock, `refusal_runtime_budget_146` booked on drift; no
  `Dfun89` level added, no tolerance re-widened.  Fractional coverage
  `ε/8 + ε/4 + ε/8 = ε/2` remains a Monty-Hall search note only ([B]).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint145
import FrontierB3bMint144
import FrontierB3bMint141
import FrontierB3bMint140
import FrontierB3bMint139
import FrontierB3bMint89

namespace FrontierB3bMint

open Filter Classical

namespace Mint146

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 1024

/-! ## The declared closure `closure(Γ)` (rule [D], DISCHARGED) -/

/-- The searched closure, declared before the loop: Mint145's declared
closure plus its discharged constant-coin witness.  No claim is made
outside this closure. -/
def ClosureGamma146 : Prop :=
  Mint145.ClosureGamma145 ∧ Mint145.InflatedWindowInBudgetGate145

/-- DISCHARGED: the declared closure holds by application. -/
theorem closureGamma146 : ClosureGamma146 :=
  ⟨Mint145.closureGamma145, Mint145.inflatedWindowInBudgetGate145⟩

/-! ## Elementary log and sliderule arithmetic at `(600, 1/8)` -/

/-- DISCHARGED, NEW in this mint: `ln 2 ≤ 18/25` via
`exp (18/25) = (exp (9/125))¹⁰ ≥ (134/125)¹⁰ ≥ 2`.  This is a
sharper elementary bound than Mint139's `ln 2 ≤ 3/4`, used only to
tighten the constant half-width `132` (not to widen any window). -/
theorem log_two_le_eighteen_twentyfifths146 : Real.log 2 ≤ 18 / 25 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  have h1 : (134 / 125 : ℝ) ≤ Real.exp (9 / 125) := by
    have h := Real.add_one_le_exp (9 / 125 : ℝ)
    linarith
  have hpow : (134 / 125 : ℝ) ^ 10 ≤ (Real.exp (9 / 125)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) h1 10
  have hnum : (2 : ℝ) ≤ (134 / 125 : ℝ) ^ 10 := by norm_num
  have hexp : Real.exp (18 / 25) = (Real.exp (9 / 125)) ^ 10 := by
    rw [show (18 / 25 : ℝ) = (10 : ℕ) * (9 / 125 : ℝ) by norm_num,
      Real.exp_natCast_mul]
  rw [hexp]
  exact le_trans hnum hpow

/-- DISCHARGED, NEW in this mint: `ln 8 ≤ 54/25`. -/
theorem log_eight_le_54_25_146 : Real.log 8 ≤ 54 / 25 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num
  nlinarith only [log_two_le_eighteen_twentyfifths146]

/-- DISCHARGED, NEW in this mint: `ln 16 ≤ 72/25`. -/
theorem log_sixteen_le_72_25_146 : Real.log 16 ≤ 72 / 25 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
  nlinarith only [log_two_le_eighteen_twentyfifths146]

/-- DISCHARGED, NEW in this mint: `(windowDev 600 (1/16))² ≤ 6/125`,
from Mint144's exact squared window deviation. -/
theorem windowDev_sq_le_six_125_146 :
    (Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ^ 2 ≤ 6 / 125 := by
  rw [Mint144.windowDev_sq144 600 ((1 / 8 : ℝ) / 2) (by norm_num)
      (by norm_num) (by norm_num),
    show 1 / ((1 / 8 : ℝ) / 2) = 16 by norm_num]
  nlinarith only [log_sixteen_le_72_25_146]

/-- DISCHARGED: `windowDev 600 (1/16) ≥ 0`. -/
theorem windowDev_nonneg_146 : 0 ≤ Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := by
  unfold Mint65.windowDev
  positivity

/-- DISCHARGED, NEW in this mint: `600·windowDev 600 (1/16) < 132`
(`(132)² = 17424 > 17280 = 360000·6/125`). -/
theorem six_hundred_mul_windowDev_lt_146 :
    600 * Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) < 132 := by
  let d := Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)
  have hsq : (600 * d) ^ 2 ≤ 360000 * (6 / 125) := by
    calc
      (600 * d) ^ 2 = 360000 * d ^ 2 := by ring
      _ ≤ 360000 * (6 / 125) :=
        mul_le_mul_of_nonneg_left (by simpa [d] using windowDev_sq_le_six_125_146)
          (by norm_num)
  have hlt : (600 * d) ^ 2 < (132 : ℝ) ^ 2 := by
    norm_num at hsq ⊢
    nlinarith only [hsq]
  have hnonneg : 0 ≤ 600 * d :=
    mul_nonneg (by norm_num) (by simpa [d] using windowDev_nonneg_146)
  have habs := (sq_lt_sq.mp hlt)
  rwa [abs_of_nonneg hnonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 132)] at habs

/-- DISCHARGED, NEW in this mint: `(600, 1/8)` lies in the open sliderule
regime `dfunBound141 600 (1/8) < 600` (`274 ≤ 275 < 600`). -/
theorem dfunBound141_open_600_146 :
    Mint141.dfunBound141 600 (1 / 8 : ℝ) < 600 := by
  have hlog32 : Real.log 32 ≤ 15 / 4 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
    nlinarith only [log_two_le_eighteen_twentyfifths146]
  have hc140 : Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) ≤ 140 := by
    apply Nat.ceil_le.mpr
    refine (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 140)).mpr ?_
    norm_num
    nlinarith only [log_eight_le_54_25_146]
  have hc45 : Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) ≤ 45 := by
    apply Nat.ceil_le.mpr
    refine (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 45)).mpr ?_
    norm_num
    nlinarith only [hlog32]
  unfold Mint141.dfunBound141 Mint134.dfunBound134 Mint133.dfunBound133
    Mint132.dfunBound132 Mint131.dfunBound131 Mint130.dfunBound130
  rw [show (10000000 ≤ 600) = False by norm_num, if_false]
  rw [show (1000000 ≤ 600) = False by norm_num, if_false]
  rw [show (100000 ≤ 600) = False by norm_num, if_false]
  rw [show (10000 ≤ 600) = False by norm_num, if_false]
  rw [show (1000 ≤ 600) = False by norm_num, if_false]
  rw [show (100 ≤ 600) = True by norm_num, if_true]
  simp only [show 600 / 10 = 60 by norm_num,
    show 1 / (1 / 8 : ℝ) = 8 by norm_num,
    show 1 / ((1 / 8 : ℝ) / 4) = 32 by norm_num]
  omega

/-- DISCHARGED, NEW in this mint (fixed sliderule, three-level unrolling):
`322 ≤ Dfun89 600 (1/8)` (indeed `Dfun89 600 (1/8) = 328`).  No 8th
level is unrolled; the existing recursion is evaluated three times. -/
theorem dfunLower_322_600_146 : 322 ≤ Mint89.Dfun89 600 (1 / 8 : ℝ) := by
  have hlog8_gt_two : (2 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    nlinarith [Mint144.log_two_gt_two_thirds144]
  have hlog32_nonneg : 0 ≤ Real.log 32 :=
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)
  have hc0 : 139 ≤ Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) := by
    have hlt : (138 : ℝ) <
        Real.sqrt ((600 : Nat) * (Real.log 8 + 30)) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
      nlinarith only [hlog8_gt_two]
    have hceil : Real.sqrt ((600 : Nat) * (Real.log 8 + 30)) ≤
        ((Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) : Nat) : ℝ) :=
      Nat.le_ceil _
    have hcast : (138 : ℝ) <
        ((Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) : Nat) : ℝ) :=
      lt_of_lt_of_le hlt hceil
    have hnat : 138 <
        Nat.ceil (Real.sqrt ((600 : Nat) * (Real.log 8 + 30))) := by
      exact_mod_cast hcast
    omega
  have hc1 : 43 ≤ Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) := by
    have hlt : (42 : ℝ) <
        Real.sqrt ((60 : Nat) * (Real.log 32 + 30)) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
      nlinarith only [hlog32_nonneg]
    have hceil : Real.sqrt ((60 : Nat) * (Real.log 32 + 30)) ≤
        ((Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) : Nat) : ℝ) :=
      Nat.le_ceil _
    have hcast : (42 : ℝ) <
        ((Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) : Nat) : ℝ) :=
      lt_of_lt_of_le hlt hceil
    have hnat : 42 <
        Nat.ceil (Real.sqrt ((60 : Nat) * (Real.log 32 + 30))) := by
      exact_mod_cast hcast
    omega
  rw [Mint89.Dfun89_eq_ge 600 (1 / 8) (by norm_num)]
  rw [show 600 / 10 = 60 by norm_num,
    show 1 / (1 / 8 : ℝ) = 8 by norm_num]
  rw [Mint89.Dfun89_eq_ge 60 ((1 / 8 : ℝ) / 4) (by norm_num)]
  rw [show 60 / 10 = 6 by norm_num,
    show 1 / ((1 / 8 : ℝ) / 4) = 32 by norm_num]
  rw [Mint89.Dfun89_eq_lt 6 (((1 / 8 : ℝ) / 4) / 4) (by norm_num)]
  omega

/-! ## The balanced canonical coin at `(600, 1/8)` -/

/-- The evenly spread (hence injective, balanced) sample map on
`Fin (ceilDiv10 600) = Fin 60`: `σ i = 10·i`, one sample per block of
10 consecutive coordinates of `Fin 600`. -/
def sigmaBalanced146 : Fin (Mint57.ceilDiv10 600) → Fin 600 :=
  fun i => ⟨10 * i.val, by
    have hi := i.isLt
    have hc := Mint144.ceilDiv10_600_144
    omega⟩

/-- DISCHARGED: `sigmaBalanced146` is injective. -/
theorem sigmaBalanced146_injective : Function.Injective sigmaBalanced146 := by
  intro i j h
  apply Fin.ext
  have hval : 10 * i.val = 10 * j.val := congrArg Fin.val h
  omega

/-- The canonical coin carrying `sigmaBalanced146` (distinct from
Mint144's constant-599 witness coin). -/
noncomputable def rBalanced146 : Fin (Mint111.RrCanon 600) :=
  (finFunctionFinEquiv : (Fin (Mint57.ceilDiv10 600) → Fin 600) ≃
    Fin (600 ^ Mint57.ceilDiv10 600)) sigmaBalanced146

/-- DISCHARGED: the canonical sample of `rBalanced146` is
`sigmaBalanced146`. -/
theorem sigmaBalanced146_spec :
    Mint111.σOfCanon 600 rBalanced146 = sigmaBalanced146 := by
  unfold rBalanced146 Mint111.σOfCanon
  exact Equiv.symm_apply_apply _ sigmaBalanced146

/-- The two-sided `ε/2` window for an arbitrary sample map `σ` (the
sample-map form of `Mint112.WindowGood112`). -/
def WindowGoodSigma146 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  ¬ Mint73.SampleBad73 n x ε σ ∧ ¬ Mint112.UpperBad112 n x ε σ

/-- DISCHARGED: at `rBalanced146` the sample-map window is exactly
Mint112's canonical-coin window. -/
theorem windowGoodSigma146_iff_balanced (x : Fin 600 → Bool) :
    WindowGoodSigma146 600 x ((1 / 8 : ℝ) / 2) sigmaBalanced146 ↔
      Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) rBalanced146 := by
  unfold WindowGoodSigma146 Mint112.WindowGood112
  rw [sigmaBalanced146_spec]

/-! ## The diagonal weight band of an injective sample map -/

/-- DISCHARGED, NEW in this mint: for ANY injective sample map `σ` on
`Fin 60 → Fin 600`, `WindowGoodSigma146 600 x (1/16) σ` forces
`|weight x − 10·sampleWeight x σ| ≤ 131` (the diagonal band of
half-width `131 = 132 − 1`). -/
theorem windowGood_balanced_bounds146 (x : Fin 600 → Bool)
    (σ : Fin (Mint57.ceilDiv10 600) → Fin 600)
    (hgood : WindowGoodSigma146 600 x ((1 / 8 : ℝ) / 2) σ) :
    Mint43.weight x ≤ 10 * Mint46.sampleWeight x σ + 131 ∧
      10 * Mint46.sampleWeight x σ ≤ Mint43.weight x + 131 := by
  let w := Mint43.weight x
  let sw := Mint46.sampleWeight x σ
  let d := Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)
  have hlo : ¬ d ≤ (w : ℝ) / 600 - (sw : ℝ) / 60 := by
    intro hbad
    apply hgood.1
    rw [Mint144.sampleBad_iff_windowDev_ge144]
    change d ≤ (w : ℝ) / 600 - (sw : ℝ) /
      ((Mint57.ceilDiv10 600 : Nat) : ℝ)
    rw [Mint144.ceilDiv10_600_144]
    exact hbad
  have hhi : ¬ (w : ℝ) / 600 + d ≤ (sw : ℝ) / 60 := by
    intro hbad
    apply hgood.2
    unfold Mint112.UpperBad112
    change (w : ℝ) / 600 + d ≤ (sw : ℝ) /
      ((Mint57.ceilDiv10 600 : Nat) : ℝ)
    rw [Mint144.ceilDiv10_600_144]
    exact hbad
  have hlt_lo : (w : ℝ) / 600 - (sw : ℝ) / 60 < d := not_le.mp hlo
  have hlt_hi : (sw : ℝ) / 60 - (w : ℝ) / 600 < d := by
    have h := not_le.mp hhi
    linarith
  have h600d : 600 * d < 132 := by
    simpa [d] using six_hundred_mul_windowDev_lt_146
  have hrw1 : ((w : ℝ) / 600 - (sw : ℝ) / 60) * 600 =
      (w : ℝ) - 10 * (sw : ℝ) := by ring
  have hrw2 : ((sw : ℝ) / 60 - (w : ℝ) / 600) * 600 =
      10 * (sw : ℝ) - (w : ℝ) := by ring
  have hlt1 : (w : ℝ) - 10 * (sw : ℝ) < 132 := by
    have h := mul_lt_mul_of_pos_right hlt_lo (by norm_num : (0 : ℝ) < 600)
    rw [hrw1] at h
    nlinarith only [h, h600d]
  have hlt2 : 10 * (sw : ℝ) - (w : ℝ) < 132 := by
    have h := mul_lt_mul_of_pos_right hlt_hi (by norm_num : (0 : ℝ) < 600)
    rw [hrw2] at h
    nlinarith only [h, h600d]
  constructor
  · have hcast : (w : ℝ) < ((10 * sw + 132 : Nat) : ℝ) := by
      push_cast
      linarith only [hlt1]
    have hnat : w < 10 * sw + 132 := by exact_mod_cast hcast
    omega
  · have hcast : ((10 * sw : Nat) : ℝ) < ((w + 132 : Nat) : ℝ) := by
      push_cast
      linarith only [hlt2]
    have hnat : 10 * sw < w + 132 := by exact_mod_cast hcast
    omega

/-! ## Interpolation on an arbitrary coordinate set -/

/-- DISCHARGED, NEW in this mint: Mint47/Mint48's unrestricted
interpolation engine on an arbitrary finite coordinate set `L ⊆ Fin n`
(no `k + r ≤ n` hypothesis), degree `≤ r − 1`. -/
theorem interpOnSet146 {n r k : Nat} (hr : 0 < r) (L : Finset (Fin n))
    (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (r - 1) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint47.weightOn L x = k + i.val →
        G.eval (oneHotVec x) = c i := by
  obtain ⟨a, ha⟩ := Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved r k c
  refine ⟨Mint47.windowGate L a, Mint47.degreeBound_windowGate hr L a, ?_⟩
  intro x i hw
  exact Mint47.windowGate_interp L k a c ha x i hw

/-- DISCHARGED, NEW in this mint: on an injective sample map, the
weight of the sample-image set equals the sample weight. -/
theorem weightOn_image_eq_sampleWeight146 {s n : Nat} (σ : Fin s → Fin n)
    (hσ : Function.Injective σ) (x : Fin n → Bool) :
    Mint47.weightOn ((Finset.univ : Finset (Fin s)).image σ) x =
      Mint46.sampleWeight x σ := by
  unfold Mint47.weightOn Mint46.sampleWeight
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact hσ hab

/-! ## NEW ATOM: uniform in-budget gate for injective balanced coins -/

/-- THE NEW ATOM `BalancedInjectiveWindowGate146` (DISCHARGED): at
`(600, 1/8)`, in the open sliderule regime `dfunBound141 600 (1/8) <
600`, every injective sample map `σ` admits a degree-`≤ 322` gate
reading `thrBit j` on its entire `ε/2 = 1/16` window, for every
`j ≤ 600`.  Not a relabel of `InflatedWindowInBudgetGate145` (which
uses the non-injective constant-599 sample), and no `Dfun89` level
added. -/
def BalancedInjectiveWindowGate146 : Prop :=
  ∀ (σ : Fin (Mint57.ceilDiv10 600) → Fin 600), Function.Injective σ →
    ∀ (j : Nat), j ≤ 600 →
      ∃ P : PolyF2Gate (Fin 600 × Fin 2),
        P.DegreeBound 322 ∧
        ∀ (x : Fin 600 → Bool),
          WindowGoodSigma146 600 x ((1 / 8 : ℝ) / 2) σ →
            P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the uniform in-budget gate holds.  `H_sw` is the
degree-`≤ 60` exact selector `sampleWeight x σ = sw` on the image of
`σ`; `G_sw` is the degree-`≤ 262` width-263 interpolation gate on
`[10·sw − 131, 10·sw + 132)`; `P = Σ_{sw<61} H_sw·G_sw` has degree
`≤ 322`. -/
theorem balancedInjectiveWindowGate146 : BalancedInjectiveWindowGate146 := by
  intro σ hσ j hj
  let L : Finset (Fin 600) :=
    (Finset.univ : Finset (Fin (Mint57.ceilDiv10 600))).image σ
  let kOf : Nat → Nat := fun sw => 10 * sw - 131
  have hsel : ∀ i : Fin 61,
      ∃ H : PolyF2Gate (Fin 600 × Fin 2), H.DegreeBound 60 ∧
        ∀ (x : Fin 600 → Bool) (t : Fin 61),
          Mint47.weightOn L x = t.val →
            H.eval (oneHotVec x) = (if t.val = i.val then (1 : ZMod 2) else 0) := by
    intro i
    obtain ⟨H, hHdeg, hHval⟩ :=
      interpOnSet146 (n := 600) (r := 61) (k := 0) (by norm_num) L
        (fun t : Fin 61 => if t.val = i.val then (1 : ZMod 2) else 0)
    refine ⟨H, ?_, ?_⟩
    · intro s hs
      have := hHdeg s hs
      omega
    · intro x t ht
      exact hHval x t (by simpa using ht)
  have hint : ∀ i : Fin 61,
      ∃ G : PolyF2Gate (Fin 600 × Fin 2), G.DegreeBound 262 ∧
        ∀ (x : Fin 600 → Bool) (t : Fin 263),
          Mint43.weight x = kOf i.val + t.val →
            G.eval (oneHotVec x) =
              (if j ≤ kOf i.val + t.val then (1 : ZMod 2) else 0) := by
    intro i
    obtain ⟨G, hGdeg, hGval⟩ :=
      interpOnSet146 (n := 600) (r := 263) (k := kOf i.val) (by norm_num)
        (Finset.univ : Finset (Fin 600))
        (fun t : Fin 263 => if j ≤ kOf i.val + t.val then (1 : ZMod 2) else 0)
    refine ⟨G, ?_, ?_⟩
    · intro s hs
      have := hGdeg s hs
      omega
    · intro x t ht
      simpa [Mint47.weightOn_univ] using hGval x t ht
  choose H hHdeg hHval using hsel
  choose G hGdeg hGval using hint
  let P : PolyF2Gate (Fin 600 × Fin 2) :=
    Mint27.gateFinSum (fun i : Fin 61 => Mint27.gateMul (H i) (G i))
  refine ⟨P, ?_, ?_⟩
  · apply Mint27.deg_gateFinSum
    intro i
    have h := Mint27.deg_gateMul (hHdeg i) (hGdeg i)
    simpa using h
  · intro x hgood
    have hbnd := windowGood_balanced_bounds146 x σ hgood
    have hsw_le : Mint46.sampleWeight x σ ≤ 60 := by
      have h := Mint65.sampleWeight_le x σ
      have hc := Mint144.ceilDiv10_600_144
      omega
    let sw : Fin 61 := ⟨Mint46.sampleWeight x σ, by omega⟩
    have hweightOn : Mint47.weightOn L x = sw.val := by
      change Mint47.weightOn
        ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 600))).image σ) x = sw.val
      rw [weightOn_image_eq_sampleWeight146 σ hσ x]
    have hwle600 : Mint43.weight x ≤ 600 := Mint78.weight_le78 x
    have hinterval : kOf sw.val ≤ Mint43.weight x ∧
        Mint43.weight x < kOf sw.val + 263 := by
      constructor <;> dsimp [kOf, sw] <;> omega
    let iw : Fin 263 := ⟨Mint43.weight x - kOf sw.val, by
      have := hinterval.2
      dsimp [kOf, sw] at this ⊢
      omega⟩
    have hiw : Mint43.weight x = kOf sw.val + iw.val := by
      dsimp [iw]
      omega
    have hGsw : (G sw).eval (oneHotVec x) = Mint43.thrBit j x := by
      rw [hGval sw x iw hiw]
      unfold Mint43.thrBit
      rw [hiw]
    have hHsw : (H sw).eval (oneHotVec x) = 1 := by
      have h := hHval sw x sw hweightOn
      simpa using h
    have hsum : (∑ i : Fin 61,
        (H i).eval (oneHotVec x) * (G i).eval (oneHotVec x)) =
        (H sw).eval (oneHotVec x) * (G sw).eval (oneHotVec x) := by
      apply Finset.sum_eq_single sw
      · intro i _ hne
        have hneq : sw.val ≠ i.val := by
          intro heq
          exact hne (Fin.ext heq.symm)
        have hHi : (H i).eval (oneHotVec x) = 0 := by
          have h := hHval i x sw hweightOn
          rw [h]
          simp [hneq]
        rw [hHi, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ sw) hnot
    dsimp [P]
    rw [Mint27.eval_gateFinSum]
    simp only [Mint27.eval_gateMul]
    rw [hsum, hHsw, one_mul, hGsw]

/-- DISCHARGED: the balanced canonical coin `rBalanced146` admits a
`Dfun89 600 (1/8)`-bounded gate for every `j ≤ 600`. -/
def BalancedCanonicalGate146 : Prop :=
  ∀ (j : Nat), j ≤ 600 →
    ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) rBalanced146 →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the canonical specialization of the uniform gate;
`322 ≤ 328 ≤ Dfun89 600 (1/8)` (`dfunLower_322_600_146`). -/
theorem balancedCanonicalGate146 : BalancedCanonicalGate146 := by
  intro j hj
  obtain ⟨P, hdeg, hread⟩ :=
    balancedInjectiveWindowGate146 sigmaBalanced146 sigmaBalanced146_injective j hj
  refine ⟨P, ?_, ?_⟩
  · intro s hs
    exact (hdeg s hs).trans dfunLower_322_600_146
  · intro x hgood
    exact hread x ((windowGoodSigma146_iff_balanced x).mpr hgood)

/-! ## NEW NAMED REFUSALS: the balanced-coin obstruction and its dual -/

/-- NAMED REFUSAL `BalancedCoinDegreeObstructionRefusal146`: the claim
that the balanced canonical coin `rBalanced146` at `(600, 1/8)` forces
some `j ≤ 600` with NO `Dfun89 600 (1/8)`-bounded gate on its
`ε/2` window. -/
def BalancedCoinDegreeObstructionRefusal146 : Prop :=
  ∃ (j : Nat), j ≤ 600 ∧
    ¬ ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) rBalanced146 →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (REFUTATION, NEW in this mint): the balanced coin admits
an in-budget gate for every threshold. -/
theorem not_balancedCoinDegreeObstruction146 :
    ¬ BalancedCoinDegreeObstructionRefusal146 := by
  rintro ⟨j, hj, hno⟩
  exact hno (balancedCanonicalGate146 j hj)

/-- DISCHARGED (REFUTATION, NEW in this mint): Mint145's exact finite
dual-certificate obstruction `EpsilonWindowDegreeObstruction145` is
refuted at the balanced coin `rBalanced146` for every `j ≤ 600`, by
`Mint145.no_epsilonWindowDegreeObstruction_of_gate` applied to the
degree-`322` gate. -/
theorem not_epsilonWindowDegreeObstruction_balanced146 (j : Nat) (hj : j ≤ 600) :
    ¬ Mint145.EpsilonWindowDegreeObstruction145 600
        (Mint89.Dfun89 600 (1 / 8)) j ((1 / 8 : ℝ) / 2) rBalanced146 := by
  obtain ⟨P, hdeg, hread⟩ := balancedCanonicalGate146 j hj
  exact Mint145.no_epsilonWindowDegreeObstruction_of_gate P hdeg hread

/-- DISCHARGED, NEW in this mint (residual narrowing): any canonical
coin at `(600, 1/8)` with NO `Dfun89 600 (1/8)`-bounded gate on its
`ε/2` window must have a NON-INJECTIVE sample map. -/
theorem nonInjective_of_noGate146 {r : Fin (Mint111.RrCanon 600)}
    (j : Nat) (hj : j ≤ 600)
    (hno : ¬ ∃ P : PolyF2Gate (Fin 600 × Fin 2),
      P.DegreeBound (Mint89.Dfun89 600 (1 / 8)) ∧
      ∀ (x : Fin 600 → Bool),
        Mint112.WindowGood112 600 x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x) :
    ¬ Function.Injective (Mint111.σOfCanon 600 r) := by
  intro hinj
  apply hno
  obtain ⟨P, hdeg, hread⟩ :=
    balancedInjectiveWindowGate146 (Mint111.σOfCanon 600 r) hinj j hj
  refine ⟨P, ?_, ?_⟩
  · intro s hs
    exact (hdeg s hs).trans dfunLower_322_600_146
  · intro x hgood
    exact hread x hgood

/-! ## Move 2: IMPORT-OR-ABSENCE (Mint140 ledger stands, no new frame) -/

/-- DISCHARGED: the Mint140 import prefix still holds unconditionally;
the AW15 import itself remains REFUTED (no ∀ᶠ families clause). -/
theorem importedPrefix146 : Mint140.ImportedPrefix140 :=
  Mint145.importedPrefix145

/-- NAMED ABSENCE carried (NOT discharged, NOT refuted): the global
missing canonical-panel field, relative to `closure(Γ)` only.  Mint146
narrows its residual once more: at `(600,1/8)`, every injective /
balanced coin (and Mint144's constant-599 coin) is a discharged
in-budget case; any obstruction there must come from another
NON-INJECTIVE coin (`nonInjective_of_noGate146`), or from uniform
`x`-dependence across the whole canonical family. -/
def GlobalPanelAbsence146 : Prop :=
  Mint144.ExactHalfGateAbsence144

/-- DISCHARGED: the carried absence is Mint144's. -/
theorem globalPanelAbsence146_iff :
    GlobalPanelAbsence146 ↔ Mint144.ExactHalfGateAbsence144 :=
  Iff.rfl

/-- DISCHARGED: the carried absence still wires Mint140's import-ledger
families clause. -/
theorem familiesClause146_of_absence (h : GlobalPanelAbsence146) :
    Mint140.FamiliesClause140 :=
  Mint145.familiesClause145_of_absence h

/-! ## Fixed sliderule, carried refutations, and composition (DISCHARGED) -/

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound (Mint141/144/145). -/
theorem dfunLower146 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint145.dfunLower145 n ε hn

/-- DISCHARGED (fixed sliderule): the seven-level budget regime closes
the per-coin gate wherever `n ≤ dfunBound141 n ε`. -/
theorem perCoinGate146_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint141.dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint145.perCoinGate145_of_budget n hn ε hD

/-- DISCHARGED: canonical cover (Mint126/143/144/145), bad `≤ ε/4`. -/
theorem canonCover146 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint145.canonCover145 n hn x ε hε0 hε4

/-- DISCHARGED (Mint143 tolerance bookkeeping): `ε − ε/2 = ε/2`. -/
theorem tolGap146 (ε : ℝ) : ε - ε / 2 = ε / 2 :=
  Mint145.tolGap145 ε

/-- DISCHARGED (Monty-Hall search note only, [B]): `ε/8 + ε/4 + ε/8 =
ε/2`; NOT a proof obligation. -/
theorem panelFractionSum146 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint145.panelFractionSum145 ε

/-- DISCHARGED (Mint116 by application): the catalog-route per-coin
selector is FALSE. -/
theorem not_perCoinSelector146 : ¬ Mint126.PerCoinSelector126 :=
  Mint145.not_perCoinSelector145

/-- DISCHARGED (Mint123 by application): the full-range route
overshoots the `Dfun89` budget in general. -/
theorem not_fullRange146 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint145.not_fullRange145

/-- DISCHARGED (Mint139 by application): numeric width REFUTED at
`(10, 1/8)`. -/
theorem not_windowWidth146 : ¬ Mint113.WindowWidth113 :=
  Mint145.not_windowWidth145

/-- DISCHARGED (Mint144 by application): exact squared inflation,
strict anti-monotone inclusion, and `(600,1/8)` witness. -/
theorem toleranceInflationGap146 : Mint144.ToleranceInflationGap144 :=
  Mint145.toleranceInflationGap145

/-- DISCHARGED (Mint144 by application): monotone transfer REFUTED. -/
theorem not_halfWindowMonotonicity146 :
    ¬ Mint144.HalfWindowMonotonicityRefusal144 :=
  Mint145.not_halfWindowMonotonicity145

/-! ## Verdict record -/

/-- Verdict record for Mint146 (content-carrying): the declared closure
holds; `(600, 1/8)` is in the open sliderule regime
`dfunBound141 600 (1/8) < 600` with `322 ≤ Dfun89 600 (1/8)`; the NEW
ATOM `BalancedInjectiveWindowGate146` is discharged (degree `≤ 322`
gate on the diagonal `ε/2 = 1/16` window for every injective sample
map, hence for the balanced canonical coin `rBalanced146`); both
`BalancedCoinDegreeObstructionRefusal146` and Mint145's exact finite
dual certificate `EpsilonWindowDegreeObstruction145` at `rBalanced146`
are REFUTED; any non-budget coin at `(600,1/8)` must be non-injective
(`nonInjective_of_noGate146`); Mint140's import ledger prefix and all
carried refutations stand; the global absence
`ExactHalfGateAbsence144` remains booked with a narrowed residual. -/
theorem mint146_verdict :
    ClosureGamma146 ∧
    Mint141.dfunBound141 600 (1 / 8 : ℝ) < 600 ∧
    322 ≤ Mint89.Dfun89 600 (1 / 8 : ℝ) ∧
    BalancedInjectiveWindowGate146 ∧
    BalancedCanonicalGate146 ∧
    (¬ BalancedCoinDegreeObstructionRefusal146) ∧
    (∀ j : Nat, j ≤ 600 →
      ¬ Mint145.EpsilonWindowDegreeObstruction145 600
          (Mint89.Dfun89 600 (1 / 8)) j ((1 / 8 : ℝ) / 2) rBalanced146) ∧
    Mint140.ImportedPrefix140 ∧
    (GlobalPanelAbsence146 → Mint140.FamiliesClause140) ∧
    (∀ (ε : ℝ), ε - ε / 2 = ε / 2) ∧
    (¬ Mint144.HalfWindowMonotonicityRefusal144) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) :=
  ⟨closureGamma146,
   dfunBound141_open_600_146,
   dfunLower_322_600_146,
   balancedInjectiveWindowGate146,
   balancedCanonicalGate146,
   not_balancedCoinDegreeObstruction146,
   not_epsilonWindowDegreeObstruction_balanced146,
   importedPrefix146,
   familiesClause146_of_absence,
   tolGap146,
   not_halfWindowMonotonicity146,
   not_perCoinSelector146,
   not_fullRange146,
   not_windowWidth146⟩

#print axioms closureGamma146
#print axioms log_two_le_eighteen_twentyfifths146
#print axioms log_eight_le_54_25_146
#print axioms log_sixteen_le_72_25_146
#print axioms windowDev_sq_le_six_125_146
#print axioms six_hundred_mul_windowDev_lt_146
#print axioms dfunBound141_open_600_146
#print axioms dfunLower_322_600_146
#print axioms sigmaBalanced146_injective
#print axioms sigmaBalanced146_spec
#print axioms windowGoodSigma146_iff_balanced
#print axioms windowGood_balanced_bounds146
#print axioms interpOnSet146
#print axioms weightOn_image_eq_sampleWeight146
#print axioms balancedInjectiveWindowGate146
#print axioms balancedCanonicalGate146
#print axioms not_balancedCoinDegreeObstruction146
#print axioms not_epsilonWindowDegreeObstruction_balanced146
#print axioms nonInjective_of_noGate146
#print axioms importedPrefix146
#print axioms globalPanelAbsence146_iff
#print axioms familiesClause146_of_absence
#print axioms dfunLower146
#print axioms perCoinGate146_of_budget
#print axioms canonCover146
#print axioms tolGap146
#print axioms panelFractionSum146
#print axioms not_perCoinSelector146
#print axioms not_fullRange146
#print axioms not_windowWidth146
#print axioms toleranceInflationGap146
#print axioms not_halfWindowMonotonicity146
#print axioms mint146_verdict

end Mint146

end FrontierB3bMint
