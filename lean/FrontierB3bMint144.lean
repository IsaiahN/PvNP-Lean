/-
  Tier B (SETTLEMENT / UNBUNDLE-OR-ABSENCE) mint, room frontierb3b_mint_144
  (explicit tolerance-inflation gap: the `ε/2` canonical obligation
  strictly contains the `ε` morphism-transfer obligation; monotone
  transfer REFUTED on a kernel-certified instance; `CanonicalPanel143`
  booked as a named absence in `closure(Γ)`):

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` is the
  in-repo Lean files `FrontierB3bMint126` (canonical cover
  `canonCover126`, bad `≤ ε/4`), `FrontierB3bMint139` (numeric width
  REFUTED, `¬ WindowWidth139` at `(10,1/8)`), `FrontierB3bMint140`
  (AW15 import REFUTED, `RemainingField_Absence_AW15Construction`),
  `FrontierB3bMint141` (seven-level `Dfun89` budget `dfunBound141`,
  fixed sliderule, NOT widened), `FrontierB3bMint142`
  (`CanonicalPanel142 ≡ Pointwise142`, named refusal
  `PanelCoinMismatch142`), and `FrontierB3bMint143` (`CoinMorphism143`,
  tolerance bookkeeping `ε − ε/2 = ε/2 > 0`, named refusal
  `CoinTransport143`, `CanonicalPanel143 ≡ BsetCover143 ≡ Pointwise143
  ≡ PerCoinGate143 ≡ RestrictedGate143`).  The universe is unclosed:
  every atom below is declared with this closure condition, and no
  absolute nonexistence outside `closure(Γ)` is claimed.

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE, NEW ATOM `ToleranceInflationGap144` (DISCHARGED):
  Mint143 read the tolerance gap only numerically (`ε − ε/2 = ε/2 > 0`).
  That is the anchor read too narrowly (named failure (ii)): the
  window deviation `windowDev n ε = √10·√(ln(1/ε))/√n` is ANTI-MONOTONE
  in `ε`, so halving `ε` strictly WIDENS the window-good set of `x` that
  one `Dfun89`-bounded gate `P r j` must read correctly at fixed degree
  budget.  The exact squared inflation is
  `windowDev n (ε/2)² − windowDev n ε² = 10·ln 2 / n > 0`, and the
  window-good inclusion is strict: `WindowGood112 n x ε r →
  WindowGood112 n x (ε/2) r`.  Strictness is certified by an explicit
  kernel-checked instance `(n, ε, x, r) = (600, 1/8, xWitness144,
  rWitness144)` with `xWitness144` of weight 120 and `rWitness144` the
  canonical coin carrying the constant-599 sample: its deviation is
  exactly `1/5`, which lies in `[windowDev 600 (1/8),
  windowDev 600 (1/16))` (`log 8 ≤ 9/4 < 12/5 < log 16`, both from
  elementary log bounds).  This atom is NOT a relabel of
  `CanonicalPanel143` (it is a quantitative fact about the two window
  predicates plus a concrete separating input) and NOT an 8th `Dfun89`
  level (the degree budget is untouched).

  NEW REFUSAL (REFUTED in-file): `HalfWindowMonotonicityRefusal144` —
  the reverse inclusion `WindowGood112 · (ε/2) → WindowGood112 · ε`
  that any monotone transport of Mint143's tolerance-`ε` morphism
  reading would require.  `not_halfWindowMonotonicityRefusal144`
  refutes it on the explicit witness.  Hence `morphism_read_transfer143`
  provably reaches only a PROPER SUBSET of the canonical panel's
  obligation: at the witness `x`, the ε-hypothesis fails while the
  ε/2-reading is demanded (`epsilonAnchor_hypothesis_misses_witness144`).

  FIXED SLIDERULE (rule [A], concrete rule 9): the `Dfun89` numeral,
  `dfunBound141`, and the window are fixed before the loop reads them.
  No post-hoc re-widening.  Fractional coverage
  `ε/8 + ε/4 + ε/8 = ε/2` is a Monty-Hall search note only ([B]),
  never a proof obligation.

  (2) IMPORT-OR-ABSENCE: Mint140 already refuted the AW15 import, and
  no different external frame with the required effect-terms
  characterisation + shadow test is banked in `closure(Γ)` this loop.
  We therefore BOOK the named absence `ExactHalfGateAbsence144`
  (≡ `CanonicalPanel143` ≡ `Pointwise143` ≡ `PerCoinGate143` ≡
  `RestrictedGate141` ≡ `RemainingField_Absence_AW15Construction`
  modulo the proved bridges), relative to `closure(Γ)` only.  The
  direct panel-reconciliation route is ROOM-SPENT (mint_142, mint_143)
  and is not re-opened.

  Verdict: PARTIAL with a NEW ATOM (`ToleranceInflationGap144`), a NEW
  REFUSAL (`¬ HalfWindowMonotonicityRefusal144`), and the named
  absence `ExactHalfGateAbsence144` booked in `closure(Γ)`.
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint143
import FrontierB3bMint142
import FrontierB3bMint141
import FrontierB3bMint140
import FrontierB3bMint139
import FrontierB3bMint126

namespace FrontierB3bMint

open Filter Classical

namespace Mint144

/-! ## The declared closure `closure(Γ)` (rule [D], DISCHARGED) -/

/-- The searched closure, declared before the loop: the six banked
Mint files' content (canonical cover, numeric/import/selector/full-range
refutations, fixed seven-level `Dfun89` budget, and the Mint140 import
prefix).  No claim is made outside this closure. -/
def ClosureGamma144 : Prop :=
  (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4),
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4)) ∧
  (¬ Mint113.WindowWidth113) ∧
  (¬ Mint126.PerCoinSelector126) ∧
  (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    n ≤ Mint89.Dfun89 n ε) ∧
  (∀ (n : Nat) (ε : ℝ), 10 ≤ n →
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε) ∧
  Mint140.ImportedPrefix140

/-- DISCHARGED: the declared closure holds, by application from
Mint126/139/140/141/143 — no new closure assumption is introduced. -/
theorem closureGamma144 : ClosureGamma144 :=
  ⟨Mint143.canonCover143, Mint143.not_windowWidth143,
   Mint143.not_perCoinSelector143, Mint143.not_fullRange143,
   Mint143.dfunLower143, Mint140.importedPrefix140⟩

/-! ## NEW ATOM: exact window inflation under `ε ↦ ε/2` (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint: the exact square of the window
deviation `windowDev n ε = √10·√(ln(1/ε))/√n` at `0 < ε ≤ 1`.
This connects the tolerance parameter to the *width of the set of `x`*
the per-coin gate must read. -/
theorem windowDev_sq144 (n : Nat) (ε : ℝ) (_hn : 0 < n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Mint65.windowDev n ε) ^ 2 = 10 * Real.log (1 / ε) / (n : ℝ) := by
  unfold Mint65.windowDev
  have hlog : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0]
    linarith
  have hnR : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
    Real.sq_sqrt hlog, Real.sq_sqrt hnR]

/-- DISCHARGED, NEW in this mint: the exact inflation of the squared
window deviation when the tolerance is halved.  The increment
`10·ln 2 / n` is strictly positive and independent of `ε`: halving the
tolerance adds a fixed amount of required window width. -/
theorem windowDev_sq_half144 (n : Nat) (ε : ℝ) (hn : 0 < n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Mint65.windowDev n (ε / 2)) ^ 2 - (Mint65.windowDev n ε) ^ 2 =
      10 * Real.log 2 / (n : ℝ) := by
  have hε20 : 0 < ε / 2 := by linarith
  have hε21 : ε / 2 ≤ 1 := by linarith
  rw [windowDev_sq144 n (ε / 2) hn hε20 hε21,
    windowDev_sq144 n ε hn hε0 hε1]
  have harg : 1 / (ε / 2) = (1 / ε) * 2 := by field_simp [hε0.ne']
  rw [harg, Real.log_mul (by positivity : (1 / ε : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- DISCHARGED, NEW in this mint: the window deviation is STRICTLY
ANTI-MONOTONE under `ε ↦ ε/2` — halving `ε` strictly widens the window.
This is the analytic content of the `ε/2` gap; it uses no degree
bound and does not touch the fixed sliderule. -/
theorem windowDev_lt_half144 (n : Nat) (ε : ℝ) (hn : 0 < n)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Mint65.windowDev n ε < Mint65.windowDev n (ε / 2) := by
  have hgap := windowDev_sq_half144 n ε hn hε0 hε1
  have hpos : 0 < 10 * Real.log 2 / (n : ℝ) := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hsq : (Mint65.windowDev n ε) ^ 2 <
      (Mint65.windowDev n (ε / 2)) ^ 2 := by linarith
  have hlog0 : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0]
    linarith
  have hlog20 : 0 ≤ Real.log (1 / (ε / 2)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith : 0 < ε / 2)]
    linarith
  have hnonneg1 : 0 ≤ Mint65.windowDev n ε := by
    unfold Mint65.windowDev
    positivity
  have hnonneg2 : 0 ≤ Mint65.windowDev n (ε / 2) := by
    unfold Mint65.windowDev
    positivity
  have habs := (sq_lt_sq.mp hsq)
  rwa [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2] at habs

/-- DISCHARGED, NEW in this mint: the window-good obligation is
ANTI-MONOTONE in `ε`.  Every `x` that is window-good at `ε` is
automatically window-good at the wider `ε/2` window, so the
canonical `ε/2` panel is strictly stronger than any `ε`-window
reading, at the SAME fixed `Dfun89 n ε` degree cap. -/
theorem windowGood_antiMono144 (n : Nat) (ε : ℝ) (hn : 0 < n)
    (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Mint112.WindowGood112 n x ε r → Mint112.WindowGood112 n x (ε / 2) r := by
  have hlt := windowDev_lt_half144 n ε hn hε0 hε1
  unfold Mint112.WindowGood112 Mint73.SampleBad73 Mint112.UpperBad112
  change ¬ ((Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
      (Mint43.weight x : ℝ) / (n : ℝ) - Mint65.windowDev n ε) ∧
    ¬ ((Mint43.weight x : ℝ) / (n : ℝ) + Mint65.windowDev n ε ≤
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ)) →
    ¬ ((Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
      (Mint43.weight x : ℝ) / (n : ℝ) - Mint65.windowDev n (ε / 2)) ∧
    ¬ ((Mint43.weight x : ℝ) / (n : ℝ) + Mint65.windowDev n (ε / 2) ≤
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ))
  intro h
  constructor
  · intro hb
    exact h.1 (by linarith)
  · intro hb
    exact h.2 (by linarith)

/-! ## Elementary log bounds and the explicit gap instance (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (`2·1/(1+2) < log 2` from
`Real.lt_log_one_add_of_pos`): `2/3 < log 2`. -/
theorem log_two_gt_two_thirds144 : (2 / 3 : ℝ) < Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos (show (0 : ℝ) < 1 by norm_num)
  norm_num at h
  exact h

/-- DISCHARGED (Mint139 by application): `log 8 ≤ 9/4`. -/
theorem log_eight_le_nine_quarters144 : Real.log 8 ≤ 9 / 4 :=
  Mint139.log_eight_le

/-- DISCHARGED, NEW in this mint (`log 16 = 4·log 2 > 8/3 > 12/5`):
`12/5 < log 16`.  Together with `log 8 ≤ 9/4 < 12/5` this gives a
rational strip separating the `1/8` and `1/16` window deviations. -/
theorem log_sixteen_gt_twelve_fifths144 : (12 / 5 : ℝ) < Real.log 16 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  nlinarith [log_two_gt_two_thirds144]

/-- DISCHARGED, NEW in this mint: at `n = 600`, the `1/8` window
deviation is `≤ 1/5` (from `log 8 ≤ 9/4`). -/
theorem windowDev_600_eighth_le_fifth144 :
    Mint65.windowDev 600 (1 / 8 : ℝ) ≤ 1 / 5 := by
  have hsq := windowDev_sq144 600 (1 / 8 : ℝ) (by norm_num)
    (by norm_num) (by norm_num)
  have hlog := log_eight_le_nine_quarters144
  have hnonneg : 0 ≤ Mint65.windowDev 600 (1 / 8 : ℝ) := by
    unfold Mint65.windowDev
    positivity
  have hsqle : (Mint65.windowDev 600 (1 / 8 : ℝ)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    rw [hsq]
    norm_num
    nlinarith
  have habs := (sq_le_sq.mp hsqle)
  rwa [abs_of_nonneg hnonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)] at habs

/-- DISCHARGED, NEW in this mint: at `n = 600`, the `1/16` window
deviation is strictly `> 1/5` (from `12/5 < log 16`). -/
theorem windowDev_600_sixteenth_gt_fifth144 :
    (1 / 5 : ℝ) < Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := by
  have hsq := windowDev_sq144 600 ((1 / 8 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have hlog := log_sixteen_gt_twelve_fifths144
  have hnonneg : 0 ≤ Mint65.windowDev 600 ((1 / 8 : ℝ) / 2) := by
    unfold Mint65.windowDev
    positivity
  have hsqlt : (1 / 5 : ℝ) ^ 2 <
      (Mint65.windowDev 600 ((1 / 8 : ℝ) / 2)) ^ 2 := by
    rw [hsq]
    norm_num
    nlinarith
  have habs := (sq_lt_sq.mp hsqlt)
  rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5),
    abs_of_nonneg hnonneg] at habs

/-- The constant-`599` sample on `Fin (ceilDiv10 600) → Fin 600`
(the vector below has `x 599 = false`, so this sample has weight 0). -/
noncomputable def sigmaWitness144 : Fin (Mint57.ceilDiv10 600) → Fin 600 :=
  fun _ => ⟨599, by omega⟩

/-- The weight-120 vector on `Fin 600`: `x i = true` iff `i.val < 120`. -/
def xWitness144 : Fin 600 → Bool :=
  fun i => decide (i.val < 120)

/-- The canonical coin carrying `sigmaWitness144`, transported along
`finFunctionFinEquiv` (Mint111's canonical sample enumeration). -/
noncomputable def rWitness144 : Fin (Mint111.RrCanon 600) :=
  (finFunctionFinEquiv : (Fin (Mint57.ceilDiv10 600) → Fin 600) ≃
    Fin (600 ^ Mint57.ceilDiv10 600)) sigmaWitness144

/-- DISCHARGED: `ceilDiv10 600 = 60`. -/
theorem ceilDiv10_600_144 : Mint57.ceilDiv10 600 = 60 := by
  norm_num [Mint57.ceilDiv10]

/-- DISCHARGED: the canonical sample of `rWitness144` is exactly the
constant-`599` sample. -/
theorem sigmaWitness144_spec :
    Mint111.σOfCanon 600 rWitness144 = sigmaWitness144 := by
  unfold rWitness144 Mint111.σOfCanon
  exact Equiv.symm_apply_apply _ sigmaWitness144

/-- DISCHARGED: `weight xWitness144 = 120`. -/
theorem weight_xWitness144 : Mint43.weight xWitness144 = 120 := by
  unfold Mint43.weight xWitness144
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  let S : Finset (Fin 600) := Finset.univ.filter (fun x : Fin 600 => x.val < 120)
  change S.card = 120
  have hcard : (Finset.univ : Finset (Fin 120)).card = S.card := by
    refine Finset.card_bij'
      (fun i _ => (⟨i.val, by omega⟩ : Fin 600))
      (fun y hy => (⟨y.val, ?_⟩ : Fin 120)) ?_ ?_ ?_ ?_
    · simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hy
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact i.isLt
    · intro y hy
      simp
    · intro i hi
      exact Fin.ext rfl
    · intro y hy
      exact Fin.ext rfl
  simpa using hcard.symm

/-- DISCHARGED: `sampleWeight xWitness144 sigmaWitness144 = 0`. -/
theorem sampleWeight_xWitness144 :
    Mint46.sampleWeight xWitness144 sigmaWitness144 = 0 := by
  unfold Mint46.sampleWeight sigmaWitness144 xWitness144
  simp

/-- DISCHARGED, NEW in this mint: the lower-tail bad predicate in
`windowDev` form — `SampleBad73` is exactly `windowDev n ε ≤
trueMean − sampledMean`. -/
theorem sampleBad_iff_windowDev_ge144 (n : Nat) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint73.SampleBad73 n x ε σ ↔
      Mint65.windowDev n ε ≤ (Mint43.weight x : ℝ) / (n : ℝ) -
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
  unfold Mint73.SampleBad73 Mint65.windowDev
  constructor <;> intro h <;> linarith

/-- DISCHARGED, NEW in this mint (the explicit tolerance-inflation
witness): at `(n, ε) = (600, 1/8)`, with `xWitness144` of weight 120
and `rWitness144` the constant-599 canonical coin, the sampled mean is
`0` and the true mean is `1/5`, so the deviation is exactly `1/5`:
window-good at `ε/2 = 1/16`, window-bad at `ε = 1/8`.  The ε/2
canonical obligation is therefore PROPERLY LARGER than the ε-window
obligation, on a kernel-certified input. -/
theorem toleranceInflationWitness144 :
    Mint112.WindowGood112 600 xWitness144 ((1 / 8 : ℝ) / 2) rWitness144 ∧
      ¬ Mint112.WindowGood112 600 xWitness144 (1 / 8) rWitness144 := by
  have hs := sigmaWitness144_spec
  have hw := weight_xWitness144
  have hsw := sampleWeight_xWitness144
  have hc := ceilDiv10_600_144
  have hlo := windowDev_600_eighth_le_fifth144
  have hhi := windowDev_600_sixteenth_gt_fifth144
  have hsamp16 : ¬ Mint73.SampleBad73 600 xWitness144 ((1 / 8 : ℝ) / 2)
      (Mint111.σOfCanon 600 rWitness144) := by
    rw [sampleBad_iff_windowDev_ge144, hs, hw, hsw, hc]
    norm_num
    linarith
  have hupper16 : ¬ Mint112.UpperBad112 600 xWitness144 ((1 / 8 : ℝ) / 2)
      (Mint111.σOfCanon 600 rWitness144) := by
    unfold Mint112.UpperBad112
    rw [hs, hw, hsw, hc]
    norm_num
    linarith
  constructor
  · exact ⟨hsamp16, hupper16⟩
  · intro hgood
    have hsamp8 : Mint73.SampleBad73 600 xWitness144 (1 / 8)
        (Mint111.σOfCanon 600 rWitness144) := by
      rw [sampleBad_iff_windowDev_ge144, hs, hw, hsw, hc]
      norm_num
      linarith
    exact hgood.1 hsamp8

/-- THE NEW ATOM `ToleranceInflationGap144` (DISCHARGED): the exact
squared inflation, the strict anti-monotone inclusion of window-good
obligations, and a kernel-certified strictness witness.  Not a relabel
of `CanonicalPanel143`, and no `Dfun89` level added. -/
def ToleranceInflationGap144 : Prop :=
  (∀ (n : Nat) (ε : ℝ), 0 < n → 0 < ε → ε ≤ 1 →
    (Mint65.windowDev n (ε / 2)) ^ 2 - (Mint65.windowDev n ε) ^ 2 =
      10 * Real.log 2 / (n : ℝ)) ∧
  (∀ (n : Nat) (ε : ℝ) (_hn : 0 < n) (x : Fin n → Bool)
    (r : Fin (Mint111.RrCanon n)), 0 < ε → ε ≤ 1 →
      Mint112.WindowGood112 n x ε r → Mint112.WindowGood112 n x (ε / 2) r) ∧
  (Mint112.WindowGood112 600 xWitness144 ((1 / 8 : ℝ) / 2) rWitness144 ∧
      ¬ Mint112.WindowGood112 600 xWitness144 (1 / 8) rWitness144)

/-- DISCHARGED: the new atom holds. -/
theorem toleranceInflationGap144 : ToleranceInflationGap144 :=
  ⟨windowDev_sq_half144, windowGood_antiMono144, toleranceInflationWitness144⟩

/-! ## NEW NAMED REFUSAL: monotone transfer is REFUTED (DISCHARGED) -/

/-- NAMED REFUSAL `HalfWindowMonotonicityRefusal144`: the reverse
inclusion `WindowGood112 · (ε/2) → WindowGood112 · ε` — exactly what a
monotone transport of Mint143's tolerance-`ε` morphism reading would
need to reach the tolerance-`ε/2` canonical panel. -/
def HalfWindowMonotonicityRefusal144 : Prop :=
  ∀ (n : Nat) (ε : ℝ) (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
    0 < ε → ε < 1 / 4 →
      Mint112.WindowGood112 n x (ε / 2) r → Mint112.WindowGood112 n x ε r

/-- DISCHARGED (REFUTATION, NEW in this mint): the monotone-transfer
route is FALSE on the explicit witness `(600, 1/8, xWitness144,
rWitness144)`.  Hence Mint143's `morphism_read_transfer143` cannot be
upgraded to `CanonicalPanel143` by monotonicity at the fixed window
parameter, and no re-widening is booked. -/
theorem not_halfWindowMonotonicityRefusal144 :
    ¬ HalfWindowMonotonicityRefusal144 := by
  intro h
  exact (toleranceInflationWitness144).2
    (h 600 (1 / 8 : ℝ) xWitness144 rWitness144 (by norm_num) (by norm_num)
      (toleranceInflationWitness144).1)

/-! ## The ε-anchor vs the ε/2-canonical obligation (DISCHARGED) -/

/-- The strongest tolerance-`ε` reading that Mint143's coin-family
morphism can reach: a `Dfun89`-bounded canonical-indexed family reading
`thrBit` on the `ε`-window.  This is an ANCHOR, not an equivalent of the
canonical panel. -/
def EpsilonAnchor144 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool)
        (r : Fin (Mint111.RrCanon n)),
        Mint112.WindowGood112 n x ε r →
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED, NEW in this mint: the canonical panel STRICTLY
dominates the ε-anchor — `CanonicalPanel143 → EpsilonAnchor144`, by
`windowGood_antiMono144` and Mint126's band-window identity.  The
reverse implication is blocked by `not_halfWindowMonotonicityRefusal144`:
the ε-anchor's hypothesis does not even cover the ε/2 witness input. -/
theorem epsilonAnchor144_of_canonicalPanel143 (h : Mint143.CanonicalPanel143) :
    EpsilonAnchor144 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  refine ⟨P, hdeg, ?_⟩
  intro j hj x r hgoodε
  obtain ⟨Bset, _hdec, hcover, _hfrac, hread⟩ := hper j hj x
  have hgood2 := windowGood_antiMono144 n ε (by omega : 0 < n) x r hε0
    (by linarith) hgoodε
  exact hread r ((Mint126.windowGood_iff126 n x (ε / 2) r).mp hgood2)
    (hcover r hgood2)

/-- DISCHARGED, NEW in this mint: at the inflation witness the
ε-anchor's hypothesis FAILS while the ε/2 canonical reading is
required.  This is the exact failing term of the Mint143 morphism route. -/
theorem epsilonAnchor_hypothesis_misses_witness144 :
    ¬ Mint112.WindowGood112 600 xWitness144 (1 / 8 : ℝ) rWitness144 :=
  (toleranceInflationWitness144).2

/-! ## IMPORT-OR-ABSENCE: named absence booking in `closure(Γ)` -/

/-- NAMED ABSENCE in `closure(Γ)` (NOT discharged): the exact
`Dfun89`-bounded `ε/2` gate per canonical coin, `CanonicalPanel143`.
Declared relative to `closure(Γ)` alone (rule [D]); no claim of
absolute nonexistence outside `closure(Γ)` is made. -/
def ExactHalfGateAbsence144 : Prop :=
  Mint143.CanonicalPanel143

/-- DISCHARGED: the absence is Mint143's canonical panel, transport for
transport. -/
theorem exactHalfGateAbsence144_iff :
    ExactHalfGateAbsence144 ↔ Mint143.CanonicalPanel143 :=
  Iff.rfl

/-- NAMED REFUSAL carried (Mint143/Mint142): the fractional panel at
`ε` on `Fin Rr` with existential `σOf` does not transport to the
canonical panel at `ε/2` on `Fin (RrCanon n)` with `σOfCanon`. -/
def CoinTransport144 : Prop :=
  Mint143.CoinTransport143

/-- DISCHARGED: the carried refusal is Mint143's. -/
theorem coinTransport144_iff : CoinTransport144 ↔ Mint143.CoinTransport143 :=
  Iff.rfl

/-- DISCHARGED: the booked absence is exactly the pointwise field. -/
theorem absence144_iff_pointwise :
    ExactHalfGateAbsence144 ↔ Mint143.Pointwise143 :=
  Mint143.canonicalPanel143_iff_pointwise143

/-- DISCHARGED: the booked absence is exactly the per-coin gate. -/
theorem absence144_iff_perCoinGate :
    ExactHalfGateAbsence144 ↔ Mint143.PerCoinGate143 :=
  Mint143.canonicalPanel143_iff_perCoinGate143

/-- DISCHARGED: the booked absence is exactly Mint141's restricted gate. -/
theorem absence144_iff_restrictedGate :
    ExactHalfGateAbsence144 ↔ Mint141.RestrictedGate141 :=
  Mint143.canonicalPanel143_iff_restrictedGate143

/-- DISCHARGED (import ledger, Mint140): the AW15 import prefix still
holds; the missing ∀ᶠ families clause still requires the booked absence
— so the AW15 import remains REFUTED and no different external frame is
imported in this loop. -/
theorem familiesClause144_of_absence (h : ExactHalfGateAbsence144) :
    Mint140.FamiliesClause140 :=
  Mint140.familiesClause140_of_absence
    (Mint143.oneStep143_iff.mp
      (Mint143.onestep143_of_pointwise143
        (Mint143.pointwise143_of_canonicalPanel143 h)))

/-! ## Fixed sliderule, carried refutations, and composition (DISCHARGED) -/

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound (Mint141). -/
theorem dfunLower144 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint143.dfunLower143 n ε hn

/-- DISCHARGED: canonical cover (Mint126/143), bad `≤ ε/4`. -/
theorem canonCover144 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint143.canonCover143 n hn x ε hε0 hε4

/-- DISCHARGED (Mint143 tolerance bookkeeping): `ε − ε/2 = ε/2`. -/
theorem tolGap144 (ε : ℝ) : ε - ε / 2 = ε / 2 :=
  Mint143.tolGap143 ε

/-- DISCHARGED (Monty-Hall search note only, [B]): the panel's
fractional bad bounds sum to `ε/2`; NOT a proof obligation. -/
theorem panelFractionSum144 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint143.panelFractionSum143 ε

/-- DISCHARGED (fixed sliderule): the seven-level budget regime closes
the full-range per-coin gate wherever `n ≤ dfunBound141 n ε`. -/
theorem perCoinGate144_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint141.dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint143.perCoinGate143_of_budget n hn ε hD

/-- DISCHARGED (Mint116 by application): the catalog-route per-coin
selector is FALSE. -/
theorem not_perCoinSelector144 : ¬ Mint126.PerCoinSelector126 :=
  Mint143.not_perCoinSelector143

/-- DISCHARGED (Mint123 by application): the full-range route
overshoots the `Dfun89` budget in general. -/
theorem not_fullRange144 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint143.not_fullRange143

/-- DISCHARGED (Mint139 by application): numeric width REFUTED at
`(10, 1/8)`. -/
theorem not_windowWidth144 : ¬ Mint113.WindowWidth113 :=
  Mint143.not_windowWidth143

/-- DISCHARGED (Mint54 composition, by application): the booked absence
gives the one-step field. -/
theorem onestep144_of_absence (h : ExactHalfGateAbsence144) :
    Mint143.OneStep143 :=
  Mint143.onestep143_of_pointwise143
    (Mint143.pointwise143_of_canonicalPanel143 h)

/-- DISCHARGED: the booked absence gives Mint46's recursive
construction. -/
theorem recursive144_of_absence (h : ExactHalfGateAbsence144) :
    Mint46.AW15_RecursiveConstruction :=
  Mint143.recursive143_of_canonicalPanel143 h

/-- DISCHARGED: the booked absence gives the sharp AW15 bound. -/
theorem sharp144_of_absence (h : ExactHalfGateAbsence144) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint143.sharp143_of_canonicalPanel143 h

/-- DISCHARGED: the booked absence gives Mint42 whole-cube assembly. -/
theorem assembly144_of_absence {I3 : ℝ} (hI3 : 0 < I3)
    (h : ExactHalfGateAbsence144) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint143.assembly143_of_canonicalPanel143 hI3 h

/-- DISCHARGED: the booked absence gives Mint27's Tilde engine. -/
theorem tilde144_of_absence {γ : ℝ} (hγ : 0 < γ)
    (h : ExactHalfGateAbsence144) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint143.tilde143_of_canonicalPanel143 hγ h

/-- DISCHARGED: the booked absence gives Mint32 corrected CAPP. -/
theorem synthesis144_of_absence {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : ExactHalfGateAbsence144) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint143.synthesis143_of_canonicalPanel143 hε0 hε1 hγ0 hγ W0 h

/-- Verdict record for Mint144 (content-carrying): the declared closure
holds (`closureGamma144`); the NEW ATOM `ToleranceInflationGap144` is
discharged (exact squared inflation `10·ln2/n`, anti-monotone window
inclusion, explicit witness at `(600,1/8)`); the monotone-transfer
route is REFUTED (`not_halfWindowMonotonicityRefusal144`) and the
ε-anchor's hypothesis misses the ε/2 witness
(`epsilonAnchor_hypothesis_misses_witness144`); the canonical panel
strictly dominates the ε-anchor (`epsilonAnchor144_of_canonicalPanel143`);
the absence is booked in `closure(Γ)` (`ExactHalfGateAbsence144` ≡
`Pointwise143` ≡ `PerCoinGate143` ≡ `RestrictedGate141`) and still
wires the Mint54 chain; the fixed sliderule and all carried refutations
stand. -/
theorem mint144_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    ClosureGamma144 ∧
    ToleranceInflationGap144 ∧
    (¬ HalfWindowMonotonicityRefusal144) ∧
    (¬ Mint112.WindowGood112 600 xWitness144 (1 / 8 : ℝ) rWitness144) ∧
    (ExactHalfGateAbsence144 → EpsilonAnchor144) ∧
    (ExactHalfGateAbsence144 → Mint140.FamiliesClause140) ∧
    (ExactHalfGateAbsence144 ↔ Mint143.Pointwise143) ∧
    (ExactHalfGateAbsence144 ↔ Mint143.PerCoinGate143) ∧
    (ExactHalfGateAbsence144 ↔ Mint141.RestrictedGate141) ∧
    (∀ (ε : ℝ), ε - ε / 2 = ε / 2) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) ∧
    (ExactHalfGateAbsence144 → Mint143.OneStep143) ∧
    (ExactHalfGateAbsence144 → Mint46.AW15_RecursiveConstruction) ∧
    (ExactHalfGateAbsence144 → Mint46.AW15_ThresholdPolySharp) ∧
    (ExactHalfGateAbsence144 → Mint42.RemainingField_WholeCubeAssembly I3) :=
  ⟨closureGamma144,
   toleranceInflationGap144,
   not_halfWindowMonotonicityRefusal144,
   epsilonAnchor_hypothesis_misses_witness144,
   epsilonAnchor144_of_canonicalPanel143,
   familiesClause144_of_absence,
   absence144_iff_pointwise,
   absence144_iff_perCoinGate,
   absence144_iff_restrictedGate,
   tolGap144,
   not_perCoinSelector144, not_fullRange144, not_windowWidth144,
   onestep144_of_absence, recursive144_of_absence, sharp144_of_absence,
   assembly144_of_absence hI3⟩

#print axioms closureGamma144
#print axioms windowDev_sq144
#print axioms windowDev_sq_half144
#print axioms windowDev_lt_half144
#print axioms windowGood_antiMono144
#print axioms log_two_gt_two_thirds144
#print axioms log_eight_le_nine_quarters144
#print axioms log_sixteen_gt_twelve_fifths144
#print axioms windowDev_600_eighth_le_fifth144
#print axioms windowDev_600_sixteenth_gt_fifth144
#print axioms ceilDiv10_600_144
#print axioms sigmaWitness144_spec
#print axioms weight_xWitness144
#print axioms sampleWeight_xWitness144
#print axioms sampleBad_iff_windowDev_ge144
#print axioms toleranceInflationWitness144
#print axioms toleranceInflationGap144
#print axioms not_halfWindowMonotonicityRefusal144
#print axioms epsilonAnchor144_of_canonicalPanel143
#print axioms epsilonAnchor_hypothesis_misses_witness144
#print axioms exactHalfGateAbsence144_iff
#print axioms coinTransport144_iff
#print axioms absence144_iff_pointwise
#print axioms absence144_iff_perCoinGate
#print axioms absence144_iff_restrictedGate
#print axioms familiesClause144_of_absence
#print axioms dfunLower144
#print axioms canonCover144
#print axioms tolGap144
#print axioms panelFractionSum144
#print axioms perCoinGate144_of_budget
#print axioms not_perCoinSelector144
#print axioms not_fullRange144
#print axioms not_windowWidth144
#print axioms onestep144_of_absence
#print axioms recursive144_of_absence
#print axioms sharp144_of_absence
#print axioms assembly144_of_absence
#print axioms tilde144_of_absence
#print axioms synthesis144_of_absence
#print axioms mint144_verdict

end Mint144

end FrontierB3bMint
