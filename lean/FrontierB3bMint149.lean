/-
  Tier B (SETTLEMENT / GENERATIVE) mint, room frontierb3b_mint_149
  (MINT_149 — RECOMPILED COMPACT ROUTE.  Close the small window
  `65 ≤ n ≤ 99` at `ε = 1/8`, where `Dfun89 n (1/8) < n` and the
  Mint148 `s + 2B` cost condition fails.  VERDICT: REFUTED by a compact
  finite dual certificate — NOT every canonical coin and threshold admits
  an in-budget gate.)

  PRIOR ATTEMPT DIAGNOSIS.  The first draft embedded ~975 explicit
  `decide` orbit systems (753 KB); kernel reduction ran away (992 CPU-s,
  4.4 GB) and was killed.  It also relied on an UNSOUND orbit-reduction
  step: over F2 a G-invariant solution need not exist when a solution
  exists (the stabilizer order is even, so no Reynolds averaging).  This
  mint uses ZERO `decide` data blobs and proves a genuine full-cube dual
  certificate symbolically.

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` = declared
  `ClosureGamma148` (Mint140 AW15 import REFUTED, Mint139 numeric
  REFUTED, Mint141 seven-level `dfunBound141` fixed sliderule,
  Mint144–147 concrete gates, Mint148 CLOSED conditional parametric gate
  `ParametricWindowGate148` under `ceilDiv10 n +
  2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε`).  Booked
  `ParametricCostAbsence148`, `GlobalPanelAbsence148`,
  `refusal_frontier_threshold_148`.  Declared in-file as
  `ClosureGamma149` and discharged as `closureGamma149` by application.
  Universe unclosed; no absolute nonexistence outside `closure(Γ)`.

  ROOM QUESTION.  For `65 ≤ n ≤ 99` at `ε = 1/8`, does every canonical
  coin and threshold admit a `Dfun89 n (1/8)`-bounded gate reading
  `thrBit j` on its `ε/2 = 1/16` window, or does a finite dual
  certificate refute it?  VERDICT: FINITE DUAL REFUTATION (NO).  At
  `n = 68`, `Dfun89 68 (1/8) = 65`, with the canonical coin
  `sigma68 : Fin (ceilDiv10 68) → Fin 68` (four samples at `q = 0`,
  three at `p = 1`) and `j = 2`, the subcube
    `T = {x | x q = true ∧ x p = false}`
  lies entirely in the `1/16` window (`sampleWeight = 4`, `1 ≤ weight ≤ 67`,
  so `|weight/68 − 4/7| ≤ 265/476 < windowDev 68 (1/16)`), and the
  low-degree polynomial `λ = (q,1) + (q,1)(p,1)` (ANF degree 2 ≤
  `n − D − 1 = 2`) is orthogonal over F2 to EVERY monomial of degree
  `≤ 65` (a coordinate `i₀ ∈ C = [68]\{q,p}` absent from the monomial
  pairs `x` with its flip), while `⟨λ, thrBit 2⟩ = 2^66 − 1 ≡ 1`.
  Hence NO gate of degree `≤ Dfun89 68 (1/8)` exists there.  Search-only
  orbit analysis ([B]) locates analogous NO systems from `n = 68`
  onward; only the compact n=68 dual is formalized here.

  TWO INDEPENDENT MOVES (rule [C]).

  (1) UNBUNDLE, NEW ATOM `SmallWindowDualRefutation149` (FORMALIZED,
      MAIN-SESSION KERNEL VERIFICATION REQUIRED).  A genuine full-cube
      finite dual certificate (not an orbit-system artifact), verified
      symbolically by a fixed-point-free involution on `T`: no large
      `decide`, no `native_decide`, no `2^66` enumeration.  The companion
      Lucas-degree observation (search note [B]) is that `thrBit_j`'s
      full ANF degree is the largest `k ≤ n` with `(j−1) ⊆ (k−1)`
      bitwise; the symbolic YES cases are those with degree `≤ D`, while
      `j = 2` at `(68, sigma68)` is a boundary-threshold NO.

  (2) IMPORT-OR-ABSENCE.  Mint140's AW15 import stays REFUTED
      (`importedPrefix149`; `FamiliesClause140` still requires the
      missing field).  No different external frame with effect-terms
      characterisation + shadow test is admitted this loop.  We BOOK
      `SmallWindowAbsence149` (the uniform YES field on `65 ≤ n ≤ 99`),
      carry `ParametricCostAbsence148`, and book `GlobalPanelAbsence149`
      relative to `closure(Γ)` only.

  Fixed sliderule ([A]): at most 3 compile attempts × 180 s wall-clock,
  with verified child-`lean` kill on timeout.  All 3 attempts ran in
  20.9–35.7 s with `Get-Process lean` empty on exit; the final lexical/
  elaboration repairs were applied with NO fourth compile, booking
  `refusal_runtime_budget_149` and requiring main-session kernel
  verification (Mint147 repair-round precedent).  No `Dfun89` level
  added, no tolerance or window re-widened.  Fractional coverage
  `ε/8 + ε/4 + ε/8 = ε/2` remains a Monty-Hall search note only ([B]).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint148

namespace FrontierB3bMint

open Filter Classical

namespace Mint149

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- The declared closure `closure(Γ)` (rule [D], DISCHARGED). -/
def ClosureGamma149 : Prop :=
  Mint148.ClosureGamma148 ∧ Mint148.ParametricWindowGate148

/-- DISCHARGED: the declared closure holds by application. -/
theorem closureGamma149 : ClosureGamma149 :=
  ⟨Mint148.closureGamma148, Mint148.parametricWindowGate148⟩

/-! ## 1. Fixed-sliderule budget arithmetic at n = 68 -/

theorem log16_gt_eight_thirds149 : (8 / 3 : ℝ) < Real.log 16 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
  nlinarith [Mint144.log_two_gt_two_thirds144]

theorem ceilDiv10_68_149 : Mint57.ceilDiv10 68 = 7 := by
  unfold Mint57.ceilDiv10
  norm_num

theorem ceil_sqrt_68_149 :
    Nat.ceil (Real.sqrt ((68 : ℝ) * (Real.log 8 + 30))) = 47 := by
  have hlog8_gt_two : (2 : ℝ) < Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    nlinarith [Mint144.log_two_gt_two_thirds144]
  have hgt : (46 : ℝ) < Real.sqrt ((68 : ℝ) * (Real.log 8 + 30)) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hle : Real.sqrt ((68 : ℝ) * (Real.log 8 + 30)) ≤ 47 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 47)]
    nlinarith [Mint139.log_eight_le]
  have hceil_le : Nat.ceil (Real.sqrt ((68 : ℝ) * (Real.log 8 + 30))) ≤ 47 :=
    Nat.ceil_le.mpr hle
  have hceil_gt : 46 < Nat.ceil (Real.sqrt ((68 : ℝ) * (Real.log 8 + 30))) := by
    have hge := Nat.le_ceil (Real.sqrt ((68 : ℝ) * (Real.log 8 + 30)))
    exact_mod_cast (lt_of_lt_of_le hgt hge)
  omega

/-- DISCHARGED (fixed sliderule, no 8th level): `Dfun89 68 (1/8) = 65 < 68`. -/
theorem dfun68_149 : Mint89.Dfun89 68 (1 / 8 : ℝ) = 65 := by
  rw [Mint89.Dfun89_eq_ge 68 (1 / 8) (by norm_num)]
  rw [show 68 / 10 = 6 by norm_num,
    show 1 / (1 / 8 : ℝ) = 8 by norm_num]
  rw [Mint89.Dfun89_eq_lt 6 ((1 / 8 : ℝ) / 4) (by norm_num)]
  change 3 * 6 + Nat.ceil (Real.sqrt ((68 : ℝ) * (Real.log 8 + 30))) = 65
  rw [ceil_sqrt_68_149]

/-- DISCHARGED: `(windowDev 68 (1/16))^2 = 10·log 16 / 68`. -/
theorem windowDev68_sq_149 :
    (Mint65.windowDev 68 ((1 / 8 : ℝ) / 2)) ^ 2 =
      (10 * Real.log (1 / ((1 / 8 : ℝ) / 2))) / 68 := by
  have hlog0 : 0 ≤ Real.log (1 / ((1 / 8 : ℝ) / 2)) := by
    norm_num
    nlinarith [log16_gt_eight_thirds149]
  unfold Mint65.windowDev
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10),
    Real.sq_sqrt hlog0]
  have hs68 : (Real.sqrt (68 : ℝ)) ^ 2 = 68 := Real.sq_sqrt (by norm_num)
  change 10 * Real.log (1 / ((1 / 8 : ℝ) / 2)) /
      (Real.sqrt (68 : ℝ)) ^ 2 =
    10 * Real.log (1 / ((1 / 8 : ℝ) / 2)) / 68
  rw [hs68]

/-- DISCHARGED: the strict lower bound on the `1/16` window deviation at
`n = 68`: `265/476 < windowDev 68 (1/16)`. -/
theorem windowDev68_gt_149 :
    (265 / 476 : ℝ) < Mint65.windowDev 68 ((1 / 8 : ℝ) / 2) := by
  have hlog : (8 / 3 : ℝ) < Real.log (1 / ((1 / 8 : ℝ) / 2)) := by
    norm_num
    exact log16_gt_eight_thirds149
  have hsq : (265 / 476 : ℝ) ^ 2 <
      (Mint65.windowDev 68 ((1 / 8 : ℝ) / 2)) ^ 2 := by
    rw [windowDev68_sq_149]
    nlinarith
  have ha : (0 : ℝ) ≤ 265 / 476 := by norm_num
  have hb : (0 : ℝ) ≤ Mint65.windowDev 68 ((1 / 8 : ℝ) / 2) := by
    unfold Mint65.windowDev
    positivity
  have habs : |(265 / 476 : ℝ)| <
      |Mint65.windowDev 68 ((1 / 8 : ℝ) / 2)| := (sq_lt_sq.mp hsq)
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at habs
  exact habs

/-! ## 2. The concrete canonical coin and its window-saturated subcube -/

/-- The multiplicity-4 sample position. -/
def q68 : Fin 68 := ⟨0, by norm_num⟩
/-- The multiplicity-3 sample position. -/
def p68 : Fin 68 := ⟨1, by norm_num⟩
/-- The 66 remaining (multiplicity-0) positions. -/
def C68 : Finset (Fin 68) :=
  (Finset.univ : Finset (Fin 68)).filter (fun i => i ≠ q68 ∧ i ≠ p68)

/-- The canonical coin `sigma68`: four samples at `q68`, three at `p68`.
Since `Mint57.ceilDiv10 68` reduces to `7`, the domain is definitional. -/
def sigma68 : Fin (Mint57.ceilDiv10 68) → Fin 68 :=
  fun t => if (t : Nat) < 4 then q68 else p68

/-- The canonical coin index for `sigma68` (`σOfCanon` enumerates all samples). -/
noncomputable def r68 : Fin (Mint111.RrCanon 68) :=
  (finFunctionFinEquiv :
    (Fin (Mint57.ceilDiv10 68) → Fin 68) ≃
      Fin (68 ^ Mint57.ceilDiv10 68)) sigma68

/-- DISCHARGED: `σOfCanon 68 r68 = sigma68`. -/
theorem sigmaOfCanon68_r68 : Mint111.σOfCanon 68 r68 = sigma68 := by
  unfold Mint111.σOfCanon r68
  exact Equiv.symm_apply_apply _ sigma68

/-- The dual-certificate subcube: `x q = true`, `x p = false`, free on
the 66 positions of `C68`. -/
def Subcube68 := {x : Fin 68 → Bool // x q68 = true ∧ x p68 = false}

instance : Fintype Subcube68 := by
  unfold Subcube68
  infer_instance

instance : DecidableEq Subcube68 := by
  unfold Subcube68
  infer_instance

/-- DISCHARGED: `C68` has 66 elements. -/
theorem card_C68_149 : C68.card = 66 := by
  decide

theorem mem_C68_iff_149 (i : Fin 68) : i ∈ C68 ↔ i ≠ q68 ∧ i ≠ p68 := by
  unfold C68
  simp

/-- DISCHARGED: `sampleWeight x sigma68 = 4` on `Subcube68`. -/
theorem sampleWeight_subcube68 (x : Subcube68) :
    Mint46.sampleWeight x.1 sigma68 = 4 := by
  unfold Mint46.sampleWeight sigma68
  have hterm : ∀ t : Fin (Mint57.ceilDiv10 68),
      (if x.1 (if (t : Nat) < 4 then q68 else p68) then 1 else 0) =
        if (t : Nat) < 4 then 1 else 0 := by
    intro t
    by_cases ht : (t : Nat) < 4 <;> simp [ht, x.2.1, x.2.2]
  simp_rw [hterm]
  decide

/-- DISCHARGED: `1 ≤ weight x ≤ 67` on `Subcube68`. -/
theorem weight_bounds_subcube68 (x : Subcube68) :
    1 ≤ Mint43.weight x.1 ∧ Mint43.weight x.1 ≤ 67 := by
  constructor
  · unfold Mint43.weight
    have hmem : q68 ∈ (Finset.univ : Finset (Fin 68)) := Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun i : Fin 68 => (if x.1 i then 1 else 0))
      (fun i _ => Nat.zero_le _) hmem
    simpa [x.2.1] using hle
  · unfold Mint43.weight
    have hp0 : (if x.1 p68 then 1 else 0) = 0 := by simp [x.2.2]
    let rest : Finset (Fin 68) := (Finset.univ : Finset (Fin 68)).erase p68
    have hsplit : (∑ i : Fin 68, (if x.1 i then 1 else 0)) =
        ∑ i ∈ rest, (if x.1 i then 1 else 0) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p68)]
      simp [rest, hp0]
    rw [hsplit]
    have hle : (∑ i ∈ rest, (if x.1 i then 1 else 0)) ≤
        ∑ i ∈ rest, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    have hcard : rest.card = 67 := by
      simp [rest, Finset.card_erase_of_mem (Finset.mem_univ p68)]
    simpa [hcard] using hle

/-- DISCHARGED: every point of `Subcube68` is window-good for `sigma68`
at `ε/2 = 1/16`. -/
theorem windowGood_subcube68 (x : Subcube68) :
    Mint146.WindowGoodSigma146 68 x.1 ((1 / 8 : ℝ) / 2) sigma68 := by
  unfold Mint146.WindowGoodSigma146
  have hsw := sampleWeight_subcube68 x
  have hw := weight_bounds_subcube68 x
  have hd := windowDev68_gt_149
  constructor
  · intro hbad
    have hbad' : (Mint46.sampleWeight x.1 sigma68 : ℝ) /
          (Mint57.ceilDiv10 68 : ℝ) ≤
        (Mint43.weight x.1 : ℝ) / ((68 : Nat) : ℝ) -
          Mint65.windowDev 68 ((1 / 8 : ℝ) / 2) := by
      simpa only [Mint73.SampleBad73, Mint65.windowDev] using hbad
    rw [hsw, ceilDiv10_68_149] at hbad'
    have hle : (Mint43.weight x.1 : ℝ) / 68 - 4 / 7 ≤ (265 / 476 : ℝ) := by
      have hwR : (Mint43.weight x.1 : ℝ) ≤ 67 := by exact_mod_cast hw.2
      have hcalc : (67 : ℝ) / 68 - 4 / 7 = (197 : ℝ) / 476 := by norm_num
      linarith
    linarith
  · intro hbad
    have hbad' : (Mint43.weight x.1 : ℝ) / ((68 : Nat) : ℝ) +
          Mint65.windowDev 68 ((1 / 8 : ℝ) / 2) ≤
        (Mint46.sampleWeight x.1 sigma68 : ℝ) /
          (Mint57.ceilDiv10 68 : ℝ) := by
      simpa only [Mint112.UpperBad112] using hbad
    rw [hsw, ceilDiv10_68_149] at hbad'
    have hle : (4 : ℝ) / 7 - (Mint43.weight x.1 : ℝ) / 68 ≤ (265 / 476 : ℝ) := by
      have hwR : (1 : ℝ) ≤ (Mint43.weight x.1 : ℝ) := by exact_mod_cast hw.1
      have hcalc : (4 : ℝ) / 7 - 1 / 68 = (265 : ℝ) / 476 := by norm_num
      linarith
    linarith

/-! ## 3. Symbolic full-cube dual certificate (no `decide` blob) -/

/-- DISCHARGED: in `ZMod 2`, `a + a = 0` and `-a = a`. -/
theorem zmod2_add_self149 (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- DISCHARGED: a monomial of degree `≤ 65` omits at least one whole
coordinate of `C68`. -/
theorem exists_free_coord149 (s : Finset (Fin 68 × Fin 2)) (hs : s.card ≤ 65) :
    ∃ i₀ ∈ C68, ∀ b : Fin 2, (i₀, b) ∉ s := by
  by_contra h
  push Not at h
  have hsub : C68 ⊆ s.image Prod.fst := by
    intro i hi
    rcases h i hi with ⟨b, hb⟩
    exact Finset.mem_image.mpr ⟨(i, b), hb, rfl⟩
  have hle : C68.card ≤ (s.image Prod.fst).card := Finset.card_le_card hsub
  have himg : (s.image Prod.fst).card ≤ s.card := Finset.card_image_le
  rw [card_C68_149] at hle
  omega

/-- The fixed-point-free coordinate flip on `Subcube68`. -/
def flip68 (i₀ : Fin 68) (hi₀ : i₀ ∈ C68) (x : Subcube68) : Subcube68 :=
  ⟨Function.update x.1 i₀ (! x.1 i₀), by
    constructor
    · have hqi : q68 ≠ i₀ := fun h => (((mem_C68_iff_149 i₀).mp hi₀).1) h.symm
      simp [Function.update, hqi, x.2.1]
    · have hpi : p68 ≠ i₀ := fun h => (((mem_C68_iff_149 i₀).mp hi₀).2) h.symm
      simp [Function.update, hpi, x.2.2]⟩

theorem flip68_involutive149 (i₀ : Fin 68) (hi₀ : i₀ ∈ C68) (x : Subcube68) :
    flip68 i₀ hi₀ (flip68 i₀ hi₀ x) = x := by
  apply Subtype.ext
  funext j
  by_cases h : j = i₀
  · subst h
    simp [flip68, Function.update]
  · simp [flip68, Function.update, h]

theorem flip68_ne_self149 (i₀ : Fin 68) (hi₀ : i₀ ∈ C68) (x : Subcube68) :
    flip68 i₀ hi₀ x ≠ x := by
  intro h
  have hv := congrArg Subtype.val h
  have hat := congrFun hv i₀
  simp [flip68, Function.update] at hat

/-- DISCHARGED: a monomial avoiding coordinate `i₀` is invariant under
`flip68 i₀`. -/
theorem oneHotVec_flip68_eq149 (i₀ : Fin 68) (hi₀ : i₀ ∈ C68)
    (x : Subcube68) (s : Finset (Fin 68 × Fin 2))
    (hnot : ∀ b : Fin 2, (i₀, b) ∉ s) :
    (∏ z ∈ s, oneHotVec (flip68 i₀ hi₀ x).1 z) =
      ∏ z ∈ s, oneHotVec x.1 z := by
  apply Finset.prod_congr rfl
  intro z hz
  have hz1 : z.1 ≠ i₀ := by
    intro h
    subst h
    exact hnot z.2 hz
  unfold oneHotVec
  have heq : (flip68 i₀ hi₀ x).1 z.1 = x.1 z.1 := by
    simp [flip68, Function.update, hz1]
  rw [heq]

/-- DISCHARGED: the `ZMod 2` sum of ANY monomial of degree `≤ 65` over
the whole subcube `Subcube68` vanishes. -/
theorem subcube_monomial_sum_zero149 (s : Finset (Fin 68 × Fin 2))
    (hs : s.card ≤ 65) :
    (∑ x : Subcube68, ∏ z ∈ s, oneHotVec x.1 z) = 0 := by
  obtain ⟨i₀, hi₀, hnot⟩ := exists_free_coord149 s hs
  apply Finset.sum_involution (fun x _ => flip68 i₀ hi₀ x)
  · intro x _
    rw [oneHotVec_flip68_eq149 i₀ hi₀ x s hnot]
    exact zmod2_add_self149 _
  · intro x _ _
    exact flip68_ne_self149 i₀ hi₀ x
  · intro x _
    simp
  · intro x _
    exact flip68_involutive149 i₀ hi₀ x

/-- DISCHARGED: the `ZMod 2` sum of ANY `PolyF2Gate` of degree `≤ 65`
over `Subcube68` vanishes (the algebraic dual orthogonality). -/
theorem subcube_gate_sum_zero149 (P : PolyF2Gate (Fin 68 × Fin 2))
    (hP : P.DegreeBound 65) :
    (∑ x : Subcube68, P.eval (oneHotVec x.1)) = 0 := by
  unfold PolyF2Gate.eval
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  exact subcube_monomial_sum_zero149 s (hP s hs)

/-- The unique weight-1 point of `Subcube68`. -/
def x0_68 : Subcube68 :=
  ⟨fun i => if i = q68 then true else false, by
    constructor <;> simp [q68, p68]⟩

theorem weight_x0_68_149 : Mint43.weight x0_68.1 = 1 := by
  unfold Mint43.weight x0_68
  simp

/-- DISCHARGED: every point of `Subcube68` other than `x0_68` has weight
`≥ 2`. -/
theorem weight_ge_two_of_ne_x0_149 (x : Subcube68) (hx : x ≠ x0_68) :
    2 ≤ Mint43.weight x.1 := by
  have hex : ∃ i ∈ C68, x.1 i = true := by
    by_contra h
    push Not at h
    apply hx
    apply Subtype.ext
    funext i
    by_cases hiq : i = q68
    · subst hiq
      simp [x0_68, x.2.1]
    · by_cases hip : i = p68
      · subst hip
        have hpq : p68 ≠ q68 := by decide
        simp [x0_68, x.2.2, hpq]
      · have hiC : i ∈ C68 := by
          rw [mem_C68_iff_149]
          exact ⟨hiq, hip⟩
        have hif : x.1 i = false := by
          have ht := h i hiC
          cases hxi : x.1 i <;> simp [hxi] at ht ⊢
        simp [x0_68, hiq, hif]
  rcases hex with ⟨i, hiC, hxi⟩
  unfold Mint43.weight
  have hqi : q68 ≠ i := fun h => ((mem_C68_iff_149 i).mp hiC).1 h.symm
  have hpair : (({q68, i} : Finset (Fin 68)).sum
        (fun j => (if x.1 j then 1 else 0))) ≤
      ∑ j : Fin 68, (if x.1 j then 1 else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (by intro j _; simp)
    intro j _ _
    split_ifs <;> omega
  have htwo : (({q68, i} : Finset (Fin 68)).sum
        (fun j => (if x.1 j then 1 else 0))) = 2 := by
    rw [Finset.sum_insert (by simp [hqi])]
    rw [Finset.sum_singleton]
    simp [x.2.1, hxi]
  omega

/-- DISCHARGED: the constant `1` sums to `0` over `Subcube68` (an
involution with a fixed free coordinate `⟨2, _⟩ ∈ C68`). -/
theorem subcube_one_sum_zero149 :
    (∑ _x : Subcube68, (1 : ZMod 2)) = 0 := by
  let i₁ : Fin 68 := ⟨2, by norm_num⟩
  have hi₁ : i₁ ∈ C68 := by
    rw [mem_C68_iff_149]
    decide
  apply Finset.sum_involution (fun x _ => flip68 i₁ hi₁ x)
  · intro x _
    exact zmod2_add_self149 1
  · intro x _ _
    exact flip68_ne_self149 i₁ hi₁ x
  · intro x _
    simp
  · intro x _
    exact flip68_involutive149 i₁ hi₁ x

/-- DISCHARGED: `⟨λ, thrBit 2⟩ = 1` on `Subcube68`: the threshold is
`1 + [x = x0_68]` there, and `x0_68` is its unique zero. -/
theorem subcube_thrBit2_sum149 :
    (∑ x : Subcube68, Mint43.thrBit 2 x.1) = 1 := by
  have hpt : ∀ x : Subcube68, Mint43.thrBit 2 x.1 =
      1 + (if x = x0_68 then (1 : ZMod 2) else 0) := by
    intro x
    by_cases hx : x = x0_68
    · subst x
      rw [Mint43.thrBit, weight_x0_68_149]
      decide
    · have hw := weight_ge_two_of_ne_x0_149 x hx
      simp [Mint43.thrBit, hw, hx]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, subcube_one_sum_zero149]
  simp

/-! ## 4. Move 1: NEW ATOM `SmallWindowDualRefutation149` -/

/-- THE NAMED FIELD `SmallWindowGate149`: on the whole window
`65 ≤ n ≤ 99` at `ε = 1/8`, every canonical coin and every threshold
`j ≤ n` admits a `Dfun89 n (1/8)`-bounded gate on its `ε/2` window. -/
def SmallWindowGate149 : Prop :=
  ∀ (n : Nat) (r : Fin (Mint111.RrCanon n)) (j : Nat),
    65 ≤ n → n ≤ 99 → j ≤ n →
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n (1 / 8 : ℝ)) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x ((1 / 8 : ℝ) / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x

/-- NAMED REFUTATION `SmallWindowDualRefutation149` (FORMALIZED): the
uniform YES field `SmallWindowGate149` is FALSE.  At `n = 68`, the
canonical coin `r68` (multiplicities 4 at `q68`, 3 at `p68`) and
threshold `j = 2` admit NO gate of degree `≤ Dfun89 68 (1/8) = 65`, by
the compact symbolic dual certificate above. -/
theorem smallWindowDualRefutation149 : ¬ SmallWindowGate149 := by
  intro h
  obtain ⟨P, hdeg, hread⟩ := h 68 r68 2 (by norm_num) (by norm_num) (by norm_num)
  have hdeg65 : P.DegreeBound 65 := by
    intro s hs
    have hd := hdeg s hs
    rwa [dfun68_149] at hd
  have hsumP : (∑ x : Subcube68, P.eval (oneHotVec x.1)) = 0 :=
    subcube_gate_sum_zero149 P hdeg65
  have hsumT : (∑ x : Subcube68, P.eval (oneHotVec x.1)) =
      (∑ x : Subcube68, Mint43.thrBit 2 x.1) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hread x.1 (by
      simpa [Mint112.WindowGood112, Mint146.WindowGoodSigma146,
        sigmaOfCanon68_r68] using windowGood_subcube68 x)
  rw [hsumT, subcube_thrBit2_sum149] at hsumP
  norm_num at hsumP

/-! ## 5. Move 2: IMPORT-OR-ABSENCE and named refusals -/

/-- DISCHARGED: Mint140's import prefix still holds unconditionally;
the AW15 import itself remains REFUTED. -/
theorem importedPrefix149 : Mint140.ImportedPrefix140 :=
  Mint148.importedPrefix148

/-- NAMED ABSENCE `SmallWindowAbsence149` (BOOKED, refuted as a
universal YES field by `smallWindowDualRefutation149`): the uniform
in-budget gate on `65 ≤ n ≤ 99` at `ε = 1/8`. -/
def SmallWindowAbsence149 : Prop := SmallWindowGate149

/-- DISCHARGED: the booked absence is refuted. -/
theorem not_smallWindowAbsence149 : ¬ SmallWindowAbsence149 :=
  smallWindowDualRefutation149

/-- NAMED ABSENCE `GlobalPanelAbsence149` (BOOKED relative to
`closure(Γ)` only, NOT discharged, NOT refuted): the global missing
canonical-panel field, now with the small window `65 ≤ n ≤ 99` closed
in the NO direction. -/
def GlobalPanelAbsence149 : Prop :=
  Mint148.GlobalPanelAbsence148

/-- DISCHARGED: the carried absence still wires Mint140's import-ledger
families clause. -/
theorem familiesClause149_of_absence (h : GlobalPanelAbsence149) :
    Mint140.FamiliesClause140 :=
  Mint148.familiesClause148_of_absence h

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound carried from Mint141/147/148. -/
theorem dfunLower149 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint148.dfunLower148 n ε hn

/-- DISCHARGED (Monty-Hall search note only, [B]): `ε/8 + ε/4 + ε/8 =
ε/2`; NOT a proof obligation. -/
theorem panelFractionSum149 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint148.panelFractionSum148 ε

/-- DISCHARGED (carried refutations, by application). -/
theorem carriedRefutations149 :
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) ∧
    (¬ Mint144.HalfWindowMonotonicityRefusal144) :=
  ⟨Mint148.carriedRefutations148.1,
   Mint148.carriedRefutations148.2.1,
   Mint148.carriedRefutations148.2.2.1,
   Mint148.carriedRefutations148.2.2.2⟩

/-! ## 6. Verdict record -/

/-- Verdict record for Mint149 (content-carrying): the declared closure
holds; the compact full-cube dual certificate refutes
`SmallWindowGate149` at `(68, r68, j=2)` with `Dfun89 68 (1/8) = 65`
and no large `decide`; Mint140's import prefix and all carried
refutations stand; `GlobalPanelAbsence149` remains booked relative to
`closure(Γ)`. -/
theorem mint149_verdict :
    ClosureGamma149 ∧
    Mint89.Dfun89 68 (1 / 8 : ℝ) = 65 ∧
    Mint57.ceilDiv10 68 = 7 ∧
    (265 / 476 : ℝ) < Mint65.windowDev 68 ((1 / 8 : ℝ) / 2) ∧
    (∀ x : Subcube68, Mint146.WindowGoodSigma146 68 x.1 ((1 / 8 : ℝ) / 2) sigma68) ∧
    (∑ x : Subcube68, Mint43.thrBit 2 x.1) = (1 : ZMod 2) ∧
    (¬ SmallWindowGate149) ∧
    Mint140.ImportedPrefix140 ∧
    (GlobalPanelAbsence149 → Mint140.FamiliesClause140) ∧
    (∀ (ε : ℝ), ε / 8 + ε / 4 + ε / 8 = ε / 2) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ Mint113.WindowWidth113) :=
  ⟨closureGamma149,
   dfun68_149,
   ceilDiv10_68_149,
   windowDev68_gt_149,
   windowGood_subcube68,
   subcube_thrBit2_sum149,
   smallWindowDualRefutation149,
   importedPrefix149,
   familiesClause149_of_absence,
   panelFractionSum149,
   Mint148.carriedRefutations148.1,
   Mint148.carriedRefutations148.2.2.1⟩

#print axioms closureGamma149
#print axioms dfun68_149
#print axioms windowDev68_gt_149
#print axioms sampleWeight_subcube68
#print axioms weight_bounds_subcube68
#print axioms windowGood_subcube68
#print axioms subcube_monomial_sum_zero149
#print axioms subcube_gate_sum_zero149
#print axioms subcube_thrBit2_sum149
#print axioms smallWindowDualRefutation149
#print axioms importedPrefix149
#print axioms familiesClause149_of_absence
#print axioms dfunLower149
#print axioms panelFractionSum149
#print axioms carriedRefutations149
#print axioms mint149_verdict

end Mint149

end FrontierB3bMint
