/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_35.

  TARGET (the (A)-path): Mint26's `MissingLemma_LTFWeightIndepRestriction`
  (Peres 2004 / Kane 2014 / CTW STOC2026 weight-independence via random
  restriction for LTFs), the cited/capped external theorem behind mint_26's
  reductions `thm45AvgCoverage_of_ltfWeightIndepRestriction` /
  `thm45PartitionSelection_of_ltfWeightIndepRestriction`.

  PYTHON CHECK FIRST (mint_23/25/26 lesson; scripts in papers record):
  Exact enumeration for n ≤ 10 over equal weights (majority), superincreasing
  weights (2^i), one huge + many unit weights (M = 10^3, 10^6), weights 1..n,
  and random weights in [-100, 100] (all thresholds near the median):
  the average bad fraction divided by (k/√n) never exceeded ≈ 0.78.
  Hence the Mint26 statement reads as TRUE AS STATED (no counterexample, no
  extra bounded-weight hypothesis needed for truth; C0 ≈ 1–2 suffices in
  all tested families). The capped scale-invariant spectral bound below
  (ratio ≤ ≈ 0.97 in the same tests) is the form we isolate as the field.

  POSITIVE FINDING (kernel-checked below):
  The repo's EO fiber route (`gateBadSpecs ≤ W_I · FmaxSpec`, mint_06)
  CANNOT be made weight-independent: scaling all weights of a gate by λ
  leaves `gateBadSpecs` invariant (eval is scale-invariant) but scales
  `W_I` by λ and leaves `FmaxSpec` positive, so
  `∑_I W_I · FmaxSpec` is unbounded in λ for the n = 1 dictator
  (`not_weightedFiberBound`). Any weight-independent proof must therefore
  use a scale-invariant (ℓ₂-normalized / spectral) interval bound, not the
  raw `W_I · FmaxSpec` bound. This is the genuine Peres/Kane content.

  DISCHARGED BUILDING BLOCKS (0 sorryAx, trio axioms):
  1. `gateNonConstOnColumn_iff` — exact interval characterization of
     non-constancy on a column (weight window `[t-P_I, t-N_I-1]`).
  2. `gateBadSpecs_le_totalSpecs` — trivial spec cap `≤ 2^{n-|I|}`.
  3. `eval_scaleGate` / `gateBadSpecs_scale` / `absWeightIn_scale` — scale
     invariance of the LTF vs. scaling of the fiber quantity.
  4. `not_weightedFiberBound` — refutation of the uniform weighted form.
  5. `sum_gateBadSpecs_le_of_large` — unconditional bound for `√n ≤ k`
     (the `k/√n ≥ 1` regime is trivial from the cap).

  NAMED FIELD (minimal remaining cited sub-lemma, capped reduce-loop):
  `MissingLemma_SpectralLO` packages exactly the analytic core that is
  NOT discharged here: (a) the per-column scale-invariant spectral
  Littlewood–Offord bound `gateBadSpecs ≤ min(total, C1·(1+W_I/‖w_J‖₂)·
  total/√(m_J+1))`, and (b) its average over k-subsets `≤ C0·k/√n·total`.
  The reduction `MissingLemma_SpectralLO → Mint26's
  MissingLemma_LTFWeightIndepRestriction` (and hence to Thm 4.5 both
  average-coverage and partition-selection) is DISCHARGED below.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint26

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint35

/-! ## Spectral quantities (scale-invariant normalization) -/

/-- ℓ₂ norm of the outside weights: `‖w_J‖₂` for `J = [n] ∖ I`. -/
noncomputable def outsideL2 {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.univ \ I, (g.w j : ℝ) ^ 2)

/-- The capped scale-invariant spectral bound for one column: a
Littlewood–Offord type majorant for `gateBadSpecs g I`, normalized by the
outside ℓ₂ norm so that it is invariant under positive scaling of `g`.
When the outside weights are all zero the column is either fully bad or
fully good, and the cap `2^{n-|I|}` is the only available bound. -/
noncomputable def spectralBound (C1 : ℝ) {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) : ℝ :=
  if outsideL2 g I = 0 then (2 : ℝ) ^ (n - I.card)
  else min ((2 : ℝ) ^ (n - I.card))
    (C1 * (1 + (absWeightIn g I : ℝ) / outsideL2 g I) *
      ((2 : ℝ) ^ (n - I.card) /
        Real.sqrt (((suppOutside g I).card : ℝ) + 1)))

/-- NAMED CITED FIELD (the minimal remaining analytic sub-lemma; the
Peres/Kane spectral Littlewood–Offord bound in averaged, scale-invariant
form). No instance is claimed or inhabited here. -/
def MissingLemma_SpectralLO : Prop :=
  ∃ C1 C0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C0 ∧
    (∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
      (gateBadSpecs g I : ℝ) ≤ spectralBound C1 g I) ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        spectralBound C1 g I) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-! ## Discharged: spec cap -/

theorem card_spec (n : Nat) (I : Finset (Fin n)) :
    Fintype.card (Spec I) = 2 ^ (n - I.card) := by
  have h1 : Fintype.card (Spec I) = 2 ^ (Fintype.card {i // i ∉ I}) := by
    simp [Spec]
  have h2 : Fintype.card {i // i ∉ I} = n - I.card := by
    have h3 : (Finset.univ.filter (fun i => i ∉ I)) = (Finset.univ \ I) := by
      ext i
      simp
    rw [Fintype.card_subtype, h3, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]

/-- DISCHARGED: the number of bad specs of one gate at `I` is at most the
total number of specs `2^{n-|I|}`. -/
theorem gateBadSpecs_le_totalSpecs {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    gateBadSpecs g I ≤ 2 ^ (n - I.card) := by
  unfold gateBadSpecs
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_univ, card_spec]

/-- DISCHARGED (trivial regime): when `√n ≤ k`, the Mint26 bound holds
unconditionally with `C0 = 1`, directly from the spec cap. -/
theorem sum_gateBadSpecs_le_of_large {n k : Nat} (g : ThrGate n)
    (hk0 : 0 < k) (hkn : k ≤ n) (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      gateBadSpecs g I : ℕ) : ℝ) ≤
      1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
        (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  have hsqrtPos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  have hfrac : (1 : ℝ) ≤ (k : ℝ) / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrtPos]
    simpa using hlarge
  have hsumNat :
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        gateBadSpecs g I) ≤
        (n.choose k) * 2 ^ (n - k) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (n - k)) ?_).trans_eq ?_
    · intro I hI
      have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
      have hcap := gateBadSpecs_le_totalSpecs g I
      rwa [hkI] at hcap
    · simp [Finset.card_powersetCard]
  have hsumR : ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      gateBadSpecs g I : ℕ) : ℝ) ≤
      ((n.choose k : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) := by
    exact_mod_cast hsumNat
  refine hsumR.trans ?_
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by positivity
  calc ((n.choose k : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)
      = 1 * (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by ring
    _ ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
        (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) * (2 : ℝ) ^ (n - k) ≤
            1 * ((k : ℝ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (n - k) := by
          have hmul := mul_le_mul_of_nonneg_right hfrac
            (show (0 : ℝ) ≤ (2 : ℝ) ^ (n - k) by positivity)
          simpa using hmul
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## Discharged: interval characterization of non-constancy -/

/-- Extremal column assignment minimizing the inside sum (negative
weights set, positive weights unset). -/
def colLow {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) (z : Fin n → Bool) :
    Fin n → Bool :=
  fun i => if _h : i ∉ I then z i else decide (g.w i < 0)

/-- Extremal column assignment maximizing the inside sum (positive
weights set, negative weights unset). -/
def colHigh {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) (z : Fin n → Bool) :
    Fin n → Bool :=
  fun i => if _h : i ∉ I then z i else decide (0 < g.w i)

theorem colLow_mem {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (z : Fin n → Bool) :
    colLow g I z ∈ Column n I z := by
  rw [mem_column]
  intro i hi
  simp [colLow, hi]

theorem colHigh_mem {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (z : Fin n → Bool) :
    colHigh g I z ∈ Column n I z := by
  rw [mem_column]
  intro i hi
  simp [colHigh, hi]

theorem inside_sum_colLow {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (z : Fin n → Bool) :
    (∑ j ∈ I, g.w j * (if colLow g I z j then (1 : ℤ) else 0)) =
      negWeightIn g I := by
  have hterm : ∀ j ∈ I, g.w j * (if colLow g I z j then (1 : ℤ) else 0) =
      if g.w j < 0 then g.w j else 0 := by
    intro j hj
    have hjI : ¬ (j ∉ I) := by simpa using hj
    by_cases h : g.w j < 0 <;> simp [colLow, hjI, h]
  unfold negWeightIn
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

theorem inside_sum_colHigh {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (z : Fin n → Bool) :
    (∑ j ∈ I, g.w j * (if colHigh g I z j then (1 : ℤ) else 0)) =
      posWeightIn g I := by
  have hterm : ∀ j ∈ I, g.w j * (if colHigh g I z j then (1 : ℤ) else 0) =
      if 0 < g.w j then g.w j else 0 := by
    intro j hj
    have hjI : ¬ (j ∉ I) := by simpa using hj
    by_cases h : 0 < g.w j <;> simp [colHigh, hjI, h]
  unfold posWeightIn
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

theorem weightOutside_eq_of_mem {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) {z x : Fin n → Bool}
    (hx : x ∈ Column n I z) :
    weightOutside g I x = weightOutside g I z := by
  unfold weightOutside
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [(mem_column.mp hx) j hj.2]

/-- DISCHARGED: exact window characterization. A gate is non-constant on
`Column(I) z` iff the outside weight lies in `[t - P_I, t - N_I - 1]`. -/
theorem gateNonConstOnColumn_iff {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    GateNonConstOnColumn g (Column n I z) ↔
      weightOutside g I z ∈
        Finset.Icc (g.t - posWeightIn g I) (g.t - negWeightIn g I - 1) := by
  have hsplitLow := sum_split_weight g (colLow_mem g I z)
  have hsplitHigh := sum_split_weight g (colHigh_mem g I z)
  rw [inside_sum_colLow] at hsplitLow
  rw [inside_sum_colHigh] at hsplitHigh
  have hevalLow : g.eval (colLow g I z) =
      decide (g.t ≤ weightOutside g I z + negWeightIn g I) := by
    unfold ThrGate.eval
    rw [hsplitLow]
  have hevalHigh : g.eval (colHigh g I z) =
      decide (g.t ≤ weightOutside g I z + posWeightIn g I) := by
    unfold ThrGate.eval
    rw [hsplitHigh]
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    have hSx := sum_split_weight g hx
    have hSy := sum_split_weight g hy
    obtain ⟨hxlo, hxhi⟩ := inside_sum_bounds g I x
    obtain ⟨hylo, hyhi⟩ := inside_sum_bounds g I y
    have hSfalse : ∀ u : Fin n → Bool, g.eval u = false →
        (∑ j, g.w j * (if u j then (1 : ℤ) else 0)) < g.t := by
      intro u hu
      unfold ThrGate.eval at hu
      rw [decide_eq_false_iff_not] at hu
      omega
    have hStrue : ∀ u : Fin n → Bool, g.eval u = true →
        g.t ≤ ∑ j, g.w j * (if u j then (1 : ℤ) else 0) := by
      intro u hu
      unfold ThrGate.eval at hu
      rwa [decide_eq_true_eq] at hu
    have hval : (g.eval x = false ∧ g.eval y = true) ∨
        (g.eval x = true ∧ g.eval y = false) := by
      cases hx2 : g.eval x <;> cases hy2 : g.eval y <;> simp_all
    rw [Finset.mem_Icc]
    rcases hval with ⟨hxf, hyt⟩ | ⟨hxt, hyf⟩
    · have h1 := hSfalse x hxf
      have h2 := hStrue y hyt
      constructor <;> omega
    · have h1 := hStrue x hxt
      have h2 := hSfalse y hyf
      constructor <;> omega
  · intro hmem
    rw [Finset.mem_Icc] at hmem
    obtain ⟨hlo, hhi⟩ := hmem
    have hlowFalse : g.eval (colLow g I z) = false := by
      rw [hevalLow, decide_eq_false_iff_not]
      omega
    have hhighTrue : g.eval (colHigh g I z) = true := by
      rw [hevalHigh, decide_eq_true_eq]
      omega
    exact ⟨colLow g I z, colLow_mem g I z, colHigh g I z, colHigh_mem g I z,
      by rw [hlowFalse, hhighTrue]; simp⟩

/-! ## Discharged: scaling — why the EO fiber route cannot be weight-free -/

/-- Positive rescaling of a gate. -/
def scaleGate {n : Nat} (lam : Nat) (g : ThrGate n) : ThrGate n where
  w j := (lam : ℤ) * g.w j
  t := (lam : ℤ) * g.t

/-- DISCHARGED: evaluation is invariant under positive rescaling. -/
theorem eval_scaleGate {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (x : Fin n → Bool) :
    (scaleGate lam g).eval x = g.eval x := by
  unfold ThrGate.eval scaleGate
  simp only
  have hsum : (∑ i, ((lam : ℤ) * g.w i) * (if x i then (1 : ℤ) else 0)) =
      (lam : ℤ) * ∑ i, g.w i * (if x i then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  have hpos : (0 : ℤ) < (lam : ℤ) := by exact_mod_cast hlam
  have hiff : ((lam : ℤ) * g.t ≤
      (lam : ℤ) * ∑ i, g.w i * (if x i then (1 : ℤ) else 0)) ↔
      g.t ≤ ∑ i, g.w i * (if x i then (1 : ℤ) else 0) := by
    constructor <;> intro h <;> nlinarith [hpos, h]
  congr 1
  exact propext hiff

/-- DISCHARGED: bad-spec count is scale-invariant. -/
theorem gateBadSpecs_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    gateBadSpecs (scaleGate lam g) I = gateBadSpecs g I := by
  unfold gateBadSpecs
  congr 1
  apply Finset.filter_congr
  intro w _
  have hev : ∀ x : Fin n → Bool, (scaleGate lam g).eval x = g.eval x :=
    fun x => eval_scaleGate hlam g x
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    exact ⟨x, hx, y, hy, by simpa only [hev] using hne⟩
  · rintro ⟨x, hx, y, hy, hne⟩
    exact ⟨x, hx, y, hy, by simpa only [hev] using hne⟩

/-- DISCHARGED: inside absolute weight scales linearly. -/
theorem absWeightIn_scale {n lam : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    absWeightIn (scaleGate lam g) I = lam * absWeightIn g I := by
  unfold absWeightIn scaleGate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Int.natAbs_mul]

/-- DISCHARGED: the largest fiber is always positive. -/
theorem FmaxSpec_pos {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    0 < FmaxSpec g I := by
  let w0 : Spec I := fun _ => false
  have hmem : weightOutside g I (extendSpec w0) ∈
      Finset.univ.image (fun w : Spec I => weightOutside g I (extendSpec w)) :=
    Finset.mem_image.mpr ⟨w0, Finset.mem_univ w0, rfl⟩
  have hcard : 0 < (Finset.univ.filter (fun w : Spec I =>
      weightOutside g I (extendSpec w) =
        weightOutside g I (extendSpec w0))).card :=
    Finset.card_pos.mpr ⟨w0, by simp [w0]⟩
  unfold FmaxSpec
  exact lt_of_lt_of_le hcard (Finset.le_sup (f := fun s =>
    (Finset.univ.filter (fun w : Spec I =>
      weightOutside g I (extendSpec w) = s)).card) hmem)

/-- The hypothetical uniform weighted form (EO route): NOT the true
statement, isolated only to be refuted. -/
def WeightedFiberBound : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ {n : Nat} (g : ThrGate n) {k : Nat}, 0 < k → k ≤ n →
      ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        absWeightIn g I * FmaxSpec g I : ℕ) : ℝ) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- The n = 1 dictator. -/
def dictGate : ThrGate 1 where
  w _ := 1
  t := 1

theorem absWeightIn_dictGate :
    absWeightIn dictGate (Finset.univ : Finset (Fin 1)) = 1 := by
  decide

/-- REFUTED (kernel-checked): no uniform constant makes the weighted
fiber quantity `W_I · FmaxSpec` average to `O(k/√n)` for all gates —
scaling the dictator by `λ` multiplies the left side by `λ` while the
right side is unchanged. Hence the EO fiber route is intrinsically
weight-dependent, and weight-independence needs the spectral form. -/
theorem not_weightedFiberBound : ¬ WeightedFiberBound := by
  rintro ⟨C0, hC0, hbound⟩
  obtain ⟨lam, hlam⟩ := exists_nat_gt C0
  have hlamPos : 0 < lam := by
    rcases Nat.eq_zero_or_pos lam with h0 | h0
    · rw [h0] at hlam
      simp at hlam
      linarith
    · exact h0
  have h := hbound (scaleGate lam dictGate) (k := 1) (by norm_num) (by norm_num)
  have hcard : Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)) =
      {Finset.univ} := by decide
  rw [hcard] at h
  simp only [Finset.sum_singleton] at h
  have hge : (lam : ℝ) ≤
      ((absWeightIn (scaleGate lam dictGate) Finset.univ *
        FmaxSpec (scaleGate lam dictGate) Finset.univ : ℕ) : ℝ) := by
    have h1 : absWeightIn (scaleGate lam dictGate) (Finset.univ : Finset (Fin 1)) =
        lam := by rw [absWeightIn_scale, absWeightIn_dictGate, mul_one]
    have h2 : 1 ≤ FmaxSpec (scaleGate lam dictGate) (Finset.univ : Finset (Fin 1)) :=
      FmaxSpec_pos _ _
    have h3 : lam ≤ absWeightIn (scaleGate lam dictGate) Finset.univ *
        FmaxSpec (scaleGate lam dictGate) Finset.univ := by
      have h4 : lam * 1 ≤ absWeightIn (scaleGate lam dictGate) Finset.univ *
          FmaxSpec (scaleGate lam dictGate) Finset.univ := by
        rw [h1]
        exact Nat.mul_le_mul_left lam h2
      simpa using h4
    exact_mod_cast h3
  have hle : (lam : ℝ) ≤ C0 := hge.trans (h.trans_eq (by simp))
  linarith

/-! ## Discharged reduction: spectral field → Mint26 → Thm 4.5 -/

/-- DISCHARGED (REDUCTION): the spectral field implies Mint26's
`MissingLemma_LTFWeightIndepRestriction`. -/
theorem ltfWeightIndep_of_spectralLO
    (h : MissingLemma_SpectralLO) :
    Mint26.MissingLemma_LTFWeightIndepRestriction := by
  obtain ⟨C1, C0, hC1, hC0, hper, havg⟩ := h
  refine ⟨C0, hC0, ?_⟩
  intro n k g hk0 hkn
  have hsum : ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      gateBadSpecs g I : ℕ) : ℝ) ≤
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        spectralBound C1 g I := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun I _ => hper g I)
  exact hsum.trans (havg g hk0 hkn)

/-- DISCHARGED (REDUCTION): spectral field → unbounded-weight Thm 4.5
average coverage (via Mint26's discharged reduction). -/
theorem thm45AvgCoverage_of_spectralLO {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_SpectralLO) :
    MissingLemma_Thm45AvgCoverage ε :=
  Mint26.thm45AvgCoverage_of_ltfWeightIndepRestriction hε0 hε1
    (ltfWeightIndep_of_spectralLO h)

/-- DISCHARGED (REDUCTION): spectral field → unbounded-weight Thm 4.5
partition selection. -/
theorem thm45PartitionSelection_of_spectralLO {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_SpectralLO) :
    MissingLemma_Thm45PartitionSelection ε :=
  Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction hε0 hε1
    (ltfWeightIndep_of_spectralLO h)

#print axioms gateNonConstOnColumn_iff
#print axioms gateBadSpecs_le_totalSpecs
#print axioms sum_gateBadSpecs_le_of_large
#print axioms not_weightedFiberBound
#print axioms ltfWeightIndep_of_spectralLO
#print axioms thm45AvgCoverage_of_spectralLO
#print axioms thm45PartitionSelection_of_spectralLO

end Mint35

end FrontierB3bMint
