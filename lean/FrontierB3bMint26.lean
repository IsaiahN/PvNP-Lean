/-
  Tier B (THR-THR) CAPP mint, room frontierb3b_mint_26 (Stage 66).

  TARGET: the SECOND engine — `MissingLemma_Thm45AvgCoverageBounded (ε)`
  (CTW STOC2026 Thm 4.5 random-restriction average-coverage bound under
  `BoundedWeightCircuit`), landed in Stage 62 by mint_24 (643ad8e9 / 659648b1).

  THREE-PART FINDING (all kernel-checked below, 0 sorryAx, trio axioms):

  1. QUANTIFIER-BUG ARTIFACT (Stage 66a):
     `MissingLemma_Thm45AvgCoverageBounded (ε)` as stated in Stage 62 quantifies
     `W : Nat → Nat` EXISTENTIALLY (`∃ part errAvg W, ... BoundedWeightCircuit C (W n) → ...`).
     Choosing `W := fun _ => 0` and `errAvg := fun _ => 0` forces every hidden
     gate to have all-zero weights (hence constant on every column,
     `nonConstCount = 0`), trivially discharging
     `MissingLemma_Thm45AvgCoverageBounded ε` (`thm45AvgCoverageBounded_artifact`)
     and `MissingLemma_Thm45PartitionSelectionBounded ε`
     (`thm45PartitionSelectionBounded_artifact`) for all `0 < ε < 1`.
     Like mint_22's `MissingLemma_Thm52LowDegreeFamilySpec`, the Stage 62
     existential-`W` statement is a vacuous modelling artifact, NOT a real proof
     of Thm 4.5.

  2. NON-VACUOUS UNIVERSAL-`W0` BOUNDED-WEIGHT ENGINE — UNCONDITIONALLY DISCHARGED
     (Stage 66b):
     Fixing the quantifier so the weight bound `W0 : Nat` is UNIVERSAL (an input
     parameter, not existential) gives `MissingLemma_Thm45AvgCoverageUniform ε W0`
     and `MissingLemma_Thm45PartitionSelectionUniform ε W0`.
     Reusing the repo's already-banked EO/Sperner + √-averaging machinery
     (`absWeightIn_mul_FmaxSpec_le_sqrt`, `sum_card_inter_powersetCard`,
     `supp_div_sqrt_le`, `tendsto_majorant_paper2`, `gateBadSpecs_le`), we
     DISCHARGE `MissingLemma_Thm45AvgCoverageUniform ε W0` AND
     `MissingLemma_Thm45PartitionSelectionUniform ε W0` UNCONDITIONALLY for ALL
     `0 < ε < 1` and ALL `W0 : Nat` (`thm45AvgCoverageUniform_discharged`,
     `thm45PartitionSelectionUniform_discharged`). No external hypothesis is
     needed for bounded-weight circuits (and Stage 62's statement is thus also
     inhabited with ANY constant `W := fun _ => W0`, not merely `W = 0`).

  3. HONEST REMAINING GAP FOR UNBOUNDED WEIGHTS — CAPPED REDUCE-LOOP (Stage 66c):
     The EO/Sperner bound scales linearly with `W0`, so it does NOT discharge
     mint_22's unbounded-weight `MissingLemma_Thm45AvgCoverage ε` (arbitrary
     `Int` weights, e.g., up to Muroga's `2^{O(n log n)}`).  We name the exact
     external theorem needed for the unbounded-weight case —
     `MissingLemma_LTFWeightIndepRestriction` (Peres 2004 / Kane 2014 / CTW
     STOC2026 weight-independent random-restriction non-constancy bound for
     arbitrary-weight LTFs: average non-constancy probability `≤ C0 · k / √n`) —
     and DISCHARGE the reduction
     `thm45AvgCoverage_of_ltfWeightIndepRestriction :
       MissingLemma_LTFWeightIndepRestriction → MissingLemma_Thm45AvgCoverage ε`
     (and hence `MissingLemma_Thm45PartitionSelection ε`).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint26

/-! ## Stage 66a: Quantifier-bug diagnosis + artifact discharge of Stage 62's
`MissingLemma_Thm45AvgCoverageBounded` (existential `W` permits `W := fun _ => 0`) -/

theorem gate_eval_const_of_boundedWeight_zero {n : Nat} {g : ThrGate n}
    (hW : BoundedWeight 0 g) (x y : Fin n → Bool) :
    g.eval x = g.eval y := by
  have hw0 : ∀ j, g.w j = 0 := by
    intro j
    have h := hW j
    omega
  unfold ThrGate.eval
  simp [hw0]

theorem nonConstHiddenCount_eq_zero_of_boundedWeight_zero {n h : Nat}
    (D : ThrThr2 n h) (I : Finset (Fin n)) (z : Fin n → Bool)
    (hW : ∀ j, BoundedWeight 0 (D.hidden j)) :
    nonConstHiddenCount D I z = 0 := by
  unfold nonConstHiddenCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hnc
  rcases hnc with ⟨x, _, y, _, hne⟩
  exact hne (gate_eval_const_of_boundedWeight_zero (hW j) x y)

theorem nonConstCount_eq_zero_of_boundedWeight_zero {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (z : Fin n → Bool)
    (hW : BoundedWeightCircuit C 0) :
    nonConstCount C I z = 0 := by
  unfold nonConstCount
  rw [nonConstHiddenCount_eq_zero_of_boundedWeight_zero C.left I z hW.1,
    nonConstHiddenCount_eq_zero_of_boundedWeight_zero C.right I z hW.2]

theorem exists_finset_card {n k : Nat} (hk : k ≤ n) :
    ∃ I : Finset (Fin n), I.card = k := by
  have hle : k ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hk
  obtain ⟨I, _, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨I, hcard⟩

/-- DISCHARGED (ARTIFACT — existential-`W` quantifier bug): Stage 62's
`MissingLemma_Thm45AvgCoverageBounded ε` is vacuously satisfied for all
`0 < ε < 1` by setting `W := fun _ => 0` and `errAvg := fun _ => 0` (every
zero-weight gate is constant, so `nonConstCount = 0`). Recorded honestly as a
modelling artifact; the non-vacuous universal-`W0` theorem is proved in
Stage 66b below. -/
theorem thm45AvgCoverageBounded_artifact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    MissingLemma_Thm45AvgCoverageBounded ε := by
  let part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n) :=
    fun {n _} _ => Classical.choose (exists_finset_card (partKSeq_le_self hε0 hε1 n))
  refine ⟨part, fun _ => 0, fun _ => 0, ?_, tendsto_const_nhds, fun _ => le_rfl, ?_⟩
  · intro n h C
    exact Classical.choose_spec (exists_finset_card (partKSeq_le_self hε0 hε1 n))
  · intro n h C _ hW
    have hzero : ∀ w : Spec (part C),
        nonConstCount C (part C) (extendSpec w) = 0 :=
      fun w => nonConstCount_eq_zero_of_boundedWeight_zero C (part C) (extendSpec w) hW
    simp [hzero]

/-- DISCHARGED (ARTIFACT corollary): Stage 62's
`MissingLemma_Thm45PartitionSelectionBounded ε` is likewise vacuously satisfied
via `W := fun _ => 0`. -/
theorem thm45PartitionSelectionBounded_artifact {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    MissingLemma_Thm45PartitionSelectionBounded ε :=
  thm45_of_avgCoverageBounded hε0 hε1 (thm45AvgCoverageBounded_artifact hε0 hε1)

/-! ## Stage 66b: NON-VACUOUS universal-`W0` bounded-weight engine —
UNCONDITIONALLY DISCHARGED via the repo's EO/Sperner + √-averaging machinery -/

/-- PAPER-FAITHFUL (NON-VACUOUS) bounded-weight average-coverage statement:
the weight bound `W0 : Nat` is an INPUT parameter (universal, not existential). -/
def MissingLemma_Thm45AvgCoverageUniform (ε : ℝ) (W0 : Nat) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errAvg : Nat → ℝ),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errAvg atTop (nhds 0) ∧
    (∀ n, 0 ≤ errAvg n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      BoundedWeightCircuit C W0 →
      (∑ w : Spec (part C),
          (nonConstCount C (part C) (extendSpec w) : ℝ)) /
          (2 : ℝ) ^ (n - (part C).card) ≤
        (boundBSeq ε n : ℝ) * errAvg n

/-- PAPER-FAITHFUL (NON-VACUOUS) bounded-weight partition-selection statement:
the weight bound `W0 : Nat` is an INPUT parameter (universal, not existential). -/
def MissingLemma_Thm45PartitionSelectionUniform (ε : ℝ) (W0 : Nat) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errBad : Nat → ℝ),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errBad atTop (nhds 0) ∧
    (∀ n, 0 ≤ errBad n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      BoundedWeightCircuit C W0 →
      ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) *
          (2 : ℝ) ^ ((part C).card) / (2 : ℝ) ^ n ≤ errBad n

theorem sum_nonConstHiddenCount_eq_sum_gateBadSpecs {n h : Nat}
    (D : ThrThr2 n h) (I : Finset (Fin n)) :
    (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) =
      ∑ j : Fin h, gateBadSpecs (D.hidden j) I := by
  have h1 : ∀ w : Spec I, nonConstHiddenCount D I (extendSpec w) =
      ∑ j : Fin h, (if GateNonConstOnColumn (D.hidden j)
        (Column n I (extendSpec w)) then (1 : Nat) else 0) := by
    intro w
    unfold nonConstHiddenCount
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold gateBadSpecs
  rw [Finset.card_filter]

theorem sum_nonConstCount_le_fiber {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) :
    (∑ w : Spec I, nonConstCount C I (extendSpec w)) ≤
      (∑ j : Fin h, absWeightIn (C.left.hidden j) I *
        FmaxSpec (C.left.hidden j) I) +
      (∑ j : Fin h, absWeightIn (C.right.hidden j) I *
        FmaxSpec (C.right.hidden j) I) := by
  have hsplit : (∑ w : Spec I, nonConstCount C I (extendSpec w)) =
      (∑ w : Spec I, nonConstHiddenCount C.left I (extendSpec w)) +
      (∑ w : Spec I, nonConstHiddenCount C.right I (extendSpec w)) := by
    rw [← Finset.sum_add_distrib]
    rfl
  rw [hsplit, sum_nonConstHiddenCount_eq_sum_gateBadSpecs,
    sum_nonConstHiddenCount_eq_sum_gateBadSpecs]
  exact Nat.add_le_add
    (Finset.sum_le_sum (fun j _ => gateBadSpecs_le (C.left.hidden j) I))
    (Finset.sum_le_sum (fun j _ => gateBadSpecs_le (C.right.hidden j) I))

/-- Pigeonhole over `k`-subsets of `Fin n`: some `I` of size `k` achieves at
most the average over all `I' ∈ powersetCard k univ`. -/
theorem exists_avg_partition_nonConstCount_le_sum {n h : Nat}
    (C : XorThrThr2 n h) {k : Nat} (hkn : k ≤ n) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (∑ w : Spec I, nonConstCount C I (extendSpec w)) * (n.choose k) ≤
        ∑ I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ∑ w : Spec I', nonConstCount C I' (extendSpec w) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n)) with h𝒥def
  have hcard : 𝒥.card = n.choose k := by
    rw [h𝒥def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hne : 𝒥.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.choose_pos hkn
  obtain ⟨I, hI𝒥, hmin⟩ := Finset.exists_min_image 𝒥
    (fun I' => ∑ w : Spec I', nonConstCount C I' (extendSpec w)) hne
  refine ⟨I, (Finset.mem_powersetCard.mp hI𝒥).2, ?_⟩
  calc (∑ w : Spec I, nonConstCount C I (extendSpec w)) * (n.choose k)
      = 𝒥.card • (∑ w : Spec I, nonConstCount C I (extendSpec w)) := by
          rw [hcard, smul_eq_mul, mul_comm]
    _ = ∑ _I' ∈ 𝒥, (∑ w : Spec I, nonConstCount C I (extendSpec w)) := by
          rw [Finset.sum_const]
    _ ≤ ∑ I' ∈ 𝒥, ∑ w : Spec I', nonConstCount C I' (extendSpec w) :=
          Finset.sum_le_sum (fun I' hI' => hmin I' hI')

/-- DISCHARGED (per-gate √-averaging over `k`-partitions): for any bounded-weight
gate `g`, summing `absWeightIn g I' * FmaxSpec g I'` over all `k`-subsets `I'`
is at most `(2k + √(2n)) · W0 · 2^{n-k} · C(n-1, k-1)`. -/
theorem sum_absWeightIn_mul_FmaxSpec_le_sqrt_majorant {n k W0 : Nat}
    (g : ThrGate n) (hW : BoundedWeight W0 g) (hk0 : 0 < k) (hkn : k ≤ n) :
    ((∑ I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
      (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) *
        ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n)) with h𝒥def
  have htermSqrt : ∀ I' ∈ 𝒥,
      ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
        (((suppAll g) ∩ I').card * W0 : ℕ) *
          (2 : ℝ) ^ (n - k) /
            Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) := by
    intro I' hI'
    have hkI' : I'.card = k := (Finset.mem_powersetCard.mp hI').2
    have h1 := absWeightIn_mul_FmaxSpec_le_sqrt g hW I'
    have hsuppOut : (suppAll g).card - k ≤ (suppOutside g I').card := by
      have heq := suppOutsideCount_eq g I'
      have hle : ((suppAll g) ∩ I').card ≤ k := by
        rw [← hkI']
        exact Finset.card_le_card Finset.inter_subset_right
      omega
    have hsqrtge : Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) ≤
        Real.sqrt (((suppOutside g I').card : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast (by omega :
        (suppAll g).card - k + 1 ≤ (suppOutside g I').card + 1)
    have hnum : (0 : ℝ) ≤
        (((suppAll g) ∩ I').card * W0 : ℕ) * (2 : ℝ) ^ (n - k) := by positivity
    have hsqrtpos : (0 : ℝ) <
        Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos _)
    refine h1.trans ?_
    rw [hkI'] at h1 ⊢
    exact div_le_div_of_nonneg_left hnum hsqrtpos hsqrtge
  have hperGate :
      ((∑ I' ∈ 𝒥, absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
        ((suppAll g).card : ℝ) / Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) := by
    rw [Nat.cast_sum]
    calc (∑ I' ∈ 𝒥, ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ))
        ≤ ∑ I' ∈ 𝒥, ((((suppAll g) ∩ I').card * W0 : ℕ) : ℝ) *
            (2 : ℝ) ^ (n - k) /
              Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum htermSqrt
      _ = (((suppAll g).card : ℝ) * ((n - 1).choose (k - 1) : ℝ)) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) /
              Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_div]
          have hterm2 : ∀ I' : Finset (Fin n),
              ((((suppAll g) ∩ I').card * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) =
              (((suppAll g) ∩ I').card : ℝ) * ((W0 : ℝ) * (2 : ℝ) ^ (n - k)) := by
            intro I'; push_cast; ring
          rw [Finset.sum_congr rfl (fun I' _ => hterm2 I'), ← Finset.sum_mul]
          have hsumInter : (∑ I' ∈ 𝒥, (((suppAll g) ∩ I').card : ℝ)) =
              ((suppAll g).card : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
            have h1 := sum_card_inter_powersetCard (suppAll g) hk0
            rw [h𝒥def]
            exact_mod_cast h1
          rw [hsumInter]
          ring
      _ = ((suppAll g).card : ℝ) /
            Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) := by
          field_simp
  refine hperGate.trans ?_
  have hsuppLe : (suppAll g).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (suppAll g)
  exact mul_le_mul_of_nonneg_right (supp_div_sqrt_le hsuppLe hkn hk0) (by positivity)

/-- DISCHARGED (circuit average-coverage bound for bounded weights): for any
`XorThrThr2 n h` circuit with `BoundedWeightCircuit C W0`, `0 < k ≤ n`, there
exists a `k`-partition `I` whose average `nonConstCount` over specs is at most
`(2h · k · W0) · (2k + √(2n)) / n`. -/
theorem exists_partition_avg_nonConstCount_le {n h k W0 : Nat}
    (C : XorThrThr2 n h) (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : BoundedWeightCircuit C W0) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) /
          (2 : ℝ) ^ (n - k) ≤
        (((2 * h * k * W0 : ℕ)) : ℝ) *
          (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) / (n : ℝ) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n)) with h𝒥def
  obtain ⟨I, hkI, havgNat⟩ := exists_avg_partition_nonConstCount_le_sum C hkn
  refine ⟨I, hkI, ?_⟩
  have hsumFibNat :
      (∑ I' ∈ 𝒥, ∑ w : Spec I', nonConstCount C I' (extendSpec w)) ≤
      (∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (C.left.hidden j) I' *
        FmaxSpec (C.left.hidden j) I') +
      (∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (C.right.hidden j) I' *
        FmaxSpec (C.right.hidden j) I') := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun I' _ => sum_nonConstCount_le_fiber C I')
  have hside : ∀ (D : ThrThr2 n h), (∀ j, BoundedWeight W0 (D.hidden j)) →
      ((∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (D.hidden j) I' *
          FmaxSpec (D.hidden j) I' : ℕ) : ℝ) ≤
        (h : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) := by
    intro D hDW
    have hcomm : (∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (D.hidden j) I' *
          FmaxSpec (D.hidden j) I') =
        ∑ j : Fin h, ∑ I' ∈ 𝒥, absWeightIn (D.hidden j) I' *
          FmaxSpec (D.hidden j) I' := Finset.sum_comm
    rw [hcomm, Nat.cast_sum]
    calc (∑ j : Fin h, ((∑ I' ∈ 𝒥, absWeightIn (D.hidden j) I' *
            FmaxSpec (D.hidden j) I' : ℕ) : ℝ))
        ≤ ∑ _j : Fin h, (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) :=
          Finset.sum_le_sum (fun j _ =>
            sum_absWeightIn_mul_FmaxSpec_le_sqrt_majorant (D.hidden j) (hDW j) hk0 hkn)
      _ = (h : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hineqR :
      (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) * (n.choose k : ℝ) ≤
        ((2 * h : ℕ) : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ)) := by
    have h1 : (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) * (n.choose k : ℝ) ≤
        ((∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I' : ℕ) : ℝ) +
        ((∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I' : ℕ) : ℝ) := by
      have hNat := havgNat.trans hsumFibNat
      have hcast : (((∑ w : Spec I, nonConstCount C I (extendSpec w)) *
            n.choose k : ℕ) : ℝ) ≤
          (((∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') +
            (∑ I' ∈ 𝒥, ∑ j : Fin h, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ) := by
        exact_mod_cast hNat
      simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using hcast
    refine h1.trans ?_
    have hLR := add_le_add (hside C.left hW.1) (hside C.right hW.2)
    refine hLR.trans_eq ?_
    push_cast
    ring
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  have hCnkPos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have h2Pos : (0 : ℝ) < (2 : ℝ) ^ (n - k) := by positivity
  have hidR : (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) =
      (k : ℝ) * ((n.choose k : ℕ) : ℝ) := by
    have h := Nat.choose_mul (show 1 ≤ k from hk0) (n := n) (k := k) (s := 1)
    simp only [Nat.choose_one_right] at h
    have hcast : ((n.choose k * k : ℕ) : ℝ) =
        ((n * ((n - 1).choose (k - 1)) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    linarith
  have hCfrac : (((n - 1).choose (k - 1) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ) =
      (k : ℝ) / (n : ℝ) := by
    rw [div_eq_div_iff hCnkPos.ne' hnPos.ne']
    linear_combination hidR
  calc (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) / (2 : ℝ) ^ (n - k)
      = ((∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) * (n.choose k : ℝ)) /
          ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ (((2 * h : ℕ) : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) * ((n - 1).choose (k - 1) : ℝ))) /
          ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hineqR (by positivity)
    _ = (((2 * h : ℕ) : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) * (W0 : ℝ)) *
          ((((n - 1).choose (k - 1) : ℕ) : ℝ) / ((n.choose k : ℕ) : ℝ)) := by
        field_simp
    _ = (((2 * h * k * W0 : ℕ)) : ℝ) *
          (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) / (n : ℝ) := by
        rw [hCfrac]
        push_cast
        ring

theorem partKSeq_pos_of_pos {ε : ℝ} (hε0 : 0 < ε) {n : Nat} (hn : 0 < n) :
    0 < partKSeq ε n := by
  unfold partKSeq
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 10) := Real.one_le_rpow hnR (by linarith)
  exact Nat.floor_pos.mpr h1

theorem boundBSeq_pos_of_pos {ε : ℝ} (hε1 : ε < 1) {n : Nat} (hn : 0 < n) :
    0 < boundBSeq ε n := by
  unfold boundBSeq
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) := Real.one_le_rpow hnR (by linarith)
  exact Nat.floor_pos.mpr h1

theorem nonConstCount_eq_zero_of_n_zero {h : Nat} (C : XorThrThr2 0 h)
    (I : Finset (Fin 0)) (z : Fin 0 → Bool) :
    nonConstCount C I z = 0 := by
  have hside : ∀ (D : ThrThr2 0 h), nonConstHiddenCount D I z = 0 := by
    intro D
    unfold nonConstHiddenCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hnc
    rcases hnc with ⟨x, _, y, _, hne⟩
    have hxy : x = y := funext (fun i => Fin.elim0 i)
    exact hne (by rw [hxy])
  unfold nonConstCount
  rw [hside C.left, hside C.right]

/-- Concrete error sequence for `MissingLemma_Thm45AvgCoverageUniform ε W0`:
`0` at `n = 0`, and `(S·k·W0)·(2k + √(2n)) / (n·B)` for `n ≥ 1`. -/
noncomputable def errAvgUniform (ε : ℝ) (W0 : Nat) (n : Nat) : ℝ :=
  if n = 0 then 0
  else (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
    (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) /
      ((n : ℝ) * (boundBSeq ε n : ℝ))

theorem errAvgUniform_nonneg (ε : ℝ) (W0 n : Nat) :
    0 ≤ errAvgUniform ε W0 n := by
  unfold errAvgUniform
  split_ifs
  · exact le_rfl
  · positivity

theorem tendsto_errAvgUniform {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (errAvgUniform ε W0) atTop (nhds 0) := by
  have h2maj : Tendsto (fun n : Nat =>
      2 * ((((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
        (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) /
          ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)))) atTop (nhds 0) := by
    simpa using (tendsto_majorant_paper2 hε0 hε1 W0).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h2maj ?_ ?_
  · filter_upwards with n
    exact errAvgUniform_nonneg ε W0 n
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    unfold errAvgUniform
    simp only [hn0, ↓reduceIte]
    have hBpos : 0 < boundBSeq ε n := boundBSeq_pos_of_pos hε1 (by omega)
    have hBge1 : (1 : ℝ) ≤ (boundBSeq ε n : ℝ) := by exact_mod_cast hBpos
    have hBposR : (0 : ℝ) < (boundBSeq ε n : ℝ) := by linarith
    have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnumNN : (0 : ℝ) ≤ (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
        (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) := by positivity
    have hdenLe : (n : ℝ) * ((boundBSeq ε n : ℝ) + 1) ≤
        2 * ((n : ℝ) * (boundBSeq ε n : ℝ)) := by nlinarith
    have hdiv : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) /
            ((n : ℝ) * (boundBSeq ε n : ℝ)) ≤
        2 * ((((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) /
            ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1))) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hdiv

/-- DISCHARGED (UNCONDITIONAL, NON-VACUOUS): for ALL `0 < ε < 1` and ALL
constant weight bounds `W0 : Nat`, `MissingLemma_Thm45AvgCoverageUniform ε W0`
holds unconditionally via the repo's EO/Sperner + √-averaging machinery. -/
theorem thm45AvgCoverageUniform_discharged {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (W0 : Nat) :
    MissingLemma_Thm45AvgCoverageUniform ε W0 := by
  have hex : ∀ {n h : Nat} (C : XorThrThr2 n h),
      ∃ I : Finset (Fin n), I.card = partKSeq ε n ∧
        (sizeOf C ≤ sizeBoundSeq ε n → BoundedWeightCircuit C W0 →
          (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) /
              (2 : ℝ) ^ (n - I.card) ≤
            (boundBSeq ε n : ℝ) * errAvgUniform ε W0 n) := by
    intro n h C
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨∅, ?_, ?_⟩
      · simp [partKSeq, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < ε / 10))]
      · intro _ _
        have hzero : ∀ w : Spec (∅ : Finset (Fin 0)),
            nonConstCount C ∅ (extendSpec w) = 0 :=
          fun w => nonConstCount_eq_zero_of_n_zero C ∅ (extendSpec w)
        simp [hzero, errAvgUniform]
    · have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
      have hk0 : 0 < partKSeq ε n := partKSeq_pos_of_pos hε0 hnPos
      have hkn : partKSeq ε n ≤ n := partKSeq_le_self hε0 hε1 n
      by_cases hcond : sizeOf C ≤ sizeBoundSeq ε n ∧ BoundedWeightCircuit C W0
      · obtain ⟨I, hkI, havg⟩ :=
          exists_partition_avg_nonConstCount_le C hk0 hkn hcond.2
        refine ⟨I, hkI, fun _ _ => ?_⟩
        rw [hkI]
        refine havg.trans ?_
        have h2h : 2 * h ≤ sizeBoundSeq ε n := by
          have hs : sizeOf C = 2 * h + 2 := rfl
          omega
        have hBpos : 0 < boundBSeq ε n := boundBSeq_pos_of_pos hε1 hnPos
        have hBne : (boundBSeq ε n : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
        unfold errAvgUniform
        simp only [hn0, ↓reduceIte]
        have hrhs : (boundBSeq ε n : ℝ) *
            ((((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
              (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) /
                ((n : ℝ) * (boundBSeq ε n : ℝ))) =
            (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
              (2 * ((partKSeq ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ))) /
                (n : ℝ) := by
          field_simp
        rw [hrhs]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.mul_le_mul_right W0 (Nat.mul_le_mul_right (partKSeq ε n) h2h)
      · obtain ⟨I, hkI⟩ := exists_finset_card hkn
        exact ⟨I, hkI, fun hC hW => False.elim (hcond ⟨hC, hW⟩)⟩
  let part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n) :=
    fun C => Classical.choose (hex C)
  refine ⟨part, errAvgUniform ε W0,
    fun C => (Classical.choose_spec (hex C)).1,
    tendsto_errAvgUniform hε0 hε1 W0,
    errAvgUniform_nonneg ε W0,
    fun C hC hW => (Classical.choose_spec (hex C)).2 hC hW⟩

/-- DISCHARGED (REDUCTION): universal-`W0` average coverage implies
universal-`W0` partition selection (Markov on `badSpecs_mul_le_sum_nonConstCount`). -/
theorem thm45PartitionSelectionUniform_of_avgCoverageUniform
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {W0 : Nat}
    (h : MissingLemma_Thm45AvgCoverageUniform ε W0) :
    MissingLemma_Thm45PartitionSelectionUniform ε W0 := by
  obtain ⟨part, errAvg, hcard, herr, hnonneg, havg⟩ := h
  refine ⟨part, errAvg, hcard, herr, hnonneg, ?_⟩
  intro n h C hC hW
  have hmark := badSpecs_mul_le_sum_nonConstCount C (part C) (boundBSeq ε n)
  have hk : (part C).card ≤ n := (hcard C).trans_le (partKSeq_le_self hε0 hε1 n)
  have havg' := havg C hC hW
  have hsum_le : (∑ w : Spec (part C),
        (nonConstCount C (part C) (extendSpec w) : ℝ)) ≤
      (boundBSeq ε n : ℝ) * errAvg n * (2 : ℝ) ^ (n - (part C).card) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - (part C).card) := by positivity
    rw [div_le_iff₀ h2pos] at havg'
    exact havg'
  have hbad_le : ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) ≤
      errAvg n * (2 : ℝ) ^ (n - (part C).card) := by
    have hmarkR : ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) *
        ((boundBSeq ε n : ℝ) + 1) ≤
        (∑ w : Spec (part C), (nonConstCount C (part C) (extendSpec w) : ℝ)) := by
      exact_mod_cast hmark
    have hden : (0 : ℝ) < (boundBSeq ε n : ℝ) + 1 := by positivity
    have hEnn : (0 : ℝ) ≤ errAvg n * (2 : ℝ) ^ (n - (part C).card) :=
      mul_nonneg (hnonneg n) (by positivity)
    have step : ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) ≤
        ((boundBSeq ε n : ℝ) * errAvg n * (2 : ℝ) ^ (n - (part C).card)) /
          ((boundBSeq ε n : ℝ) + 1) := by
      rw [le_div_iff₀ hden]
      exact hmarkR.trans hsum_le
    refine step.trans ?_
    rw [div_le_iff₀ hden]
    nlinarith [hEnn]
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ ((part C).card) *
      (2 : ℝ) ^ (n - (part C).card) := by
    rw [← pow_add]; congr 1; omega
  rw [h2n]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) <
    (2 : ℝ) ^ ((part C).card) * (2 : ℝ) ^ (n - (part C).card))]
  calc ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) * (2 : ℝ) ^ ((part C).card)
      ≤ (errAvg n * (2 : ℝ) ^ (n - (part C).card)) * (2 : ℝ) ^ ((part C).card) :=
        mul_le_mul_of_nonneg_right hbad_le (by positivity)
    _ = errAvg n * ((2 : ℝ) ^ ((part C).card) * (2 : ℝ) ^ (n - (part C).card)) := by
        ring

/-- DISCHARGED (UNCONDITIONAL, NON-VACUOUS): for ALL `0 < ε < 1` and ALL
constant weight bounds `W0 : Nat`, `MissingLemma_Thm45PartitionSelectionUniform ε W0`
holds unconditionally. -/
theorem thm45PartitionSelectionUniform_discharged {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (W0 : Nat) :
    MissingLemma_Thm45PartitionSelectionUniform ε W0 :=
  thm45PartitionSelectionUniform_of_avgCoverageUniform hε0 hε1
    (thm45AvgCoverageUniform_discharged hε0 hε1 W0)

/-- DISCHARGED: any non-vacuous universal-`W0` witness also inhabits Stage 62's
`MissingLemma_Thm45AvgCoverageBounded ε` with constant weight bound `W := fun _ => W0`. -/
theorem thm45AvgCoverageBounded_of_uniform {ε : ℝ} {W0 : Nat}
    (h : MissingLemma_Thm45AvgCoverageUniform ε W0) :
    MissingLemma_Thm45AvgCoverageBounded ε := by
  obtain ⟨part, errAvg, hcard, herr, hnonneg, havg⟩ := h
  exact ⟨part, errAvg, fun _ => W0, hcard, herr, hnonneg, havg⟩

/-! ## Stage 66c: Honest remaining gap for UNBOUNDED `Int` weights (CAPPED
reduce-loop) — weight-independent LTF random-restriction non-constancy bound -/

/-- NAMED CITED EXTERNAL THEOREM (uninhabited; no instance claimed):
Peres (2004) / Kane (2014) / CTW STOC2026 weight-independent random-restriction
non-constancy bound for arbitrary integer-weight LTFs.  For every `g : ThrGate n`
(NO weight bound) and every `0 < k ≤ n`, the average over `k`-subsets `I` and
specs `w : Spec I` of `[g is non-constant on Column(I) w]` is `≤ C0 · k / √n`.
The reduce-loop for the unbounded-weight `MissingLemma_Thm45AvgCoverage ε` is
CAPPED here. -/
def MissingLemma_LTFWeightIndepRestriction : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          gateBadSpecs g I : ℕ) : ℝ) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- Concrete error sequence for the unbounded-weight reduction:
`0` at `n = 0`, and `C0 · S · k / (√n · B)` for `n ≥ 1`. -/
noncomputable def errAvgUnbounded (ε C0 : ℝ) (n : Nat) : ℝ :=
  if n = 0 then 0
  else C0 * ((sizeBoundSeq ε n : ℝ) * (partKSeq ε n : ℝ)) /
    (Real.sqrt (n : ℝ) * (boundBSeq ε n : ℝ))

theorem errAvgUnbounded_nonneg (ε : ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0) (n : Nat) :
    0 ≤ errAvgUnbounded ε C0 n := by
  unfold errAvgUnbounded
  split_ifs
  · exact le_rfl
  · positivity

theorem tendsto_errAvgUnbounded {ε C0 : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC0 : 0 ≤ C0) :
    Tendsto (errAvgUnbounded ε C0) atTop (nhds 0) := by
  have hbound : Tendsto (fun n : Nat => (4 * C0) * (n : ℝ) ^ (-(2 * ε / 5)))
      atTop (nhds 0) := by
    have h1 : (0 : ℝ) < 2 * ε / 5 := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (2 * ε / 5))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop h1).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat => (4 * C0) * (n : ℝ) ^ (-(2 * ε / 5))) =
        fun n : Nat => (4 * C0) * (((n : ℝ) ^ (2 * ε / 5))⁻¹) := by
      funext n
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (4 * C0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound ?_ ?_
  · filter_upwards with n
    exact errAvgUnbounded_nonneg ε hC0 n
  · have hB2 : ∀ᶠ (n : Nat) in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 2 - ε / 2 by linarith)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop 1, hB2] with n hn1 hr2
    have hn0 : n ≠ 0 := by omega
    unfold errAvgUnbounded
    simp only [hn0, ↓reduceIte]
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsize : ((sizeBoundSeq ε n : Nat) : ℝ) ≤ 2 * (n : ℝ) ^ (5 / 2 - ε) := by
      have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) + 1 := by
        unfold sizeBoundSeq
        exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) := Real.one_le_rpow hnR (by linarith)
      linarith
    have hpartk : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      unfold partKSeq
      exact Nat.floor_le (Real.rpow_nonneg hnPos.le _)
    have hBge : (n : ℝ) ^ (2 - ε / 2) / 2 ≤ ((boundBSeq ε n : Nat) : ℝ) := by
      have hf : (n : ℝ) ^ (2 - ε / 2) - 1 < ((boundBSeq ε n : Nat) : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (2 - ε / 2))
        unfold boundBSeq
        linarith
      linarith
    have hBpos : (0 : ℝ) < ((boundBSeq ε n : Nat) : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) ^ (2 - ε / 2) / 2 := by positivity
      linarith
    have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hnum : C0 * (((sizeBoundSeq ε n : Nat) : ℝ) * ((partKSeq ε n : Nat) : ℝ)) ≤
        C0 * ((2 * (n : ℝ) ^ (5 / 2 - ε)) * (n : ℝ) ^ (ε / 10)) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      exact mul_le_mul hsize hpartk (by positivity) (by positivity)
    have hden : Real.sqrt (n : ℝ) * ((n : ℝ) ^ (2 - ε / 2) / 2) ≤
        Real.sqrt (n : ℝ) * ((boundBSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_left hBge (Real.sqrt_nonneg _)
    have hdenPos : (0 : ℝ) < Real.sqrt (n : ℝ) * ((n : ℝ) ^ (2 - ε / 2) / 2) := by
      positivity
    calc C0 * (((sizeBoundSeq ε n : Nat) : ℝ) * ((partKSeq ε n : Nat) : ℝ)) /
          (Real.sqrt (n : ℝ) * ((boundBSeq ε n : Nat) : ℝ))
        ≤ C0 * ((2 * (n : ℝ) ^ (5 / 2 - ε)) * (n : ℝ) ^ (ε / 10)) /
          (Real.sqrt (n : ℝ) * ((n : ℝ) ^ (2 - ε / 2) / 2)) :=
          div_le_div₀ (by positivity) hnum hdenPos hden
      _ = (4 * C0) * ((n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) /
          ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (2 - ε / 2))) := by
          rw [hsqrt]; ring
      _ = (4 * C0) * (n : ℝ) ^ (-(2 * ε / 5)) := by
          congr 1
          rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos, ← Real.rpow_sub hnPos]
          congr 1
          ring

/-- DISCHARGED (REDUCTION): the cited weight-independent LTF random-restriction
bound (`MissingLemma_LTFWeightIndepRestriction`) implies mint_22's UNBOUNDED-weight
`MissingLemma_Thm45AvgCoverage ε` for all `0 < ε < 1`. -/
theorem thm45AvgCoverage_of_ltfWeightIndepRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hLTF : MissingLemma_LTFWeightIndepRestriction) :
    MissingLemma_Thm45AvgCoverage ε := by
  obtain ⟨C0, hC0, hbound⟩ := hLTF
  have hex : ∀ {n h : Nat} (C : XorThrThr2 n h),
      ∃ I : Finset (Fin n), I.card = partKSeq ε n ∧
        (sizeOf C ≤ sizeBoundSeq ε n →
          (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) /
              (2 : ℝ) ^ (n - I.card) ≤
            (boundBSeq ε n : ℝ) * errAvgUnbounded ε C0 n) := by
    intro n h C
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨∅, ?_, ?_⟩
      · simp [partKSeq, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < ε / 10))]
      · intro _
        have hzero : ∀ w : Spec (∅ : Finset (Fin 0)),
            nonConstCount C ∅ (extendSpec w) = 0 :=
          fun w => nonConstCount_eq_zero_of_n_zero C ∅ (extendSpec w)
        simp [hzero, errAvgUnbounded]
    · have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
      have hk0 : 0 < partKSeq ε n := partKSeq_pos_of_pos hε0 hnPos
      have hkn : partKSeq ε n ≤ n := partKSeq_le_self hε0 hε1 n
      set k := partKSeq ε n
      set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n))
      obtain ⟨I, hkI, havgNat⟩ := exists_avg_partition_nonConstCount_le_sum C hkn
      refine ⟨I, hkI, fun hC => ?_⟩
      rw [hkI]
      have hsplit : (∑ I' ∈ 𝒥, ∑ w : Spec I', nonConstCount C I' (extendSpec w)) =
          (∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.left.hidden j) I') +
          (∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.right.hidden j) I') := by
        have h1 : ∀ I' : Finset (Fin n),
            (∑ w : Spec I', nonConstCount C I' (extendSpec w)) =
            (∑ j : Fin h, gateBadSpecs (C.left.hidden j) I') +
            (∑ j : Fin h, gateBadSpecs (C.right.hidden j) I') := by
          intro I'
          have hs : (∑ w : Spec I', nonConstCount C I' (extendSpec w)) =
              (∑ w : Spec I', nonConstHiddenCount C.left I' (extendSpec w)) +
              (∑ w : Spec I', nonConstHiddenCount C.right I' (extendSpec w)) := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [hs, sum_nonConstHiddenCount_eq_sum_gateBadSpecs,
            sum_nonConstHiddenCount_eq_sum_gateBadSpecs]
        rw [Finset.sum_congr rfl (fun I' _ => h1 I'), Finset.sum_add_distrib,
          Finset.sum_comm, Finset.sum_comm (s := 𝒥)]
      have hside : ∀ (D : ThrThr2 n h),
          ((∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (D.hidden j) I' : ℕ) : ℝ) ≤
            (h : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
              (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)) := by
        intro D
        rw [Nat.cast_sum]
        calc (∑ j : Fin h, ((∑ I' ∈ 𝒥, gateBadSpecs (D.hidden j) I' : ℕ) : ℝ))
            ≤ ∑ _j : Fin h, (C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
                (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)) :=
              Finset.sum_le_sum (fun j _ => hbound (D.hidden j) hk0 hkn)
          _ = (h : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
                (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hineqR :
          (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) * (n.choose k : ℝ) ≤
            ((2 * h : ℕ) : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
              (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)) := by
        have hcast : (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) *
              (n.choose k : ℝ) ≤
            ((∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.left.hidden j) I' : ℕ) : ℝ) +
            ((∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.right.hidden j) I' : ℕ) : ℝ) := by
          have hNat : (∑ w : Spec I, nonConstCount C I (extendSpec w)) * (n.choose k) ≤
              (∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.left.hidden j) I') +
              (∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.right.hidden j) I') := by
            rw [← hsplit]; exact havgNat
          have hc : (((∑ w : Spec I, nonConstCount C I (extendSpec w)) *
                (n.choose k) : ℕ) : ℝ) ≤
              (((∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.left.hidden j) I') +
                (∑ j : Fin h, ∑ I' ∈ 𝒥, gateBadSpecs (C.right.hidden j) I') : ℕ) : ℝ) := by
            exact_mod_cast hNat
          simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using hc
        refine hcast.trans ?_
        have hLR := add_le_add (hside C.left) (hside C.right)
        refine hLR.trans_eq ?_
        push_cast; ring
      have hCnkPos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
      have h2Pos : (0 : ℝ) < (2 : ℝ) ^ (n - k) := by positivity
      have hBpos : 0 < boundBSeq ε n := boundBSeq_pos_of_pos hε1 hnPos
      have hBne : (boundBSeq ε n : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
      have h2h : 2 * h ≤ sizeBoundSeq ε n := by
        have hs : sizeOf C = 2 * h + 2 := rfl
        omega
      unfold errAvgUnbounded
      simp only [hn0, ↓reduceIte]
      have hrhs : (boundBSeq ε n : ℝ) *
          (C0 * ((sizeBoundSeq ε n : ℝ) * (k : ℝ)) /
            (Real.sqrt (n : ℝ) * (boundBSeq ε n : ℝ))) =
          ((sizeBoundSeq ε n : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ)))) := by
        field_simp
      rw [hrhs]
      calc (∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) / (2 : ℝ) ^ (n - k)
          = ((∑ w : Spec I, (nonConstCount C I (extendSpec w) : ℝ)) * (n.choose k : ℝ)) /
              ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
            field_simp
        _ ≤ (((2 * h : ℕ) : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
              (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ))) /
              ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) :=
            div_le_div_of_nonneg_right hineqR (by positivity)
        _ = ((2 * h : ℕ) : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ))) := by
            field_simp
        _ ≤ (sizeBoundSeq ε n : ℝ) * (C0 * ((k : ℝ) / Real.sqrt (n : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast h2h
  let part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n) :=
    fun C => Classical.choose (hex C)
  refine ⟨part, errAvgUnbounded ε C0,
    fun C => (Classical.choose_spec (hex C)).1,
    tendsto_errAvgUnbounded hε0 hε1 hC0,
    errAvgUnbounded_nonneg ε hC0,
    fun C hC => (Classical.choose_spec (hex C)).2 hC⟩

/-- DISCHARGED (REDUCTION corollary): `MissingLemma_LTFWeightIndepRestriction`
implies mint_22's UNBOUNDED-weight `MissingLemma_Thm45PartitionSelection ε`. -/
theorem thm45PartitionSelection_of_ltfWeightIndepRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hLTF : MissingLemma_LTFWeightIndepRestriction) :
    MissingLemma_Thm45PartitionSelection ε :=
  thm45_of_avgCoverage hε0 hε1
    (thm45AvgCoverage_of_ltfWeightIndepRestriction hε0 hε1 hLTF)

#print axioms thm45AvgCoverageBounded_artifact
#print axioms thm45PartitionSelectionBounded_artifact
#print axioms thm45AvgCoverageUniform_discharged
#print axioms thm45PartitionSelectionUniform_discharged
#print axioms thm45AvgCoverageBounded_of_uniform
#print axioms thm45AvgCoverage_of_ltfWeightIndepRestriction
#print axioms thm45PartitionSelection_of_ltfWeightIndepRestriction

end Mint26

end FrontierB3bMint
