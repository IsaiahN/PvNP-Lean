/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_40.

  VERDICT: FIELD CLOSED — `MissingLemma_LTFWeightIndepRestriction`
  (Mint26) is inhabited by Kane–Williams import, and the UNCONDITIONAL
  Thm 4.5 (both forms) follows by the discharged Mint26 reductions.

  TARGET: `Mint26.MissingLemma_LTFWeightIndepRestriction` (Peres 2004 /
  Kane 2014 / CTW STOC2026 weight-independent random-restriction
  non-constancy bound for arbitrary-weight LTFs: average non-constancy
  over `k`-partitions ≤ `C0 · k / √n`).

  IMPORT: cslib-frontier
  `CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction.sum_card_not_forcedToConst_ltfEval_le`
  (Kane–Williams Lemma 1.1, Gate Random Restriction Lemma):
  for `a : ι → ℝ`, `θ : ℝ`, live sets `B : Ω → Finset ι` with
  `#{ω | i ∈ B ω} ≤ p · |Ω|` for every `i ∈ ltfSupport a`,
  `∑ ω, #{w | ¬ ForcedToConst (ltfEval a θ) (B ω) w}
    ≤ |Ω| · 2^{|ι|} · (4 · p · √(#(ltfSupport a)))`.

  BRIDGES (all discharged below; B1–B4 per papers/cslib_scan_integrated.md
  MATH-LEVEL MATCHES):
  * B1 `ThrGate → ltfEval` (`aᵢ = (g.w i : ℝ)`, `θ = (g.t : ℝ)`):
    `thrGate_eval_eq_ltfEval` (decide congruence through the Int→ℝ cast).
  * B2 fiber count: `card_not_forced_eq`:
    `#{w | ¬ForcedToConst (ltfEval a θ) I w} = 2^{|I|} · gateBadSpecs g I`
    (Spec I ≅ fixed coords — the fiber over a spec is exactly
    `Column n I (extendSpec s)`, of card `2^{|I|}` by `column_card_eq`;
    `GateNonConstOnColumn ↔ ¬ForcedToConst` by
    `gateNonConst_iff_not_forced`).
  * B3 `powersetCard k ↔ {S // card = k}` at `p = k/n`:
    `card_kSubsets_eq_choose` + `card_kSubsets_mem_eq` (re-proved;
    cslib's `RandomRestrictionAlg` version is private).
  * B4 `√#supp ≤ √n`: `sqrt_ltfSupport_card_le` (`ltfSupport ⊆ univ`).

  Then `missingLemma_ltfWeightIndepRestriction_discharged` applies the
  Kane–Williams lemma at `Ω = {S : Finset (Fin n) // S.card = k}`,
  `B ω = ω.val`, `p = k/n`, `C0 = 4`, and the Mint26 reductions give the
  UNCONDITIONAL `MissingLemma_Thm45AvgCoverage ε` and
  `MissingLemma_Thm45PartitionSelection ε` for all `0 < ε < 1`
  (`thm45AvgCoverage_unconditional`,
  `thm45PartitionSelection_unconditional`).

  dial_70 task 4 (OrDegree template): already done in mint_38
  (`or_degree_ge_card` via `card_le_totalDegree_of_eval_eq_or`);
  not repeated here.

  No P=NP / P!=NP claim. 0 sorryAx, trio axioms.
-/
import FrontierB3bMint26
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction

namespace FrontierB3bMint

open FrontierB3bShadow
open Finset
open Filter

open Cslib.Circuits.Boolean.WeightedThreshold

namespace Mint40

/-! ## B1: ThrGate → ltfEval -/

/-- B1: a `ThrGate` evaluates as the real-weight `ltfEval` at the
`Int → ℝ` cast of its weights and threshold. -/
theorem thrGate_eval_eq_ltfEval {n : Nat} (g : ThrGate n) (x : Fin n → Bool) :
    g.eval x = ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ) x := by
  have hsum : ((∑ i, g.w i * (if x i then (1 : ℤ) else 0) : ℤ) : ℝ) =
      ∑ i, (g.w i : ℝ) * (x i).toNat := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    cases hxi : x i <;> simp
  unfold ThrGate.eval ltfEval
  rw [← hsum]
  congr 1
  simp only [Int.cast_le]

/-! ## B2: fiber count -/

/-- B2 (equivalence half): a gate is non-constant on a column iff the
corresponding `ltfEval` is not forced to a constant at any extension of
the column's outside values. -/
theorem gateNonConst_iff_not_forced {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    GateNonConstOnColumn g (Column n I z) ↔
      ¬ ForcedToConst (ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ)) I z := by
  have hcol : ∀ u : Fin n → Bool, restrictUpdate I z u ∈ Column n I z := by
    intro u
    rw [mem_column]
    intro i hi
    simp [restrictUpdate, hi]
  have hcompl : ∀ x ∈ Column n I z, restrictUpdate I z x = x := by
    intro x hx
    funext i
    by_cases hi : i ∈ I
    · simp [restrictUpdate, hi]
    · have hxi : x i = z i := (mem_column.mp hx) i hi
      simp [restrictUpdate, hi, hxi]
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩ hforced
    obtain ⟨c, hc⟩ := hforced
    have h1 : ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ) x = c := by
      rw [← hcompl x hx]
      exact hc x
    have h2 : ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ) y = c := by
      rw [← hcompl y hy]
      exact hc y
    rw [← thrGate_eval_eq_ltfEval g x] at h1
    rw [← thrGate_eval_eq_ltfEval g y] at h2
    exact hne (h1.trans h2.symm)
  · intro hnot
    by_contra h
    push Not at h
    refine hnot ⟨ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ) z, fun u => ?_⟩
    rw [← thrGate_eval_eq_ltfEval g (restrictUpdate I z u),
      ← thrGate_eval_eq_ltfEval g z]
    exact h _ (hcol u) _ (by rw [mem_column]; intro i _; rfl)

/-- B2 (counting half): the number of full assignments not forcing the
gate to a constant on the live set `I` is `2^{|I|}` times the number of
bad specs (fiber over a spec = the spec's column). -/
theorem card_not_forced_eq {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Fin n → Bool =>
      ¬ ForcedToConst (ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ)) I w)).card
      = 2 ^ I.card * gateBadSpecs g I := by
  classical
  have hfiber : ∀ s : Spec I,
      ((Finset.univ.filter (fun w : Fin n → Bool =>
        ¬ ForcedToConst (ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ)) I w)).filter
          (fun w => (fun j : {i // i ∉ I} => w j.1) = s)).card
        = if GateNonConstOnColumn g (Column n I (extendSpec s))
            then 2 ^ I.card else 0 := by
    intro s
    split_ifs with hnc
    · have hset : (Finset.univ.filter (fun w : Fin n → Bool =>
            ¬ ForcedToConst (ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ)) I w)).filter
            (fun w => (fun j : {i // i ∉ I} => w j.1) = s)
          = Column n I (extendSpec s) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hnot, hfs⟩
          rw [mem_column]
          intro i hi
          rw [extendSpec_apply s hi]
          exact congrFun hfs ⟨i, hi⟩
        · intro hw
          have hfs : (fun j : {i // i ∉ I} => w j.1) = s := by
            funext ⟨i, hi⟩
            show w i = s ⟨i, hi⟩
            rw [← extendSpec_apply s hi]
            exact (mem_column.mp hw) i hi
          have hCol : Column n I w = Column n I (extendSpec s) :=
            column_congr (fun i hi => (mem_column.mp hw) i hi)
          have hncW : GateNonConstOnColumn g (Column n I w) := by
            rw [hCol]
            exact hnc
          exact ⟨(gateNonConst_iff_not_forced g I w).mp hncW, hfs⟩
      rw [hset]
      exact column_card_eq I (extendSpec s)
    · rw [Finset.filter_false_of_mem, Finset.card_empty]
      intro w hw hfs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hwcol : w ∈ Column n I (extendSpec s) := by
        rw [mem_column]
        intro i hi
        rw [extendSpec_apply s hi]
        exact congrFun hfs ⟨i, hi⟩
      have hCol : Column n I w = Column n I (extendSpec s) :=
        column_congr (fun i hi => (mem_column.mp hwcol) i hi)
      have hncW : GateNonConstOnColumn g (Column n I w) :=
        (gateNonConst_iff_not_forced g I w).mpr hw
      rw [hCol] at hncW
      exact hnc hncW
  have hfib : (Finset.univ.filter (fun w : Fin n → Bool =>
        ¬ ForcedToConst (ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ)) I w)).card
      = ∑ s : Spec I,
          (((Finset.univ.filter (fun w : Fin n → Bool =>
            ¬ ForcedToConst (ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ)) I w)).filter
              (fun w => (fun j : {i // i ∉ I} => w j.1) = s)).card) :=
    Finset.card_eq_sum_card_fiberwise
      (f := fun w : Fin n → Bool => (fun j : {i // i ∉ I} => w j.1))
      (fun w _ => Finset.mem_univ _)
  rw [hfib]
  rw [Finset.sum_congr rfl (fun s _ => hfiber s)]
  unfold gateBadSpecs
  rw [← Finset.sum_filter, Finset.sum_const]
  simp only [nsmul_eq_mul, Nat.cast_id, mul_comm]

/-! ## B3: powersetCard k ↔ {S // card = k} -/

/-- B3 (index set): the `k`-subsets of `Fin n` number `n.choose k`. -/
theorem card_kSubsets_eq_choose (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
    (Finset.univ : Finset (Fin n)).powersetCard k by ext S; simp,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- B3 (averaging factor): every coordinate lies in exactly
`(k/n) · #{S // card = k}` of the `k`-subsets (re-proved; cslib's
`RandomRestrictionAlg.card_kSubsets_mem_eq` is private). -/
theorem card_kSubsets_mem_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (i : Fin n) :
    (#{ω : {S : Finset (Fin n) // S.card = k} | i ∈ ω.val} : ℝ) =
      ((k : ℝ) / (n : ℝ)) * (Fintype.card {S : Finset (Fin n) // S.card = k} : ℝ) := by
  rw [card_kSubsets_eq_choose]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h0 : (Finset.univ.filter fun ω : {S : Finset (Fin n) // S.card = 0} => i ∈ ω.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨S, hS⟩ _ => by simp [Finset.card_eq_zero.mp hS]
    simp [h0]
  · have hbij : #{ω : {S : Finset (Fin n) // S.card = k} | i ∈ ω.val} =
        #(((Finset.univ : Finset (Fin n)).erase i).powersetCard (k - 1)) :=
      Finset.card_bij (fun ω _ => ω.val.erase i)
        (fun ω hω => Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase i (Finset.subset_univ _),
           by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hω).2, ω.property]⟩)
        (fun _ h₁ _ h₂ h => Subtype.ext <| by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h])
        (fun T hT =>
          have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
          have hnot : i ∉ T := fun hi => (Finset.mem_erase.mp (hsub hi)).1 rfl
          ⟨⟨insert i T, by rw [Finset.card_insert_of_notMem hnot, hcard]; omega⟩,
            by simp, Finset.erase_insert hnot⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
    match n, k, hn, hkpos with
    | n' + 1, k' + 1, _, _ =>
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n' k' :
        (n' + 1) * n'.choose k' = (k' + 1) * (n' + 1).choose (k' + 1))

/-! ## B4: √#supp ≤ √n -/

/-- B4: the ltf support is contained in `univ`. -/
theorem sqrt_ltfSupport_card_le {n : Nat} (a : Fin n → ℝ) :
    Real.sqrt #(ltfSupport a) ≤ Real.sqrt (n : ℝ) := by
  apply Real.sqrt_le_sqrt
  have h : #(ltfSupport a) ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (ltfSupport a)
  exact_mod_cast h

/-! ## Main: Mint26 field inhabited + unconditional Thm 4.5 -/

/-- FIELD CLOSED: cslib's Kane–Williams Gate Random Restriction Lemma
(`sum_card_not_forcedToConst_ltfEval_le`, Lemma 1.1, `C0 = 4`) inhabits
`MissingLemma_LTFWeightIndepRestriction` via bridges B1–B4. -/
theorem missingLemma_ltfWeightIndepRestriction_discharged :
    Mint26.MissingLemma_LTFWeightIndepRestriction := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro n k g hk0 hkn
  have hn : 0 < n := lt_of_lt_of_le hk0 hkn
  set a : Fin n → ℝ := fun i => (g.w i : ℝ) with hadef
  set θ : ℝ := (g.t : ℝ) with hθdef
  set Ω := {S : Finset (Fin n) // S.card = k} with hΩdef
  have hcardΩ : Fintype.card Ω = n.choose k := card_kSubsets_eq_choose n k
  have hp : ∀ i ∈ ltfSupport a,
      (#{ω : Ω | i ∈ ω.val} : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (Fintype.card Ω : ℝ) :=
    fun i _ => (card_kSubsets_mem_eq hn hkn i).le
  have hKW := sum_card_not_forcedToConst_ltfEval_le a θ (fun ω : Ω => ω.val) hp
  have hLHS : (∑ ω : Ω, (#{w : Fin n → Bool | ¬ ForcedToConst (ltfEval a θ) ω.val w} : ℝ))
      = (2 : ℝ) ^ k *
        ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            gateBadSpecs g I : ℕ) : ℝ) := by
    have hterm : ∀ ω : Ω,
        (#{w : Fin n → Bool | ¬ ForcedToConst (ltfEval a θ) ω.val w} : ℝ)
          = (2 : ℝ) ^ k * (gateBadSpecs g ω.val : ℝ) := by
      intro ω
      have h1 := card_not_forced_eq g ω.val
      rw [ω.property] at h1
      have h2 : ltfEval a θ = ltfEval (fun i => (g.w i : ℝ)) (g.t : ℝ) := rfl
      rw [h2]
      have h3 : (#{w : Fin n → Bool | ¬ ForcedToConst (ltfEval a θ) ω.val w} : ℝ)
          = ((2 ^ k * gateBadSpecs g ω.val : ℕ) : ℝ) := by exact_mod_cast h1
      rw [h3]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl (fun ω _ => hterm ω), ← Finset.mul_sum]
    congr 1
    have hsub : (∑ ω : Ω, (gateBadSpecs g ω.val : ℝ))
        = (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            (gateBadSpecs g I : ℝ)) := by
      apply Finset.sum_bij (fun ω _ => ω.val)
      · intro ω _
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, ω.property⟩
      · intro I₁ _ I₂ _ h
        exact Subtype.ext h
      · intro I hI
        exact ⟨⟨I, (Finset.mem_powersetCard.mp hI).2⟩, Finset.mem_univ _, rfl⟩
      · intro ω _
        rfl
    rw [hsub, ← Nat.cast_sum]
  rw [hLHS] at hKW
  simp only [hcardΩ, Fintype.card_fin] at hKW
  have hsupp : Real.sqrt #(ltfSupport a) ≤ Real.sqrt (n : ℝ) :=
    sqrt_ltfSupport_card_le a
  have hfactor : (4 : ℝ) * ((k : ℝ) / (n : ℝ)) * Real.sqrt #(ltfSupport a) ≤
      (4 : ℝ) * ((k : ℝ) / (n : ℝ)) * Real.sqrt (n : ℝ) := by
    apply mul_le_mul_of_nonneg_left hsupp
    positivity
  have hKW' : (2 : ℝ) ^ k *
        ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            gateBadSpecs g I : ℕ) : ℝ)
      ≤ ((n.choose k : ℕ) : ℝ) * (2 : ℝ) ^ n *
        ((4 : ℝ) * ((k : ℝ) / (n : ℝ)) * Real.sqrt (n : ℝ)) := by
    refine hKW.trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hfactor)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hkk : (k : ℝ) / Real.sqrt (n : ℝ) = ((k : ℝ) / (n : ℝ)) * Real.sqrt (n : ℝ) := by
    rw [div_eq_iff hrpos.ne', mul_assoc, Real.mul_self_sqrt (by positivity)]
    exact (div_mul_cancel₀ _ hnR.ne').symm
  have heq : (2 : ℝ) ^ k *
        ((4 : ℝ) * ((k : ℝ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (n - k) *
          ((n.choose k : ℕ) : ℝ))
      = ((n.choose k : ℕ) : ℝ) * (2 : ℝ) ^ n *
        ((4 : ℝ) * ((k : ℝ) / (n : ℝ)) * Real.sqrt (n : ℝ)) := by
    rw [h2n, hkk]
    ring
  have hfinal : ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        gateBadSpecs g I : ℕ) : ℝ)
      ≤ (4 : ℝ) * ((k : ℝ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (n - k) *
        ((n.choose k : ℕ) : ℝ) :=
    le_of_mul_le_mul_left (hKW'.trans_eq heq.symm) (by positivity)
  exact hfinal

/-- UNCONDITIONAL Thm 4.5 (average coverage), `0 < ε < 1`. -/
theorem thm45AvgCoverage_unconditional {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    MissingLemma_Thm45AvgCoverage ε :=
  Mint26.thm45AvgCoverage_of_ltfWeightIndepRestriction hε0 hε1
    missingLemma_ltfWeightIndepRestriction_discharged

/-- UNCONDITIONAL Thm 4.5 (partition selection), `0 < ε < 1`. -/
theorem thm45PartitionSelection_unconditional {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    MissingLemma_Thm45PartitionSelection ε :=
  Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction hε0 hε1
    missingLemma_ltfWeightIndepRestriction_discharged

#print axioms thrGate_eval_eq_ltfEval
#print axioms gateNonConst_iff_not_forced
#print axioms card_not_forced_eq
#print axioms card_kSubsets_eq_choose
#print axioms card_kSubsets_mem_eq
#print axioms sqrt_ltfSupport_card_le
#print axioms missingLemma_ltfWeightIndepRestriction_discharged
#print axioms thm45AvgCoverage_unconditional
#print axioms thm45PartitionSelection_unconditional

end Mint40

end FrontierB3bMint
