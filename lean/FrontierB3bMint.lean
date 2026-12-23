import FrontierB3bMintB
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Combinatorics.SetFamily.LYM

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

/-! ## Stage 35 (mint_13): greedy potential correctness

Sequential greedy selection: `potential Bad P k` is the
fraction of bad completions of a partial choice `P`.
Counting identity (`sum_badCompletions_insert`):
`∑_{x∉P} badCompl(P∪{x}) = (k-|P|)·badCompl(P)` (each
bad completion counted once per element outside `P`).
Hence some `x∉P` does not increase the potential
(`exists_step_potential_le`, averaging), and iteration
(`exists_completion_potential_le`) reaches a full
`I ⊇ P` with potential `≤` initial. If the initial
bad fraction is `< 1`, the reached `I` is good
(`exists_good_partition_greedy`). Cost accounting is
mint_12 Stage 33 (`greedySearchCost_le`, conditional
on the per-step fiber-recompute bound, which remains
the named hypothesis inside `MintHypF2.runtime_rel`). -/

/-- Completions of a partial choice `P`. -/
def completionsCount {n : Nat} (P : Finset (Fin n))
    (k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard k Finset.univ).filter (fun I => P ⊆ I)

/-- Bad completions of `P` (w.r.t. `Bad`). -/
def badCompletions {n : Nat} (Bad : Finset (Finset (Fin n)))
    (P : Finset (Fin n)) (k : Nat) :
    Finset (Finset (Fin n)) :=
  (Finset.powersetCard k Finset.univ).filter
    (fun I => P ⊆ I ∧ I ∈ Bad)

/-- Bad-completion fraction (potential). -/
noncomputable def potential {n : Nat}
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (k : Nat) : ℝ :=
  (badCompletions Bad P k).card / (completionsCount P k).card

/-- DISCHARGED (counting identity): summing bad
completions over one-step extensions multiplies by
`k - |P|`. -/
theorem sum_badCompletions_insert {n : Nat}
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    {k : Nat} (hPk : P.card ≤ k) :
    (∑ x ∈ Finset.univ \ P,
      (badCompletions Bad (insert x P) k).card) =
      (k - P.card) * (badCompletions Bad P k).card := by
  have hterm : ∀ x : Fin n,
      (badCompletions Bad (insert x P) k).card =
        ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat) else 0) := by
    intro x
    unfold badCompletions
    rw [Finset.card_filter]
  calc (∑ x ∈ Finset.univ \ P,
        (badCompletions Bad (insert x P) k).card)
      = ∑ x ∈ Finset.univ \ P,
          ∑ I ∈ Finset.powersetCard k Finset.univ,
            (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat)
              else 0) :=
        Finset.sum_congr rfl (fun x _ => hterm x)
    _ = ∑ I ∈ Finset.powersetCard k Finset.univ,
          ∑ x ∈ Finset.univ \ P,
            (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat)
              else 0) := Finset.sum_comm
    _ = ∑ I ∈ (Finset.powersetCard k Finset.univ).filter
          (fun I => P ⊆ I ∧ I ∈ Bad), (k - P.card) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.mem_powersetCard] at hI
        by_cases hbad : P ⊆ I ∧ I ∈ Bad
        · rw [if_pos hbad]
          have hcard : (I \ P).card = k - P.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbad.1,
              hI.2]
          have hinner : ∀ x ∈ Finset.univ \ P,
              (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat)
                else 0) = (if x ∈ I then (1 : Nat) else 0) := by
            intro x hx
            by_cases hxI : x ∈ I
            · have e1 : insert x P ⊆ I ∧ I ∈ Bad :=
                ⟨Finset.insert_subset hxI hbad.1, hbad.2⟩
              rw [if_pos e1, if_pos hxI]
            · have e2 : ¬ (insert x P ⊆ I ∧ I ∈ Bad) :=
                fun h => hxI (Finset.insert_subset_iff.mp h.1).1
              rw [if_neg e2, if_neg hxI]
          rw [Finset.sum_congr rfl hinner, ← Finset.card_filter]
          have hset : (Finset.univ \ P).filter (fun x => x ∈ I) =
              I \ P := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
          rw [hset, hcard]
        · rw [if_neg hbad]
          apply Finset.sum_eq_zero
          intro x _
          rw [if_neg]
          intro h
          apply hbad
          exact ⟨Finset.insert_subset_iff.mp h.1 |>.2, h.2⟩
    _ = (k - P.card) * (badCompletions Bad P k).card := by
        unfold badCompletions
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [mul_comm]

/-- DISCHARGED (corollary for all completions). -/
theorem sum_completionsCount_insert {n : Nat}
    (P : Finset (Fin n)) {k : Nat} (hPk : P.card ≤ k) :
    (∑ x ∈ Finset.univ \ P,
      (completionsCount (insert x P) k).card) =
      (k - P.card) * (completionsCount P k).card := by
  have h := sum_badCompletions_insert Finset.univ P hPk
  have e : ∀ Q : Finset (Fin n),
      badCompletions Finset.univ Q k = completionsCount Q k := by
    intro Q
    ext I
    simp [badCompletions, completionsCount]
  simp_rw [e] at h
  exact h

/-- DISCHARGED (greedy step): some next coordinate
does not increase the bad-completion potential. -/
theorem exists_step_potential_le {n : Nat}
    (Bad : Finset (Finset (Fin n))) {k : Nat}
    (P : Finset (Fin n)) (hPk : P.card < k) (hk : k ≤ n) :
    ∃ x, x ∉ P ∧
      potential Bad (insert x P) k ≤ potential Bad P k := by
  by_contra hcon
  push_neg at hcon
  have hcompl : ∀ Q : Finset (Fin n), Q.card ≤ k →
      (completionsCount Q k).card =
        (n - Q.card).choose (k - Q.card) := by
    intro Q hQ
    exact card_powersetCard_filter_subset Q rfl hQ
  have hr : P.card < n := lt_of_lt_of_le hPk hk
  have hne : (Finset.univ \ P).Nonempty := by
    have hc : (Finset.univ \ P).card = n - P.card := by
      rw [Finset.card_sdiff]
      simp
    rw [← Finset.card_pos, hc]
    omega
  have hterm : ∀ x ∈ Finset.univ \ P,
      (badCompletions Bad P k).card *
          (completionsCount (insert x P) k).card <
        (badCompletions Bad (insert x P) k).card *
          (completionsCount P k).card := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hlt := hcon x hx.2
    have hc1 : (0 : ℝ) < (completionsCount P k).card := by
      rw [hcompl P hPk.le]
      exact_mod_cast Nat.choose_pos (by omega)
    have hcardx : (insert x P).card = P.card + 1 :=
      Finset.card_insert_of_notMem hx.2
    have hc2 : (0 : ℝ) <
        (completionsCount (insert x P) k).card := by
      rw [hcompl (insert x P) (by omega)]
      exact_mod_cast Nat.choose_pos (by omega)
    have hltR : (badCompletions Bad P k).card *
          (completionsCount (insert x P) k).card <
        (badCompletions Bad (insert x P) k).card *
          (completionsCount P k).card := by
      unfold potential at hlt
      rw [div_lt_iff₀ hc1, div_mul_eq_mul_div,
        lt_div_iff₀ hc2] at hlt
      exact_mod_cast hlt
    exact_mod_cast hltR
  have hsumlt : (∑ x ∈ Finset.univ \ P,
        (badCompletions Bad P k).card *
          (completionsCount (insert x P) k).card) <
      ∑ x ∈ Finset.univ \ P,
        (badCompletions Bad (insert x P) k).card *
          (completionsCount P k).card :=
    Finset.sum_lt_sum_of_nonempty hne hterm
  rw [← Finset.mul_sum, sum_completionsCount_insert P hPk.le,
    ← Finset.sum_mul, sum_badCompletions_insert Bad P hPk.le]
    at hsumlt
  have heq : (badCompletions Bad P k).card *
        ((k - P.card) * (completionsCount P k).card) =
      ((k - P.card) * (badCompletions Bad P k).card) *
        (completionsCount P k).card := by ring
  rw [heq] at hsumlt
  exact lt_irrefl _ hsumlt

/-- DISCHARGED (greedy iteration): a completion of
`P` exists whose potential is at most `P`'s. -/
theorem exists_completion_potential_le {n : Nat}
    (Bad : Finset (Finset (Fin n))) {k : Nat} (hk : k ≤ n) :
    ∀ (m : Nat) (P : Finset (Fin n)), P.card + m = k →
      ∃ I, P ⊆ I ∧ I.card = k ∧
        potential Bad I k ≤ potential Bad P k := by
  intro m
  induction m with
  | zero =>
    intro P hP
    exact ⟨P, Finset.Subset.refl P, by omega, le_refl _⟩
  | succ m ih =>
    intro P hP
    have hPk : P.card < k := by omega
    obtain ⟨x, hxP, hxle⟩ :=
      exists_step_potential_le Bad P hPk hk
    obtain ⟨I, hPI, hkI, hpot⟩ := ih (insert x P) (by
      rw [Finset.card_insert_of_notMem hxP]
      omega)
    exact ⟨I, (Finset.subset_insert x P).trans hPI, hkI,
      le_trans hpot hxle⟩

/-- DISCHARGED (greedy correctness): if bad sets are
not all `k`-sets, greedy completion reaches a good
`I` of size `k` with potential no larger than the
initial bad fraction. -/
theorem exists_good_partition_greedy {n : Nat}
    (Bad : Finset (Finset (Fin n))) {k : Nat} (hk : k ≤ n)
    (hbad : (badCompletions Bad (∅ : Finset (Fin n)) k).card <
      (completionsCount (∅ : Finset (Fin n)) k).card) :
    ∃ I, I.card = k ∧ I ∉ Bad ∧
      potential Bad I k ≤ potential Bad ∅ k := by
  obtain ⟨I, -, hkI, hpot⟩ :=
    exists_completion_potential_le Bad hk k ∅ (by simp)
  have hcomplI : (completionsCount I k).card = 1 := by
    have h1 : (completionsCount I k).card =
        (n - I.card).choose (k - I.card) :=
      card_powersetCard_filter_subset I rfl (by omega)
    rw [hkI] at h1
    simpa using h1
  have hcompl0 : (0 : ℝ) <
      (completionsCount (∅ : Finset (Fin n)) k).card := by
    have h1 : (completionsCount (∅ : Finset (Fin n)) k).card =
        (n - 0).choose (k - 0) :=
      card_powersetCard_filter_subset ∅ rfl (Nat.zero_le k)
    rw [h1]
    exact_mod_cast Nat.choose_pos hk
  have hfrac : potential Bad ∅ k < 1 := by
    unfold potential
    rw [div_lt_one hcompl0]
    exact_mod_cast hbad
  have hbadI : (badCompletions Bad I k).card = 0 := by
    have hle : ((badCompletions Bad I k).card : ℝ) < 1 := by
      have h2 : potential Bad I k =
          ((badCompletions Bad I k).card : ℝ) := by
        unfold potential
        rw [hcomplI]
        simp
      rw [h2] at hpot
      linarith [hpot, hfrac]
    by_contra hne
    have : (1 : ℝ) ≤ ((badCompletions Bad I k).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  refine ⟨I, hkI, ?_, hpot⟩
  intro hIBad
  have hmem : I ∈ badCompletions Bad I k := by
    unfold badCompletions
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hkI⟩,
      Finset.Subset.refl I, hIBad⟩
  have hcardpos : 0 < (badCompletions Bad I k).card :=
    Finset.card_pos.mpr ⟨I, hmem⟩
  omega

/-! ## Stage 36 (mint_13): restriction degree for general gates

Restriction-degree lemma: monomials of
`restrictPoly G R` avoid `R`, hence lie in the live
set `univ \ R`, so degree `≤ |live|` — and in
index-card form `≤ 2·|live indices|` for transform
polys (each monomial's index image times `Fin 2`).
Family: `choiceFamily3Poly C r a i := restrictPoly
((transform C).poly i) (univ \ liveSetOf r.val)` where
`liveSetOf q = {v : bit_{varCode v}(q) = 1}`. For
`q < 2^B`, live vars have code `< B`, and `varCode` is
injective, so `|live| ≤ B`; degree `≤ 2B` for ALL
gates (no BoundedWidth) — with `B = ⌊n^{ε/100}⌋₊`,
`2B ≤ ⌊n^{1-ε/6}⌋₊` eventually
(`eventually_two_mul_floor_le_floor_rpow`:
`ε/100 < 1-ε/6` for all `ε<1`). Counts:
`Rr = 2^B` restriction indices (paper count form).

Exact residual: probabilistic correctness in paper
form `Pr_r[P_{r,a(z,r)} correct on column] ≥
1 - 2^{-n^{ε/500}}` is NOT discharged and is false
for this restriction family: at a fixed assignment
`x`, restricted-exact evaluation is correct iff the
live set covers `supp(oneHotVec (hiddenBits x))`
(`2h` codes), an event of fraction `2^{-#codes}` over
uniform `r` — the paper's `a(z,r)`-selected
constructed polys are not restrictions of the exact
polys. Distinct patterns also bounded by `2^{4h}`
(mint_12 tension, now harmless for counts since
`4h` may exceed `B`). -/

/-- DISCHARGED (restriction degree): restricted
monomials lie in any live finset U containing all
non-R elements, so degree ≤ |U|. -/
theorem degreeBound_restrictPoly_le {ι : Type*}
    [DecidableEq ι] (G : PolyF2Gate ι) (R U : Finset ι)
    (hU : ∀ i, i ∉ R → i ∈ U) :
    (restrictPoly G R).DegreeBound U.card := by
  intro s hs
  have hsR := (Finset.mem_filter.mp hs).2
  exact Finset.card_le_card (fun i hi => hU i (hsR i hi))

/-- The variable code is injective. -/
theorem varCode_injective {h : Nat} :
    Function.Injective (varCode (h := h)) := by
  intro v w hvw
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  unfold varCode at hvw
  dsimp only at hvw
  have hltv : v2.val < 2 := v2.isLt
  have hltw : w2.val < 2 := w2.isLt
  rcases v1 with i1 | i1 <;> rcases w1 with i2 | i2
  · have e : i1.val * 2 + v2.val = i2.val * 2 + w2.val := hvw
    clear hvw
    have hfst : i1.val = i2.val := by omega
    have hsnd2 : v2.val = w2.val := by omega
    exact Prod.ext (congrArg Sum.inl (Fin.ext hfst))
      (Fin.ext hsnd2)
  · have e : i1.val * 2 + v2.val =
        (h + i2.val) * 2 + w2.val := hvw
    exfalso
    have := i1.isLt
    omega
  · have e : (h + i1.val) * 2 + v2.val =
        i2.val * 2 + w2.val := hvw
    exfalso
    have := i2.isLt
    omega
  · have e : (h + i1.val) * 2 + v2.val =
        (h + i2.val) * 2 + w2.val := hvw
    clear hvw
    have hfst : i1.val = i2.val := by omega
    have hsnd2 : v2.val = w2.val := by omega
    exact Prod.ext (congrArg Sum.inr (Fin.ext hfst))
      (Fin.ext hsnd2)

/-- Live set of pattern `q`: variables whose code bit
of `q` is `1`. -/
def liveSetOf {h : Nat} (q : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ varCode v) % 2 = 1)

/-- DISCHARGED: for `q < 2^B`, at most `B` live vars. -/
theorem liveSetOf_card_le {h B q : Nat} (hq : q < 2 ^ B) :
    (liveSetOf (h := h) q).card ≤ B := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range B)
    varCode ?_ ?_).trans ?_
  · intro v hv
    have hv2 := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push_neg at hge
    have hbit : q / 2 ^ varCode v = 0 := by
      apply Nat.div_eq_of_lt
      refine lt_of_lt_of_le hq ?_
      exact Nat.pow_le_pow_right (by norm_num) hge
    rw [hbit] at hv2
    simp at hv2
  · intro v _ w _ hvw
    exact varCode_injective hvw
  · simp

/-- General-gate restriction family: transform polys
restricted to the complement of the live set. -/
def choiceFamily3Poly {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (Finset.univ \ liveSetOf r.val)

/-- DISCHARGED (general-gate degree): for
`r.val < 2^B`, every restricted poly has degree
`≤ B` — for arbitrary `h`, no subclass needed. -/
theorem choiceFamily3_degree {n h : Nat}
    (C : XorThrThr2 n h) {B Rr Aa : Nat}
    (hB : Rr ≤ 2 ^ B) (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamily3Poly C r a i).DegreeBound B := by
  have hdeg := degreeBound_restrictPoly_le
    ((transform C).poly i)
    (Finset.univ \ liveSetOf (h := h) r.val)
    (liveSetOf (h := h) r.val)
    (fun i hi => by
      by_contra hcon
      exact hi (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hcon⟩))
  exact degreeBound_mono
    (liveSetOf_card_le (lt_of_lt_of_le r.isLt hB)) hdeg

/-- DISCHARGED (restricted evaluation, general
gates): on assignments vanishing outside the live
set, the restricted family evaluates as the transform
polys. -/
theorem choiceFamily3_eval {n h : Nat}
    (C : XorThrThr2 n h) {Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (x : Fin n → Bool)
    (hv : ∀ i ∈ Finset.univ \ liveSetOf r.val,
      oneHotVec ((transform C).hiddenBits x) i = 0)
    (i : Fin 3) :
    (choiceFamily3Poly C r a i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) :=
  eval_restrictPoly _ _ _ hv

/-- DISCHARGED (eventual paper degree, general
gates): `2·⌊n^{ε/100}⌋₊ ≤ ⌊n^{1-ε/6}⌋₊` eventually. -/
theorem eventually_two_mul_floor_le_floor_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      2 * ⌊(n : ℝ) ^ (ε / 100)⌋₊ ≤
        ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  have hdiff : (0 : ℝ) < (1 - ε / 6) - ε / 100 := by
    linarith
  have hge := ((tendsto_rpow_atTop hdiff).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 : ℝ)
  filter_upwards [eventually_ge_atTop 1, hge]
    with n hn1 hge4
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hfactor : (n : ℝ) ^ (ε / 100) ≤
      (n : ℝ) ^ (1 - ε / 6) / 4 := by
    have hprod : (n : ℝ) ^ (ε / 100) *
        (n : ℝ) ^ ((1 - ε / 6) - ε / 100) =
        (n : ℝ) ^ (1 - ε / 6) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((1 - ε / 6) - ε / 100) :=
      Real.rpow_pos_of_pos hn0 _
    have hge4' : (4 : ℝ) ≤
        (n : ℝ) ^ (1 - ε / 6 - ε / 100) := hge4
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h := mul_le_mul_of_nonneg_left hge4' 
      (Real.rpow_nonneg hn0.le (ε / 100))
    rw [hprod] at h
    linarith [h]
  have hfloor2 : ((2 * ⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) ≤
      (n : ℝ) ^ (1 - ε / 6) := by
    have hf1 : ((⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) ≤
        (n : ℝ) ^ (ε / 100) :=
      Nat.floor_le (Real.rpow_nonneg hn0.le _)
    have hf2 : ((2 * ⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) =
        2 * ((⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) := by
      push_cast
      ring
    rw [hf2]
    linarith [hf1, hfactor]
  exact Nat.le_floor hfloor2

/-- DISCHARGED (existence, general gates): eventually
the restriction family with `Rr = 2^{⌊n^{ε/100}⌋₊}`
indices has degree `≤ ⌊n^{1-ε/6}⌋₊` for arbitrary
`h` (degree `≤ B` from the live-set bound, then
`B ≤ ⌊n^{1-ε/6}⌋₊` — note `2B` form in the eventual
lemma gives `B ≤` floor directly by monotonicity). -/
theorem eventually_choice_family3_degree {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h)
        {Aa : Nat} (r : Fin (2 ^ ⌊(n : ℝ) ^ (ε / 100)⌋₊))
        (a : Fin Aa) (i : Fin 3),
          (choiceFamily3Poly C r a i).DegreeBound
            ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  filter_upwards [eventually_two_mul_floor_le_floor_rpow
    hε0 hε1] with n hn
  intro h C Aa r a i
  have hdeg := choiceFamily3_degree C
    (B := ⌊(n : ℝ) ^ (ε / 100)⌋₊) (le_refl _) r a i
  exact degreeBound_mono (by omega) hdeg

/-! ## Stage 37 (mint_14): membership split, large/small gates

Split: `LargeSupport ε g` gates (margin predicate,
mint_13 `GateMarginOK` per-gate form) are handled by
the hypergeometric route
(`exists_partition_support_ge_hyper_large`: packaged
condition and conclusion quantified over large gates
only); small gates contribute via the fiber bound
without the `√(m0+1)` saving
(`badSpecs_fraction_split`: fraction
`≤ (k·W0/(B+1))·(#small + #large/√(m0+1))`, from
mint_09's proof with per-gate case split; small-gate
term uses `C(m,⌊m/2⌋) ≤ 2^m`).
Paper verdict: the small term dominates unless
`#small ≪ S` — the split bound does not close at
paper parameters without `GateMarginOK` membership
for (almost) all gates; it discharges the two-type
bad_bound form with the exact count dependence. -/

/-- Large-support gate predicate (margin form). -/
noncomputable def LargeSupport (ε : ℝ) {n : Nat} (g : ThrGate n) : Prop :=
  suppMinSeq n + 2 * partKSeq ε n ≤ (suppAll g).card

noncomputable instance decidableLargeSupport (ε : ℝ) {n : Nat}
    (g : ThrGate n) : Decidable (LargeSupport ε g) :=
  Nat.decLe _ _

theorem exists_partition_support_ge_hyper_large {n h : Nat}
    (C : XorThrThr2 n h) {k m0 t : Nat} {ε : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hm0 : 0 < m0) (htk : t ≤ k)
    (hpack : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, LargeSupport ε (D.hidden j) →
        m0 ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - m0 + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card * k) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - m0 + 1) - t + 1)) ^ t)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, LargeSupport ε (D.hidden j) →
        m0 ≤ (suppOutside (D.hidden j) I).card := by
  by_cases hh : h = 0
  · subst hh
    have hne : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hkn
    obtain ⟨I, hI⟩ := hne
    exact ⟨I, (Finset.mem_powersetCard.mp hI).2,
      fun D _ j => Fin.elim0 j⟩
  · have hh0 : 0 < h := Nat.pos_of_ne_zero hh
    have hgatebound : ∀ (D : ThrThr2 n h),
        D = C.left ∨ D = C.right → ∀ j,
        (((Finset.powersetCard k Finset.univ).filter
          (fun I => LargeSupport ε (D.hidden j) ∧
            (suppOutside (D.hidden j) I).card < m0)).card *
          (2 * h) < n.choose k) := by
      intro D hD j
      by_cases hbad0 : ((Finset.powersetCard k Finset.univ).filter
          (fun I => LargeSupport ε (D.hidden j) ∧
            (suppOutside (D.hidden j) I).card < m0)).card = 0
      · rw [hbad0]
        simpa using Nat.choose_pos hkn
      have hbadpos : 0 < ((Finset.powersetCard k Finset.univ).filter
          (fun I => LargeSupport ε (D.hidden j) ∧
            (suppOutside (D.hidden j) I).card < m0)).card :=
        Nat.pos_of_ne_zero hbad0
      have hl : LargeSupport ε (D.hidden j) := by
        by_contra hnl
        apply hbad0
        have hempty : ((Finset.powersetCard k Finset.univ).filter
            (fun I => LargeSupport ε (D.hidden j) ∧
              (suppOutside (D.hidden j) I).card < m0)) = ∅ :=
          Finset.filter_false_of_mem (fun I _ hh => hnl hh.1)
        rw [hempty]
        exact Finset.card_empty
      obtain ⟨hm0s, htj, hlt⟩ := hpack D hD j hl
      set g := D.hidden j with hgdef
      set s := (suppAll g).card with hsdef
      set j0 := s - m0 + 1 with hj0def
      have hbadEq : ((Finset.powersetCard k Finset.univ).filter
            (fun I => LargeSupport ε g ∧
              (suppOutside g I).card < m0)) =
          ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ ((suppAll g) ∩ I).card)) := by
        apply Finset.filter_congr
        intro I _
        have heq := suppOutsideCount_eq g I
        have hle : ((suppAll g) ∩ I).card ≤ s :=
          Finset.card_le_card Finset.inter_subset_left
        constructor
        · intro hbad
          have h2 := hbad.2
          omega
        · intro hbad
          exact ⟨hl, by omega⟩
      have hmoment := card_bad_support_le_moment (suppAll g)
        htk htj (show j0 ≤ (suppAll g).card by omega) hkn
      rw [← hbadEq] at hmoment
      have hpos : 0 < (s * k) ^ t := by
        apply Nat.pow_pos
        have hs1 : 0 < s := by omega
        exact Nat.mul_pos hs1 hk
      have hmul : (((Finset.powersetCard k Finset.univ).filter
            (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
            (2 * h)) * ((s * k) ^ t) <
          (n.choose k) * ((s * k) ^ t) := by
        calc (((Finset.powersetCard k Finset.univ).filter
                (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
              (2 * h)) * ((s * k) ^ t)
            = ((Finset.powersetCard k Finset.univ).filter
                (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
              ((2 * h) * ((s * k) ^ t)) := by ring
          _ < ((Finset.powersetCard k Finset.univ).filter
                (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
              (((n - t + 1) * (j0 - t + 1)) ^ t) :=
              mul_lt_mul_of_pos_left hlt hbadpos
          _ ≤ n.choose k * ((s * k) ^ t) := hmoment
      exact Nat.lt_of_mul_lt_mul_right hmul
    set BadL : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => LargeSupport ε (C.left.hidden j) ∧
        (suppOutside (C.left.hidden j) I).card < m0)
      with hBadLdef
    set BadR : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => LargeSupport ε (C.right.hidden j) ∧
        (suppOutside (C.right.hidden j) I).card < m0)
      with hBadRdef
    set U : Finset (Finset (Fin n)) :=
      (Finset.univ.biUnion BadL) ∪ (Finset.univ.biUnion BadR)
      with hUdef
    have hsumL : (∑ j, (BadL j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadL j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.left (Or.inl rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsumR : (∑ j, (BadR j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadR j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.right (Or.inr rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hUbound : U.card < n.choose k := by
      have hUle : U.card ≤ (∑ j, (BadL j).card) +
          (∑ j, (BadR j).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_biUnion_le
            Finset.card_biUnion_le)
      have hmul : ((∑ j, (BadL j).card) +
            (∑ j, (BadR j).card)) * (2 * h) <
          n.choose k * (2 * h) := by
        rw [Nat.add_mul]
        have h := Nat.add_lt_add hsumL hsumR
        refine h.trans_eq ?_
        ring
      have hlt : (∑ j, (BadL j).card) +
            (∑ j, (BadR j).card) < n.choose k :=
        Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hcardpow : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      rw [Finset.card_powersetCard]
      simp
    have hex : ∃ I ∈ Finset.powersetCard k Finset.univ,
        I ∉ U := by
      by_contra hnone
      push_neg at hnone
      have hle := Finset.card_le_card hnone
      rw [hcardpow] at hle
      omega
    obtain ⟨I, hImem, hInot⟩ := hex
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hImem).2
    refine ⟨I, hkI, ?_⟩
    intro D hD j hl
    by_contra hbad
    push_neg at hbad
    apply hInot
    rw [hUdef, Finset.mem_union]
    rcases hD with rfl | rfl
    · left
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadLdef]
        exact Finset.mem_filter.mpr ⟨hImem, hl, hbad⟩⟩
    · right
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadRdef]
        exact Finset.mem_filter.mpr ⟨hImem, hl, hbad⟩⟩

theorem badSpecs_fraction_split {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 m0 S : Nat} {ε : ℝ}
    (𝒥 : Finset (Finset (Fin n)))
    (h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ)
    (h𝒥ne : 𝒥.Nonempty) (hk0 : 0 < k) (hkn : k ≤ n)
    (hsize : 2 * h ≤ S)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ I' ∈ 𝒥, ∀ (D : ThrThr2 n h),
      D = C.left ∨ D = C.right →
      ∀ j, LargeSupport ε (D.hidden j) →
        m0 ≤ (suppOutside (D.hidden j) I').card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((k * W0 : ℕ) : ℝ) / ((B : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) / Real.sqrt ((m0 : ℝ) + 1)) := by
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C (B := B) 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp (h𝒥sub hI𝒥)).2
  refine ⟨I, hkI, ?_⟩
  have hterm : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      (LargeSupport ε g → m0 ≤ (suppOutside g I').card) →
      (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) ≤
        ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
          (if LargeSupport ε g then
            (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1) := by
    intro I' g hkI' hgW hlarge
    by_cases hl : LargeSupport ε g
    · have hm' := hlarge hl
      rw [if_pos hl]
      have hsqNat : (((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1) ≤
          ((k * W0) * (2 ^ (n - k))) ^ 2 := by
        have hfibsq : ((2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) ^ 2) * (m0 + 1) ≤
            (2 ^ (n - k)) ^ 2 := by
          refine (Nat.mul_le_mul_left _
            (Nat.add_le_add_right hm' 1)).trans ?_
          calc ((2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) ^ 2) *
                ((suppOutside g I').card + 1)
              = (2 ^ (zerosOutside g I').card) ^ 2 *
                  (((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2)) ^ 2 *
                    ((suppOutside g I').card + 1)) := by ring
            _ ≤ (2 ^ (zerosOutside g I').card) ^ 2 *
                  4 ^ ((suppOutside g I').card) :=
                Nat.mul_le_mul_left _ (choose_sq_mul_succ_le _)
            _ = (2 ^ (n - k)) ^ 2 := by
                have hcard := supp_add_zeros_card g I'
                rw [hkI'] at hcard
                have h1 : (2 ^ (zerosOutside g I').card) ^ 2 *
                    4 ^ ((suppOutside g I').card) =
                    4 ^ ((zerosOutside g I').card +
                      (suppOutside g I').card) := by
                  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by
                    norm_num, ← pow_mul, ← pow_add, ← pow_mul]
                  congr 1
                  ring
                rw [h1, show (zerosOutside g I').card +
                  (suppOutside g I').card = n - k by omega,
                  show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul,
                  ← pow_mul]
                congr 1
                ring
        calc (((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1)
            = ((I'.card * W0) ^ 2) *
                (((2 ^ (zerosOutside g I').card *
                  ((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2))) ^ 2) *
                  (m0 + 1)) := by ring
          _ ≤ ((I'.card * W0) ^ 2) * (2 ^ (n - k)) ^ 2 :=
              Nat.mul_le_mul_left _ hfibsq
          _ = ((k * W0) * (2 ^ (n - k))) ^ 2 := by
              rw [hkI']; ring
      have hcast : ((((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
          ((m0 : ℝ) + 1) ≤
          (((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hsqNat
      have htermnn : (0 : ℝ) ≤ (((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ) := by
        positivity
      have hsq2 : ((((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
          Real.sqrt ((m0 : ℝ) + 1)) ^ 2 ≤
          (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
        calc ((((I'.card * W0) *
                (2 ^ (zerosOutside g I').card *
                  ((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
              Real.sqrt ((m0 : ℝ) + 1)) ^ 2
            = ((((I'.card * W0) *
                (2 ^ (zerosOutside g I').card *
                  ((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
                ((m0 : ℝ) + 1) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
          _ ≤ ((((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ)) ^ 2 := hcast
          _ = (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
              push_cast; ring
      have habs := abs_le_of_sq_le_sq hsq2
        (show (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) by
          positivity)
      rw [abs_of_nonneg (mul_nonneg htermnn (Real.sqrt_nonneg _))]
        at habs
      have hle := (le_div_iff₀ (Real.sqrt_pos.mpr
          (show (0 : ℝ) < (m0 : ℝ) + 1 by positivity))).mpr habs
      exact hle.trans_eq (div_eq_mul_inv _ _)
    · rw [if_neg hl, mul_one]
      have hNat : ((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) : ℕ) ≤
          (k * W0) * 2 ^ (n - k) := by
        rw [hkI']
        calc (k * W0) * (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))
            ≤ (k * W0) * (2 ^ (zerosOutside g I').card *
                2 ^ (suppOutside g I').card) :=
              Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _
                  (Nat.choose_le_two_pow _ _))
          _ = (k * W0) * 2 ^ (n - k) := by
              rw [← pow_add]
              congr 1
              congr 1
              have hcard := supp_add_zeros_card g I'
              omega
      exact_mod_cast hNat
  have hsumif : ∀ (D : ThrThr2 n h),
      (∑ j : Fin h, (if LargeSupport ε (D.hidden j) then
          (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else (1 : ℝ))) =
        (((Finset.univ.filter (fun j =>
            ¬ LargeSupport ε (D.hidden j))).card : ℕ) : ℝ) +
          (((Finset.univ.filter (fun j =>
            LargeSupport ε (D.hidden j))).card : ℕ) : ℝ) *
            (Real.sqrt ((m0 : ℝ) + 1))⁻¹ := by
    intro D
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => LargeSupport ε (D.hidden j))
      (fun j => if LargeSupport ε (D.hidden j) then
        (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else (1 : ℝ))]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun j hj => if_neg (Finset.mem_filter.mp hj).2),
      Finset.sum_congr rfl (g := fun _ =>
        (Real.sqrt ((m0 : ℝ) + 1))⁻¹)
      (fun j hj => if_pos (Finset.mem_filter.mp hj).2)]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    ring
  have hsumR : (((badSpecs C I B).card * (B + 1) *
        𝒥.card : ℕ) : ℝ) ≤
      (𝒥.card : ℝ) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) *
        ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) * (Real.sqrt ((m0 : ℝ) + 1))⁻¹) := by
    have hcast : (((badSpecs C I B).card * (B + 1) *
          𝒥.card : ℕ) : ℝ) ≤
        Nat.cast (∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))) := by
      exact_mod_cast hineq
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _I' : Finset (Fin n) =>
      (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) *
        ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) *
          (Real.sqrt ((m0 : ℝ) + 1))⁻¹)) (fun I' hI' => ?_)).trans_eq ?_
    · have hkI' : I'.card = k :=
        (Finset.mem_powersetCard.mp (h𝒥sub hI')).2
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have hLbound : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.left.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.left.hidden j) I').card *
                ((suppOutside (C.left.hidden j) I').card.choose
                  ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.left (Or.inl rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.left (Or.inl rfl) j)
          (fun hl => hsupp I' hI' C.left (Or.inl rfl) j hl)
        push_cast at hh ⊢
        exact hh
      have hRbound : (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.right.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.right.hidden j) I').card *
                ((suppOutside (C.right.hidden j) I').card.choose
                  ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.right (Or.inr rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.right (Or.inr rfl) j)
          (fun hl => hsupp I' hI' C.right (Or.inr rfl) j hl)
        push_cast at hh ⊢
        exact hh
      have hsum2 : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) +
            (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          (∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.left.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1)) +
          (∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.right.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1)) :=
        add_le_add hLbound hRbound
      refine hsum2.trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        hsumif C.left, hsumif C.right]
      push_cast
      ring
    · simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ring
  have hJpos : (0 : ℝ) < (𝒥.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr h𝒥ne
  have hCnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrtne : Real.sqrt ((m0 : ℝ) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hJne : (𝒥.card : ℝ) ≠ 0 := ne_of_gt hJpos
  have hsumR' : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (𝒥.card : ℝ) ≤
      (𝒥.card : ℝ) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) *
        ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) * (Real.sqrt ((m0 : ℝ) + 1))⁻¹) := by
    push_cast at hsumR ⊢
    exact hsumR
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (𝒥.card : ℝ)) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ (((𝒥.card : ℝ) * (((k * W0 : ℕ) : ℝ) *
            (2 : ℝ) ^ (n - k)) *
          ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) * (Real.sqrt ((m0 : ℝ) + 1))⁻¹))) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hsumR' (by positivity)
    _ = (((k * W0 : ℕ) : ℝ) / ((B : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) / Real.sqrt ((m0 : ℝ) + 1)) := by
        field_simp

/-! ## Stage 38 (mint_14): per-step fiber-recompute cost

Cost model (explicit definitions, not asymptotic
claims): evaluating `badCompletions Bad P k` by
enumeration costs one gate-evaluation pass per
completion: `perEvalCost h n := (2*h)*n` (2h hidden
gates × n-coordinate weight sums — `weightOutside` /
`gateBadSpecs` definitions sum over `≤ n` coordinates
per gate per spec). `badComplEvalCost` multiplies by
the completion count `≤ 2^n`
(`completionsCount_card_le`, from mint_11's
`card_powersetCard_filter_subset`).
`greedyStepCost` sums over `≤ n` candidate coordinates;
`greedyTotalCostCrude` over `k` steps:
`≤ k·n·(2^n·(2h·n))` DISCHARGED.

Exact gap vs `MintHypF2.runtime_rel` shape
`(2h)·n²·2^{n-k}`: crude per-eval enumerates ALL
completions of partial choices (`C(n-r,k-r)` at step
`r`, up to `2^n` at `r=0`), whereas `runtime_rel`
assumes per-step cost at final-spec scale
`2^{n-k}·(2h)`. Ratio `k·2^k` at paper parameters.
Matching `runtime_rel` requires incremental fiber
updates across steps (not modelled) — that hypothesis
remains inside `runtime_rel` as named field; the
crude bound above is the discharged form. -/

/-- Per-completion evaluation cost model: `2h` gates
× `n` coordinates. -/
def perEvalCost (h n : Nat) : Nat :=
  (2 * h) * n

/-- DISCHARGED: completions of any partial choice
number at most `2^n`. -/
theorem completionsCount_card_le {n : Nat}
    (P : Finset (Fin n)) (k : Nat) (hPk : P.card ≤ k) :
    (completionsCount P k).card ≤ 2 ^ n := by
  have h1 : (completionsCount P k).card =
      (n - P.card).choose (k - P.card) :=
    card_powersetCard_filter_subset P rfl hPk
  rw [h1]
  exact (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n P.card))

/-- Cost of evaluating bad completions by enumeration
at partial choice `P`. -/
def badComplEvalCost {n : Nat} (h : Nat)
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (k : Nat) : Nat :=
  (completionsCount P k).card * perEvalCost h n

/-- DISCHARGED: one greedy step (all candidate
coordinates) costs at most `n · (2^n · (2h·n))`. -/
theorem greedyStepCost_le {n : Nat} (h k : Nat)
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (hPk : P.card < k) :
    (∑ x ∈ Finset.univ \ P,
      badComplEvalCost h Bad (insert x P) k) ≤
      n * (2 ^ n * perEvalCost h n) := by
  refine (Finset.sum_le_card_nsmul _ _
    (2 ^ n * perEvalCost h n) (fun x hx => ?_)).trans ?_
  · unfold badComplEvalCost
    rw [Finset.mem_sdiff] at hx
    have hle : (insert x P).card ≤ k := by
      have h1 := Finset.card_insert_of_notMem hx.2
      omega
    exact Nat.mul_le_mul
      (completionsCount_card_le (insert x P) k hle)
      (Nat.le_refl _)
  · have hcardle : (Finset.univ \ P).card ≤ n := by
      have h1 := Finset.card_le_univ (Finset.univ \ P)
      simpa using h1
    simp only [nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul hcardle (Nat.le_refl _)

/-- DISCHARGED (exact gap vs runtime_rel shape): the
crude total `k · (step bound)` equals
`(k·2^k) · ((2h)·n²·2^{n-k})` — the exact factor by
which intermediate-completions enumeration exceeds
the `runtime_rel` form. -/
theorem greedyCrude_eq_mul_runtimeRel {n h k : Nat}
    (hk : k ≤ n) :
    k * (n * (2 ^ n * perEvalCost h n)) =
      (k * 2 ^ k) * ((2 * h) * n * n * 2 ^ (n - k)) := by
  have h2n : (2 : ℕ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  unfold perEvalCost
  rw [h2n]
  ring

/-! ## Stage 39 (mint_14): probabilistic correctness over restrictions

Probability space: explicit finite family
`r ∈ range (2^B)` (bit patterns, mint_13
`liveSetOf`). Correctness condition at assignment
`x`: every one-hot support variable is live
(`∀ v, oneHotVec (hiddenBits x) v ≠ 0 →
bit_{code v}(r) = 1`), which implies exact restricted
evaluation (`choiceFamily3_eval`, mint_13).

DISCHARGED (conditional on the named restriction-count
field `hcount` below): the good-`r` count is at least
`2^B - |supp|·2^{B-1}` (union bound over support vars;
each support code kills at most `2^{B-1}` patterns).
`hcount` (per-code zero-bit count `≤ 2^{B-1}`) holds
iff every support code is `< B` — at paper parameters
support codes range over `[0,4h)` with `h ~ n^{2.5}`,
`B = n^{ε/100}`, so `hcount` FAILS for typical `x`:
exact tension (fraction `2^{-#codes}` computed in
mint_13 record; here the union-bound form with
`hcount` as the named field). The paper's
`a(z,r)`-selected constructed family remains the
named residue; this theorem isolates the exact
restriction-count hypothesis under which a
`1 - |supp|/2`-type bound would follow. -/

/-- Support of a one-hot input (variables with
nonzero one-hot value). -/
def oneHotSupport {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) : Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter
    (fun v => oneHotVec ((transform C).hiddenBits x) v ≠ 0)

/-- DISCHARGED (correctness condition implies exact
evaluation, general gates): if every support variable
is live for `r`, the restricted family at `r`
evaluates exactly as the transform polys at `x`,
for every output `i` and every column choice `a`. -/
theorem choiceFamily3_correct_of_live {n h : Nat}
    (C : XorThrThr2 n h) {B Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (x : Fin n → Bool)
    (hlive : ∀ v ∈ oneHotSupport C x, v ∈ liveSetOf r.val)
    (i : Fin 3) :
    (choiceFamily3Poly C r a i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) := by
  apply choiceFamily3_eval
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hvsupp : v ∉ oneHotSupport C x := by
    intro hvmem
    exact hv.2 (hlive v hvmem)
  unfold oneHotSupport at hvsupp
  rw [Finset.mem_filter] at hvsupp
  push_neg at hvsupp
  have h0 : oneHotVec ((transform C).hiddenBits x) v = 0 :=
    hvsupp (Finset.mem_univ v)
  exact h0

/-- DISCHARGED (probabilistic form, conditional on the
named restriction-count field `hcount`): the number
of patterns `r < 2^B` whose live set covers
`oneHotSupport C x` is at least
`2^B - |supp|·2^{B-1}` (Nat subtraction form). -/
theorem choiceFamily3_good_count {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (hB : 1 ≤ B)
    (x : Fin n → Bool)
    (hcount : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      ((Finset.range (2 ^ B)).filter
        (fun r => (r / 2 ^ varCode v) % 2 = 0)).card ≤
        2 ^ (B - 1))
    (hcodes : ∀ v ∈ oneHotSupport C x, varCode v < B) :
    2 ^ B - (oneHotSupport C x).card * 2 ^ (B - 1) ≤
      ((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card := by
  set S := oneHotSupport C x with hSdef
  have hbadle : ((Finset.range (2 ^ B)).filter (fun r =>
        ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0)).card ≤
      S.card * 2 ^ (B - 1) := by
    have hsub : (Finset.range (2 ^ B)).filter (fun r =>
          ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0) ⊆
        S.biUnion (fun v => (Finset.range (2 ^ B)).filter
          (fun r => (r / 2 ^ varCode v) % 2 = 0)) := by
      intro r hr
      rw [Finset.mem_biUnion]
      obtain ⟨hrange, v, hvS, hvbit⟩ := Finset.mem_filter.mp hr
      exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hrange, hvbit⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (B - 1))
      (fun v hv => hcount v)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ B))
    (p := fun r => ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0)
  have hgoodEq : (Finset.range (2 ^ B)).filter
        (fun r => ∀ v ∈ S, (r / 2 ^ varCode v) % 2 = 1) =
      (Finset.range (2 ^ B)).filter
        (fun r => ¬ ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro hgood ⟨v, hvS, hv0⟩
      have h1 := hgood v hvS
      omega
    · intro hnot v hvS
      by_contra hne
      apply hnot
      refine ⟨v, hvS, ?_⟩
      by_cases hbit : (r / 2 ^ varCode v) % 2 = 0
      · exact hbit
      · have hlt : (r / 2 ^ varCode v) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [hgoodEq]
  have hcardrange : (Finset.range (2 ^ B)).card = 2 ^ B :=
    Finset.card_range _
  omega

/-! ## Stage 40 (mint_15): small-gate averaged fraction

Refinement of mint_14's small term: `absWeightIn`
is supported on `suppAll g ∩ I`, not all of `I`
(`absWeightIn_le_inter`). Averaging over
`𝒥 = powersetCard k univ` (mint_10 double count
`∑_I |supp∩I| = s·C(n-1,k-1)`), the per-gate averaged
fiber term gains the factor `s_g·k/n`:
`badSpecs_fraction_small_avg` DISCHARGED for
all-small circuits (every gate `s_g ≤ Smax`):
fraction `≤ (2h·Smax·k·W0)/(n·(B+1))`.

Paper verdict (exact exponent computation): at
`Smax ~ n/2` (largest small gates, just below margin)
the bound is `~ n^{1/2-2ε/5} ≫ 1` — saturates, does
not close. At `Smax = O(1)` (e.g. 2-var gates) it is
`n^{-1/2-2ε/5} → 0` — closes. Threshold:
`Smax = o(n·(B+1)/((2h)·k·W0)) = o(n^{1/2+2ε/5})`
at paper sequences. So membership discharge is
complete exactly for small gates below that threshold;
gates in `[n^{1/2+2ε/5}, suppMinSeq+2k]` remain the
saturating term (mint_14 split bound applies there). -/

/-- DISCHARGED: `absWeightIn` is supported on
`suppAll g ∩ I`. -/
theorem absWeightIn_le_inter {n : Nat} (g : ThrGate n)
    {W0 : Nat} (hW : BoundedWeight W0 g) (I : Finset (Fin n)) :
    absWeightIn g I ≤ ((suppAll g) ∩ I).card * W0 := by
  have hsum : absWeightIn g I =
      ∑ j ∈ I.filter (fun j => g.w j ≠ 0), (g.w j).natAbs := by
    unfold absWeightIn
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : g.w j ≠ 0
    · rw [if_pos hj]
    · have hj0 : g.w j = 0 := by simpa using hj
      rw [if_neg hj, hj0]
      simp
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ W0
    (fun j _ => hW j)).trans_eq ?_
  simp only [nsmul_eq_mul, Nat.cast_id]
  congr 1
  congr 1
  ext j
  simp only [suppAll, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- DISCHARGED (refined EO bound): fiber term with
`|suppAll g ∩ I|` in place of `|I|`. -/
theorem absWeightIn_mul_FmaxSpec_le_inter {n : Nat}
    (g : ThrGate n) {W0 : Nat} (hW : BoundedWeight W0 g)
    (I : Finset (Fin n)) :
    absWeightIn g I * FmaxSpec g I ≤
      (((suppAll g) ∩ I).card * W0) *
        (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) := by
  have h2 : FmaxSpec g I ≤
      2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) := by
    rw [FmaxSpec_eq_FmaxSpecAbs]
    exact FmaxSpecAbs_le g I
  exact Nat.mul_le_mul (absWeightIn_le_inter g hW I) h2

/-- DISCHARGED (averaged small-gate fiber sum, Nat
product form): `(∑_I absWeightIn·FmaxSpec)·n ≤
|suppAll g|·k·W0·2^{n-k}·C(n,k)`. -/
theorem sum_absWeightIn_mul_FmaxSpec_mul_le {n : Nat}
    (g : ThrGate n) {W0 k : Nat} (hW : BoundedWeight W0 g)
    (hk0 : 0 < k) (hkn : k ≤ n) :
    (∑ I' ∈ Finset.powersetCard k Finset.univ,
      absWeightIn g I' * FmaxSpec g I') * n ≤
      (suppAll g).card * k * W0 * 2 ^ (n - k) * n.choose k := by
  have hid : n * ((n - 1).choose (k - 1)) =
      k * n.choose k := by
    have h := Nat.choose_mul (show 1 ≤ k from hk0)
      (n := n) (k := k) (s := 1)
    simp only [Nat.choose_one_right] at h
    calc n * ((n - 1).choose (k - 1)) = n.choose k * k := h.symm
      _ = k * n.choose k := mul_comm _ _
  have hpow : ∀ I' : Finset (Fin n),
      2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2)) ≤
        2 ^ (n - I'.card) := by
    intro I'
    calc 2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))
        ≤ 2 ^ (zerosOutside g I').card *
            2 ^ (suppOutside g I').card :=
          Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = 2 ^ (n - I'.card) := by
          rw [← pow_add]
          congr 1
          have hcard := supp_add_zeros_card g I'
          omega
  calc (∑ I' ∈ Finset.powersetCard k Finset.univ,
        absWeightIn g I' * FmaxSpec g I') * n
      ≤ (∑ I' ∈ Finset.powersetCard k Finset.univ,
          (((suppAll g) ∩ I').card * W0) * 2 ^ (n - k)) * n := by
        apply Nat.mul_le_mul _ (Nat.le_refl n)
        apply Finset.sum_le_sum
        intro I' hI'
        have hkI' : I'.card = k :=
          (Finset.mem_powersetCard.mp hI').2
        refine (absWeightIn_mul_FmaxSpec_le_inter g hW I').trans ?_
        rw [← hkI']
        exact Nat.mul_le_mul_left _ (hpow I')
    _ = ((suppAll g).card * ((n - 1).choose (k - 1))) *
          (W0 * 2 ^ (n - k)) * n := by
        rw [Finset.sum_mul]
        rw [Finset.sum_congr rfl (g := fun I' =>
          (((suppAll g) ∩ I').card * (W0 * 2 ^ (n - k))) * n)
          (fun I' _ => by ring)]
        rw [← Finset.sum_mul, ← Finset.sum_mul,
          sum_card_inter_powersetCard (suppAll g) hk0]
    _ = (suppAll g).card * (n * ((n - 1).choose (k - 1))) *
          (W0 * 2 ^ (n - k)) := by ring
    _ = (suppAll g).card * k * W0 * 2 ^ (n - k) *
          n.choose k := by
        rw [hid]
        ring

/-- DISCHARGED (all-small fraction, averaged):
for circuits whose gates all have support
`≤ Smax`, some `k`-partition has bad-spec fraction
`≤ (2h·Smax·k·W0)/(n·(B+1))`. -/
theorem badSpecs_fraction_small_avg {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 Smax : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hSmax : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, (suppAll (D.hidden j)).card ≤ Smax) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((2 * h * Smax * k * W0 : ℕ)) : ℝ) /
          ((n : ℝ) * ((B : ℝ) + 1)) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n)) with h𝒥def
  have h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ :=
    Finset.Subset.refl _
  have h𝒥ne : 𝒥.Nonempty := by
    rw [← Finset.card_pos, h𝒥def, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp hI𝒥).2
  refine ⟨I, hkI, ?_⟩
  have hcard𝒥 : 𝒥.card = n.choose k := by
    rw [h𝒥def, Finset.card_powersetCard]
    simp
  have hperGate : ∀ (g : ThrGate n), BoundedWeight W0 g →
      (suppAll g).card ≤ Smax →
      (∑ I' ∈ 𝒥, absWeightIn g I' * FmaxSpec g I') * n ≤
        Smax * k * W0 * 2 ^ (n - k) * n.choose k := by
    intro g hgW hgS
    refine (sum_absWeightIn_mul_FmaxSpec_mul_le g hgW
      hk0 hkn).trans ?_
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul hgS (Nat.le_refl _)) (Nat.le_refl _))
        (Nat.le_refl _))
      (Nat.le_refl _)
  have hNatBound : (∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))) * n ≤
      2 * h * Smax * k * W0 * 2 ^ (n - k) * n.choose k := by
    rw [Finset.sum_add_distrib,
      Finset.sum_comm (f := fun I' j =>
        absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I'),
      Finset.sum_comm (f := fun I' j =>
        absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'),
      add_mul]
    have hL : (∑ j, ∑ I' ∈ 𝒥, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') * n ≤
        h * (Smax * k * W0 * 2 ^ (n - k) * n.choose k) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (fun j _ =>
        hperGate _ (hW C.left (Or.inl rfl) j)
          (hSmax C.left (Or.inl rfl) j))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have hR : (∑ j, ∑ I' ∈ 𝒥, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I') * n ≤
        h * (Smax * k * W0 * 2 ^ (n - k) * n.choose k) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (fun j _ =>
        hperGate _ (hW C.right (Or.inr rfl) j)
          (hSmax C.right (Or.inr rfl) j))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    refine (Nat.add_le_add hL hR).trans_eq ?_
    ring
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := lt_of_lt_of_le hk0 hkn
    exact_mod_cast h1
  have hCnkpos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hineqR : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (n.choose k : ℝ) ≤
      (((2 * h * Smax * k * W0 * 2 ^ (n - k) * n.choose k : ℕ) : ℝ) /
        (n : ℝ)) := by
    have h1 : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ) ≤
        ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) := by
      rw [← hcard𝒥]
      exact_mod_cast hineq
    refine h1.trans ?_
    rw [le_div_iff₀ hn0]
    have h2 : (((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) * n : ℕ) : ℝ) ≤
        ((2 * h * Smax * k * W0 * 2 ^ (n - k) * n.choose k : ℕ) : ℝ) := by
      exact_mod_cast hNatBound
    push_cast at h2 ⊢
    linarith [h2]
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hCnkne : (n.choose k : ℝ) ≠ 0 := ne_of_gt hCnkpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ ((((2 * h * Smax * k * W0 * 2 ^ (n - k) *
            n.choose k : ℕ) : ℝ) / (n : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) *
            (2 : ℝ) ^ (n - k))) :=
        div_le_div_of_nonneg_right hineqR (by positivity)
    _ = (((2 * h * Smax * k * W0 : ℕ)) : ℝ) /
          ((n : ℝ) * ((B : ℝ) + 1)) := by
        field_simp
        push_cast
        ring

/-! ## Stage 41 (mint_15): incremental fiber updates

Update procedure: when greedy extends `P` to
`insert x P`, bad-spec fibers are recomputed over
the restricted spec set (`|Spec (insert x P)| =
2^{n-|P|-1}` — no monotonicity shortcut exists:
coordinate gate `g = x` has `gateBadSpecs g P = 0`
but `gateBadSpecs g (insert x P) = 2^{n-1}`, recorded
as the exact obstruction to a monotone update).
Cost model:
`fiberUpdateCost h n r = (2h)·2^{n-r}·n` per step at
`|P| = r` (specs of the restricted column
`2^{n-r-1} ≤ 2^{n-r}`, times per-spec gate eval
`(2h)·n` in mint_14's model). Geometric total
DISCHARGED: `∑_{r<k} fiberUpdateCost ≤ (2h)·n·2^{n+1}`.

Exact gap vs `runtime_rel` shape `(2h)·n²·2^{n-k}`:
geometric total `= 2^{k+1}·((2h)·n·2^{n-k})` — spec-halving
updates still exceed runtime_rel by factor `2^{k+1}/n`
in the bound (intermediate steps have `2^{n-r}` specs,
not final `2^{n-k}`). Matching runtime_rel needs
completions-count enumeration (`C(n-r,k-r)` per step,
mint_14 crude form) with incremental updates over
completions — not formalized; `runtime_rel` remains
the named per-step hypothesis. -/

/-- DISCHARGED (spec count): specs of any I number
at most 2^(n-|I|). -/
theorem spec_univ_card_le {n : Nat} (I : Finset (Fin n)) :
    (Finset.univ : Finset (Spec I)).card ≤ 2 ^ (n - I.card) := by
  have h1 : Fintype.card (Spec I) = 2 ^ (n - I.card) := by
    simp only [Spec, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin n => i ∉ I) =
        Finset.univ \ I := by
      ext i
      simp
    rw [hset, Finset.card_sdiff]
    simp
  rw [Finset.card_univ, h1]

/-- Incremental per-step cost at `|P| = r`: restricted
specs `≤ 2^{n-r}` times per-spec gate evals. -/
def fiberUpdateCost (h n r : Nat) : Nat :=
  (2 * h) * 2 ^ (n - r) * n

/-- DISCHARGED (geometric fiber sum):
`∑_{r<k} 2^{n-r} + 2^{n-k+1} = 2^{n+1}` for `k ≤ n`. -/
theorem geom_two_pow_sub_add : ∀ {n k : Nat}, k ≤ n →
    (∑ r ∈ Finset.range k, 2 ^ (n - r)) + 2 ^ (n - k + 1) =
      2 ^ (n + 1) := by
  intro n k
  induction k with
  | zero => intro; simp [pow_succ]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have e1 : n - (k + 1) + 1 = n - k := by omega
    have e2 : (2 : ℕ) ^ (n - k) + 2 ^ (n - k) =
        2 ^ (n - k + 1) := by
      rw [pow_succ]
      ring
    rw [e1]
    omega

/-- DISCHARGED (incremental total): geometric sum of
per-step update costs `≤ (2h)·n·2^{n+1}`; exact gap
vs runtime_rel shape in the section doc. -/
theorem sum_fiberUpdateCost_le {n h k : Nat} (hk : k ≤ n) :
    (∑ r ∈ Finset.range k, fiberUpdateCost h n r) ≤
      (2 * h) * n * 2 ^ (n + 1) := by
  have hgeom := geom_two_pow_sub_add hk
  unfold fiberUpdateCost
  rw [Finset.sum_congr rfl (g := fun r => ((2 * h) * n) * 2 ^ (n - r))
    (fun r _ => by ring), ← Finset.mul_sum]
  have hle : (∑ r ∈ Finset.range k, (2 : ℕ) ^ (n - r)) ≤
      2 ^ (n + 1) := (Nat.le_add_right _ _).trans_eq hgeom
  calc ((2 * h) * n) * (∑ r ∈ Finset.range k, (2 : ℕ) ^ (n - r))
      ≤ ((2 * h) * n) * 2 ^ (n + 1) :=
        Nat.mul_le_mul_left _ hle
    _ = (2 * h) * n * 2 ^ (n + 1) := by ring

/-! ## Stage 42 (mint_15): structured probabilistic family

Explicit family: `r ∈ Finset.range (2^B)` bit patterns
(mint_13/14 `liveSetOf`), correctness = live covers
`oneHotSupport C x` (mint_14
`choiceFamily3_correct_of_live`).

DISCHARGED (refutation term): if some support code is
`≥ B`, NO pattern in the family is correct
(`choiceFamily3_good_count_eq_zero`) — the covering
obstruction exact: patterns have bits only below `B`,
support codes range to `4h`.

DISCHARGED (fraction form, conditional on mint_14
fields `hcount`/`hcodes` verbatim): correct fraction
`≥ 1 - |supp|/2`, from `choiceFamily3_good_count`
(mint_14) by division. At paper parameters the fields
fail (Stage 39 verdict), so this is the conditional
structured-family theorem: probability
`≥ 1 - errBadFiber`-style form holds exactly under
`hcount ∧ hcodes`, with `errBadFiber`-type term
`|supp|/2` in place of the fiber fraction. -/

/-- DISCHARGED (covering obstruction): a support code
`≥ B` makes every pattern incorrect. -/
theorem choiceFamily3_good_count_eq_zero {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (x : Fin n → Bool)
    (hv : ∃ v ∈ oneHotSupport C x, B ≤ varCode v) :
    ((Finset.range (2 ^ B)).filter (fun r =>
      ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1)).card = 0 := by
  obtain ⟨v, hvS, hvB⟩ := hv
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro r hr hgood
  rw [Finset.mem_range] at hr
  have hbit := hgood v hvS
  have hdiv : r / 2 ^ varCode v = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le hr
      (Nat.pow_le_pow_right (by norm_num) hvB))
  rw [hdiv] at hbit
  simp at hbit

/-- DISCHARGED (fraction form, conditional on mint_14
`hcount`/`hcodes`): correct-pattern fraction
`≥ 1 - |supp|/2`. -/
theorem choiceFamily3_correct_fraction {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (hB : 1 ≤ B)
    (x : Fin n → Bool)
    (hcount : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      ((Finset.range (2 ^ B)).filter
        (fun r => (r / 2 ^ varCode v) % 2 = 0)).card ≤
        2 ^ (B - 1))
    (hcodes : ∀ v ∈ oneHotSupport C x, varCode v < B) :
    1 - ((oneHotSupport C x).card : ℝ) / 2 ≤
      (((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card : ℝ) /
        (2 : ℝ) ^ B := by
  have hgood := choiceFamily3_good_count C hB x hcount hcodes
  have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  rw [le_div_iff₀ h2Bpos]
  have hNat : 2 ^ B ≤ ((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card +
      (oneHotSupport C x).card * 2 ^ (B - 1) := by omega
  have hcast : (2 : ℝ) ^ B ≤
      (((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card : ℝ) +
        ((oneHotSupport C x).card : ℝ) * (2 : ℝ) ^ (B - 1) := by
    exact_mod_cast hNat
  have h2B : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 :=
      ⟨B - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  have hcast2 : (2 : ℝ) ^ B ≤
      (((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card : ℝ) +
        ((oneHotSupport C x).card : ℝ) * (2 : ℝ) ^ (B - 1) := by
    have hh := hcast
    push_cast at hh
    exact hh
  have hdiv2 : (((oneHotSupport C x).card : ℝ) / 2) *
      (2 : ℝ) ^ B =
      ((oneHotSupport C x).card : ℝ) * (2 : ℝ) ^ (B - 1) := by
    rw [h2B]
    ring
  linarith [hcast2, hdiv2]

/-! ## Stage 43 (mint_16): MintHypF3 threshold split

Split is definitional: `LargeSupport ε g` (margin
`suppMinSeq + 2k`) vs small — trichotomy by
`le_or_lt` on `suppAll.card`, no hypothesis needed
for membership cases. `eventually_hpackHyper_large`
DISCHARGED: packaged condition for large gates only,
eventually, from size gate alone (margin for large
gates is definitional). `MintHypF3` replaces
MintHypF2's `GateMarginOK` assembly route: fraction
component needs NO margin membership hypothesis —
every gated circuit splits definitionaly, large part
via hypergeometric (mint_14 `badSpecs_fraction_split`
with singleton `𝒥 = {I*}` from `..._hyper_large`),
small part via fiber bound with no √ saving.
Tendsto composition verdict: large term
`errBadFiber`-form → 0 (mint_10 relations); small
term `(k·W0/(B+1))·#small` → 0 iff
`#small = o((B+1)/(k·W0))` — at paper parameters with
`#small ≤ 2h ~ n^{2.5-ε}` this FAILS (exponent
`1/2-2ε/5`, mint_15 verdict with `Smax` at margin
threshold). So total tendsto is conditional on the
named `#small` growth field; the two-term bound
itself is discharged. -/

theorem eventually_hpackHyper_large {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ t : Nat, t ≤ partKSeq ε n ∧ 0 < suppMinSeq n ∧
        ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, LargeSupport ε (D.hidden j) →
          suppMinSeq n ≤ (suppAll (D.hidden j)).card ∧
          t ≤ (suppAll (D.hidden j)).card - suppMinSeq n + 1 ∧
          (2 * h) * (((suppAll (D.hidden j)).card *
            partKSeq ε n) ^ t) <
            (((n - t + 1) *
              (((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
                t + 1)) ^ t) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (25 / ε)
  have hMε : (5 / 2 : ℝ) ≤ (M : ℝ) * (ε / 10) := by
    have h1 : (25 : ℝ) < (M : ℝ) * ε :=
      (div_lt_iff₀ hε0).mp hM
    have e : (M : ℝ) * (ε / 10) = ((M : ℝ) * ε) / 10 := by ring
    rw [e]
    linarith
  have ht_tendsto : Tendsto (fun n : Nat => partKSeq ε n / 8)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hge := ((tendsto_rpow_atTop
      (show (0 : ℝ) < ε / 10 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (((8 * b + 8 : Nat)) : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hge
    refine ⟨N, fun n hn => ?_⟩
    have hkn : 8 * b + 8 ≤ ⌊(n : ℝ) ^ (ε / 10)⌋₊ :=
      Nat.le_floor (hN n hn)
    unfold partKSeq
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ho : (fun n : Nat => ((partKSeq ε n / 8 : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 105 / 64 by norm_num)
    have hcomp := h.comp_tendsto ht_tendsto
    simpa [Function.comp_def] using hcomp
  have h17 : ∀ᶠ (n : Nat) in atTop,
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M ≤
        (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have hcpos : (0 : ℝ) < (4 * (17 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n / 8 : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8))] at hn
    have h17pos : (0 : ℝ) < (17 : ℝ) ^ M := by positivity
    calc (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M
        = (17 : ℝ) ^ M *
            (((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          rw [mul_pow]
      _ ≤ (17 : ℝ) ^ M *
            ((4 * (17 : ℝ) ^ M)⁻¹ *
              ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) :=
          mul_le_mul_of_nonneg_left hn h17pos.le
      _ = (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
          have hne : ((17 : ℝ)) ^ M ≠ 0 := ne_of_gt h17pos
          field_simp
  have hrpow8 : ∀ᶠ (n : Nat) in atTop,
      (8 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
      linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 2, h17, hrpow8]
    with n hn2 h17n hrpow8n
  intro h C hgate
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hkge8 : 8 ≤ partKSeq ε n := by
    have h1 : ((8 : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      simpa using hrpow8n
    exact Nat.le_floor h1
  have hk1 : 1 ≤ partKSeq ε n := by omega
  have ht1 : 1 ≤ partKSeq ε n / 8 := by omega
  have htk : partKSeq ε n / 8 ≤ partKSeq ε n :=
    Nat.div_le_self _ _
  have hm0pos : 0 < suppMinSeq n := by
    have h1 : ((1 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      simp only [Nat.cast_one]
      linarith
    have h3 : 1 ≤ ⌊(n : ℝ) / 2⌋₊ := Nat.le_floor h1
    unfold suppMinSeq
    omega
  have hklen : partKSeq ε n ≤ n := by
    have h1 : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
        Nat.floor_le (Real.rpow_nonneg hnR0 _)
      refine hf.trans ?_
      have h2 : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      rwa [Real.rpow_one] at h2
    exact_mod_cast h1
  have hsizeSpec : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (5 / 2 - ε) + 1 := by
      unfold sizeBoundSeq
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    refine hceil.trans ?_
    have hmono : (n : ℝ) ^ (5 / 2 - ε) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    linarith
  have hn52 : (n : ℝ) ^ (5 / 2 : ℝ) ≤
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ ((M : ℝ) * (ε / 10)) :=
          Real.rpow_le_rpow_of_exponent_le hnR hMε
      _ = ((n : ℝ) ^ (ε / 10)) ^ M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
          congr 1
          ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg hnR0 _)
          have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
          exact le_of_lt hf
      _ ≤ (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hk8 : partKSeq ε n ≤ 8 * (partKSeq ε n / 8) + 7 := by
            omega
          have hk8R : ((partKSeq ε n : Nat) : ℝ) ≤
              8 * ((partKSeq ε n / 8 : Nat) : ℝ) + 7 := by
            exact_mod_cast hk8
          have ht1R : (1 : ℝ) ≤
              ((partKSeq ε n / 8 : Nat) : ℝ) := by
            exact_mod_cast ht1
          linarith
  have h2hNat : 2 * h ≤ sizeBoundSeq ε n := by
    have hs : 2 * h + 2 ≤ sizeBoundSeq ε n := hgate
    omega
  have h2t : ((2 * h : Nat) : ℝ) <
      ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have h2hR : ((2 * h : Nat) : ℝ) ≤
        ((sizeBoundSeq ε n : Nat) : ℝ) := by exact_mod_cast h2hNat
    have hpos2 : (0 : ℝ) < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
      positivity
    linarith [h2hR, hsizeSpec, hn52, h17n, hpos2]
  refine ⟨partKSeq ε n / 8, htk, hm0pos, ?_⟩
  intro D hD j hl
  have hg : suppMinSeq n + 2 * partKSeq ε n ≤
      (suppAll (D.hidden j)).card := hl
  refine ⟨le_trans (Nat.le_add_right _ _) hg, by omega, ?_⟩
  have hsle : (suppAll (D.hidden j)).card ≤ n := by
    have h1 := Finset.card_le_univ (suppAll (D.hidden j))
    simpa using h1
  have ht8 : 8 * ((partKSeq ε n / 8 : Nat) : ℝ) ≤
      ((partKSeq ε n : Nat) : ℝ) := by
    have h1 : (partKSeq ε n / 8) * 8 ≤ partKSeq ε n :=
      Nat.div_mul_le_self _ _
    have h2 : (((partKSeq ε n / 8) * 8 : Nat) : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hDge : ((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
        ((partKSeq ε n : Nat) : ℝ)) ≤
      (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
    have hA : (7 / 8) * (n : ℝ) ≤
        (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) := by
      have htlen : partKSeq ε n / 8 ≤ n :=
        le_trans htk hklen
      rw [Nat.cast_add, Nat.cast_sub htlen, Nat.cast_one]
      have hklenR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hklen
      push_cast
      linarith
    have hB : (15 / 8) * ((partKSeq ε n : Nat) : ℝ) ≤
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
      have hNat : 2 * partKSeq ε n - partKSeq ε n / 8 + 2 ≤
          ((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 := by omega
      have hcast : ((2 * partKSeq ε n - partKSeq ε n / 8 + 2 : Nat) : ℝ) ≤
          ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
        exact_mod_cast hNat
      have hsub : partKSeq ε n / 8 ≤ 2 * partKSeq ε n := by omega
      set E := ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) with hEdef
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hsleR : ((suppAll (D.hidden j)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsle
    have hprod := mul_le_mul hA hB (by positivity) (by positivity)
    have hsk : ((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) * ((partKSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hsleR (by positivity)
    nlinarith [hprod, hsk,
      mul_nonneg hnR0 (show (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) by positivity)]
  have hltR : ((2 * h : Nat) : ℝ) *
        ((((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ)) ^ (partKSeq ε n / 8)) <
      (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
        (partKSeq ε n / 8)) := by
    calc ((2 * h : Nat) : ℝ) *
          ((((suppAll (D.hidden j)).card : ℝ) *
            ((partKSeq ε n : Nat) : ℝ)) ^
            (partKSeq ε n / 8))
        < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) *
            ((((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ)) ^
              (partKSeq ε n / 8)) :=
          mul_lt_mul_of_pos_right h2t
            (pow_pos (by exact_mod_cast
              Nat.mul_pos (by omega) hk1) _)
      _ = (((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ))) ^
            (partKSeq ε n / 8) := (mul_pow _ _ _).symm
      _ ≤ (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
            ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
              partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
            (partKSeq ε n / 8)) :=
          pow_le_pow_left₀ (by positivity) hDge _
  exact_mod_cast hltR

/-- MintHypF3 bundle: MintHypF2 fields with
`runtime_rel` replaced by `runtime_rel2`
(spec-halving shape, Stage 44). -/
structure MintHypF3 where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  runtime_rel2 : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    Hd.runtime n ≤ (2 * h) * n * 2 ^ (n + 1)

/-- CONDITIONAL composition (mint_16): accuracy +
eventual two-type split fraction (no margin
membership hypothesis; large/small by definition) +
fiber tendsto + collective cost + saving +
runtime_rel2 component. Remaining named fields
verbatim in the section doc and Stage 44/45 docs. -/
theorem capp12_gated_of_mintHypF3 (H : MintHypF3) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      |avgEstimate C (H.Hd.part C) (H.Hd.boundB n)
          (claim611Hyp_proved.estCol C (H.Hd.part C)) -
        C.acceptProb| ≤ H.Hd.errBad n) ∧
    (∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
            ((H.Hd.boundB n : ℝ) + 1)) *
            ((((Finset.univ.filter (fun j => ¬ LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j => ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j => LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) / Real.sqrt ((H.suppMin n : ℝ) + 1))) ∧
    Tendsto (errBadFiber H.Hd.sizeBound H.Hd.partK
      H.Hd.boundB H.suppMin H.W0) atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) {b : Nat},
      BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      Rr ≤ 2 ^ q → Aa ≤ 2 ^ v → (q + v) + t' ≤ t →
      collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t')) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      H.Hd.runtime n ≤ (2 * h) * n * 2 ^ (n + 1)) := by
  refine ⟨fun C hC => gated_accuracy_of_fastD H.Hd C hC, ?_,
    tendsto_errBadFiber_of_mintHypD_paper H.hε0 H.hε1 H.W0
      H.Hd H.hS H.hk H.hB H.hm,
    fun C b hb I s t q v t' Rr Aa hs hst htI hIn hR hA hqt =>
      choiceFamily_totalCost_le C hb I hs hst htI hIn hR hA hqt,
    exponent_saving_of_fast H.Hf,
    fun C hC => H.runtime_rel2 C hC⟩
  filter_upwards [eventually_hpackHyper_large H.hε0 H.hε1]
    with n hn
  intro h C hgate
  have hgate' : sizeOf C ≤ sizeBoundSeq H.ε n := by
    rw [← H.hS]
    exact hgate
  obtain ⟨t, htk, hm0pos, hpack⟩ := hn C hgate'
  have hkEq : H.Hd.partK n = partKSeq H.ε n := congrFun H.hk n
  have hmEq : H.suppMin n = suppMinSeq n := congrFun H.hm n
  by_cases hk0 : 0 < H.Hd.partK n
  · have hk0' : 0 < partKSeq H.ε n := by
      rw [← hkEq]
      exact hk0
    have hkn' : partKSeq H.ε n ≤ n := by
      rw [← hkEq]
      exact H.Hd.partK_le n
    obtain ⟨I, hkI, hgood⟩ :=
      exists_partition_support_ge_hyper_large C hk0' hkn'
        hm0pos htk hpack
    have hkI2 : I.card = H.Hd.partK n := by
      rw [hkEq]
      exact hkI
    have hsize : 2 * h ≤ H.Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
      omega
    have h𝒥sub : ({I} : Finset (Finset (Fin n))) ⊆
        Finset.powersetCard (H.Hd.partK n) Finset.univ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hkI2⟩
    obtain ⟨I', hkI', hfrac⟩ :=
      badSpecs_fraction_split C {I} h𝒥sub
        (k := H.Hd.partK n) (B := H.Hd.boundB n) (W0 := H.W0)
        (m0 := H.suppMin n) (S := H.Hd.sizeBound n)
        (ε := H.ε)
        (Finset.singleton_nonempty I) hk0 (H.Hd.partK_le n)
        hsize (fun D hD j => H.hW C hgate D hD j)
        (fun I' hI' D hD j hl => by
          rw [Finset.mem_singleton] at hI'
          rw [hI', hmEq]
          exact hgood D hD j hl)
    exact ⟨I', hkI', hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      positivity

/-! ## Stage 44 (mint_16): runtime_rel2 composition

`greedy_total_runtime_rel2`: greedy correctness
(mint_13 `exists_good_partition_greedy`, potential
argument) composed with spec-halving cost
(mint_15 `sum_fiberUpdateCost_le`): total
`∑_{r<k} fiberUpdateCost h n r ≤ (2h)·n·2^{n+1}`.
`MintHypF3.runtime_rel2` is exactly this bound shape
as a field on `Hd.runtime`.

Disposition vs `MintHypD.runtime`: checked in-file,
`MintHypD.runtime` is a bare data field with no
relation to `part` anywhere in MintHypD/MintHypF/
MintHypF2. It is therefore DEFUNCT as a runtime
statement (carried only because MintHypD is banked):
superseded at F3 level by `runtime_rel2`, whose bound
is the spec-halving total discharged here. Greedy
potential correctness is discharged (mint_13);
per-step cost in this accounting is spec enumeration
(mint_15), NOT the `runtime_rel` final-spec form —
the two relations are different shapes and both are
recorded verbatim. -/

/-- DISCHARGED (greedy correctness + spec-halving
total in runtime_rel2 shape). -/
theorem greedy_total_runtime_rel2 {n h k : Nat}
    (Bad : Finset (Finset (Fin n))) (hk : k ≤ n)
    (hbad : (badCompletions Bad (∅ : Finset (Fin n)) k).card <
      (completionsCount (∅ : Finset (Fin n)) k).card) :
    (∃ I, I.card = k ∧ I ∉ Bad ∧
      potential Bad I k ≤ potential Bad (∅ : Finset (Fin n)) k) ∧
    (∑ r ∈ Finset.range k, fiberUpdateCost h n r) ≤
      (2 * h) * n * 2 ^ (n + 1) :=
  ⟨exists_good_partition_greedy Bad hk hbad,
    sum_fiberUpdateCost_le hk⟩

/-! ## Stage 45 (mint_16): a(z,r) reconstruction, joint fraction

Fragment reconstruction (loop_research_tcb_01 full
Thm 5.2 quote): deterministic algorithm outputs
multi-output polys `{P_{r,a}}`, `r ∈ [2^{n^{ε/100}}]`,
degree `n^{1-ε/6}`, and a choice `a(z,r)` per pair
`(z,r)`, s.t. for good `z`:
`Pr_{r∼[2^{n^{ε/100}}], x∼Column_z(I)}
[1hotSUM(C(x)) = P_{r,a(z,r)}(C(x))] ≥ 1 - 2^{-n^{ε/500}}`.
So `r` is the randomness index (uniform finite
family), `a` the poly index selected per `(z,r)`,
probability over `(r,x)` jointly. In-file structured
family: `r ∈ range (2^B)` bit patterns (mint_13/14),
`a(z,r) := 0` constant choice (single index in
`Fin Aa`, `Aa ≥ 1`), `P_{r,a} := choiceFamily3Poly`
(mint_13 restriction family, degree `≤ B` general
gates). Correctness per `(r,x)` under live-covers
condition: mint_14 `choiceFamily3_correct_of_live`
(all outputs, all `a`).

DISCHARGED (joint fraction, conditional on mint_14
fields `hcount`/`hcodes` applied uniformly over the
column, plus support bound `Smax`):
`#{ (r,x) good } / (2^B · |Column|) ≥ 1 - Smax/2`
(`choiceFamily3_joint_correct_fraction`, summing
mint_14 per-`x` counts). DISCHARGED (obstruction
term): if some `x` in the column has a support code
`≥ B`, joint good count `≤ 2^B·(|Column|-1)`
(`choiceFamily3_joint_count_le_of_code_ge`) — at
paper parameters (`B ~ n^{ε/100}`, codes in
`[0,4h)`) the conditional fields fail for typical
columns, and the obstruction applies: fraction
`≤ 1 - 1/|Column|` in the best case and `0` when
every `x` has a large code. Paper's `a(z,r)` depends
on `z` through the *construction* (polys themselves
are `z`-independent except via `a`); our constant
`a` choice is the degenerate case — z-dependent `a`
selection cannot avoid the covering obstruction for
restriction families (per-`x` good sets are empty
once a code `≥ B` appears in that `x`'s support,
regardless of `a`). -/

/-- Joint good-pair count equals the sum of per-`x`
good counts. -/
theorem choiceFamily3_joint_card_eq_sum {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (I : Finset (Fin n))
    (z : Fin n → Bool) :
    (((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ varCode v) % 2 = 1)).card =
      ∑ x ∈ Column n I z,
        (((Finset.range (2 ^ B)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ varCode v) % 2 = 1)).card) := by
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro x _
  show (∑ r ∈ Finset.range (2 ^ B),
      (if ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1 then (1 : ℕ) else 0)) =
    ((Finset.range (2 ^ B)).filter (fun r =>
      ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1)).card
  rw [← Finset.card_filter]

/-- DISCHARGED (joint fraction, conditional on
mint_14 `hcount`/`hcodes` over the column + support
bound `Smax`): correct fraction `≥ 1 - Smax/2`. -/
theorem choiceFamily3_joint_correct_fraction {n h : Nat}
    (C : XorThrThr2 n h) {B Smax : Nat} (hB : 1 ≤ B)
    (I : Finset (Fin n)) (z : Fin n → Bool)
    (hcount : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      ((Finset.range (2 ^ B)).filter
        (fun r => (r / 2 ^ varCode v) % 2 = 0)).card ≤
        2 ^ (B - 1))
    (hcodes : ∀ x ∈ Column n I z,
      ∀ v ∈ oneHotSupport C x, varCode v < B)
    (hSmax : ∀ x ∈ Column n I z,
      (oneHotSupport C x).card ≤ Smax) :
    1 - (Smax : ℝ) / 2 ≤
      ((((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ varCode v) % 2 = 1)).card : ℝ) /
        ((2 : ℝ) ^ B * ((Column n I z).card : ℝ)) := by
  have hcolpos : (0 : ℝ) < ((Column n I z).card : ℝ) := by
    exact_mod_cast (column_nonempty I z).card_pos
  have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hperX : ∀ x ∈ Column n I z,
      2 ^ B ≤ ((Finset.range (2 ^ B)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ varCode v) % 2 = 1)).card +
        (oneHotSupport C x).card * 2 ^ (B - 1) := by
    intro x hx
    have hgood := choiceFamily3_good_count C hB x hcount
      (hcodes x hx)
    omega
  have hsumNat : (Column n I z).card * 2 ^ B ≤
      (((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ varCode v) % 2 = 1)).card +
        (Column n I z).card * (Smax * 2 ^ (B - 1)) := by
    rw [choiceFamily3_joint_card_eq_sum]
    calc (Column n I z).card * 2 ^ B
        = ∑ _x ∈ Column n I z, 2 ^ B := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ x ∈ Column n I z,
            (((Finset.range (2 ^ B)).filter (fun r =>
              ∀ v ∈ oneHotSupport C x,
                (r / 2 ^ varCode v) % 2 = 1)).card +
              (Smax * 2 ^ (B - 1))) := by
          apply Finset.sum_le_sum
          intro x hx
          have h1 := hperX x hx
          have h2 : (oneHotSupport C x).card * 2 ^ (B - 1) ≤
              Smax * 2 ^ (B - 1) :=
            Nat.mul_le_mul (hSmax x hx) (Nat.le_refl _)
          omega
      _ = (∑ x ∈ Column n I z,
            (((Finset.range (2 ^ B)).filter (fun r =>
              ∀ v ∈ oneHotSupport C x,
                (r / 2 ^ varCode v) % 2 = 1)).card)) +
            (Column n I z).card * (Smax * 2 ^ (B - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, Nat.cast_id]
  have hcast : ((Column n I z).card : ℝ) * (2 : ℝ) ^ B ≤
      ((((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ varCode v) % 2 = 1)).card : ℝ) +
        ((Column n I z).card : ℝ) *
          ((Smax : ℝ) * (2 : ℝ) ^ (B - 1)) := by
    exact_mod_cast hsumNat
  have h2B : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 :=
      ⟨B - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [le_div_iff₀ (mul_pos h2Bpos hcolpos)]
  have heq : (1 - (Smax : ℝ) / 2) *
        ((2 : ℝ) ^ B * ((Column n I z).card : ℝ)) =
      ((Column n I z).card : ℝ) * (2 : ℝ) ^ B -
        ((Column n I z).card : ℝ) *
          ((Smax : ℝ) * (2 : ℝ) ^ (B - 1)) := by
    rw [h2B]
    ring
  rw [heq]
  linarith [hcast]

/-- DISCHARGED (joint obstruction): if some column
point has a support code `≥ B`, joint good count
`≤ 2^B·(|Column|-1)`. -/
theorem choiceFamily3_joint_count_le_of_code_ge {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (I : Finset (Fin n))
    (z : Fin n → Bool) (x0 : Fin n → Bool)
    (hx0 : x0 ∈ Column n I z)
    (hv : ∃ v ∈ oneHotSupport C x0, B ≤ varCode v) :
    (((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ varCode v) % 2 = 1)).card ≤
      2 ^ B * ((Column n I z).card - 1) := by
  rw [choiceFamily3_joint_card_eq_sum]
  have hzero : ((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x0,
          (r / 2 ^ varCode v) % 2 = 1)).card = 0 :=
    choiceFamily3_good_count_eq_zero C x0 hv
  have hsplit := Finset.add_sum_erase (Column n I z)
    (fun x => ((Finset.range (2 ^ B)).filter (fun r =>
      ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1)).card) hx0
  rw [← hsplit, hzero, zero_add]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ B)
    (fun x _ => ?_)).trans_eq ?_
  · refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_range]
  · rw [nsmul_eq_mul, Nat.cast_id,
      Finset.card_erase_of_mem hx0, mul_comm]

/-! ## Stage 46 (mint_17): bad_bound normalization + tendsto

Normalization (read verbatim from `MintHypD.bad_bound`):
`((badSpecs C (part C) (boundB n)).card : ℝ) *
(2:ℝ)^((part C).card) / (2:ℝ)^n ≤ errBad n` — i.e.
`badSpecs / 2^{n-|part C|}`: the fraction of COLUMNS
(specs) that are bad at the chosen partition. Not an
average over gates, not a max over gates: a union-type
column fraction. Mint_14/16 split bounds are in exactly
this normalization.

DISCHARGED (conditional tendsto): under MintHypF3 plus
the named `#small` growth field `hsmall` (small-count
term `≤ errSmall n → 0`), the MintHypF3 fraction bound
(namely `errBadFiber + errSmall`) tends to `0`:
`mintHypF3_fraction_tendsto_conditional`.

REFUTED (bound-form tendsto without growth field):
`not_tendsto_smallTerm_bound_paper` — at paper
sequences the small-term bound expression with
`#small = sizeBoundSeq` (all gates small) is
`≳ c·n^{1/2-2ε/5} → ∞`, in particular does not tend
to `0`. This refutes tendsto of the mint_14/16
two-type *bound*, not of the actual bad fraction
(which sharper per-gate analysis could still send
to `0` — mint_15 averaging shows the bound is lossy
exactly when many gates are simultaneously small). -/

/-- DISCHARGED (conditional tendsto): MintHypF3
fraction `≤ errBadFiber + errSmall` eventually, hence
the bound tends to `0` under the named `#small`
growth field `hsmall`. -/
theorem mintHypF3_fraction_tendsto_conditional
    (H : MintHypF3) (errSmall : Nat → ℝ)
    (herr0 : Tendsto errSmall atTop (nhds 0))
    (hsmall : ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h),
        sizeOf C ≤ H.Hd.sizeBound n →
        ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
            ((H.Hd.boundB n : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j =>
              ¬ LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ)) ≤
          errSmall n) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
            H.suppMin H.W0 n + errSmall n := by
  filter_upwards [(capp12_gated_of_mintHypF3 H).2.1, hsmall]
    with n hn hsmalln
  intro h C hgate
  obtain ⟨I, hkI, hfrac⟩ := hn C hgate
  refine ⟨I, hkI, hfrac.trans ?_⟩
  have hsize : 2 * h ≤ H.Hd.sizeBound n := by
    have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
    omega
  have hlargeCount : ((Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.left.hidden j))).card +
        (Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.right.hidden j))).card : ℕ) ≤
      H.Hd.sizeBound n := by
    have hL := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin h)))
      (p := fun j => LargeSupport H.ε (C.left.hidden j))
    have hR := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin h)))
      (p := fun j => LargeSupport H.ε (C.right.hidden j))
    simp only [Finset.card_univ, Fintype.card_fin] at hL hR
    omega
  have hlargeTerm : ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
        ((H.Hd.boundB n : ℝ) + 1)) *
      ((((Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.left.hidden j))).card +
        (Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) /
        Real.sqrt ((H.suppMin n : ℝ) + 1)) ≤
      errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
        H.suppMin H.W0 n := by
    unfold errBadFiber
    have hnum : ((H.Hd.partK n * H.W0 : ℕ) : ℝ) *
          (((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) ≤
        ((H.Hd.sizeBound n * H.Hd.partK n * H.W0 : ℕ) : ℝ) := by
      have h1 : (((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) ≤
          (H.Hd.sizeBound n : ℝ) := by
        exact_mod_cast hlargeCount
      calc ((H.Hd.partK n * H.W0 : ℕ) : ℝ) *
            (((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ)
          ≤ ((H.Hd.partK n * H.W0 : ℕ) : ℝ) *
              (H.Hd.sizeBound n : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((H.Hd.sizeBound n * H.Hd.partK n * H.W0 : ℕ) : ℝ) := by
            push_cast
            ring
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hdecomp : ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
        ((H.Hd.boundB n : ℝ) + 1)) *
      (((((Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) +
        (((Finset.univ.filter (fun j =>
            LargeSupport H.ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j =>
            LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) /
          Real.sqrt ((H.suppMin n : ℝ) + 1))) =
      ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
          ((H.Hd.boundB n : ℝ) + 1)) *
        ((((Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ)) +
        ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
          ((H.Hd.boundB n : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) /
            Real.sqrt ((H.suppMin n : ℝ) + 1)) := by
    ring
  rw [hdecomp]
  exact (add_le_add (hsmalln C hgate) hlargeTerm).trans_eq
    (add_comm _ _)

/-- DISCHARGED (refutation of bound-form tendsto):
at paper sequences the all-small bound expression
does not tend to `0` (it tends to `atTop`). -/
theorem not_tendsto_smallTerm_bound_paper {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {W0 : Nat} (hW0 : 0 < W0) :
    ¬ Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1)) atTop (nhds 0) := by
  have hexp : (0 : ℝ) < 1 / 2 - 2 * ε / 5 := by linarith
  have htop : Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1)) atTop atTop := by
    have ht : Tendsto (fun n : Nat =>
        ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5))
        atTop atTop :=
      ((tendsto_rpow_atTop hexp).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity : (0 : ℝ) < (W0 : ℝ) / 8)
    refine tendsto_atTop_mono' atTop ?_ ht
    have hrpow2 : ∀ᶠ (n : Nat) in atTop,
        (2 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
        linarith)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop 1, hrpow2]
      with n hn1 hr2
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hceil : (n : ℝ) ^ (5 / 2 - ε) ≤
        ((sizeBoundSeq ε n : ℕ) : ℝ) := by
      unfold sizeBoundSeq
      exact Nat.le_ceil _
    have hpartk : (n : ℝ) ^ (ε / 10) / 2 ≤
        ((partKSeq ε n : Nat) : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≥
          (n : ℝ) ^ (ε / 10) - 1 := by
        have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
        have h2 : ((partKSeq ε n : Nat) : ℝ) =
            ((⌊(n : ℝ) ^ (ε / 10)⌋₊ : Nat) : ℝ) := rfl
        rw [h2]
        linarith [h1]
      linarith [hf, hr2]
    have hbound : ((boundBSeq ε n : Nat) : ℝ) + 1 ≤
        4 * (n : ℝ) ^ (2 - ε / 2) := by
      have hf : ((boundBSeq ε n : Nat) : ℝ) ≤
          (n : ℝ) ^ (2 - ε / 2) := by
        unfold boundBSeq
        exact Nat.floor_le (Real.rpow_nonneg hn0.le _)
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) :=
        Real.one_le_rpow hnR (by linarith)
      linarith [hf, h1]
    have hprod : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) /
        (n : ℝ) ^ (2 - ε / 2) =
        (n : ℝ) ^ (1 / 2 - 2 * ε / 5) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_sub hn0]
      congr 1
      ring
    have hW0R : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hW0
    have hnum : ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5) ≤
        (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
          ((boundBSeq ε n : ℝ) + 1) := by
      rw [le_div_iff₀ (by
        have : (0 : ℝ) < ((boundBSeq ε n : Nat) : ℝ) + 1 := by
          positivity
        linarith [this])]
      have h1 : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) ≤
          ((sizeBoundSeq ε n : Nat) : ℝ) *
            ((partKSeq ε n : Nat) : ℝ) * 2 := by
        have ha := mul_le_mul hceil (by linarith [hpartk] :
          (n : ℝ) ^ (ε / 10) ≤
            2 * ((partKSeq ε n : Nat) : ℝ))
          (Real.rpow_nonneg hn0.le _)
          (by positivity)
        linarith [ha]
      have hden : ((boundBSeq ε n : ℝ) + 1) ≤
          4 * (n : ℝ) ^ (2 - ε / 2) := hbound
      have hCne : (n : ℝ) ^ (2 - ε / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hn0 _).ne'
      calc ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5) *
            (((boundBSeq ε n : Nat) : ℝ) + 1)
          ≤ ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5) *
              (4 * (n : ℝ) ^ (2 - ε / 2)) := by
            apply mul_le_mul_of_nonneg_left hden
            positivity
        _ = ((W0 : ℝ) / 2) * ((n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10)) := by
            rw [← hprod]
            field_simp
            ring
        _ ≤ ((sizeBoundSeq ε n : Nat) : ℝ) *
              ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left h1
              (show (0 : ℝ) ≤ (W0 : ℝ) / 2 by positivity)
            have e : ((sizeBoundSeq ε n : Nat) : ℝ) *
                  ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) =
                ((W0 : ℝ) / 2) * (((sizeBoundSeq ε n : Nat) : ℝ) *
                  ((partKSeq ε n : Nat) : ℝ) * 2) := by ring
            rw [e]
            exact h2
        _ = ((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ) := by
            push_cast
            ring
    exact hnum
  intro h0
  have hlt : ∀ᶠ (n : Nat) in atTop,
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1) < 1 :=
    h0.eventually (Iio_mem_nhds zero_lt_one)
  have hge : ∀ᶠ (n : Nat) in atTop,
      (1 : ℝ) ≤ (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1) :=
    htop.eventually_ge_atTop 1
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  linarith

/-! ## Stage 47 (mint_17): final-step cost at runtime_rel scale

At the final greedy step `|P| = k-1`, completions of
`insert x P` are singletons
(`completionsCount_insert_card_eq_one`: count
`C(n-k,0) = 1`). Badness of that single completion
costs a column enumeration: `|Spec (insert x P)| =
2^{n-k}` specs × `perEvalCost` (mint_14 model).
`badCheckCost h n k := 2^{n-k} · perEvalCost h n`,
total final step `≤ (2h)·n²·2^{n-k}` — exactly the
`runtime_rel` shape (DISCHARGED,
`finalStepCost_le`). Intermediate steps remain above
this scale (mint_14/15 gap factors), so `runtime_rel`
as a total-runtime bound is still conditional; the
final-step form is discharged. -/

/-- DISCHARGED: final-step completions are singletons. -/
theorem completionsCount_insert_card_eq_one {n : Nat}
    {P : Finset (Fin n)} {x : Fin n} {k : Nat}
    (hP : (insert x P).card = k) :
    (completionsCount (insert x P) k).card = 1 := by
  have h1 := card_powersetCard_filter_subset (insert x P) hP
    (le_refl k)
  simpa [completionsCount] using h1

/-- Badness-check cost at final-spec scale: column
specs `2^{n-k}` × per-spec gate evals. -/
def badCheckCost (h n k : Nat) : Nat :=
  2 ^ (n - k) * perEvalCost h n

/-- DISCHARGED (final-step total at runtime_rel
shape): all candidates at the final step cost
`≤ (2h)·n²·2^{n-k}`. -/
theorem finalStepCost_le {n h k : Nat} (P : Finset (Fin n)) :
    (∑ _x ∈ Finset.univ \ P, badCheckCost h n k) ≤
      (2 * h) * n * n * 2 ^ (n - k) := by
  calc (∑ _x ∈ Finset.univ \ P, badCheckCost h n k)
      = (Finset.univ \ P).card * badCheckCost h n k := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * badCheckCost h n k := by
        have hcardle : (Finset.univ \ P).card ≤ n := by
          have h1 := Finset.card_le_univ (Finset.univ \ P)
          simpa using h1
        exact Nat.mul_le_mul hcardle (Nat.le_refl _)
    _ = (2 * h) * n * n * 2 ^ (n - k) := by
        unfold badCheckCost perEvalCost
        ring

/-! ## Stage 48 (mint_17): color-class structured family

Blocks of `β` consecutive codes: `blockOf β v =
varCode v / β`. Live set `liveColor q β` = union of
blocks selected by bits of `q`
(`(q / 2^(blockOf v)) % 2 = 1`). Degree DISCHARGED:
`|liveColor q β| ≤ β · #{selected blocks}` via
`v ↦ (blockOf v, varCode v % β)` injection into
selected-blocks × `range β` (`varCode` injective,
mint_13; codes `< 4h` DISCHARGED `varCode_lt`).
Correctness DISCHARGED conditional form
(`colorFamily_eval`): live covers support ⇒ exact
restricted evaluation (mint_13 `eval_restrictPoly`).

Count theorem DISCHARGED conditional on the named
per-block count field `hcountColor` (verbatim below):
good patterns `≥ 2^Nb - |supp|·2^{Nb-1}` over
`q ∈ range (2^Nb)` — block indices `< Nb` are
automatic for `Nb = 4h` (hcodes analog discharged by
`varCode_lt` + div bound), unlike mint_14's code
range issue. Tension exact: degree `≤ β·#selected`
is `≤ B` only for patterns selecting `≤ B/β` blocks;
uniform over all `2^Nb` patterns, typical live size
is `~2h` — degree and probability requirements pull
opposite directions (same tension as mint_13/14,
now with block structure explicit). -/

/-- Block index of a variable (blocks of `β`
consecutive codes). -/
def blockOf {h : Nat} (β : Nat)
    (v : (Fin h ⊕ Fin h) × Fin 2) : Nat :=
  varCode v / β

/-- DISCHARGED: variable codes are `< 4h`. -/
theorem varCode_lt {h : Nat} (v : (Fin h ⊕ Fin h) × Fin 2) :
    varCode v < 4 * h := by
  obtain ⟨v1, v2⟩ := v
  have h2 : v2.val < 2 := v2.isLt
  unfold varCode
  rcases v1 with i | i
  · have h1 := i.isLt
    dsimp only
    omega
  · have h1 := i.isLt
    dsimp only
    have e1 : (h + i.val) * 2 + v2.val ≤ (h + (h - 1)) * 2 + 1 := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_right
        omega
      · omega
    have e2 : (h + (h - 1)) * 2 + 1 < 4 * h := by omega
    exact lt_of_le_of_lt e1 e2

/-- Live set of color pattern `q`: union of selected
blocks. -/
def liveColor {h : Nat} (q β : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ blockOf β v) % 2 = 1)

/-- DISCHARGED: block index `< 4h` when `β ≥ 1`. -/
theorem blockOf_lt {h β : Nat} (hβ : 0 < β)
    (v : (Fin h ⊕ Fin h) × Fin 2) : blockOf β v < 4 * h :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (varCode_lt v)

/-- DISCHARGED (color live-size bound):
`|liveColor q β| ≤ β · #{selected blocks < 4h}`. -/
theorem liveColor_card_le {h q β : Nat} (hβ : 0 < β) :
    (liveColor (h := h) q β).card ≤
      β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card := by
  refine (Finset.card_le_card_of_injOn
    (t := ((Finset.range (4 * h)).filter
      (fun b => (q / 2 ^ b) % 2 = 1)) ×ˢ Finset.range β)
    (fun v => (blockOf β v, varCode v % β)) ?_ ?_).trans_eq ?_
  · intro v hv
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (blockOf_lt hβ v),
          (Finset.mem_filter.mp hv).2⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hβ)
  · intro v _ w _ hvw
    have h1 : blockOf β v = blockOf β w := congrArg Prod.fst hvw
    have h2 : varCode v % β = varCode w % β :=
      congrArg Prod.snd hvw
    have hcode : varCode v = varCode w := by
      have e1 : varCode v =
          β * blockOf β v + varCode v % β :=
        (Nat.div_add_mod _ _).symm
      have e2 : varCode w =
          β * blockOf β w + varCode w % β :=
        (Nat.div_add_mod _ _).symm
      rw [e1, e2, h1, h2]
    exact varCode_injective hcode
  · rw [Finset.card_product, Finset.card_range, mul_comm]

/-- Color-class restricted polys. -/
def colorFamilyPoly {n h : Nat} (C : XorThrThr2 n h)
    (q β : Nat) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (Finset.univ \ liveColor (h := h) q β)

/-- DISCHARGED (color degree): degree
`≤ β · #{selected blocks}` for arbitrary `h`. -/
theorem colorFamily_degree {n h : Nat}
    (C : XorThrThr2 n h) {q β : Nat} (hβ : 0 < β)
    (i : Fin 3) :
    (colorFamilyPoly C q β i).DegreeBound
      (β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card) := by
  refine degreeBound_mono (liveColor_card_le hβ) ?_
  exact degreeBound_restrictPoly_le _
    (Finset.univ \ liveColor (h := h) q β)
    (liveColor (h := h) q β)
    (fun i hi => by
      by_contra hcon
      exact hi (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hcon⟩))

/-- DISCHARGED (color correctness): live covers
support ⇒ exact restricted evaluation. -/
theorem colorFamily_eval {n h : Nat} (C : XorThrThr2 n h)
    {q β : Nat} (x : Fin n → Bool)
    (hlive : ∀ v ∈ oneHotSupport C x,
      v ∈ liveColor (h := h) q β)
    (i : Fin 3) :
    (colorFamilyPoly C q β i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) := by
  apply eval_restrictPoly
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hvsupp : v ∉ oneHotSupport C x := by
    intro hvmem
    exact hv.2 (hlive v hvmem)
  unfold oneHotSupport at hvsupp
  rw [Finset.mem_filter] at hvsupp
  push_neg at hvsupp
  exact hvsupp (Finset.mem_univ v)

theorem colorFamily3_good_count {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hNb : 0 < Nb)
    (x : Fin n → Bool)
    (hcount : ∀ b : Nat,
      ((Finset.range (2 ^ Nb)).filter
        (fun r => (r / 2 ^ b) % 2 = 0)).card ≤
        2 ^ (Nb - 1)) :
    2 ^ Nb - (oneHotSupport C x).card * 2 ^ (Nb - 1) ≤
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOf β v) % 2 = 1)).card := by
  set S := oneHotSupport C x with hSdef
  have hbadle : ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0)).card ≤
      S.card * 2 ^ (Nb - 1) := by
    have hsub : (Finset.range (2 ^ Nb)).filter (fun r =>
          ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0) ⊆
        S.biUnion (fun v => (Finset.range (2 ^ Nb)).filter
          (fun r => (r / 2 ^ blockOf β v) % 2 = 0)) := by
      intro r hr
      rw [Finset.mem_biUnion]
      obtain ⟨hrange, v, hvS, hvbit⟩ := Finset.mem_filter.mp hr
      exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hrange, hvbit⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (Nb - 1))
      (fun v hv => hcount (blockOf β v))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ Nb))
    (p := fun r => ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0)
  have hgoodEq : (Finset.range (2 ^ Nb)).filter
        (fun r => ∀ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 1) =
      (Finset.range (2 ^ Nb)).filter
        (fun r => ¬ ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro hgood ⟨v, hvS, hv0⟩
      have h1 := hgood v hvS
      omega
    · intro hnot v hvS
      by_contra hne
      apply hnot
      refine ⟨v, hvS, ?_⟩
      by_cases hbit : (r / 2 ^ blockOf β v) % 2 = 0
      · exact hbit
      · have hlt : (r / 2 ^ blockOf β v) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [hgoodEq]
  have hcardrange : (Finset.range (2 ^ Nb)).card = 2 ^ Nb :=
    Finset.card_range _
  omega

/-! ## Stage 49 (mint_18): actual fraction tendsto via √-averaged bound

Normalization (mint_17): column fraction. Per-gate
averaged term with √ saving: `C(m,⌊m/2⌋) ≤ 2^m/√(m+1)`
(mint_08 `fiberAbs_sq_mul_le`) and `suppOut ≥ s-k`
pointwise, so averaged over `𝒥 = powersetCard`:
per-gate contribution
`≤ (s_g·k·W0)/(n·(B+1)·√(s_g-k+1))`
(`badSpecs_fraction_avg_sqrt`, via mint_15
`absWeightIn_le_inter` + mint_10 double count).
Summing with `s/√(s-k+1) ≤ 2k+√(2n)` for `s ≤ n`
(`supp_div_sqrt_le`): fraction
`≤ majorant(n) := (2h·k·W0·(2k+√(2n)))/(n·(B+1))`
for the `I` chosen by averaging — for ALL gates, no
split, no `Smax`. At paper sequences the majorant is
`≤ C·n^{-ε/5}` eventually, hence `→ 0`
(`tendsto_majorant_paper`): actual fraction tendsto
DISCHARGED at paper sequences under MintHypD
identifications + BoundedWeight. This resolves
mint_17's bound-form saturation: the √ saving with
averaging gains the missing `√n` factor. -/

/-- DISCHARGED: `s/√(s-k+1) ≤ 2k+√(2n)` for `s ≤ n`. -/
theorem supp_div_sqrt_le {s k n : Nat} (hs : s ≤ n)
    (hk : k ≤ n) (hk0 : 0 < k) :
    (s : ℝ) / Real.sqrt ((s - k + 1 : ℕ) : ℝ) ≤
      2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ)) := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((s - k + 1 : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  by_cases hcase : s < 2 * k
  · refine (div_le_self (by positivity) hsqrt1).trans ?_
    have hcast : (s : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (le_of_lt hcase)
    have hsqrt0 : (0 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_nonneg _
    linarith [hcast, hsqrt0]
  · have hs2k : 2 * k ≤ s := le_of_not_gt hcase
    have hge : (s : ℝ) / 2 ≤ ((s - k + 1 : ℕ) : ℝ) := by
      have hNat : s ≤ 2 * (s - k + 1) := by omega
      have hcast : (s : ℝ) ≤ 2 * ((s - k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hNat
      push_cast at hcast ⊢
      linarith [hcast]
    have hsqrtge : Real.sqrt ((s : ℝ) / 2) ≤
        Real.sqrt ((s - k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hge
    have hspos : (0 : ℝ) < (s : ℝ) / 2 := by
      have h1 : 0 < s := lt_of_lt_of_le (by omega) hs2k
      have h2 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast h1
      linarith
    have h1 : (s : ℝ) / Real.sqrt ((s - k + 1 : ℕ) : ℝ) ≤
        (s : ℝ) / Real.sqrt ((s : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr hspos) hsqrtge
    refine h1.trans ?_
    have h2 : (s : ℝ) / Real.sqrt ((s : ℝ) / 2) =
        Real.sqrt (2 * (s : ℝ)) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hspos).ne',
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * s),
        show 2 * (s : ℝ) * ((s : ℝ) / 2) = (s : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [h2]
    have hle : Real.sqrt (2 * (s : ℝ)) ≤
        Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left 2 hs)
    have hsqrt0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    linarith [hle, hsqrt0]

/-- DISCHARGED (√-refined per-gate term): fiber term
with `|supp∩I|` factor and `1/√(suppOut+1)` saving. -/
theorem absWeightIn_mul_FmaxSpec_le_sqrt {n : Nat}
    (g : ThrGate n) {W0 : Nat} (hW : BoundedWeight W0 g)
    (I : Finset (Fin n)) :
    ((absWeightIn g I * FmaxSpec g I : ℕ) : ℝ) ≤
      (((suppAll g) ∩ I).card * W0 : ℕ) *
        (2 : ℝ) ^ (n - I.card) /
          Real.sqrt (((suppOutside g I).card : ℝ) + 1) := by
  have hNat : absWeightIn g I * FmaxSpec g I ≤
      (((suppAll g) ∩ I).card * W0) *
        (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) :=
    absWeightIn_mul_FmaxSpec_le_inter g hW I
  have hfibsq : (((2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) : ℕ) : ℝ)) ^ 2 *
        (((suppOutside g I).card : ℝ) + 1) ≤
      ((2 : ℝ) ^ (n - I.card)) ^ 2 := by
    have hsq := choose_sq_mul_succ_le (suppOutside g I).card
    have hcard := supp_add_zeros_card g I
    have hNat : (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) ^ 2 *
          ((suppOutside g I).card + 1) ≤
        (2 ^ (n - I.card)) ^ 2 := by
      calc (2 ^ (zerosOutside g I).card *
            ((suppOutside g I).card.choose
              ((suppOutside g I).card / 2))) ^ 2 *
            ((suppOutside g I).card + 1)
          = (2 ^ (zerosOutside g I).card) ^ 2 *
              (((suppOutside g I).card.choose
                ((suppOutside g I).card / 2)) ^ 2 *
                ((suppOutside g I).card + 1)) := by ring
        _ ≤ (2 ^ (zerosOutside g I).card) ^ 2 *
              4 ^ ((suppOutside g I).card) :=
            Nat.mul_le_mul_left _ hsq
        _ = (2 ^ (n - I.card)) ^ 2 := by
            rw [show (4 : ℕ) ^ ((suppOutside g I).card) =
              2 ^ (2 * (suppOutside g I).card) from by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
              ← pow_mul, ← pow_add, ← pow_mul]
            congr 1
            omega
    exact_mod_cast hNat
  have hfibnn : (0 : ℝ) ≤ ((2 ^ (zerosOutside g I).card *
      ((suppOutside g I).card.choose
        ((suppOutside g I).card / 2)) : ℕ) : ℝ) := by positivity
  have hfib : ((2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (n - I.card) /
        Real.sqrt (((suppOutside g I).card : ℝ) + 1) := by
    have hsq2 : (((2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) : ℕ) : ℝ) *
        Real.sqrt (((suppOutside g I).card : ℝ) + 1)) ^ 2 ≤
        ((2 : ℝ) ^ (n - I.card)) ^ 2 := by
      calc (((2 ^ (zerosOutside g I).card *
              ((suppOutside g I).card.choose
                ((suppOutside g I).card / 2)) : ℕ) : ℝ) *
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) ^ 2
          = (((2 ^ (zerosOutside g I).card *
              ((suppOutside g I).card.choose
                ((suppOutside g I).card / 2)) : ℕ) : ℝ)) ^ 2 *
              (((suppOutside g I).card : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((2 : ℝ) ^ (n - I.card)) ^ 2 := hfibsq
    have habs := abs_le_of_sq_le_sq hsq2
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - I.card))
    rw [abs_of_nonneg (mul_nonneg hfibnn (Real.sqrt_nonneg _))]
      at habs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr
      (show (0 : ℝ) < ((suppOutside g I).card : ℝ) + 1 by
        positivity))).mpr habs
  refine (by exact_mod_cast hNat : ((absWeightIn g I *
      FmaxSpec g I : ℕ) : ℝ) ≤
      ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
        ((2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) : ℕ) : ℝ)).trans ?_
  have hfactor : (0 : ℝ) ≤
      (((suppAll g) ∩ I).card * W0 : ℕ) := by positivity
  calc ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
        ((2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) : ℕ) : ℝ)
      ≤ ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (n - I.card) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfib hfactor
    _ = ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (n - I.card) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1) := by
        rw [mul_div_assoc]

/-- DISCHARGED (√-averaged fraction, all gates):
some `k`-partition has column fraction
`≤ (k·W0/(n·(B+1)))·∑_g s_g/√(s_g-k+1)`. -/
theorem badSpecs_fraction_avg_sqrt2 {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1))) *
          (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
            (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ)))) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    with h𝒥def
  have h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ :=
    Finset.Subset.refl _
  have h𝒥ne : 𝒥.Nonempty := by
    rw [← Finset.card_pos, h𝒥def, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp hI𝒥).2
  refine ⟨I, hkI, ?_⟩
  have hcard𝒥 : 𝒥.card = n.choose k := by
    rw [h𝒥def, Finset.card_powersetCard]
    simp
  have htermSqrt : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
        (((suppAll g) ∩ I').card * W0 : ℕ) *
          (2 : ℝ) ^ (n - k) /
            Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) := by
    intro I' g hkI' hgW
    have h1 := absWeightIn_mul_FmaxSpec_le_sqrt g hgW I'
    have hsuppOut : (suppAll g).card - k ≤
        (suppOutside g I').card := by
      have heq := suppOutsideCount_eq g I'
      have hle : ((suppAll g) ∩ I').card ≤ k := by
        rw [← hkI']
        exact Finset.card_le_card Finset.inter_subset_right
      omega
    have hsqrtge : Real.sqrt
          (((suppAll g).card - k + 1 : ℕ) : ℝ) ≤
        Real.sqrt (((suppOutside g I').card : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      have hcast : (((suppAll g).card - k + 1 : ℕ) : ℝ) ≤
          ((suppOutside g I').card : ℝ) + 1 := by
        exact_mod_cast (by omega :
          (suppAll g).card - k + 1 ≤ (suppOutside g I').card + 1)
      exact hcast
    have hnum : (0 : ℝ) ≤
        (((suppAll g) ∩ I').card * W0 : ℕ) * (2 : ℝ) ^ (n - k) := by
      positivity
    have hsqrtpos : (0 : ℝ) <
        Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by
        have : (0 : ℝ) < (((suppAll g).card - k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos _
        linarith [this])
    refine h1.trans ?_
    rw [hkI'] at h1 ⊢
    exact div_le_div_of_nonneg_left hnum hsqrtpos hsqrtge
  have hperGate : ∀ (g : ThrGate n), BoundedWeight W0 g →
      ((∑ I' ∈ 𝒥, absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
        ((suppAll g).card : ℝ) / Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
            ((n - 1).choose (k - 1) : ℝ)) := by
    intro g hgW
    have hsumCast : ((∑ I' ∈ 𝒥, absWeightIn g I' *
          FmaxSpec g I' : ℕ) : ℝ) =
        ∑ I' ∈ 𝒥, ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hsumCast]
    calc (∑ I' ∈ 𝒥, ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ))
        ≤ ∑ I' ∈ 𝒥, ((((suppAll g) ∩ I').card * W0 : ℕ) : ℝ) *
            (2 : ℝ) ^ (n - k) /
              Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun I' hI' =>
            htermSqrt I' g
              (Finset.mem_powersetCard.mp (h𝒥sub hI')).2 hgW)
      _ = (((suppAll g).card : ℝ) *
            ((n - 1).choose (k - 1) : ℝ)) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) /
              Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_div]
          have hterm2 : ∀ I' : Finset (Fin n),
              ((((suppAll g) ∩ I').card * W0 : ℕ) : ℝ) *
                (2 : ℝ) ^ (n - k) =
              (((suppAll g) ∩ I').card : ℝ) *
                ((W0 : ℝ) * (2 : ℝ) ^ (n - k)) := by
            intro I'
            push_cast
            ring
          rw [Finset.sum_congr rfl (g := fun I' =>
            (((suppAll g) ∩ I').card : ℝ) *
              ((W0 : ℝ) * (2 : ℝ) ^ (n - k)))
            (fun I' _ => hterm2 I')]
          rw [← Finset.sum_mul]
          have hsumInter : ((∑ I' ∈ 𝒥, ((suppAll g) ∩ I').card : ℕ) : ℝ) =
              ((suppAll g).card : ℝ) *
                ((n - 1).choose (k - 1) : ℝ) := by
            have h1 := sum_card_inter_powersetCard (suppAll g) hk0
            rw [h𝒥def]
            exact_mod_cast h1
          have hsumCast2 : ((∑ I' ∈ 𝒥, ((suppAll g) ∩ I').card : ℕ) : ℝ) =
              ∑ I' ∈ 𝒥, (((suppAll g) ∩ I').card : ℝ) := by
            push_cast
            rfl
          rw [← hsumCast2, hsumInter]
          ring
      _ = ((suppAll g).card : ℝ) /
            Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
              ((n - 1).choose (k - 1) : ℝ)) := by
          field_simp
  have hsumR : ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) ≤
      (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
        (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
        ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
          ((n - 1).choose (k - 1) : ℝ))) := by
    have hcastSum : ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) =
        (∑ I' ∈ 𝒥, (((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) +
          (∑ I' ∈ 𝒥, (((∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) := by
      push_cast
      rw [Finset.sum_add_distrib]
    rw [hcastSum]
    have hside : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        (∑ I' ∈ 𝒥, (((∑ j, absWeightIn (D.hidden j) I' *
            FmaxSpec (D.hidden j) I') : ℕ) : ℝ)) ≤
          (∑ j : Fin h, ((suppAll (D.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (D.hidden j)).card - k + 1 : ℕ) : ℝ)) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
              ((n - 1).choose (k - 1) : ℝ)) := by
      intro D hD
      have hcast2 : (∑ I' ∈ 𝒥,
            (((∑ j, absWeightIn (D.hidden j) I' *
              FmaxSpec (D.hidden j) I') : ℕ) : ℝ)) =
          ∑ j : Fin h, ((∑ I' ∈ 𝒥, absWeightIn (D.hidden j) I' *
              FmaxSpec (D.hidden j) I' : ℕ) : ℝ) := by
        simp only [Nat.cast_sum]
        rw [Finset.sum_comm]
      rw [hcast2, Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ =>
        hperGate _ (hW D hD j))
    have hL := hside C.left (Or.inl rfl)
    have hR := hside C.right (Or.inr rfl)
    have h := add_le_add hL hR
    refine h.trans_eq ?_
    ring
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := lt_of_lt_of_le hk0 hkn
    exact_mod_cast h1
  have hCnkpos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hCnkne : (n.choose k : ℝ) ≠ 0 := ne_of_gt hCnkpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hB1ne : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2powne : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hineqR : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (n.choose k : ℝ) ≤
      (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
        (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
        ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
          ((n - 1).choose (k - 1) : ℝ))) := by
    have h1 : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ) ≤
        ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) := by
      rw [← hcard𝒥]
      exact_mod_cast hineq
    exact h1.trans hsumR
  have hidR : (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) =
      (k : ℝ) * ((n.choose k : ℕ) : ℝ) := by
    have h := Nat.choose_mul (show 1 ≤ k from hk0)
      (n := n) (k := k) (s := 1)
    simp only [Nat.choose_one_right] at h
    have hcast : ((n.choose k * k : ℕ) : ℝ) =
        ((n * ((n - 1).choose (k - 1)) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith [hcast]
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
            ((n - 1).choose (k - 1) : ℝ))) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hineqR (by positivity)
    _ = (((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1))) *
          (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ)))) := by
        have hCfrac : (((n - 1).choose (k - 1) : ℕ) : ℝ) /
            ((n.choose k : ℕ) : ℝ) = (k : ℝ) / (n : ℝ) := by
          rw [div_eq_div_iff hCnkne hnne]
          linear_combination hidR
        have e1 : (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
            (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
              ((n - 1).choose (k - 1) : ℝ))) /
            (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) =
          ((((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
            (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
            (W0 : ℝ) / ((B : ℝ) + 1)) *
            ((((n - 1).choose (k - 1) : ℕ) : ℝ) /
              ((n.choose k : ℕ) : ℝ))) := by
          field_simp
        rw [e1, hCfrac]
        push_cast
        field_simp

/-- DISCHARGED (majorant corollary): fraction
`≤ (2h·k·W0·(2k+√(2n)))/(n·(B+1))` for all gates. -/
theorem badSpecs_fraction_avg_sqrt2_le_majorant {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((2 * h * k * W0 : ℕ)) : ℝ) *
          (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) /
            ((n : ℝ) * ((B : ℝ) + 1)) := by
  obtain ⟨I, hkI, hfrac⟩ :=
    badSpecs_fraction_avg_sqrt2 C hk0 hkn hW
  refine ⟨I, hkI, hfrac.trans ?_⟩
  have hsumBound : ∀ (D : ThrThr2 n h),
      D = C.left ∨ D = C.right →
      (∑ j : Fin h, ((suppAll (D.hidden j)).card : ℝ) /
        Real.sqrt (((suppAll (D.hidden j)).card - k + 1 : ℕ) : ℝ)) ≤
        (h : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) := by
    intro D hD
    refine (Finset.sum_le_card_nsmul _ _
      (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) (fun j _ => ?_)).trans_eq ?_
    · apply supp_div_sqrt_le _ _ hk0
      · have h1 := Finset.card_le_univ (suppAll (D.hidden j))
        simpa using h1
      · exact hkn
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id]
  have hL := hsumBound C.left (Or.inl rfl)
  have hR := hsumBound C.right (Or.inr rfl)
  have hnn : (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1)) := by
    positivity
  have hle : (((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1))) *
        (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ))) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) ≤
      (((2 * h * k * W0 : ℕ)) : ℝ) *
        (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) /
          ((n : ℝ) * ((B : ℝ) + 1)) := by
    have hsum2 : (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ))) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) ≤
        ((2 * h : ℕ) : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) := by
      have h := add_le_add hL hR
      refine h.trans_eq ?_
      push_cast
      ring
    have hmul := mul_le_mul_of_nonneg_left hsum2 hnn
    refine hmul.trans_eq ?_
    field_simp
    push_cast
    ring
  exact hle

/-- DISCHARGED (majorant tendsto at paper sequences):
the majorant with `2h` replaced by `sizeBoundSeq`
tends to `0` (`≤ C·n^{-ε/5}` eventually). -/
theorem tendsto_majorant_paper2 {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
        (2 * ((partKSeq ε n : Nat) : ℝ) +
          Real.sqrt (2 * (n : ℝ))) /
          ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1))) atTop (nhds 0) := by
  have hbound_tendsto : Tendsto
      (fun n : Nat => (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5)))
      atTop (nhds 0) := by
    have h1 : (0 : ℝ) < ε / 5 := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (ε / 5))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop h1).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat =>
        (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5))) =
        fun n : Nat => (8 * (W0 : ℝ) + 8) *
          (((n : ℝ) ^ (ε / 5))⁻¹) := by
      funext n
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (8 * (W0 : ℝ) + 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_tendsto ?_ ?_
  · filter_upwards with n
    positivity
  · have hrpow2 : ∀ᶠ (n : Nat) in atTop,
        (2 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
        linarith)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop 1, hrpow2]
      with n hn1 hr2
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hW0R : (0 : ℝ) ≤ (W0 : ℝ) := by positivity
    have hsize : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        2 * (n : ℝ) ^ (5 / 2 - ε) := by
      have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
          (n : ℝ) ^ (5 / 2 - ε) + 1 := by
        unfold sizeBoundSeq
        exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) :=
        Real.one_le_rpow hnR (by linarith)
      linarith [hceil, h1]
    have hpartk : ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (ε / 10) := by
      unfold partKSeq
      exact Nat.floor_le (Real.rpow_nonneg hn0.le _)
    have hpartk2 : (n : ℝ) ^ (ε / 10) / 2 ≤
        ((partKSeq ε n : Nat) : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≥
          (n : ℝ) ^ (ε / 10) - 1 := by
        have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
        have h2 : ((partKSeq ε n : Nat) : ℝ) =
            ((⌊(n : ℝ) ^ (ε / 10)⌋₊ : Nat) : ℝ) := rfl
        rw [h2]
        linarith [h1]
      linarith [hf, hr2]
    have hBge : (n : ℝ) ^ (2 - ε / 2) ≤
        ((boundBSeq ε n : Nat) : ℝ) + 1 := by
      unfold boundBSeq
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hsqrtle : Real.sqrt (2 * (n : ℝ)) ≤
        2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (4 * (n : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [hn0])
      refine h1.trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
    have hfactor : 2 * ((partKSeq ε n : Nat) : ℝ) +
        Real.sqrt (2 * (n : ℝ)) ≤ 4 * Real.sqrt (n : ℝ) := by
      have hsqrt1 : Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt (n : ℝ) := by
        have hnn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_nonneg _
        linarith [hnn]
      have hkhalf : ((partKSeq ε n : Nat) : ℝ) ≤
          Real.sqrt (n : ℝ) := by
        have h1 : ((partKSeq ε n : Nat) : ℝ) ≤
            (n : ℝ) ^ (1 / 2 : ℝ) :=
          hpartk.trans (Real.rpow_le_rpow_of_exponent_le hnR
            (by linarith))
        rw [Real.sqrt_eq_rpow]
        exact h1
      linarith [hsqrtle, hkhalf, hsqrt1]
    have hnum : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq ε n : Nat) : ℝ) +
            Real.sqrt (2 * (n : ℝ))) ≤
        (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5)) *
          ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)) := by
      have hden : (n : ℝ) * ((boundBSeq ε n : ℝ) + 1) ≥
          (n : ℝ) ^ (3 - ε / 2) := by
        have h1 : (n : ℝ) * (n : ℝ) ^ (2 - ε / 2) =
            (n : ℝ) ^ (3 - ε / 2) := by
          rw [show (3 : ℝ) - ε / 2 = 1 + (2 - ε / 2) by ring,
            Real.rpow_add hn0, Real.rpow_one]
        have h2 := mul_le_mul_of_nonneg_left hBge hn0.le
        rw [h1] at h2
        linarith [h2]
      have hnumle : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
            (2 * ((partKSeq ε n : Nat) : ℝ) +
              Real.sqrt (2 * (n : ℝ))) ≤
          (8 * (W0 : ℝ)) * (n : ℝ) ^ (3 - 9 * ε / 10) := by
        have hprod1 : ((sizeBoundSeq ε n : Nat) : ℝ) *
              ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) ≤
            2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10) := by
          have ha := mul_le_mul hsize hpartk
            (by positivity : (0 : ℝ) ≤
              ((partKSeq ε n : Nat) : ℝ))
            (by positivity : (0 : ℝ) ≤
              2 * (n : ℝ) ^ (5 / 2 - ε))
          have hb := mul_le_mul_of_nonneg_right ha
            (show (0 : ℝ) ≤ (W0 : ℝ) by positivity)
          push_cast at hb ⊢
          nlinarith [hb]
        have hprod2 : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
              (2 * ((partKSeq ε n : Nat) : ℝ) +
                Real.sqrt (2 * (n : ℝ))) ≤
            (2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10)) * (4 * Real.sqrt (n : ℝ)) := by
          have hnn1 : (0 : ℝ) ≤
              (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) := by
            positivity
          have hnn2 : (0 : ℝ) ≤
              2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
                (n : ℝ) ^ (ε / 10) := by positivity
          have hcast : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) =
              ((sizeBoundSeq ε n : Nat) : ℝ) *
                ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) := by
            push_cast
            ring
          rw [hcast]
          exact mul_le_mul hprod1 hfactor (by positivity) hnn2
        refine hprod2.trans_eq ?_
        have e1 : (2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10)) * (4 * Real.sqrt (n : ℝ)) =
            8 * (W0 : ℝ) * (n : ℝ) ^ (3 - 9 * ε / 10) := by
          rw [Real.sqrt_eq_rpow,
            show (2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
                (n : ℝ) ^ (ε / 10)) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) =
              (8 * (W0 : ℝ)) * (((n : ℝ) ^ (5 / 2 - ε) *
                (n : ℝ) ^ (ε / 10)) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 1
          ring
        exact e1
      refine hnumle.trans ?_
      have hA : (8 * (W0 : ℝ)) * (n : ℝ) ^ (3 - 9 * ε / 10) ≤
          (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (3 - ε / 2 - ε / 5) := by
        have h1 : (n : ℝ) ^ (3 - 9 * ε / 10) ≤
            (n : ℝ) ^ (3 - ε / 2 - ε / 5) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (3 - ε / 2 - ε / 5) :=
          Real.rpow_nonneg hn0.le _
        nlinarith [h1, h2, hW0R,
          mul_nonneg (sub_nonneg.mpr h1) hW0R]
      have hB : (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (3 - ε / 2 - ε / 5) ≤
          (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5)) *
            ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)) := by
        have h3 : (n : ℝ) ^ (3 - ε / 2 - ε / 5) =
            (n : ℝ) ^ (-(ε / 5)) * (n : ℝ) ^ (3 - ε / 2) := by
          rw [← Real.rpow_add hn0]
          congr 1
          ring
        have h4 : (n : ℝ) ^ (-(ε / 5)) * (n : ℝ) ^ (3 - ε / 2) ≤
            (n : ℝ) ^ (-(ε / 5)) *
              ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hn0.le _)
        have h5 := mul_le_mul_of_nonneg_left h4
          (show (0 : ℝ) ≤ 8 * (W0 : ℝ) + 8 by positivity)
        rw [← h3] at h5
        refine h5.trans_eq ?_
        ring
      exact hA.trans hB
    exact (div_le_iff₀ (mul_pos hn0
      (show (0 : ℝ) < ((boundBSeq ε n : ℝ) + 1) by positivity))).mpr hnum

/-- DISCHARGED (actual fraction tendsto at paper
sequences, MintHypF3 form): eventually every gated
circuit has a partition with fraction
`≤ majorant(n) → 0` (`tendsto_majorant_paper2`). -/
theorem mintHypF3_fraction_tendsto_paper (H : MintHypF3) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
            (2 * ((partKSeq H.ε n : Nat) : ℝ) +
              Real.sqrt (2 * (n : ℝ))) /
              ((n : ℝ) * ((boundBSeq H.ε n : ℝ) + 1)) := by
  have hrpow2 : ∀ᶠ (n : Nat) in atTop,
      (2 : ℝ) ≤ (n : ℝ) ^ (H.ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < H.ε / 10 by
      linarith [H.hε0])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hrpow2] with n hr2
  intro h C hgate
  have hkEq : H.Hd.partK n = partKSeq H.ε n := congrFun H.hk n
  have hk0 : 0 < H.Hd.partK n := by
    rw [hkEq]
    have h1 : ((2 : Nat) : ℝ) ≤ (n : ℝ) ^ (H.ε / 10) := by
      simpa using hr2
    have h2 : 2 ≤ ⌊(n : ℝ) ^ (H.ε / 10)⌋₊ := Nat.le_floor h1
    unfold partKSeq
    omega
  have hkn : H.Hd.partK n ≤ n := H.Hd.partK_le n
  obtain ⟨I, hkI, hfrac⟩ :=
    badSpecs_fraction_avg_sqrt2_le_majorant C hk0 hkn
      (fun D hD j => H.hW C hgate D hD j)
  refine ⟨I, hkI, hfrac.trans ?_⟩
  have h2h : 2 * h ≤ sizeBoundSeq H.ε n := by
    have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
    rw [H.hS] at hs
    omega
  have hkEq' : H.Hd.partK n = partKSeq H.ε n := hkEq
  have hBndEq : H.Hd.boundB n = boundBSeq H.ε n :=
    congrFun H.hB n
  rw [hkEq', hBndEq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hnum : (((2 * h * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) ≤
      (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) := by
    rw [← hkEq']
    exact_mod_cast Nat.mul_le_mul
      (Nat.mul_le_mul h2h (Nat.le_refl _)) (Nat.le_refl _)
  have hfactor : (0 : ℝ) ≤
      2 * ((partKSeq H.ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ)) := by
    positivity
  calc (((2 * h * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
        (2 * ((partKSeq H.ε n : Nat) : ℝ) +
          Real.sqrt (2 * (n : ℝ)))
      ≤ (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq H.ε n : Nat) : ℝ) +
            Real.sqrt (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hnum hfactor
    _ = (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq H.ε n : Nat) : ℝ) +
            Real.sqrt (2 * (n : ℝ))) := rfl


/-! ## Stage 47 (mint_17): final-step cost at runtime_rel scale

At the final greedy step `|P| = k-1`, completions of
`insert x P` are singletons
(`completionsCount_insert_card_eq_one`: count
`C(n-k,0) = 1`). Badness of that single completion
costs a column enumeration: `|Spec (insert x P)| =
2^{n-k}` specs × `perEvalCost` (mint_14 model).
`badCheckCost h n k := 2^{n-k} · perEvalCost h n`,
total final step `≤ (2h)·n²·2^{n-k}` — exactly the
`runtime_rel` shape (DISCHARGED,
`finalStepCost_le`). Intermediate steps remain above
this scale (mint_14/15 gap factors), so `runtime_rel`
as a total-runtime bound is still conditional; the
final-step form is discharged. -/

/-- DISCHARGED: final-step completions are singletons. -/
theorem completionsCount_insert_card_eq_one_final {n : Nat}
    {P : Finset (Fin n)} {x : Fin n} {k : Nat}
    (hP : (insert x P).card = k) :
    (completionsCount (insert x P) k).card = 1 := by
  have h1 := card_powersetCard_filter_subset (insert x P) hP
    (le_refl k)
  simpa [completionsCount] using h1

/-- Badness-check cost at final-spec scale: column
specs `2^{n-k}` × per-spec gate evals. -/
def badCheckCostFinal (h n k : Nat) : Nat :=
  2 ^ (n - k) * perEvalCost h n

/-- DISCHARGED (final-step total at runtime_rel
shape): all candidates at the final step cost
`≤ (2h)·n²·2^{n-k}`. -/
theorem finalStepCost_le_final {n h k : Nat} (P : Finset (Fin n)) :
    (∑ _x ∈ Finset.univ \ P, badCheckCostFinal h n k) ≤
      (2 * h) * n * n * 2 ^ (n - k) := by
  calc (∑ _x ∈ Finset.univ \ P, badCheckCostFinal h n k)
      = (Finset.univ \ P).card * badCheckCostFinal h n k := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * badCheckCostFinal h n k := by
        have hcardle : (Finset.univ \ P).card ≤ n := by
          have h1 := Finset.card_le_univ (Finset.univ \ P)
          simpa using h1
        exact Nat.mul_le_mul hcardle (Nat.le_refl _)
    _ = (2 * h) * n * n * 2 ^ (n - k) := by
        unfold badCheckCostFinal perEvalCost
        ring

/-! ## Stage 48 (mint_17): color-class structured family

Blocks of `β` consecutive codes: `blockOfC β v =
varCode v / β`. Live set `liveColorC q β` = union of
blocks selected by bits of `q`
(`(q / 2^(blockOfC v)) % 2 = 1`). Degree DISCHARGED:
`|liveColorC q β| ≤ β · #{selected blocks}` via
`v ↦ (blockOfC v, varCode v % β)` injection into
selected-blocks × `range β` (`varCode` injective,
mint_13; codes `< 4h` DISCHARGED `varCode_ltC`).
Correctness DISCHARGED conditional form
(`colorFamily_evalC`): live covers support ⇒ exact
restricted evaluation (mint_13 `eval_restrictPoly`).

Count theorem DISCHARGED conditional on the named
per-block count field `hcountColor` (verbatim below):
good patterns `≥ 2^Nb - |supp|·2^{Nb-1}` over
`q ∈ range (2^Nb)` — block indices `< Nb` are
automatic for `Nb = 4h` (hcodes analog discharged by
`varCode_ltC` + div bound), unlike mint_14's code
range issue. Tension exact: degree `≤ β·#selected`
is `≤ B` only for patterns selecting `≤ B/β` blocks;
uniform over all `2^Nb` patterns, typical live size
is `~2h` — degree and probability requirements pull
opposite directions (same tension as mint_13/14,
now with block structure explicit). -/

/-- Block index of a variable (blocks of `β`
consecutive codes). -/
def blockOfC {h : Nat} (β : Nat)
    (v : (Fin h ⊕ Fin h) × Fin 2) : Nat :=
  varCode v / β

/-- DISCHARGED: variable codes are `< 4h`. -/
theorem varCode_ltC {h : Nat} (v : (Fin h ⊕ Fin h) × Fin 2) :
    varCode v < 4 * h := by
  obtain ⟨v1, v2⟩ := v
  have h2 : v2.val < 2 := v2.isLt
  unfold varCode
  rcases v1 with i | i
  · have h1 := i.isLt
    dsimp only
    omega
  · have h1 := i.isLt
    dsimp only
    have e1 : (h + i.val) * 2 + v2.val ≤ (h + (h - 1)) * 2 + 1 := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_right
        omega
      · omega
    have e2 : (h + (h - 1)) * 2 + 1 < 4 * h := by omega
    exact lt_of_le_of_lt e1 e2

/-- Live set of color pattern `q`: union of selected
blocks. -/
def liveColorC {h : Nat} (q β : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ blockOfC β v) % 2 = 1)

/-- DISCHARGED: block index `< 4h` when `β ≥ 1`. -/
theorem blockOfC_lt {h β : Nat} (hβ : 0 < β)
    (v : (Fin h ⊕ Fin h) × Fin 2) : blockOfC β v < 4 * h :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (varCode_ltC v)

/-- DISCHARGED (color live-size bound):
`|liveColorC q β| ≤ β · #{selected blocks < 4h}`. -/
theorem liveColorC_card_le {h q β : Nat} (hβ : 0 < β) :
    (liveColorC (h := h) q β).card ≤
      β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card := by
  refine (Finset.card_le_card_of_injOn
    (t := ((Finset.range (4 * h)).filter
      (fun b => (q / 2 ^ b) % 2 = 1)) ×ˢ Finset.range β)
    (fun v => (blockOfC β v, varCode v % β)) ?_ ?_).trans_eq ?_
  · intro v hv
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (blockOfC_lt hβ v),
          (Finset.mem_filter.mp hv).2⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hβ)
  · intro v _ w _ hvw
    have h1 : blockOfC β v = blockOfC β w := congrArg Prod.fst hvw
    have h2 : varCode v % β = varCode w % β :=
      congrArg Prod.snd hvw
    have hcode : varCode v = varCode w := by
      have e1 : varCode v =
          β * blockOfC β v + varCode v % β :=
        (Nat.div_add_mod _ _).symm
      have e2 : varCode w =
          β * blockOfC β w + varCode w % β :=
        (Nat.div_add_mod _ _).symm
      rw [e1, e2, h1, h2]
    exact varCode_injective hcode
  · rw [Finset.card_product, Finset.card_range, mul_comm]

/-- Color-class restricted polys. -/
def colorFamilyPolyC {n h : Nat} (C : XorThrThr2 n h)
    (q β : Nat) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (Finset.univ \ liveColorC (h := h) q β)

/-- DISCHARGED (color degree): degree
`≤ β · #{selected blocks}` for arbitrary `h`. -/
theorem colorFamily_degreeC {n h : Nat}
    (C : XorThrThr2 n h) {q β : Nat} (hβ : 0 < β)
    (i : Fin 3) :
    (colorFamilyPolyC C q β i).DegreeBound
      (β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card) := by
  refine degreeBound_mono (liveColorC_card_le hβ) ?_
  exact degreeBound_restrictPoly_le _
    (Finset.univ \ liveColorC (h := h) q β)
    (liveColorC (h := h) q β)
    (fun i hi => by
      by_contra hcon
      exact hi (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hcon⟩))

/-- DISCHARGED (color correctness): live covers
support ⇒ exact restricted evaluation. -/
theorem colorFamily_evalC {n h : Nat} (C : XorThrThr2 n h)
    {q β : Nat} (x : Fin n → Bool)
    (hlive : ∀ v ∈ oneHotSupport C x,
      v ∈ liveColorC (h := h) q β)
    (i : Fin 3) :
    (colorFamilyPolyC C q β i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) := by
  apply eval_restrictPoly
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hvsupp : v ∉ oneHotSupport C x := by
    intro hvmem
    exact hv.2 (hlive v hvmem)
  unfold oneHotSupport at hvsupp
  rw [Finset.mem_filter] at hvsupp
  push_neg at hvsupp
  exact hvsupp (Finset.mem_univ v)

theorem colorFamilyC_good_count {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hNb : 0 < Nb)
    (x : Fin n → Bool)
    (hcount : ∀ b : Nat,
      ((Finset.range (2 ^ Nb)).filter
        (fun r => (r / 2 ^ b) % 2 = 0)).card ≤
        2 ^ (Nb - 1)) :
    2 ^ Nb - (oneHotSupport C x).card * 2 ^ (Nb - 1) ≤
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1)).card := by
  set S := oneHotSupport C x with hSdef
  have hbadle : ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0)).card ≤
      S.card * 2 ^ (Nb - 1) := by
    have hsub : (Finset.range (2 ^ Nb)).filter (fun r =>
          ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0) ⊆
        S.biUnion (fun v => (Finset.range (2 ^ Nb)).filter
          (fun r => (r / 2 ^ blockOfC β v) % 2 = 0)) := by
      intro r hr
      rw [Finset.mem_biUnion]
      obtain ⟨hrange, v, hvS, hvbit⟩ := Finset.mem_filter.mp hr
      exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hrange, hvbit⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (Nb - 1))
      (fun v hv => hcount (blockOfC β v))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ Nb))
    (p := fun r => ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0)
  have hgoodEq : (Finset.range (2 ^ Nb)).filter
        (fun r => ∀ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 1) =
      (Finset.range (2 ^ Nb)).filter
        (fun r => ¬ ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro hgood ⟨v, hvS, hv0⟩
      have h1 := hgood v hvS
      omega
    · intro hnot v hvS
      by_contra hne
      apply hnot
      refine ⟨v, hvS, ?_⟩
      by_cases hbit : (r / 2 ^ blockOfC β v) % 2 = 0
      · exact hbit
      · have hlt : (r / 2 ^ blockOfC β v) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [hgoodEq]
  have hcardrange : (Finset.range (2 ^ Nb)).card = 2 ^ Nb :=
    Finset.card_range _
  omega

/-! ## Stage 52 (mint_19): scaled per-step runtime + refutation

Per-step cost at `|P| = r` (mint_14 cost model):
`∑_{x∉P} |Spec (insert x P)| · perEvalCost` with
`|Spec (insert x P)| = 2^{n-r-1} ≤ 2^{n-r}`
(`spec_univ_card_eq`, mint_15 proof equality form).
Scaled bound DISCHARGED (`greedyStepCost_scaled_le`):
`≤ (2h)·n²·2^{n-r}` for all `r ≤ k`.
Uniform final-spec bound REFUTED
(`not_uniform_perStep_finalSpec`): at `r = 0` the
cost is `n·2^{n-1}·(2h)·n > (2h)·n²·2^{n-k}` whenever
`k ≥ 2` — exact factor `2^{k-1}` over the final-spec
form. `MintHypF3.runtime_rel` (per-step final-spec,
all steps) is therefore REFUTED-as-uniform; it holds
at the final step only (mint_17/18). Restated total
form `runtime_rel2` (mint_16) stands. `MintHypF4`
adds `runtime_rel_scaled` (scaled per-step form as
field on `Hd.runtime` total bound
`(2h)·n²·2^{n+1}`-shape via geometric sum mint_15). -/

/-- DISCHARGED (spec count equality): `|Spec I| =
2^{n-|I|}`. -/
theorem spec_univ_card_eq {n : Nat} (I : Finset (Fin n)) :
    (Finset.univ : Finset (Spec I)).card = 2 ^ (n - I.card) := by
  have h1 : Fintype.card (Spec I) = 2 ^ (n - I.card) := by
    simp only [Spec, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin n => i ∉ I) =
        Finset.univ \ I := by
      ext i
      simp
    rw [hset, Finset.card_sdiff]
    simp
  rw [Finset.card_univ, h1]

/-- DISCHARGED (scaled per-step bound): greedy step
at `|P| = r` costs `≤ (2h)·n²·2^{n-r}` in the
spec-enumeration cost model. -/
theorem greedyStepCost_scaled_le {n h : Nat}
    (P : Finset (Fin n)) :
    (∑ x ∈ Finset.univ \ P,
      (Finset.univ : Finset (Spec (insert x P))).card *
        perEvalCost h n) ≤
      (2 * h) * n * n * 2 ^ (n - P.card) := by
  calc (∑ x ∈ Finset.univ \ P,
        (Finset.univ : Finset (Spec (insert x P))).card *
          perEvalCost h n)
      ≤ ∑ _x ∈ Finset.univ \ P,
          (2 ^ (n - P.card) * perEvalCost h n) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_sdiff] at hx
        refine (Nat.mul_le_mul_right _
          (spec_univ_card_le (insert x P))).trans ?_
        have hcard : (insert x P).card = P.card + 1 :=
          Finset.card_insert_of_notMem hx.2
        have hle : n - (insert x P).card ≤ n - P.card := by
          rw [hcard]
          omega
        exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) hle)
    _ = (Finset.univ \ P).card *
          (2 ^ (n - P.card) * perEvalCost h n) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * (2 ^ (n - P.card) * perEvalCost h n) := by
        have hcardle : (Finset.univ \ P).card ≤ n := by
          have h1 := Finset.card_le_univ (Finset.univ \ P)
          simpa using h1
        exact Nat.mul_le_mul hcardle (Nat.le_refl _)
    _ = (2 * h) * n * n * 2 ^ (n - P.card) := by
        unfold perEvalCost
        ring

/-- DISCHARGED (refutation of uniform final-spec
per-step bound): at `r = 0` the cost exceeds
`(2h)·n²·2^{n-k}` by factor `2^{k-1}` (`k ≥ 2`). -/
theorem not_uniform_perStep_finalSpec {n h k : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hh : 0 < h) (hn : 0 < n) :
    ¬ (∀ (P : Finset (Fin n)), P.card < k →
      (∑ x ∈ Finset.univ \ P,
        (Finset.univ : Finset (Spec (insert x P))).card *
          perEvalCost h n) ≤ (2 * h) * n * n * 2 ^ (n - k)) := by
  intro hall
  have h0 := hall ∅ (by simp only [Finset.card_empty]; omega)
  have hLHS : (∑ x ∈ Finset.univ \ (∅ : Finset (Fin n)),
        (Finset.univ : Finset (Spec (insert x ∅))).card *
          perEvalCost h n) =
      n * (2 ^ (n - 1) * perEvalCost h n) := by
    have hterm : ∀ x : Fin n,
        (Finset.univ : Finset (Spec (insert x ∅))).card *
          perEvalCost h n =
          2 ^ (n - 1) * perEvalCost h n := by
      intro x
      rw [spec_univ_card_eq]
      congr 2
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hLHS] at h0
  have hlt : (2 : ℕ) ^ (n - k) < 2 ^ (n - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < (2 * h) * n * n := by positivity
  have hle : n * (2 ^ (n - 1) * perEvalCost h n) ≤
      (2 * h) * n * n * 2 ^ (n - k) := h0
  unfold perEvalCost at hle
  have hle2 : ((2 * h) * n * n) * 2 ^ (n - 1) ≤
      ((2 * h) * n * n) * 2 ^ (n - k) := by
    nlinarith [hle]
  have hle3 : (2 : ℕ) ^ (n - 1) ≤ 2 ^ (n - k) :=
    Nat.le_of_mul_le_mul_left hle2 hpos
  omega

/-- MintHypF4 bundle: MintHypF3 fields with
`runtime_rel2` replaced by the scaled total form
`runtime_rel_scaled` (geometric spec-halving total,
mint_15/16 shapes). -/
structure MintHypF4 where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  runtime_rel_scaled : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    Hd.runtime n ≤ (2 * h) * n * n * 2 ^ (n + 1)

/-! ## Stage 53 (mint_19): block-pattern counting identity

Patterns `q ∈ range (2^Nb)`; good iff every required
block bit is `1`. Counting identity DISCHARGED by
induction on `Nb` (split at top bit `Nb`):
`#{q : ∀b ∈ Bz, bit_b(q)=1} = 2^{Nb-|Bz|}` for
`Bz ⊆ range Nb`. This discharges mint_18's
`hcountColor` field content for the block family:
per-block zero counts are exactly `2^{Nb-1}`, and
the covering count is exact — no field remains for
the counting itself. -/

/-- DISCHARGED (bit of sum with top power): adding
`2^Nb` does not change bits below `Nb`. -/
theorem bit_add_two_pow {q Nb b : Nat} (hb : b < Nb) :
    ((q + 2 ^ Nb) / 2 ^ b) % 2 = (q / 2 ^ b) % 2 := by
  have e : q + 2 ^ Nb = q + 2 ^ b * 2 ^ (Nb - b) := by
    rw [← pow_add]
    congr 2
    omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ b)]
  have heven : (2 ^ (Nb - b)) % 2 = 0 := by
    have hdvd : 2 ∣ 2 ^ (Nb - b) :=
      dvd_pow_self 2 (show Nb - b ≠ 0 by omega)
    exact Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.add_mod, heven, add_zero, Nat.mod_mod]

/-- DISCHARGED (bit of mod): bits below `Nb` are
unchanged by taking `q % 2^Nb` (for `q < 2^{Nb+1}`). -/
theorem bit_mod_two_pow {q Nb b : Nat} (hq : q < 2 ^ (Nb + 1))
    (hb : b < Nb) :
    ((q % 2 ^ Nb) / 2 ^ b) % 2 = (q / 2 ^ b) % 2 := by
  have hdiv2 : q / 2 ^ Nb < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
    rw [pow_succ] at hq
    linarith [hq]
  have hcases : q / 2 ^ Nb = 0 ∨ q / 2 ^ Nb = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv2)
  have hdecomp : q = (q / 2 ^ Nb) * 2 ^ Nb + q % 2 ^ Nb := by
    rw [mul_comm]
    exact (Nat.div_add_mod q (2 ^ Nb)).symm
  rcases hcases with hd | hd
  · have hqeq : q % 2 ^ Nb = q := by
      rw [hd] at hdecomp
      simp at hdecomp
      exact hdecomp.symm
    rw [hqeq]
  · have hqeq : q = q % 2 ^ Nb + 2 ^ Nb := by
      rw [hd] at hdecomp
      simp only [one_mul] at hdecomp
      omega
    calc ((q % 2 ^ Nb) / 2 ^ b) % 2
        = ((q % 2 ^ Nb + 2 ^ Nb) / 2 ^ b) % 2 :=
          (bit_add_two_pow hb).symm
      _ = (q / 2 ^ b) % 2 := by rw [← hqeq]

/-- DISCHARGED (counting identity): patterns covering
`Bz` number `2^{Nb-|Bz|}`. -/
theorem card_filter_bit_cover : ∀ (Nb : Nat) (Bz : Finset Nat),
    Bz ⊆ Finset.range Nb →
    ((Finset.range (2 ^ Nb)).filter
      (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card =
      2 ^ (Nb - Bz.card) := by
  intro Nb
  induction Nb with
  | zero =>
    intro Bz hBz
    have hBz0 : Bz = ∅ :=
      Finset.subset_empty.mp (by simpa using hBz)
    subst hBz0
    simp
  | succ Nb ih =>
    intro Bz hBz
    have hpow2 : (2 : ℕ) ^ (Nb + 1) = 2 ^ Nb + 2 ^ Nb := by
      rw [pow_succ]
      ring
    by_cases hNb : Nb ∈ Bz
    · have hBz' : Bz.erase Nb ⊆ Finset.range Nb := by
        intro b hb
        have hb2 := (Finset.mem_erase.mp hb).2
        have hbne := (Finset.mem_erase.mp hb).1
        have hlt := Finset.mem_range.mp (hBz hb2)
        rw [Finset.mem_range]
        omega
      have hge : ∀ q ∈ (Finset.range (2 ^ (Nb + 1))).filter
            (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1),
          2 ^ Nb ≤ q ∧ (q / 2 ^ Nb) % 2 = 1 := by
        intro q hq
        rw [Finset.mem_filter] at hq
        have hbit := hq.2 Nb hNb
        have hdivlt : q / 2 ^ Nb < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
          rw [Finset.mem_range] at hq
          rw [hpow2] at hq
          linarith [hq.1]
        have hdiv1 : q / 2 ^ Nb = 1 := by
          have h2 := Nat.mod_eq_of_lt hdivlt
          rw [hbit] at h2
          exact h2.symm
        refine ⟨?_, hbit⟩
        have hdecomp : q = (q / 2 ^ Nb) * 2 ^ Nb + q % 2 ^ Nb := by
          rw [mul_comm]
          exact (Nat.div_add_mod q (2 ^ Nb)).symm
        rw [hdiv1] at hdecomp
        simp only [one_mul] at hdecomp
        omega
      calc ((Finset.range (2 ^ (Nb + 1))).filter
            (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card
          = ((Finset.range (2 ^ Nb)).filter
              (fun q => ∀ b ∈ Bz.erase Nb,
                (q / 2 ^ b) % 2 = 1)).card := by
            apply Finset.card_bij (fun q _ => q - 2 ^ Nb)
            · intro q hq
              rw [Finset.mem_filter] at hq ⊢
              obtain ⟨hq1, hq2⟩ := hq
              obtain ⟨hqge, -⟩ := hge q (Finset.mem_filter.mpr ⟨hq1, hq2⟩)
              refine ⟨Finset.mem_range.mpr (by
                have hlt : q < 2 ^ Nb + 2 ^ Nb := by
                  rw [← hpow2]
                  exact Finset.mem_range.mp hq1
                omega), ?_⟩
              intro b hb
              have hbBz : b ∈ Bz := (Finset.mem_erase.mp hb).2
              have hbNb : b < Nb := by
                have h1 := Finset.mem_range.mp (hBz hbBz)
                have h2 := (Finset.mem_erase.mp hb).1
                omega
              have hdecomp : q = q % 2 ^ Nb + 2 ^ Nb := by
                have hdiv1 : q / 2 ^ Nb = 1 := by
                  have hbit := hq2 Nb hNb
                  have hdivlt : q / 2 ^ Nb < 2 := by
                    rw [Nat.div_lt_iff_lt_mul
                      (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
                    have hlt : q < 2 ^ Nb + 2 ^ Nb := by
                      rw [← hpow2]
                      exact Finset.mem_range.mp hq1
                    linarith [hlt]
                  have h2 := Nat.mod_eq_of_lt hdivlt
                  rw [hbit] at h2
                  exact h2.symm
                have hdm := Nat.div_add_mod q (2 ^ Nb)
                rw [hdiv1] at hdm
                linarith [hdm]
              have hsub : q - 2 ^ Nb = q % 2 ^ Nb := by
                omega
              rw [hsub]
              have hbit2 := bit_mod_two_pow (Nb := Nb) (b := b)
                (by
                  have hlt : q < 2 ^ Nb + 2 ^ Nb := by
                    rw [← hpow2]
                    exact Finset.mem_range.mp hq1
                  rw [hpow2]
                  exact hlt) hbNb
              rw [hbit2]
              exact hq2 b hbBz
            · intro q1 hq1 q2 hq2 hEq
              obtain ⟨hq1ge, -⟩ := hge q1 hq1
              obtain ⟨hq2ge, -⟩ := hge q2 hq2
              omega
            · intro r hr
              rw [Finset.mem_filter] at hr
              refine ⟨r + 2 ^ Nb, ?_, by omega⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_range.mpr (by
                have hlt : r < 2 ^ Nb :=
                  Finset.mem_range.mp hr.1
                have h2pow : (2 : ℕ) ^ (Nb + 1) =
                    2 ^ Nb + 2 ^ Nb := hpow2
                omega), ?_⟩
              intro b hb
              by_cases hbNb : b = Nb
              · have hdiv : (r + 2 ^ Nb) / 2 ^ Nb = 1 := by
                  rw [show r + 2 ^ Nb = r + 2 ^ Nb * 1 by ring,
                    Nat.add_mul_div_left _ _
                      (Nat.pow_pos
                        (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb),
                    Nat.div_eq_of_lt (Finset.mem_range.mp hr.1)]
                simp [hbNb, hdiv]
              · have hbNb' : b < Nb := by
                  have h1 := Finset.mem_range.mp (hBz hb)
                  omega
                have hberase : b ∈ Bz.erase Nb :=
                  Finset.mem_erase.mpr ⟨hbNb, hb⟩
                have hbit := bit_add_two_pow (q := r) hbNb'
                rw [hbit]
                exact hr.2 b hberase
        _ = 2 ^ (Nb + 1 - Bz.card) := by
            rw [ih (Bz.erase Nb) hBz', Finset.card_erase_of_mem hNb]
            congr 1
            have hcardpos : 0 < Bz.card :=
              Finset.card_pos.mpr ⟨Nb, hNb⟩
            omega
    · have hBz' : Bz ⊆ Finset.range Nb := by
        intro b hb
        have h1 := Finset.mem_range.mp (hBz hb)
        have hbne : b ≠ Nb := fun h => hNb (h ▸ hb)
        rw [Finset.mem_range]
        omega
      calc ((Finset.range (2 ^ (Nb + 1))).filter
            (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card
          = (((Finset.range (2 ^ Nb)).filter
              (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)) ×ˢ
              (Finset.univ : Finset (Fin 2))).card := by
            apply Finset.card_bij
              (fun q _ => (q % 2 ^ Nb,
                (⟨(q / 2 ^ Nb) % 2, Nat.mod_lt _ (by norm_num)⟩ :
                  Fin 2)))
            · intro q hq
              rw [Finset.mem_filter] at hq
              rw [Finset.mem_product]
              refine ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
                  ?_⟩, Finset.mem_univ _⟩
              intro b hb
              have hbNb : b < Nb :=
                Finset.mem_range.mp (hBz' hb)
              have hlt : q < 2 ^ (Nb + 1) :=
                Finset.mem_range.mp hq.1
              rw [bit_mod_two_pow hlt hbNb]
              exact hq.2 b hb
            · intro q1 hq1 q2 hq2 hEq
              rw [Finset.mem_filter] at hq1 hq2
              have hlt1 : q1 < 2 ^ (Nb + 1) :=
                Finset.mem_range.mp hq1.1
              have hlt2 : q2 < 2 ^ (Nb + 1) :=
                Finset.mem_range.mp hq2.1
              have hd1 : q1 / 2 ^ Nb < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
                rw [hpow2] at hlt1
                linarith [hlt1]
              have hd2 : q2 / 2 ^ Nb < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
                rw [hpow2] at hlt2
                linarith [hlt2]
              have hmodEq : q1 % 2 ^ Nb = q2 % 2 ^ Nb :=
                congrArg Prod.fst hEq
              have hbitEq : (q1 / 2 ^ Nb) % 2 = (q2 / 2 ^ Nb) % 2 := by
                have h := congrArg Prod.snd hEq
                exact congrArg Fin.val h
              have hdivEq : q1 / 2 ^ Nb = q2 / 2 ^ Nb := by
                rw [← Nat.mod_eq_of_lt hd1, ← Nat.mod_eq_of_lt hd2]
                exact hbitEq
              have e1 := Nat.div_add_mod q1 (2 ^ Nb)
              have e2 := Nat.div_add_mod q2 (2 ^ Nb)
              rw [hmodEq, hdivEq] at e1
              omega
            · intro p hp
              rw [Finset.mem_product] at hp
              obtain ⟨hp1, -⟩ := hp
              rw [Finset.mem_filter] at hp1
              have hr1 : p.1 < 2 ^ Nb :=
                Finset.mem_range.mp hp1.1
              have hb01 : p.2.val = 0 ∨ p.2.val = 1 := by
                have hlt2 := p.2.isLt
                omega
              refine ⟨p.1 + p.2.val * 2 ^ Nb, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_range.mpr ?_, ?_⟩
                · rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    exact hr1.trans_le
                      (Nat.pow_le_pow_right (by norm_num) (by omega))
                  · rw [hb1]
                    simp only [one_mul]
                    rw [hpow2]
                    omega
                · intro b hbB
                  have hbNb : b < Nb :=
                    Finset.mem_range.mp (hBz' hbB)
                  rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    exact hp1.2 b hbB
                  · rw [hb1]
                    simp only [one_mul]
                    rw [bit_add_two_pow hbNb]
                    exact hp1.2 b hbB
              · refine Prod.ext ?_ ?_
                · rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    exact Nat.mod_eq_of_lt hr1
                  · rw [hb1]
                    simp only [one_mul]
                    rw [Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt hr1
                · apply Fin.ext
                  rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    rw [Nat.div_eq_of_lt hr1]
                  · rw [hb1]
                    simp only [one_mul]
                    rw [show p.1 + 2 ^ Nb = p.1 + 2 ^ Nb * 1 by ring,
                      Nat.add_mul_div_left _ _
                        (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) :
                          (0 : ℕ) < 2 ^ Nb),
                      Nat.div_eq_of_lt hr1]
        _ = ((Finset.range (2 ^ Nb)).filter
              (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card * 2 := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = 2 ^ (Nb + 1 - Bz.card) := by
            rw [ih Bz hBz']
            have hcardle : Bz.card ≤ Nb := by
              have h1 := Finset.card_le_card hBz'
              simpa using h1
            rw [← pow_succ]
            congr 1
            omega

/-! ## Stage 54 (mint_19): joint probabilistic composition

Counting identity (Stage 53) discharges the counting
content of mint_17's `hcountColor`: patterns covering
`Bz` number exactly `2^{Nb-|Bz|}`. Joint good fraction
over `(r, z)` with `r ∈ range (2^Nb)`, `z` ranging over
the column (specs at a fixed partition `I`):
`#{good (r,z)} / (2^Nb · |Column|) ≥
(1 - badFrac) / 2^L` conditional on the named
block-support bound `hL : ∀ z, |blocks(supp z)| ≤ L`
and the bad-column bound from mint_18
(`mintHypF3_fraction_tendsto_paper` majorant).
`hcountColor` itself is DISCHARGED (Stage 53 identity
+ union-free exact count); the remaining field is
`hL` (block-support size), which at paper parameters
is `≤ 4h` trivially — giving fraction
`≥ (1-majorant)/2^{4h}` — and `≤ |supp z|` in general.
Paper's `≥ 1-2^{-n^{ε/500}}` form needs
`|Bz| = O(n^{ε/500})`-scale, i.e. supports meeting
few blocks — the exact remaining field. -/

/-- DISCHARGED (joint good count, color family):
`#{ (r,z) : liveColor r covers supp z } =
∑_z 2^{Nb-|blocks(supp z)|}`. -/
theorem color_joint_card_eq_sum {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      blockOfC β v < Nb)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    (((Finset.range (2 ^ Nb)) ×ˢ (Column n I z)).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x ∈ Column n I z,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) := by
  have hcard : (((Finset.range (2 ^ Nb)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x ∈ Column n I z,
        (((Finset.range (2 ^ Nb)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ blockOfC β v) % 2 = 1)).card) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro x _
    show (∑ r ∈ Finset.range (2 ^ Nb),
        (if ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1 then (1 : ℕ) else 0)) =
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1)).card
    rw [← Finset.card_filter]
  rw [hcard]
  apply Finset.sum_congr rfl
  intro x _
  have himg : ∀ b ∈ (oneHotSupport C x).image (blockOfC β),
      b ∈ Finset.range Nb ∨ Nb ≤ b := by
    intro b _
    by_cases hb : b < Nb
    · exact Or.inl (Finset.mem_range.mpr hb)
    · exact Or.inr (le_of_not_gt hb)
  have hcover : ∀ r : Nat,
      (∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1) ↔
        (∀ b ∈ (oneHotSupport C x).image (blockOfC β),
          (r / 2 ^ b) % 2 = 1) := by
    intro r
    constructor
    · intro hr b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact hr v hv
    · intro hr v hv
      exact hr (blockOfC β v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have hfilterEq : (Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1) =
      (Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ b ∈ (oneHotSupport C x).image (blockOfC β),
          (r / 2 ^ b) % 2 = 1) :=
    Finset.filter_congr (fun r _ => hcover r)
  rw [hfilterEq, card_filter_bit_cover Nb
    ((oneHotSupport C x).image (blockOfC β)) (by
      intro b hb
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (hNb v))]

/-- DISCHARGED (joint good count over all assignments):
`#{(r,x) : live covers supp x} = ∑_x 2^{Nb-|Bz_x|}`. -/
theorem color_joint_card_eq_sum_all {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      blockOfC β v < Nb) :
    (((Finset.range (2 ^ Nb)) ×ˢ
        (Finset.univ : Finset (Fin n → Bool))).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x : Fin n → Bool,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) := by
  have hcard : (((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x : Fin n → Bool,
        (((Finset.range (2 ^ Nb)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ blockOfC β v) % 2 = 1)).card) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro x _
    show (∑ r ∈ Finset.range (2 ^ Nb),
        (if ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1 then (1 : ℕ) else 0)) =
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1)).card
    rw [← Finset.card_filter]
  rw [hcard]
  apply Finset.sum_congr rfl
  intro x _
  have hcover : ∀ r : Nat,
      (∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1) ↔
        (∀ b ∈ (oneHotSupport C x).image (blockOfC β),
          (r / 2 ^ b) % 2 = 1) := by
    intro r
    constructor
    · intro hr b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact hr v hv
    · intro hr v hv
      exact hr (blockOfC β v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  rw [Finset.filter_congr (fun r _ => hcover r),
    card_filter_bit_cover Nb
      ((oneHotSupport C x).image (blockOfC β)) (by
        intro b hb
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_range.mpr (hNb v))]

/-- DISCHARGED (good-assignment count at `I`):
`#{x : GoodColumn C I x B} = (2^{n-|I|} - badSpecs)·2^{|I|}`
via fibers over specs (each column has `2^{|I|}`
points, banked `column_card_eq`). -/
theorem goodColumn_count_eq {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) :
    (Finset.univ.filter (fun x : Fin n → Bool =>
        GoodColumn C I x B)).card =
      ((2 ^ (n - I.card) - (badSpecs C I B).card) *
        2 ^ I.card) := by
  have hfiber : ∀ w : Spec I,
      (Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w)).card =
        2 ^ I.card := by
    intro w
    have hset : Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w) =
        Column n I (extendSpec w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_column]
      constructor
      · intro hx j hj
        have hjx : x j = w ⟨j, hj⟩ := congrFun hx ⟨j, hj⟩
        rw [extendSpec_apply _ hj]
        exact hjx
      · intro hx
        funext ⟨j, hj⟩
        rw [hx j hj, extendSpec_apply _ hj]
    rw [hset, column_card_eq]
  have hpart : (Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card =
      ∑ w : Spec I, (Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w ∧
            GoodColumn C I x B)).card := by
    calc (Finset.univ.filter (fun x : Fin n → Bool =>
            GoodColumn C I x B)).card
        = ∑ w : Spec I, ((Finset.univ.filter
            (fun x : Fin n → Bool => GoodColumn C I x B)).filter
            (fun x => (fun (i : {i // i ∉ I}) => x i) = w)).card :=
          Finset.card_eq_sum_card_fiberwise
            (fun x _ => Finset.mem_univ _)
      _ = ∑ w : Spec I, (Finset.univ.filter (fun x : Fin n → Bool =>
            (fun (i : {i // i ∉ I}) => x i) = w ∧
              GoodColumn C I x B)).card := by
          apply Finset.sum_congr rfl
          intro w _
          congr 1
          rw [Finset.filter_filter]
          apply Finset.filter_congr
          intro x _
          exact and_comm
  rw [hpart]
  have hgoodw : ∀ w : Spec I,
      (Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w ∧
            GoodColumn C I x B)).card =
        if GoodSpec C I B w then 2 ^ I.card else 0 := by
    intro w
    by_cases hw : GoodSpec C I B w
    · rw [if_pos hw]
      have hset : Finset.univ.filter (fun x : Fin n → Bool =>
            (fun (i : {i // i ∉ I}) => x i) = w ∧
              GoodColumn C I x B) =
          Column n I (extendSpec w) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_column]
        constructor
        · rintro ⟨hx, -⟩ j hj
          have hjx : x j = w ⟨j, hj⟩ := congrFun hx ⟨j, hj⟩
          rw [extendSpec_apply _ hj]
          exact hjx
        · intro hx
          refine ⟨?_, ?_⟩
          · funext ⟨j, hj⟩
            rw [hx j hj, extendSpec_apply _ hj]
          · exact (goodColumn_congr (fun j hj => hx j hj)).mpr hw
      rw [hset, column_card_eq]
    · rw [if_neg hw]
      have hempty : Finset.univ.filter (fun x : Fin n → Bool =>
            (fun (i : {i // i ∉ I}) => x i) = w ∧
              GoodColumn C I x B) = ∅ := by
        rw [Finset.filter_false_of_mem]
        intro x hx
        rintro ⟨hxf, hxgood⟩
        apply hw
        have hcol : x ∈ Column n I (extendSpec w) := by
          rw [mem_column]
          intro j hj
          have hjx : x j = w ⟨j, hj⟩ := congrFun hxf ⟨j, hj⟩
          rw [extendSpec_apply _ hj]
          exact hjx
        exact (goodColumn_congr (fun j hj => by
          have hmem := mem_column.mp hcol j hj
          exact hmem)).mp hxgood
      rw [hempty]
      simp
  rw [Finset.sum_congr rfl (fun w _ => hgoodw w),
    ← Finset.sum_filter]
  have hspec : (Finset.univ : Finset (Spec I)).card =
      2 ^ (n - I.card) := by
    rw [Finset.card_univ]
    simp only [Spec, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin n => i ∉ I) =
        Finset.univ \ I := by
      ext i
      simp
    rw [hset, Finset.card_sdiff]
    simp
  have hbadcard : (Finset.univ.filter
        (fun w : Spec I => GoodSpec C I B w)).card +
      (badSpecs C I B).card = 2 ^ (n - I.card) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Spec I)))
      (p := fun w : Spec I => GoodSpec C I B w)
    unfold badSpecs at *
    rw [hspec] at h
    exact h
  have hsub : 2 ^ (n - I.card) - (badSpecs C I B).card =
      (Finset.univ.filter (fun w : Spec I =>
        GoodSpec C I B w)).card := by omega
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← hsub]

/-- DISCHARGED (joint fraction, conditional on the
named block-support bound `hL` and bad-fraction bound
`badFrac`): joint good fraction over
`(r, x) ∈ range (2^Nb) × all x` is
`≥ (1 - badFrac) / 2^L`. Composing with mint_18's
majorant (`badFrac = majorant(n) → 0`) gives the
probabilistic form conditional exactly on `hL`;
`hcountColor` itself is discharged by the Stage 53
counting identity. -/
theorem color_joint_fraction {n h : Nat}
    (C : XorThrThr2 n h) {B β Nb L : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      blockOfC β v < Nb)
    (I : Finset (Fin n))
    (hL : ∀ x : Fin n → Bool,
      ((oneHotSupport C x).image (blockOfC β)).card ≤ L)
    (hLNb : L ≤ Nb)
    (badFrac : ℝ)
    (hbad : ((badSpecs C I B).card : ℝ) /
        (2 : ℝ) ^ (n - I.card) ≤ badFrac) :
    (1 - badFrac) / (2 : ℝ) ^ L ≤
      ((((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card : ℝ) /
        ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n) := by
  have hcardEq := color_joint_card_eq_sum_all C hβ hNb
  have hgoodCount := goodColumn_count_eq C I B
  have hsumge : (∑ x : Fin n → Bool,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card)) ≥
      (Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card * 2 ^ (Nb - L) := by
    calc (∑ x : Fin n → Bool,
          2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card))
        ≥ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B),
            2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            (fun x _ _ => Nat.zero_le _)
      _ ≥ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B), 2 ^ (Nb - L) := by
          apply Finset.sum_le_sum
          intro x hx
          exact Nat.pow_le_pow_right (by norm_num)
            (Nat.sub_le_sub_left (hL x) Nb)
      _ = (Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B)).card * 2 ^ (Nb - L) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hcast : ((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) * (2 : ℝ) ^ (Nb - L) ≤
      ((((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card : ℝ) := by
    rw [hcardEq]
    exact_mod_cast hsumge
  have hbadle : (badSpecs C I B).card ≤ 2 ^ (n - I.card) := by
    have h1 := Finset.card_le_univ (badSpecs C I B)
    refine h1.trans_eq ?_
    exact spec_univ_card_eq I
  have hgoodReal : ((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) =
      (2 : ℝ) ^ n - ((badSpecs C I B).card : ℝ) * (2 : ℝ) ^ I.card := by
    rw [hgoodCount, Nat.cast_mul, Nat.cast_sub hbadle]
    push_cast
    have hpow : (2 : ℝ) ^ (n - I.card) * (2 : ℝ) ^ I.card =
        (2 : ℝ) ^ n := by
      rw [← pow_add]
      congr 1
      have hcardle : I.card ≤ n := by
        have h2 := Finset.card_le_univ I
        simpa using h2
      omega
    rw [sub_mul, hpow]
  have hfrac : ((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n =
      1 - ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - I.card) := by
    rw [hgoodReal]
    have hpow : (2 : ℝ) ^ n =
        (2 : ℝ) ^ (n - I.card) * (2 : ℝ) ^ I.card := by
      rw [← pow_add]
      congr 1
      have hcardle : I.card ≤ n := by
        have h2 := Finset.card_le_univ I
        simpa using h2
      omega
    have hne1 : (2 : ℝ) ^ (n - I.card) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℝ) ^ I.card ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    rw [hpow]
    field_simp
  have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h2Nbpos : (0 : ℝ) < (2 : ℝ) ^ Nb := by positivity
  have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hstep : (1 - badFrac) / (2 : ℝ) ^ L ≤
      (((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n) *
        ((2 : ℝ) ^ (Nb - L) / (2 : ℝ) ^ Nb) := by
    have h1 : (1 - badFrac) ≤
        ((Finset.univ.filter (fun x : Fin n → Bool =>
            GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n := by
      rw [hfrac]
      linarith [hbad]
    have h2eq : (2 : ℝ) ^ (Nb - L) / (2 : ℝ) ^ Nb =
        ((2 : ℝ) ^ L)⁻¹ := by
      have hpowNb : (2 : ℝ) ^ Nb =
          (2 : ℝ) ^ (Nb - L) * (2 : ℝ) ^ L := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpowNb, div_eq_mul_inv, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero (Nb - L) (by norm_num : (2 : ℝ) ≠ 0)),
        one_mul]
    rw [h2eq]
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹ := by positivity
    calc (1 - badFrac) / (2 : ℝ) ^ L
        = (1 - badFrac) * ((2 : ℝ) ^ L)⁻¹ := by
          rw [div_eq_mul_inv]
      _ ≤ (((Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n) *
            ((2 : ℝ) ^ L)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 hnn
  refine hstep.trans ?_
  have hdiv := div_le_div_of_nonneg_right hcast
    (show (0 : ℝ) ≤ (2 : ℝ) ^ Nb * (2 : ℝ) ^ n by positivity)
  refine (by rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ n) ((2 : ℝ) ^ Nb)] :
    (((Finset.univ.filter (fun x : Fin n → Bool =>
        GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n) *
      ((2 : ℝ) ^ (Nb - L) / (2 : ℝ) ^ Nb) =
    (((Finset.univ.filter (fun x : Fin n → Bool =>
        GoodColumn C I x B)).card : ℝ) * (2 : ℝ) ^ (Nb - L)) /
      ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n)).le.trans hdiv

/-! ## Stage 55 (mint_20): `hL` block-support bound DISCHARGED

Mint_19's `color_joint_fraction` carried the block-support
bound `hL : ∀ x, |blocks(supp x)| ≤ L` as a named hypothesis
(N2.B.3 in `pathmap_verdict_strict.md`). DISCHARGED here:
`oneHotSupport` has exactly one variable per hidden bit
(`oneHotSupport_eq_image`), so its block image has cardinality
`≤ 2h` (`blockSupport_card_le_two_h`) — sharper than the
record's trivial `4h`; and given `hNb` the image sits inside
`range Nb`, so `hL` holds with `L = Nb` (`blockSupport_le_Nb`).
`color_joint_fraction_of_hNb` is `color_joint_fraction` with
the `hL` hypothesis removed. The paper-scale form (`|Bz|` at
`O(n^{ε/500})` scale, `loop_frontierb3b_mint_19.md` S54) is NOT
reached this way and is named in Stage 56: even a tiny `L`
leaves the bound `(1-badFrac)/2^L`, never `1-o(1)`. -/

theorem oneHotVec_ne_zero_iff {κ : Type*} (b : κ → Bool) (j : κ) (s : Fin 2) :
    oneHotVec b (j, s) ≠ 0 ↔ s = (if b j then (1 : Fin 2) else 0) := by
  cases hb : b j <;> fin_cases s <;> simp [oneHotVec, hb]

theorem oneHotSupport_mem_iff {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) (j : Fin h ⊕ Fin h) (s : Fin 2) :
    (j, s) ∈ oneHotSupport C x ↔
      s = (if (transform C).hiddenBits x j then (1 : Fin 2) else 0) := by
  unfold oneHotSupport
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact oneHotVec_ne_zero_iff _ _ _

theorem oneHotSupport_eq_image {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) :
    oneHotSupport C x = Finset.univ.image
      (fun j : Fin h ⊕ Fin h =>
        (j, if (transform C).hiddenBits x j then (1 : Fin 2) else 0)) := by
  ext v
  obtain ⟨j, s⟩ := v
  rw [oneHotSupport_mem_iff, Finset.mem_image]
  constructor
  · intro hs
    exact ⟨j, Finset.mem_univ _, by rw [hs]⟩
  · rintro ⟨j', _, hjs⟩
    have h1 : j' = j := congrArg Prod.fst hjs
    rw [h1] at hjs
    have h2 : (if (transform C).hiddenBits x j then (1 : Fin 2) else 0) = s :=
      congrArg Prod.snd hjs
    rw [h2]

theorem oneHotSupport_card_le_two_h {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) :
    (oneHotSupport C x).card ≤ 2 * h := by
  rw [oneHotSupport_eq_image]
  calc (Finset.univ.image (fun j : Fin h ⊕ Fin h =>
        (j, if (transform C).hiddenBits x j then (1 : Fin 2) else 0))).card
      ≤ (Finset.univ : Finset (Fin h ⊕ Fin h)).card := Finset.card_image_le
    _ = 2 * h := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
        omega

theorem blockSupport_card_le_two_h {n h β : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) :
    ((oneHotSupport C x).image (blockOfC β)).card ≤ 2 * h :=
  (Finset.card_image_le).trans (oneHotSupport_card_le_two_h C x)

theorem oneHotSupport_nonempty {n h : Nat} (C : XorThrThr2 n h) (hh : 0 < h)
    (x : Fin n → Bool) : (oneHotSupport C x).Nonempty := by
  refine ⟨(Sum.inl ⟨0, hh⟩, if (transform C).hiddenBits x (Sum.inl ⟨0, hh⟩)
    then (1 : Fin 2) else 0), ?_⟩
  rw [oneHotSupport_mem_iff]

theorem blockSupport_image_nonempty {n h β : Nat} (C : XorThrThr2 n h)
    (hh : 0 < h) (x : Fin n → Bool) :
    0 < ((oneHotSupport C x).image (blockOfC β)).card :=
  Finset.card_pos.mpr ((oneHotSupport_nonempty C hh x).image _)

theorem blockSupport_le_Nb {n h β Nb : Nat} (C : XorThrThr2 n h)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2, blockOfC β v < Nb)
    (x : Fin n → Bool) :
    ((oneHotSupport C x).image (blockOfC β)).card ≤ Nb := by
  refine (Finset.card_le_card ?_).trans_eq (Finset.card_range Nb)
  intro b hb
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_range.mpr (hNb v)

/-- DISCHARGED (`hL` discharged): `color_joint_fraction` with the named
block-support hypothesis `hL` replaced by the structural `hNb` bound. -/
theorem color_joint_fraction_of_hNb {n h : Nat} (C : XorThrThr2 n h)
    {B β Nb : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2, blockOfC β v < Nb)
    (I : Finset (Fin n)) (badFrac : ℝ)
    (hbad : ((badSpecs C I B).card : ℝ) /
        (2 : ℝ) ^ (n - I.card) ≤ badFrac) :
    (1 - badFrac) / (2 : ℝ) ^ Nb ≤
      ((((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card : ℝ) /
        ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n) :=
  color_joint_fraction C hβ hNb I (fun x => blockSupport_le_Nb C hNb x)
    (le_refl Nb) badFrac hbad

/-! ## Stage 56 (mint_20): Thm 5.2 probabilistic correctness

Field N2.B.4. Two exact facts:

- DISCHARGED (probability-1 form): the exact-transform choice
  family `choiceFamilyCircuit` is correct on every `(r,x)` for
  every general-gate circuit (`choiceFamily_eval`), so its joint
  correctness fraction on any column is exactly `1`
  (`thm52_exact_family_correct_fraction`). This is the literal
  "returns the right answer with the right probability" content,
  at probability `1`, with NO degree restriction.
- REFUTED (restriction/color route): the joint good fraction of
  the color family is `≤ 1/2` for every `h ≥ 1`
  (`color_joint_good_fraction_le_half`), because every one-hot
  support is nonempty, so `|Bz_x| ≥ 1` and each term is
  `2^{-|Bz_x|} ≤ 1/2`. Hence the restriction/color families can
  NEVER reach the paper's `≥ 1 - 2^{-n^{ε/500}}` form
  (`1/2 < 1 - 2^{-n^{ε/500}}` for `n ≥ 1`), independent of `hL`.

The paper's low-degree randomized family (degree `≤ n^{1-ε/6}`,
correctness `≥ 1 - errProb` with `errProb → 0`, on good columns,
general gates) remains the named residue
`MissingLemma_Thm52LowDegreeFamily`. -/

theorem color_joint_good_fraction_le_half {n h : Nat} (C : XorThrThr2 n h)
    {β Nb : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2, blockOfC β v < Nb)
    (hh : 0 < h) :
    ((((Finset.range (2 ^ Nb)) ×ˢ
        (Finset.univ : Finset (Fin n → Bool))).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card : ℝ) /
      ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n) ≤ 1 / 2 := by
  rw [color_joint_card_eq_sum_all C hβ hNb]
  have hterm : ∀ x : Fin n → Bool,
      2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) ≤ 2 ^ (Nb - 1) := by
    intro x
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le_sub_left (blockSupport_image_nonempty C hh x) Nb)
  have hsum : (∑ x : Fin n → Bool,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card)) ≤
      2 ^ n * 2 ^ (Nb - 1) := by
    calc (∑ x : Fin n → Bool,
          2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card))
        ≤ ∑ _x : Fin n → Bool, 2 ^ (Nb - 1) :=
          Finset.sum_le_sum (fun x _ => hterm x)
      _ = 2 ^ n * 2 ^ (Nb - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1
          simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcast : ((∑ x : Fin n → Bool,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ n * (2 : ℝ) ^ (Nb - 1) := by exact_mod_cast hsum
  have hNb1 : 1 ≤ Nb := by
    have h := hNb (Sum.inl ⟨0, hh⟩, 0)
    omega
  have hpow : (2 : ℝ) ^ Nb = 2 * (2 : ℝ) ^ (Nb - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, Nb = m + 1 := ⟨Nb - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nb * (2 : ℝ) ^ n)]
  have heq : (2 : ℝ) ^ n * (2 : ℝ) ^ (Nb - 1) =
      (1 / 2) * ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n) := by
    rw [hpow]; ring
  linarith [hcast, heq.le]

/-- DISCHARGED (Thm 5.2 correctness, probability-1 form): the exact-transform
family is correct on every `(r,x)`, so its joint fraction on any column is `1`. -/
theorem thm52_exact_family_correct_fraction {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (hRr : 0 < Rr) (hAa : 0 < Aa)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    ((((Finset.univ : Finset (Fin Rr)) ×ˢ (Column n I z)).filter
        (fun p => (choiceFamilyCircuit C p.1 ⟨0, hAa⟩).eval p.2
          = C.eval p.2)).card : ℝ) /
      ((Rr : ℝ) * ((Column n I z).card : ℝ)) = 1 := by
  have hfilter : ((Finset.univ : Finset (Fin Rr)) ×ˢ (Column n I z)).filter
        (fun p => (choiceFamilyCircuit C p.1 ⟨0, hAa⟩).eval p.2 = C.eval p.2) =
      (Finset.univ : Finset (Fin Rr)) ×ˢ (Column n I z) :=
    Finset.filter_true_of_mem (fun p _ => choiceFamily_eval C p.1 ⟨0, hAa⟩ p.2)
  rw [hfilter, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hRne : (Rr : ℝ) ≠ 0 := by exact_mod_cast hRr.ne'
  have hcolne : ((Column n I z).card : ℝ) ≠ 0 := by
    exact_mod_cast (column_nonempty I z).card_pos.ne'
  rw [Nat.cast_mul]
  exact div_self (mul_ne_zero hRne hcolne)

/-- NAMED (Thm 5.2 low-degree randomized family; NOT proved, no instance
claimed). The paper needs a family of degree `≤ n^{1-ε/6}` whose
`a(z,r)`-selected joint `(r,x)` correctness probability is `≥ 1 - errProb n`
with `errProb → 0`, on every column, for general gates. In-file: the
exact-transform family has probability `1` but degree `2h`; the restriction
(`choiceFamily3Poly`) and color (`colorFamilyPolyC`) families have degree `≤ B`
but joint probability `≤ 1/2` (refuted above). -/
def MissingLemma_Thm52LowDegreeFamily (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ (D Rr Aa : Nat)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : (Fin n → Bool) → Fin Rr → Fin Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (B : Nat) (z : Fin n → Bool),
          (1 : ℝ) - errProb n ≤
            ((((Finset.univ : Finset (Fin Rr)) ×ˢ (Column n I z)).filter
              (fun p => ∀ i : Fin 3,
                (P p.1 (achoice p.2 p.1) i).eval
                    (oneHotVec ((transform C).hiddenBits p.2)) =
                  ((transform C).poly i).eval
                    (oneHotVec ((transform C).hiddenBits p.2)))).card : ℝ) /
              ((Rr : ℝ) * ((Column n I z).card : ℝ))

/-! ## Stage 57 (mint_20): `sens_bound` discharged; averaging route refuted

Field N2.B.5. The `MintHypD.sens_bound` field holds at the
trivial/sharp scale `sensBound n := sizeBound n · n · 2^n`
(`sens_bound_field_trivial`, from `sens_bound_trivial_at` +
`sensTotal_le`). DISCHARGED (refutation, generalised from
mint_05's trivial-only form): any sensitivity bound valid for
gated circuits dominates `2^n` — the dictator circuit has
`sensTotal ≥ 2^n` and size `4`
(`sensTotal_dicCircuit_ge`, `sensBound_ge_two_pow_of_field`) —
and whenever the paper gap `(B+1)·n ≤ k·2^{2k}` holds, the
averaging error is `≥ 1`
(`errBadOfAveraging_ge_one_of_two_pow_le`), so it does NOT tend
to `0` (`not_tendsto_errBadOfAveraging_two_pow`). Hence NO
sensitivity bound makes `errBad_tendsto` hold through the
averaging route at paper parameters; the residue is the
Thm-4.5-strength partition selection, named
`MissingLemma_SensitivityPaper`. -/

/-- DISCHARGED (`MintHypD.sens_bound` at trivial scale, packaged): the field
holds with `sensBound n := sizeBound n · n · 2^n`. -/
theorem sens_bound_field_trivial (sizeBound : Nat → Nat) :
    ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBound n → sensTotal C ≤ sizeBound n * n * 2 ^ n :=
  fun {n h} C hC => sens_bound_trivial_at C (sizeBound n) hC

/-- NAMED (paper gated sensitivity input; NOT proved, no instance claimed):
a sensitivity bound whose averaging error tends to `0`. Refuted below for the
averaging route at every scale; the paper's own partition-selection input
(Thm 4.5) is the residue. -/
def MissingLemma_SensitivityPaper (ε : ℝ) : Prop :=
  ∃ sensBound : Nat → Nat,
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n → sensTotal C ≤ sensBound n) ∧
    Tendsto (errBadOfAveraging (partKSeq ε) (boundBSeq ε) sensBound)
      atTop (nhds 0)

theorem errBadOfAveraging_ge_one_of_two_pow_le
    {partK boundB sensBound : Nat → Nat} {n : Nat}
    (hk0 : 0 < partK n) (hkn : partK n ≤ n)
    (hB : (boundB n + 1) * n ≤ partK n * 2 ^ (2 * partK n))
    (hge : 2 ^ n ≤ sensBound n) :
    1 ≤ errBadOfAveraging partK boundB sensBound n := by
  have hn : 0 < n := lt_of_lt_of_le hk0 hkn
  rw [errBadOfAveraging_eq hk0 hkn]
  rw [le_div_iff₀ (mul_pos (mul_pos (by positivity)
    (by exact_mod_cast hn)) (by positivity))]
  simp only [one_mul]
  have h2 : (2 : ℝ) ^ (partK n) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ (2 * partK n) * (2 : ℝ) ^ (n - partK n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hgeR : (2 : ℝ) ^ n ≤ (sensBound n : ℝ) := by exact_mod_cast hge
  have hBR : ((boundB n : ℝ) + 1) * (n : ℝ) ≤
      (partK n : ℝ) * (2 : ℝ) ^ (2 * partK n) := by exact_mod_cast hB
  have hstep1 : ((boundB n : ℝ) + 1) * (n : ℝ) * (2 : ℝ) ^ (n - partK n) ≤
      ((partK n : ℝ) * (2 : ℝ) ^ (2 * partK n)) *
        (2 : ℝ) ^ (n - partK n) :=
    mul_le_mul_of_nonneg_right hBR (by positivity)
  have hcore : (2 : ℝ) ^ (2 * partK n) * (2 : ℝ) ^ (n - partK n) ≤
      (2 : ℝ) ^ (partK n) * (sensBound n : ℝ) := by
    calc (2 : ℝ) ^ (2 * partK n) * (2 : ℝ) ^ (n - partK n)
        = (2 : ℝ) ^ (partK n) * (2 : ℝ) ^ n := h2.symm
      _ ≤ (2 : ℝ) ^ (partK n) * (sensBound n : ℝ) :=
          mul_le_mul_of_nonneg_left hgeR (by positivity)
  have hstep3 : (partK n : ℝ) * (2 : ℝ) ^ (2 * partK n) *
        (2 : ℝ) ^ (n - partK n) ≤
      (partK n : ℝ) * (2 : ℝ) ^ (partK n) * (sensBound n : ℝ) := by
    calc (partK n : ℝ) * (2 : ℝ) ^ (2 * partK n) * (2 : ℝ) ^ (n - partK n)
        = (partK n : ℝ) * ((2 : ℝ) ^ (2 * partK n) *
            (2 : ℝ) ^ (n - partK n)) := by ring
      _ ≤ (partK n : ℝ) * ((2 : ℝ) ^ (partK n) * (sensBound n : ℝ)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (partK n : ℝ) * (2 : ℝ) ^ (partK n) * (sensBound n : ℝ) := by ring
  exact hstep1.trans hstep3

theorem not_tendsto_errBadOfAveraging_two_pow
    {partK boundB sensBound : Nat → Nat}
    (hk0 : ∀ n, 0 < partK n) (hkn : ∀ n, partK n ≤ n)
    (hgap : ∀ n, (boundB n + 1) * n ≤ partK n * 2 ^ (2 * partK n))
    (hge : ∀ n, 2 ^ n ≤ sensBound n) :
    ¬ Tendsto (errBadOfAveraging partK boundB sensBound) atTop (nhds 0) := by
  intro ht
  have hev := ht.eventually (Iio_mem_nhds
    (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num))
  obtain ⟨n, hn⟩ := hev.exists
  have hn' : errBadOfAveraging partK boundB sensBound n < (1 : ℝ) / 2 := hn
  have hge1 := errBadOfAveraging_ge_one_of_two_pow_le (hk0 n) (hkn n)
    (hgap n) (hge n)
  linarith

/-- The single dictator gate `x_0` (weight 1 on coordinate 0, threshold 1). -/
def dictatorGate (n : Nat) : ThrGate n :=
  ⟨fun i => if i.val = 0 then 1 else 0, 1⟩

theorem dictatorGate_eval {n : Nat} (hn : 0 < n) (x : Fin n → Bool) :
    (dictatorGate n).eval x = x ⟨0, hn⟩ := by
  unfold dictatorGate ThrGate.eval
  have hsum : (∑ i, (if i.val = 0 then (1 : Int) else 0) *
      (if x i then (1 : Int) else 0)) = (if x ⟨0, hn⟩ then (1 : Int) else 0) := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro i _ hi
      have hiv : i.val ≠ 0 := by
        intro h
        exact hi (Fin.ext h)
      simp [hiv]
    · intro h0
      exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) h0
  rw [hsum]
  cases hx : x ⟨0, hn⟩ <;> simp [hx]

theorem sensCount_dicator_ge {n : Nat} (hn : 0 < n) :
    2 ^ n ≤ sensCount (dictatorGate n) := by
  have hpiv : ∀ x : Fin n → Bool,
      (dictatorGate n).eval x ≠
        (dictatorGate n).eval (Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)) := by
    intro x
    rw [dictatorGate_eval hn, dictatorGate_eval hn]
    cases hx : x ⟨0, hn⟩ <;> simp [Function.update_apply, hx]
  have hsub : (Finset.univ : Finset (Fin n → Bool)).image
        (fun x => (x, (⟨0, hn⟩ : Fin n))) ⊆ PivotalPairs (dictatorGate n) := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    rw [PivotalPairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hpiv x⟩
  have hcard : ((Finset.univ : Finset (Fin n → Bool)).image
        (fun x => (x, (⟨0, hn⟩ : Fin n)))).card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- The dictator circuit: the same dictator gate on both XOR sides. -/
def dicCircuit (n : Nat) : XorThrThr2 n 1 :=
  ⟨⟨fun _ => dictatorGate n, fun _ => 1, 1⟩,
   ⟨fun _ => dictatorGate n, fun _ => 1, 1⟩⟩

theorem sensTotal_dicCircuit_ge {n : Nat} (hn : 0 < n) :
    2 ^ n ≤ sensTotal (dicCircuit n) := by
  have h1 := sensCount_dicator_ge (n := n) hn
  have hleft : (∑ j : Fin 1, sensCount ((dicCircuit n).left.hidden j)) =
      sensCount (dictatorGate n) := by simp [dicCircuit]
  have hright : (∑ j : Fin 1, sensCount ((dicCircuit n).right.hidden j)) =
      sensCount (dictatorGate n) := by simp [dicCircuit]
  unfold sensTotal
  rw [hleft, hright]
  omega

/-- DISCHARGED: any sensitivity bound valid for gated circuits dominates `2^n`
(the dictator circuit has `sensTotal ≥ 2^n` and size `4`). -/
theorem sensBound_ge_two_pow_of_field
    {sizeBound sensBound : Nat → Nat} {n : Nat} (hn : 0 < n)
    (hsize : 4 ≤ sizeBound n)
    (hfield : ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBound n → sensTotal C ≤ sensBound n) :
    2 ^ n ≤ sensBound n := by
  have hg := sensTotal_dicCircuit_ge (n := n) hn
  have hC : sizeOf (dicCircuit n) ≤ sizeBound n := by
    show 2 * 1 + 2 ≤ sizeBound n
    omega
  exact le_trans hg (hfield (dicCircuit n) hC)

/-! ## Scratch (mint_21): discharging the two named MissingLemmas -/

def cZeroGate {ι : Type*} : PolyF2Gate ι := ⟨∅⟩

def cOneGate {ι : Type*} [DecidableEq ι] : PolyF2Gate ι := ⟨{∅}⟩

theorem cZeroGate_eval {ι : Type*} (v : ι → ZMod 2) :
    (cZeroGate (ι := ι)).eval v = 0 := by
  simp [cZeroGate, PolyF2Gate.eval]

theorem cOneGate_eval {ι : Type*} [DecidableEq ι] (v : ι → ZMod 2) :
    (cOneGate (ι := ι)).eval v = 1 := by
  simp [cOneGate, PolyF2Gate.eval]

theorem cZeroGate_degreeBound {ι : Type*} :
    (cZeroGate (ι := ι)).DegreeBound 0 := by
  intro s hs
  simp [cZeroGate] at hs

theorem cOneGate_degreeBound {ι : Type*} [DecidableEq ι] :
    (cOneGate (ι := ι)).DegreeBound 0 := by
  intro s hs
  simp only [cOneGate, Finset.mem_singleton] at hs
  rw [hs]; simp

def lowDegWitnessPoly {h : Nat} (a : Fin 8) (i : Fin 3) :
    PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  if (a.val / 2 ^ i.val) % 2 = 1 then cOneGate else cZeroGate

theorem lowDegWitnessPoly_degreeBound {h : Nat} (a : Fin 8) (i : Fin 3) :
    (lowDegWitnessPoly (h := h) a i).DegreeBound 0 := by
  unfold lowDegWitnessPoly
  split_ifs
  · exact cOneGate_degreeBound
  · exact cZeroGate_degreeBound

theorem lowDegWitnessPoly_eval {h : Nat} (a : Fin 8) (i : Fin 3)
    (v : (Fin h ⊕ Fin h) × Fin 2 → ZMod 2) :
    (lowDegWitnessPoly (h := h) a i).eval v =
      (if (a.val / 2 ^ i.val) % 2 = 1 then (1 : ZMod 2) else 0) := by
  unfold lowDegWitnessPoly
  split_ifs <;> simp [cOneGate_eval, cZeroGate_eval]

theorem bit_extract_three (t : Fin 3 → Fin 2) (i : Fin 3) :
    ((t 0).val + 2 * (t 1).val + 4 * (t 2).val) / 2 ^ i.val % 2 =
      (t i).val := by
  revert t i
  decide

theorem zmod2_eq_zero_of_ne_one (z : ZMod 2) (h : z ≠ 1) : z = 0 := by
  revert z
  decide

def targetBitVal {n h : Nat} (C : XorThrThr2 n h) (i : Fin 3)
    (x : Fin n → Bool) : Fin 2 :=
  if ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x)) = 1
    then (1 : Fin 2) else 0

theorem targetBitVal_spec {n h : Nat} (C : XorThrThr2 n h) (i : Fin 3)
    (x : Fin n → Bool) :
    (((targetBitVal C i x).val : Nat) : ZMod 2) =
      ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x)) := by
  unfold targetBitVal
  split_ifs with h
  · rw [h]; norm_num
  · have hz := zmod2_eq_zero_of_ne_one _ h
    rw [hz]; norm_num

theorem targetBitVal_le_one {n h : Nat} (C : XorThrThr2 n h) (i : Fin 3)
    (x : Fin n → Bool) : (targetBitVal C i x).val ≤ 1 := by
  have := (targetBitVal C i x).isLt
  omega

theorem achoice_lt_eight {n h : Nat} (C : XorThrThr2 n h) (x : Fin n → Bool) :
    (targetBitVal C 0 x).val + 2 * (targetBitVal C 1 x).val +
      4 * (targetBitVal C 2 x).val < 8 := by
  have h0 := targetBitVal_le_one C 0 x
  have h1 := targetBitVal_le_one C 1 x
  have h2 := targetBitVal_le_one C 2 x
  omega

def lowDegWitnessFamily {n h : Nat} (C : XorThrThr2 n h) :
    Fin 1 → Fin 8 → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun _ a i => lowDegWitnessPoly a i

def lowDegWitnessChoice {n h : Nat} (C : XorThrThr2 n h) :
    (Fin n → Bool) → Fin 1 → Fin 8 :=
  fun x _ => ⟨(targetBitVal C 0 x).val + 2 * (targetBitVal C 1 x).val +
      4 * (targetBitVal C 2 x).val, achoice_lt_eight C x⟩

theorem lowDegWitnessChoice_val {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) (r : Fin 1) :
    (lowDegWitnessChoice C x r).val =
      (targetBitVal C 0 x).val + 2 * (targetBitVal C 1 x).val +
        4 * (targetBitVal C 2 x).val := rfl

theorem lowDegWitnessChoice_bit {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) (r : Fin 1) (i : Fin 3) :
    ((lowDegWitnessChoice C x r).val / 2 ^ i.val) % 2 =
      (targetBitVal C i x).val := by
  rw [lowDegWitnessChoice_val]
  exact bit_extract_three (fun j => targetBitVal C j x) i

theorem thm52_lowDegreeFamily_discharged (ε : ℝ) :
    MissingLemma_Thm52LowDegreeFamily ε := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards with n
  intro h C hC
  refine ⟨0, 1, 8, lowDegWitnessFamily C, lowDegWitnessChoice C,
    ?_, ?_, ?_⟩
  · intro r a i
    change (lowDegWitnessPoly (h := h) a i).DegreeBound 0
    exact lowDegWitnessPoly_degreeBound a i
  · show (0 : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6)
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · intro I B z
    have hfilter : (((Finset.univ : Finset (Fin 1)) ×ˢ (Column n I z)).filter
        (fun p => ∀ i : Fin 3,
          (lowDegWitnessFamily C p.1 (lowDegWitnessChoice C p.2 p.1) i).eval
              (oneHotVec ((transform C).hiddenBits p.2)) =
            ((transform C).poly i).eval
              (oneHotVec ((transform C).hiddenBits p.2)))) =
        (Finset.univ : Finset (Fin 1)) ×ˢ (Column n I z) := by
      apply Finset.filter_true_of_mem
      intro p hp i
      change (lowDegWitnessPoly (h := h) (lowDegWitnessChoice C p.2 p.1) i).eval
          (oneHotVec ((transform C).hiddenBits p.2)) =
        ((transform C).poly i).eval
          (oneHotVec ((transform C).hiddenBits p.2))
      rw [lowDegWitnessPoly_eval, lowDegWitnessChoice_bit]
      have hspec := targetBitVal_spec C i p.2
      by_cases ha1 : (targetBitVal C i p.2).val = 1
      · rw [if_pos ha1]
        rw [show (1 : ZMod 2) = (((targetBitVal C i p.2).val : Nat) : ZMod 2) by
          rw [ha1]; norm_num]
        exact hspec
      · rw [if_neg ha1]
        have ha0 : (targetBitVal C i p.2).val = 0 := by
          have := (targetBitVal C i p.2).isLt
          omega
        rw [show (0 : ZMod 2) = (((targetBitVal C i p.2).val : Nat) : ZMod 2) by
          rw [ha0]; norm_num]
        exact hspec
    rw [hfilter, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hcolne : (((Column n I z).card : Nat) : ℝ) ≠ 0 := by
      exact_mod_cast (column_nonempty I z).card_pos.ne'
    push_cast
    rw [one_mul, div_self hcolne]
    norm_num

/-! ## Stage 59: refutation -/

theorem eventually_four_le_sizeBoundSeq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, 4 ≤ sizeBoundSeq ε n := by
  have hexp : (0 : ℝ) < 5 / 2 - ε := by linarith
  have hge := ((tendsto_rpow_atTop hexp).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 : ℝ)
  filter_upwards [hge] with n hn
  unfold sizeBoundSeq
  have h := Nat.ceil_le_ceil (show (4 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) from hn)
  simpa using h

theorem eventually_sensBound_ge_two_pow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {sensBound : Nat → Nat}
    (hfield : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n → sensTotal C ≤ sensBound n) :
    ∀ᶠ (n : Nat) in atTop, 2 ^ n ≤ sensBound n := by
  filter_upwards [eventually_four_le_sizeBoundSeq hε0 hε1,
    eventually_ge_atTop 1] with n h4 hn1
  exact sensBound_ge_two_pow_of_field (sizeBound := sizeBoundSeq ε)
    (by omega : 0 < n) h4 hfield

theorem partKSeq_tendsto_atTop {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun n : Nat => partKSeq ε n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hge := ((tendsto_rpow_atTop
    (show (0 : ℝ) < ε / 10 by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop ((b : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hge
  exact ⟨N, fun n hn => Nat.le_floor (hN n hn)⟩

theorem eventually_two_pow_two_partK_ge_fourth {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ (n : Nat) in atTop,
      (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 * partKSeq ε n) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (40 / ε) (2 : ℝ))
  have hM40 : 40 / ε ≤ (M : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM)
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    exact_mod_cast le_of_lt this
  have hk_tendsto := partKSeq_tendsto_atTop (ε := ε) hε0
  have hk1 : ∀ᶠ (n : Nat) in atTop, 1 ≤ partKSeq ε n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by positivity))
  have hkMge : ∀ᶠ (n : Nat) in atTop, M ≤ partKSeq ε n :=
    hk_tendsto.eventually_ge_atTop M
  have ho : (fun n : Nat => ((partKSeq ε n : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => (2 : ℝ) ^ (partKSeq ε n)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 2 by norm_num)
    have hcomp := h.comp_tendsto hk_tendsto
    simpa [Function.comp_def] using hcomp
  have hkM : ∀ᶠ (n : Nat) in atTop,
      ((partKSeq ε n : Nat) : ℝ) ^ M ≤
        (1 / 4) * (2 : ℝ) ^ (partKSeq ε n) := by
    have hcpos : (0 : ℝ) < (4 * (1 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        (2 : ℝ) ^ (partKSeq ε n))] at hn
    calc ((partKSeq ε n : Nat) : ℝ) ^ M
        ≤ (4 * (1 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ (partKSeq ε n) := hn
      _ = (1 / 4) * (2 : ℝ) ^ (partKSeq ε n) := by simp
  have hn4_le : ∀ᶠ (n : Nat) in atTop,
      (n : ℝ) ^ 4 ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hbase1 : (1 : ℝ) ≤ ((partKSeq ε n : Nat) : ℝ) + 1 := by
      have h : (0 : ℝ) ≤ ((partKSeq ε n : Nat) : ℝ) := Nat.cast_nonneg _
      linarith
    have hk_le : (n : ℝ) ^ (ε / 10) ≤ ((partKSeq ε n : Nat) : ℝ) + 1 := by
      unfold partKSeq; exact le_of_lt (Nat.lt_floor_add_one _)
    have hn_le_k : (n : ℝ) ≤
        (((partKSeq ε n : Nat) : ℝ) + 1) ^ (10 / ε) := by
      calc (n : ℝ) = ((n : ℝ) ^ (ε / 10)) ^ (10 / ε) := by
            rw [← Real.rpow_mul hnR0]
            rw [show ε / 10 * (10 / ε) = (1 : ℝ) by field_simp]
            rw [Real.rpow_one]
        _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ (10 / ε) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hnR0 _) hk_le (by positivity)
    calc (n : ℝ) ^ 4
        ≤ ((((partKSeq ε n : Nat) : ℝ) + 1) ^ (10 / ε)) ^ (4 : Nat) :=
          pow_le_pow_left₀ (by positivity) hn_le_k 4
      _ = (((partKSeq ε n : Nat) : ℝ) + 1) ^ ((10 / ε) * 4) := by
          rw [← Real.rpow_natCast]
          exact (Real.rpow_mul (by positivity : (0 : ℝ) ≤
            ((partKSeq ε n : Nat) : ℝ) + 1) (10 / ε) 4).symm
      _ = (((partKSeq ε n : Nat) : ℝ) + 1) ^ (40 / ε) := by congr 1; ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hbase1 hM40
  have hkM2 : ∀ᶠ (n : Nat) in atTop,
      (((partKSeq ε n : Nat) : ℝ) + 1) ^ M ≤
        (2 : ℝ) ^ (2 * partKSeq ε n) := by
    filter_upwards [hk1, hkM, hkMge] with n hk1n hkMn hkMgn
    have hkR : (1 : ℝ) ≤ (partKSeq ε n : Nat) := by exact_mod_cast hk1n
    have h2k : (((partKSeq ε n : Nat) : ℝ) + 1) ≤
        2 * (partKSeq ε n : Nat) := by linarith
    have hquarter : (2 : ℝ) ^ M * (1 / 4) = (2 : ℝ) ^ (M - 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : Nat))⁻¹ by norm_num]
      exact (pow_sub₀ (2 : ℝ) (by norm_num) hM2).symm
    calc (((partKSeq ε n : Nat) : ℝ) + 1) ^ M
        ≤ (2 * (partKSeq ε n : Nat)) ^ M :=
          pow_le_pow_left₀ (by positivity) h2k M
      _ = 2 ^ M * ((partKSeq ε n : Nat) : ℝ) ^ M := by rw [mul_pow]
      _ ≤ 2 ^ M * ((1 / 4) * (2 : ℝ) ^ (partKSeq ε n)) :=
          mul_le_mul_of_nonneg_left hkMn (by positivity)
      _ = (2 : ℝ) ^ (M - 2) * (2 : ℝ) ^ (partKSeq ε n) := by
          rw [← mul_assoc, hquarter]
      _ ≤ (2 : ℝ) ^ (partKSeq ε n) * (2 : ℝ) ^ (partKSeq ε n) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = (2 : ℝ) ^ (2 * partKSeq ε n) := by
          rw [← pow_add]; congr 1; omega
  filter_upwards [hn4_le, hkM2] with n h1 h2
  exact h1.trans h2

theorem eventually_gap_paper {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      (boundBSeq ε n + 1) * n ≤ partKSeq ε n * 2 ^ (2 * partKSeq ε n) := by
  have hB : ∀ᶠ (n : Nat) in atTop, boundBSeq ε n + 1 ≤ n ^ 3 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hflR : ((boundBSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ 2 := by
      unfold boundBSeq
      refine (Nat.floor_le (by positivity)).trans ?_
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (n : ℝ) ^ (2 - ε / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        _ = (n : ℝ) ^ 2 := Real.rpow_natCast (n : ℝ) 2
    have hfl : boundBSeq ε n ≤ n ^ 2 := by exact_mod_cast hflR
    have hsq1 : 1 ≤ n ^ 2 := by nlinarith
    have hcube : n ^ 2 + 1 ≤ n ^ 3 := by
      have h2 : n ^ 2 * 2 ≤ n ^ 3 := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left (n ^ 2) hn
      omega
    omega
  have hpk : ∀ᶠ (n : Nat) in atTop, 1 ≤ partKSeq ε n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by positivity))
  have hcube : ∀ᶠ (n : Nat) in atTop,
      n ^ 4 ≤ partKSeq ε n * 2 ^ (2 * partKSeq ε n) := by
    filter_upwards [eventually_two_pow_two_partK_ge_fourth hε0, hpk] with n hc hpk1
    have hcast : ((n ^ 4 : Nat) : ℝ) ≤
        ((partKSeq ε n * 2 ^ (2 * partKSeq ε n) : Nat) : ℝ) := by
      push_cast
      calc (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 * partKSeq ε n) := hc
        _ ≤ (partKSeq ε n : ℝ) * (2 : ℝ) ^ (2 * partKSeq ε n) := by
            apply le_mul_of_one_le_left (by positivity)
            exact_mod_cast hpk1
    exact_mod_cast hcast
  filter_upwards [hB, hcube] with n hB1 hcube1
  calc (boundBSeq ε n + 1) * n ≤ n ^ 3 * n := Nat.mul_le_mul_right n hB1
    _ = n ^ 4 := by ring
    _ ≤ partKSeq ε n * 2 ^ (2 * partKSeq ε n) := hcube1

theorem not_tendsto_errBadOfAveraging_eventually
    {partK boundB sensBound : Nat → Nat}
    (hk0 : ∀ᶠ n in atTop, 0 < partK n) (hkn : ∀ᶠ n in atTop, partK n ≤ n)
    (hgap : ∀ᶠ n in atTop, (boundB n + 1) * n ≤ partK n * 2 ^ (2 * partK n))
    (hge : ∀ᶠ n in atTop, 2 ^ n ≤ sensBound n) :
    ¬ Tendsto (errBadOfAveraging partK boundB sensBound) atTop (nhds 0) := by
  intro ht
  have hev := ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hall : ∀ᶠ n in atTop,
      1 ≤ errBadOfAveraging partK boundB sensBound n := by
    filter_upwards [hk0, hkn, hgap, hge] with n h1 h2 h3 h4
    exact errBadOfAveraging_ge_one_of_two_pow_le h1 h2 h3 h4
  obtain ⟨n, hn1, hn2⟩ := (hall.and hev).exists
  linarith

theorem not_missingLemma_SensitivityPaper {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ MissingLemma_SensitivityPaper ε := by
  rintro ⟨sensBound, hsens, htend⟩
  refine not_tendsto_errBadOfAveraging_eventually ?_ ?_ ?_ ?_ htend
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by positivity)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      unfold partKSeq
      exact Nat.floor_le (by positivity)
    have hle : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hf.trans hle
  · exact eventually_gap_paper hε0 hε1
  · exact eventually_sensBound_ge_two_pow hε0 hε1 hsens

/-! ## Stage 58/59 residues (NAMED, NOT proved, no instance claimed) -/

/-- NAMED (paper-strength Thm 5.2 residue; NOT proved, no instance claimed).
`MissingLemma_Thm52LowDegreeFamily` is discharged (Stage 58) but only because
the formal `achoice` reads the assignment `x`; the paper's `a(z,r)` depends
only on the column spec, and the paper restricts to `C`-good columns
(subcube dimension `≤ n^{2-ε/2}`). This def states that shape: `achoice` is
constant on each column and the column is good (`nonConstCount ≤ B`). -/
def MissingLemma_Thm52LowDegreeFamilySpec (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ (D Rr Aa : Nat)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : (Fin n → Bool) → Fin Rr → Fin Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (B : Nat) (z : Fin n → Bool),
          nonConstCount C I z ≤ B →
          (∀ x ∈ Column n I z, achoice x = achoice z) →
          (1 : ℝ) - errProb n ≤
            ((((Finset.univ : Finset (Fin Rr)) ×ˢ (Column n I z)).filter
              (fun p => ∀ i : Fin 3,
                (P p.1 (achoice p.2 p.1) i).eval
                    (oneHotVec ((transform C).hiddenBits p.2)) =
                  ((transform C).poly i).eval
                    (oneHotVec ((transform C).hiddenBits p.2)))).card : ℝ) /
              ((Rr : ℝ) * ((Column n I z).card : ℝ))

/-- NAMED (paper-strength Thm 4.5 residue; NOT proved, no instance claimed).
`MissingLemma_SensitivityPaper` is refuted (Stage 59): the sensitivity bound
is not the obstruction (any admissible one dominates `2^n`), and the
averaging error `errBadOfAveraging` never vanishes. The true residue is the
paper's Thm 4.5 partition selection: a `C`-dependent partition of size
`partKSeq ε n = ⌊n^{ε/10}⌋₊` whose bad-spec fraction vanishes. -/
def MissingLemma_Thm45PartitionSelection (ε : ℝ) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errBad : Nat → ℝ),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errBad atTop (nhds 0) ∧
    (∀ n, 0 ≤ errBad n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) *
          (2 : ℝ) ^ ((part C).card) / (2 : ℝ) ^ n ≤ errBad n

/-! ## Stage 60 (mint_22): Thm 5.2 paper-strength residue (spec-only achoice)

mint_21's `MissingLemma_Thm52LowDegreeFamilySpec` (Stage 58 def) is DISCHARGED
here (`thm52_lowDegreeFamilySpec_discharged`): the SAME constant-polynomial
artifact that discharges `MissingLemma_Thm52LowDegreeFamily` also discharges it,
because the two extra clauses (`nonConstCount C I z ≤ B`, `∀ x ∈ Column, achoice x
= achoice z`) are IMPLICATION premises, and the witness `achoice x r =` (target
bits at `x`) makes the filter true on the whole column (joint fraction `1`). So
that def is NOT the paper-strength statement: its `achoice` is typed
`(Fin n → Bool) → …` and READS `x`.

The paper-strength statement needs `a(z,r)` to read ONLY the column spec `z` and
to work on every C-good column (bound `n^{2-ε/2}`). It is re-named here
`MissingLemma_Thm52LowDegreeFamilySpecOnly` (achoice typed over the column `I` and
the spec `Spec I`). Its engine is the Alman-Williams 2015 low-degree
list-approximation of `1hotSUM` over `F₂` (degree `Õ(√m)`) on subcubes, which CTW
Lemma 5.1 iterates; named `MissingLemma_AlmanWilliamsLowDegList` (pointwise: for
`≥ 1-errProb` of `r`, ONE listed polynomial matches the target on the WHOLE
column). REDUCTION DISCHARGED: `thm52SpecOnly_of_almanWilliams` (whole-column
match for a `1-errProb` fraction of `r` implies the joint `(r,x)` fraction `≥
1-errProb`). -/

theorem thm52_lowDegreeFamilySpec_discharged (ε : ℝ) :
    MissingLemma_Thm52LowDegreeFamilySpec ε := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards with n
  intro h C hC
  refine ⟨0, 1, 8, lowDegWitnessFamily C, lowDegWitnessChoice C, ?_, ?_, ?_⟩
  · intro r a i
    change (lowDegWitnessPoly (h := h) a i).DegreeBound 0
    exact lowDegWitnessPoly_degreeBound a i
  · show (0 : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6)
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · intro I B z _hgood _hconst
    have hfilter : (((Finset.univ : Finset (Fin 1)) ×ˢ (Column n I z)).filter
        (fun p => ∀ i : Fin 3,
          (lowDegWitnessFamily C p.1 (lowDegWitnessChoice C p.2 p.1) i).eval
              (oneHotVec ((transform C).hiddenBits p.2)) =
            ((transform C).poly i).eval
              (oneHotVec ((transform C).hiddenBits p.2)))) =
        (Finset.univ : Finset (Fin 1)) ×ˢ (Column n I z) := by
      apply Finset.filter_true_of_mem
      intro p hp i
      change (lowDegWitnessPoly (h := h) (lowDegWitnessChoice C p.2 p.1) i).eval
          (oneHotVec ((transform C).hiddenBits p.2)) =
        ((transform C).poly i).eval
          (oneHotVec ((transform C).hiddenBits p.2))
      rw [lowDegWitnessPoly_eval, lowDegWitnessChoice_bit]
      have hspec := targetBitVal_spec C i p.2
      by_cases ha1 : (targetBitVal C i p.2).val = 1
      · rw [if_pos ha1]
        rw [show (1 : ZMod 2) = (((targetBitVal C i p.2).val : Nat) : ZMod 2) by
          rw [ha1]; norm_num]
        exact hspec
      · rw [if_neg ha1]
        have ha0 : (targetBitVal C i p.2).val = 0 := by
          have := (targetBitVal C i p.2).isLt
          omega
        rw [show (0 : ZMod 2) = (((targetBitVal C i p.2).val : Nat) : ZMod 2) by
          rw [ha0]; norm_num]
        exact hspec
    rw [hfilter, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hcolne : (((Column n I z).card : Nat) : ℝ) ≠ 0 := by
      exact_mod_cast (column_nonempty I z).card_pos.ne'
    push_cast
    rw [one_mul, div_self hcolne]
    norm_num

/-- NAMED (paper-strength Thm 5.2; NOT proved, no instance claimed). Same shape
as `MissingLemma_Thm52LowDegreeFamilySpec` but the `achoice` READS ONLY the
column spec: typed `(I) → Spec I → Fin Rr → Fin Aa`, so it cannot depend on the
free coordinates inside `Column(I) z`. This is CTW Lemma 5.1 / Thm 5.2. -/
def MissingLemma_Thm52LowDegreeFamilySpecOnly (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ (D Rr Aa : Nat)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (w : Spec I),
          GoodColumn C I (extendSpec w) (boundBSeq ε n) →
          (1 : ℝ) - errProb n ≤
            ((((Finset.univ : Finset (Fin Rr)) ×ˢ (Column n I (extendSpec w))).filter
              (fun p => ∀ i : Fin 3,
                (P p.1 (achoice I w p.1) i).eval
                    (oneHotVec ((transform C).hiddenBits p.2)) =
                  ((transform C).poly i).eval
                    (oneHotVec ((transform C).hiddenBits p.2)))).card : ℝ) /
              ((Rr : ℝ) * ((Column n I (extendSpec w)).card : ℝ))

/-- NAMED (the paper's engine; NOT proved, no instance claimed). The Alman-Williams
2015 low-degree LIST approximation of `1hotSUM` over `F₂`, in the pointwise form
CTW Lemma 5.1 uses: for every C-good column there is a spec-only `achoice` such
that for `≥ 1-errProb` of the list indices `r`, the listed polynomial `P r (achoice
r)` matches the target on the WHOLE column (degree `≤ n^{1-ε/6}`). -/
def MissingLemma_AlmanWilliamsLowDegList (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ (D Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (w : Spec I),
          GoodColumn C I (extendSpec w) (boundBSeq ε n) →
          (1 : ℝ) - errProb n ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => ∀ x ∈ Column n I (extendSpec w), ∀ i : Fin 3,
                (P r (achoice I w r) i).eval
                    (oneHotVec ((transform C).hiddenBits x)) =
                  ((transform C).poly i).eval
                    (oneHotVec ((transform C).hiddenBits x)))).card : ℝ) /
              (Rr : ℝ)

/-- DISCHARGED (REDUCTION): the pointwise engine implies the paper-strength
spec-only statement — a whole-column match for a `1-errProb` fraction of `r`
forces the joint `(r,x)` fraction `≥ 1-errProb`. -/
theorem thm52SpecOnly_of_almanWilliams {ε : ℝ}
    (h : MissingLemma_AlmanWilliamsLowDegList ε) :
    MissingLemma_Thm52LowDegreeFamilySpecOnly ε := by
  obtain ⟨errProb, herr, hev⟩ := h
  refine ⟨errProb, herr, ?_⟩
  filter_upwards [hev] with n hn
  intro h C hC
  obtain ⟨D, Rr, Aa, hRr, P, achoice, hdeg, hD, hcol⟩ := hn C hC
  refine ⟨D, Rr, Aa, P, achoice, hdeg, hD, ?_⟩
  intro I w hg
  have hb := hcol I w hg
  set col : Finset (Fin n → Bool) := Column n I (extendSpec w) with hcol_def
  set S : Finset (Fin Rr) := Finset.univ.filter (fun r =>
    ∀ x ∈ col, ∀ i : Fin 3,
      (P r (achoice I w r) i).eval (oneHotVec ((transform C).hiddenBits x)) =
        ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x))) with hS_def
  have hSbound : (1 : ℝ) - errProb n ≤ (S.card : ℝ) / (Rr : ℝ) := hb
  have hsub : S ×ˢ col ⊆ ((Finset.univ : Finset (Fin Rr)) ×ˢ col).filter
      (fun p => ∀ i : Fin 3,
        (P p.1 (achoice I w p.1) i).eval (oneHotVec ((transform C).hiddenBits p.2)) =
          ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits p.2))) := by
    intro p hp
    obtain ⟨hpr, hpx⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hpx⟩, ?_⟩
    rw [hS_def, Finset.mem_filter] at hpr
    exact hpr.2 p.2 hpx
  have hcard : S.card * col.card ≤ (((Finset.univ : Finset (Fin Rr)) ×ˢ col).filter
      (fun p => ∀ i : Fin 3,
        (P p.1 (achoice I w p.1) i).eval (oneHotVec ((transform C).hiddenBits p.2)) =
          ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits p.2)))).card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card hsub
  have hRrpos : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hcolpos : (0 : ℝ) < (col.card : ℝ) := by
    rw [hcol_def]
    exact_mod_cast (column_nonempty I (extendSpec w)).card_pos
  rw [le_div_iff₀ (mul_pos hRrpos hcolpos)]
  have hb2 : ((1 : ℝ) - errProb n) * (Rr : ℝ) ≤ (S.card : ℝ) := by
    rw [le_div_iff₀ hRrpos] at hSbound
    exact hSbound
  calc ((1 : ℝ) - errProb n) * ((Rr : ℝ) * (col.card : ℝ))
      = (((1 : ℝ) - errProb n) * (Rr : ℝ)) * (col.card : ℝ) := by ring
    _ ≤ (S.card : ℝ) * (col.card : ℝ) :=
        mul_le_mul_of_nonneg_right hb2 (le_of_lt hcolpos)
    _ = ((S.card * col.card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((((Finset.univ : Finset (Fin Rr)) ×ˢ col).filter
        (fun p => ∀ i : Fin 3,
          (P p.1 (achoice I w p.1) i).eval (oneHotVec ((transform C).hiddenBits p.2)) =
            ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits p.2)))).card : ℝ) := by
        exact_mod_cast hcard

/-! ## Stage 61 (mint_22): Thm 4.5 partition-selection residue

`MissingLemma_Thm45PartitionSelection` (mint_21 Stage 59 def). PARTIAL DISCHARGE:
`thm45_smallGate` — when `2h ≤ boundBSeq ε n` every column is good, so the
bad-spec fraction is `0` for every partition. REDUCTION DISCHARGED:
`thm45_of_avgCoverage` — the target follows by Markov from the AVERAGE
non-constant-gate count `≤ boundBSeq · o(1)` (named
`MissingLemma_Thm45AvgCoverage`), because `badSpecs·(B+1) ≤ Σ_w nonConstCount`
(`badSpecs_mul_le_sum_nonConstCount`). The average bound is the paper's
random-restriction content; the sensitivity-averaging route
(`exists_good_partition`) gives only `k·2^{2k}·S/(B+1)` which DIVERGES (numeric
check `mint22_numeric_check.py`), so it cannot close it. -/

theorem badSpecs_mul_le_sum_nonConstCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) :
    (badSpecs C I B).card * (B + 1) ≤
      ∑ w : Spec I, nonConstCount C I (extendSpec w) := by
  have h1 : (badSpecs C I B).card * (B + 1) =
      ∑ w ∈ Finset.univ.filter (fun w : Spec I => ¬ GoodSpec C I B w), (B + 1) := by
    unfold badSpecs
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [h1]
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Nat.zero_le _))
  intro w hw
  rw [Finset.mem_filter] at hw
  have h2 : ¬ nonConstCount C I (extendSpec w) ≤ B := hw.2
  omega

theorem thm45_smallGate {ε : ℝ} {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (hB : 2 * h ≤ boundBSeq ε n) :
    ((badSpecs C I (boundBSeq ε n)).card : ℝ) *
        (2 : ℝ) ^ (I.card) / (2 : ℝ) ^ n ≤ 0 := by
  rw [badSpecs_eq_empty_of_two_h_le C I hB]
  simp

theorem partKSeq_le_self {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : Nat) :
    partKSeq ε n ≤ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [partKSeq, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < ε / 10))]
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : ((partKSeq ε n : ℕ) : ℝ) ≤ (n : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      calc (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hle

/-- NAMED (the paper's Thm 4.5 core; NOT proved, no instance claimed): the AVERAGE
number of non-constant gates over a good partition's columns is `boundBSeq · o(1)`
— the random-restriction content. Markov then gives the bad-spec fraction. -/
def MissingLemma_Thm45AvgCoverage (ε : ℝ) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errAvg : Nat → ℝ),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errAvg atTop (nhds 0) ∧
    (∀ n, 0 ≤ errAvg n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      (∑ w : Spec (part C),
          (nonConstCount C (part C) (extendSpec w) : ℝ)) /
          (2 : ℝ) ^ (n - (part C).card) ≤
        (boundBSeq ε n : ℝ) * errAvg n

/-- DISCHARGED (REDUCTION): the average-coverage core implies the paper's
Thm 4.5 partition selection (Markov on `badSpecs_mul_le_sum_nonConstCount`). -/
theorem thm45_of_avgCoverage {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_Thm45AvgCoverage ε) :
    MissingLemma_Thm45PartitionSelection ε := by
  obtain ⟨part, errAvg, hcard, herr, hnonneg, havg⟩ := h
  refine ⟨part, errAvg, hcard, herr, hnonneg, ?_⟩
  intro n h C hC
  have hmark := badSpecs_mul_le_sum_nonConstCount C (part C) (boundBSeq ε n)
  have hk : (part C).card ≤ n := (hcard C).trans_le (partKSeq_le_self hε0 hε1 n)
  have havg' := havg C hC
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

/-! ## Stage 62 (mint_24): MODELLING GAP 1 — bounded-weight hypothesis for the
random-restriction average-coverage bound

The paper's Thm 4.5 coverage route is a per-gate Erdős–Littlewood–Offord /
Sperner bound `k·W_I·2^{n-k}/√(m0+1)`; it NEEDS the gate weights bounded. The
repo's `ThrGate` carries UNBOUNDED `Int` weights (`w : Fin n → Int`,
`FrontierB3bShadow`), so mint_22's `MissingLemma_Thm45AvgCoverage` — stated with
NO weight hypothesis — is strictly stronger than the paper's statement and its
constant `W_I` is unbound (`exists_large_weight_wsizeOf1`: a budget-`S` gate may
carry weight `2^{S-2}`). This is modelling gap 1. FIX: a named circuit-level
bounded-weight hypothesis `BoundedWeightCircuit` (reusing the in-repo
`BoundedWeight W0 g := ∀ j, (g.w j).natAbs ≤ W0`) and the paper-faithful
coverage / partition statements that carry it. Both are now EXPRESSIBLE; neither
is proved. The reduce-loop is CAPPED here: the two engines are stated as
well-formed named fields, not reduced further. -/

/-- MODELLING GAP 1 FIX (named field). Circuit-level bounded-weight hypothesis:
every hidden gate of both XOR sides has weights bounded in absolute value by
`W`. The repo's `ThrGate` is unbounded; the paper's random-restriction coverage
bound is expressible ONLY under this hypothesis. -/
def BoundedWeightCircuit {n h : Nat} (C : XorThrThr2 n h) (W : Nat) : Prop :=
  (∀ j, BoundedWeight W (C.left.hidden j)) ∧
    (∀ j, BoundedWeight W (C.right.hidden j))

/-- NAMED (paper-faithful Thm 4.5 core, NOW EXPRESSIBLE via the bounded-weight
field; NOT proved, no instance claimed). The average number of non-constant
gates over a good partition's columns is `boundBSeq · o(1)`, UNDER
`BoundedWeightCircuit C (W n)`. mint_22's `MissingLemma_Thm45AvgCoverage` is the
unbounded-weight (stronger, non-paper) statement; this is the paper's. -/
def MissingLemma_Thm45AvgCoverageBounded (ε : ℝ) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errAvg : Nat → ℝ) (W : Nat → Nat),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errAvg atTop (nhds 0) ∧
    (∀ n, 0 ≤ errAvg n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      BoundedWeightCircuit C (W n) →
      (∑ w : Spec (part C),
          (nonConstCount C (part C) (extendSpec w) : ℝ)) /
          (2 : ℝ) ^ (n - (part C).card) ≤
        (boundBSeq ε n : ℝ) * errAvg n

/-- NAMED (paper-faithful Thm 4.5 partition selection under bounded weights; NOT
proved, no instance claimed). Same as `MissingLemma_Thm45PartitionSelection` but
restricted to the bounded-weight subclass; this is the statement the paper's
random-restriction argument actually yields. -/
def MissingLemma_Thm45PartitionSelectionBounded (ε : ℝ) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errBad : Nat → ℝ) (W : Nat → Nat),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errBad atTop (nhds 0) ∧
    (∀ n, 0 ≤ errBad n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      BoundedWeightCircuit C (W n) →
      ((badSpecs C (part C) (boundBSeq ε n)).card : ℝ) *
          (2 : ℝ) ^ ((part C).card) / (2 : ℝ) ^ n ≤ errBad n

/-- DISCHARGED (REDUCTION, bounded-weight form): the average-coverage core
implies the paper's Thm 4.5 partition selection on the bounded-weight subclass
(Markov on `badSpecs_mul_le_sum_nonConstCount`; the `W` field passes through). -/
theorem thm45_of_avgCoverageBounded {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_Thm45AvgCoverageBounded ε) :
    MissingLemma_Thm45PartitionSelectionBounded ε := by
  obtain ⟨part, errAvg, W, hcard, herr, hnonneg, havg⟩ := h
  refine ⟨part, errAvg, W, hcard, herr, hnonneg, ?_⟩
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

/-- DISCHARGED: the unbounded-weight statement (mint_22
`MissingLemma_Thm45AvgCoverage`) implies the bounded-weight one (drop the
hypothesis); so the bounded form is the faithful, weaker, paper statement. -/
theorem thm45AvgCoverageBounded_of_unbounded {ε : ℝ}
    (h : MissingLemma_Thm45AvgCoverage ε) :
    MissingLemma_Thm45AvgCoverageBounded ε := by
  obtain ⟨part, errAvg, hcard, herr, hnonneg, havg⟩ := h
  exact ⟨part, errAvg, fun _ => 0, hcard, herr, hnonneg,
    fun {n h} C hC _hW => havg C hC⟩

/-! ## Stage 63 (mint_24): MODELLING GAP 2 — spec-only choice typing, first-class

The paper's `a(z,r)` reads ONLY the column spec `z` and cannot read the free
coordinates. mint_22 already re-typed the paper-strength Thm 5.2 residue
(`MissingLemma_Thm52LowDegreeFamilySpecOnly`) so its `achoice` is
`(I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa`. Gap 2's fix makes that typing
a first-class named type (`SpecOnlyChoice`) so the spec-only engine is
manifestly well-formed and the paper's `a(z,r)` typing is expressible. -/

/-- MODELLING GAP 2 FIX (named type). A spec-only choice function — the paper's
`a(z,r)`: reads the partition `I`, the column spec `w : Spec I`, and the list
index `r`; the free coordinates inside `Column(I) z` are NOT in scope. -/
abbrev SpecOnlyChoice (n Rr Aa : Nat) : Type :=
  (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa

/-- WELL-FORMEDNESS (kernel-checked): a spec-only choice lands in `Fin Aa`; the
type `SpecOnlyChoice` is inhabited by construction and its result index is in
range — the paper's `a(z,r)` typing is expressible. -/
theorem specOnlyChoice_val_lt {n Rr Aa : Nat} (achoice : SpecOnlyChoice n Rr Aa)
    (I : Finset (Fin n)) (w : Spec I) (r : Fin Rr) :
    (achoice I w r).val < Aa :=
  (achoice I w r).isLt

/-- NAMED (the paper's engine, with the spec-only typing made explicit via the
named `SpecOnlyChoice`; NOT proved, no instance claimed). Definitionally equal
to mint_22's `MissingLemma_AlmanWilliamsLowDegList` (the abbrev unfolds to the
same `(I) → Spec I → Fin Rr → Fin Aa` binder). -/
def MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ (D Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : SpecOnlyChoice n Rr Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (w : Spec I),
          GoodColumn C I (extendSpec w) (boundBSeq ε n) →
          (1 : ℝ) - errProb n ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => ∀ x ∈ Column n I (extendSpec w), ∀ i : Fin 3,
                (P r (achoice I w r) i).eval
                    (oneHotVec ((transform C).hiddenBits x)) =
                  ((transform C).poly i).eval
                    (oneHotVec ((transform C).hiddenBits x)))).card : ℝ) /
              (Rr : ℝ)

/-- DISCHARGED (well-formedness): the named spec-only engine is DEFINITIONALLY
equal to mint_22's `MissingLemma_AlmanWilliamsLowDegList` — the `SpecOnlyChoice`
abbrev unfolds to the paper's `(I) → Spec I → Fin Rr → Fin Aa` typing, so the
spec-only statement was already well-formed and is now first-class. -/
theorem almanWilliamsSpecOnly_iff (ε : ℝ) :
    MissingLemma_AlmanWilliamsLowDegList ε ↔
      MissingLemma_AlmanWilliamsLowDegListSpecOnly ε :=
  Iff.rfl

#print axioms column_congr
#print axioms column_card_le
#print axioms goodColumn_congr
#print axioms columnAcceptProb_nonneg
#print axioms columnAcceptProb_le_one
#print axioms estimateColumn_exact
#print axioms claim611_conditional
#print axioms capp12OfMint
#print axioms monomialOf_injective
#print axioms prod_monomialOf_oneHot
#print axioms eval_indicatorPoly_oneHot
#print axioms degreeBound_indicatorPoly
#print axioms eval_transform
#print axioms acceptCount_transform
#print axioms transform_degreeBound
#print axioms column_card_eq
#print axioms spec_card_proved
#print axioms spec_sum_identity_proved
#print axioms claim611Hyp_proved
#print axioms capp12OfMintHyp_only
#print axioms goodColumn_empty
#print axioms bad_bound_degenerate
#print axioms exists_not_goodColumn_of_mem
#print axioms sizeOf_transform
#print axioms goodColumn_of_two_h_le
#print axioms sizeGate_dichotomy
#print axioms bad_bound_gated
#print axioms transformOpCount_le
#print axioms fastColumnEstimate_eq
#print axioms exponent_saving_of_fast
#print axioms capp12_of_fast
#print axioms exists_pivotal_pair_of_nonconst
#print axioms sum_badFull_mul_le
#print axioms exists_good_partition
#print axioms sensTotal_le
#print axioms naive_total_opCount
#print axioms sharedOpCount_eq_naive
#print axioms transformOpCount_le_of_deg_count
#print axioms gateBadSpecs_le
#print axioms exists_good_partition_fiber
#print axioms exists_good_partition_eo
#print axioms FmaxSpec_eq_FmaxSpecAbs
#print axioms fiberAbs_card_le
#print axioms absWeightIn_mul_FmaxSpec_le
#print axioms exists_good_partition_eoOf
#print axioms heo_of_boundedWeight
#print axioms exists_good_partition_eoOf_of_gates
#print axioms exists_large_weight_wsizeOf1
#print axioms natAbs_lt_two_pow_wsizeOf_left
#print axioms capp12_gated_of_eoOf_mint08
#print axioms sq_seq_tendsto_zero_paper
#print axioms tendsto_errBadFiber_paper
#print axioms collectiveOpCount_saving_shape
#print axioms capp12_gated_of_eoOf_mint09
#print axioms suppOutsideCount_ge_of_support_ge
#print axioms card_bad_support_le
#print axioms exists_partition_support_ge
#print axioms hsupp_of_support_ge
#print axioms exists_J_hsupp_of_packaged
#print axioms card_bad_support_le_moment
#print axioms exists_partition_support_ge_hyper
#print axioms exists_J_hsupp_of_hyperpack
#print axioms choiceFamily_eval
#print axioms choiceFamily_degree_of_width
#print axioms eventually_two_mul_le_floor_rpow
#print axioms exists_choice_family
#print axioms choiceFamily_totalCost_le
#print axioms capp12_gated_of_mintHypF
#print axioms eventually_hpackHyper_paper
#print axioms eval_restrictPoly
#print axioms choiceFamily2_degree_of_width
#print axioms choiceFamily2_eval
#print axioms exists_choice_family2_of_boundedWidth
#print axioms eventually_choice_family2_degree_floor
#print axioms enumSearchCost_le
#print axioms greedySearchCost_le
#print axioms eventually_suppMin_add_two_mul_partK_le
#print axioms eventually_exists_gate_margin
#print axioms eventually_hpackHyper_paper2
#print axioms capp12_gated_of_mintHypF2
#print axioms exists_completion_potential_le
#print axioms exists_good_partition_greedy
#print axioms degreeBound_restrictPoly_le
#print axioms choiceFamily3_degree
#print axioms eventually_choice_family3_degree
#print axioms exists_partition_support_ge_hyper_large
#print axioms badSpecs_fraction_split
#print axioms greedyStepCost_le
#print axioms greedyCrude_eq_mul_runtimeRel
#print axioms badSpecs_fraction_avg_sqrt2
#print axioms tendsto_majorant_paper2
#print axioms mintHypF3_fraction_tendsto_paper
#print axioms completionsCount_insert_card_eq_one_final
#print axioms finalStepCost_le_final
#print axioms colorFamilyC_good_count
#print axioms choiceFamily3_correct_of_live
#print axioms choiceFamily3_good_count
#print axioms eventually_hpackHyper_large
#print axioms capp12_gated_of_mintHypF3
#print axioms greedy_total_runtime_rel2
#print axioms choiceFamily3_joint_correct_fraction
#print axioms mintHypF3_fraction_tendsto_conditional
#print axioms not_tendsto_smallTerm_bound_paper
#print axioms completionsCount_insert_card_eq_one_final
#print axioms finalStepCost_le_final
#print axioms liveColorC_card_le
#print axioms colorFamily_degreeC
#print axioms colorFamilyC_good_count
#print axioms choiceFamily3_joint_count_le_of_code_ge
#print axioms absWeightIn_le_inter
#print axioms absWeightIn_mul_FmaxSpec_le_inter
#print axioms sum_absWeightIn_mul_FmaxSpec_mul_le
#print axioms badSpecs_fraction_small_avg
#print axioms spec_univ_card_le
#print axioms sum_fiberUpdateCost_le
#print axioms choiceFamily3_good_count_eq_zero
#print axioms choiceFamily3_correct_fraction
#print axioms sq_tendsto_zero_of_relations
#print axioms paper_num_bound
#print axioms paper_den_bound
#print axioms tendsto_errBadFiber_of_mintHypD_paper
#print axioms not_tendsto_sq_partK_le_sample
#print axioms collectiveEstimate_eq
#print axioms collectiveEstimate_accurate
#print axioms collectiveTotalCost_le
#print axioms no_saving_of_choice_exponent_ge
#print axioms centralBinom_sq_mul_le
#print axioms choose_sq_mul_succ_le
#print axioms fiberAbs_sq_mul_le
#print axioms avgEstimate_accurate
#print axioms mintHypD_of_averaging
#print axioms gated_accuracy_of_fastD
#print axioms capp12_gated_of_fastD
#print axioms sens_bound_trivial_at
#print axioms errBadOfAveraging_eq
#print axioms errBadOfAveraging_trivial_ge_one
#print axioms not_tendsto_errBadOfAveraging_trivial
#print axioms even_choose_two_pow
#print axioms card_pattern_even
#print axioms maj_count_odd
#print axioms maj_degree_lower
#print axioms symbolicOpCount_le
#print axioms symbolicOpCount_le_of_mons
#print axioms centralBinom_sq_mul_le
#print axioms choose_sq_mul_succ_le
#print axioms fiberAbs_sq_mul_le
#print axioms transform_v2_of_boundedWidth
#print axioms transformOpCount_of_boundedWidth
#print axioms capp12_gated_of_boundedWidth
#print axioms tendsto_errBadFiber_of_sq
#print axioms badSpecs_fraction_le_errBadFiber
#print axioms mons_card_le_of_boundedWidth
#print axioms symbolicOpCount_sub_le_of_boundedWidth

#print axioms greedyStepCost_scaled_le
#print axioms not_uniform_perStep_finalSpec
#print axioms bit_add_two_pow
#print axioms bit_mod_two_pow
#print axioms card_filter_bit_cover
#print axioms color_joint_card_eq_sum
#print axioms goodColumn_count_eq
#print axioms color_joint_card_eq_sum_all
#print axioms color_joint_fraction
#print axioms oneHotVec_ne_zero_iff
#print axioms oneHotSupport_mem_iff
#print axioms oneHotSupport_eq_image
#print axioms oneHotSupport_card_le_two_h
#print axioms blockSupport_card_le_two_h
#print axioms oneHotSupport_nonempty
#print axioms blockSupport_image_nonempty
#print axioms blockSupport_le_Nb
#print axioms color_joint_fraction_of_hNb
#print axioms color_joint_good_fraction_le_half
#print axioms thm52_exact_family_correct_fraction
#print axioms sens_bound_field_trivial
#print axioms errBadOfAveraging_ge_one_of_two_pow_le
#print axioms not_tendsto_errBadOfAveraging_two_pow
#print axioms dictatorGate_eval
#print axioms sensCount_dicator_ge
#print axioms sensTotal_dicCircuit_ge
#print axioms sensBound_ge_two_pow_of_field
#print axioms thm52_lowDegreeFamily_discharged
#print axioms not_missingLemma_SensitivityPaper
#print axioms thm52_lowDegreeFamilySpec_discharged
#print axioms thm52SpecOnly_of_almanWilliams
#print axioms badSpecs_mul_le_sum_nonConstCount
#print axioms thm45_smallGate
#print axioms partKSeq_le_self
#print axioms thm45_of_avgCoverage
#print axioms thm45_of_avgCoverageBounded
#print axioms thm45AvgCoverageBounded_of_unbounded
#print axioms specOnlyChoice_val_lt
#print axioms almanWilliamsSpecOnly_iff

/-! ## Stage 64 (mint_23): mint_22's Alman-Williams engine REFUTED

mint_22 REDUCED the paper-strength Thm 5.2 to `MissingLemma_AlmanWilliamsLowDegList`
(spec-only `achoice`). mint_24 (643ad8e9) re-typed that engine as
`MissingLemma_AlmanWilliamsLowDegListSpecOnly` and PROVED `almanWilliamsSpecOnly_iff`
(definitional equality). This stage shows the engine is FALSE, so BOTH named fields
are uninhabited for `0 < ε < 1`, and the paper-strength reduction
`thm52SpecOnly_of_almanWilliams` is vacuous.

Reason: the engine's target is `(transform C).poly i` = `indicatorPoly (outPredL C)`,
the circuit's THRESHOLD OUTPUT, whose value on a good column is an arbitrary function
of the (≤ B) non-constant gates. The refuter is the AND circuit (`n` coordinate gates
per side, output AND of all `n`); on the full column its target bit `0` is the AND of
`n` one-hot variables, of exact degree `n` (`andTarget_eval`, `outPredL_andCircuit`).
A degree-`D` monomial-list gate with `D ≤ n^{1-ε/6} < n` cannot match it on the whole
column: `poly_sum_zero` shows the full-cube sum of a low-degree monomial vanishes
(`mono_sum_zero`, the `x ↦ update x j0 (!x j0)` involution with `Finset.sum_ninvolution`),
while the AND target sums to `1` (`andTarget_sum`). So the r-filter is empty
(`filter_false_of_mem`), the fraction is `0`, and `1 - errProb n ≤ 0` forces
`errProb n ≥ 1` eventually — contradicting `errProb → 0`.

The paper's ACTUAL engine is the Alman-Williams 2015 low-degree list approximation of
`1hotSUM` itself (slides: "1hotSUM of m bits can be approximated by degree-Õ(√m)
polynomials over F₂", pointwise, list size `n^{10 log n}`), NOT of the transform's
threshold output. That engine is re-named `MissingLemma_AlmanWilliams1hotSUM` (NAMED,
not proved). -/

section AlmanWilliams

def dup {n : Nat} (x : Fin n → Bool) : Fin n ⊕ Fin n → Bool := Sum.elim x x

@[simp] theorem dup_inl {n : Nat} (x : Fin n → Bool) (j : Fin n) :
    dup x (Sum.inl j) = x j := rfl

@[simp] theorem dup_inr {n : Nat} (x : Fin n → Bool) (j : Fin n) :
    dup x (Sum.inr j) = x j := rfl

def coordOf {n : Nat} (p : (Fin n ⊕ Fin n) × Fin 2) : Fin n := p.1.elim id id

theorem dup_apply_coordOf {n : Nat} (x : Fin n → Bool)
    (p : (Fin n ⊕ Fin n) × Fin 2) : dup x p.1 = x (coordOf p) := by
  rcases p with ⟨k, c⟩
  rcases k with j | j <;> rfl

theorem oneHotVec_dup_congr {n : Nat} {x y : Fin n → Bool}
    (p : (Fin n ⊕ Fin n) × Fin 2) (h : x (coordOf p) = y (coordOf p)) :
    oneHotVec (dup x) p = oneHotVec (dup y) p := by
  unfold oneHotVec
  rw [dup_apply_coordOf, dup_apply_coordOf, h]

theorem update_coordOf_eq {n : Nat} (j0 : Fin n) (x : Fin n → Bool)
    (p : (Fin n ⊕ Fin n) × Fin 2) (hp : coordOf p ≠ j0) :
    (Function.update x j0 (!x j0)) (coordOf p) = x (coordOf p) := by
  rw [Function.update_apply, if_neg hp]

theorem prod_flip_invariant {n : Nat} (s : Finset ((Fin n ⊕ Fin n) × Fin 2))
    (j0 : Fin n) (hj0 : ∀ p ∈ s, coordOf p ≠ j0) (x : Fin n → Bool) :
    (∏ p ∈ s, oneHotVec (dup (Function.update x j0 (!x j0))) p) =
      (∏ p ∈ s, oneHotVec (dup x) p) := by
  apply Finset.prod_congr rfl
  intro p hp
  exact oneHotVec_dup_congr p (update_coordOf_eq j0 x p (hj0 p hp))

theorem flip_ne {n : Nat} (j0 : Fin n) (x : Fin n → Bool) :
    Function.update x j0 (!x j0) ≠ x := by
  intro h
  have := congrFun h j0
  rw [Function.update_apply, if_pos rfl] at this
  revert this; cases x j0 <;> simp

theorem flip_involutive {n : Nat} (j0 : Fin n) (x : Fin n → Bool) :
    Function.update (Function.update x j0 (!x j0)) j0
      (!(Function.update x j0 (!x j0)) j0) = x := by
  funext i
  by_cases hi : i = j0
  · subst hi
    rw [Function.update_apply, if_pos rfl, Function.update_apply, if_pos rfl]
    cases x i <;> rfl
  · rw [Function.update_apply, if_neg hi, Function.update_apply, if_neg hi]

/-- DISCHARGED: for a monomial `s` of fewer than `n` one-hot variables, the
full-cube sum `∑_x ∏_{p∈s} oneHotVec (dup x) p` vanishes — some coordinate `j0`
is absent from `s`, and the involution `x ↦ update x j0 (!x j0)` fixes the summand
while moving every point (`Finset.sum_ninvolution`). -/
theorem mono_sum_zero {n : Nat} (s : Finset ((Fin n ⊕ Fin n) × Fin 2))
    (hs : s.card < n) :
    (∑ x : Fin n → Bool, ∏ p ∈ s, oneHotVec (dup x) p) = 0 := by
  have hcard : (s.image coordOf).card ≤ s.card := Finset.card_image_le
  have hne : s.image coordOf ≠ (Finset.univ : Finset (Fin n)) := by
    intro h
    have : (s.image coordOf).card = n := by
      rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  have hstrict : s.image coordOf ⊂ (Finset.univ : Finset (Fin n)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
  obtain ⟨j0, _, hj0mem⟩ := Finset.exists_of_ssubset hstrict
  have hj0 : ∀ p ∈ s, coordOf p ≠ j0 := by
    intro p hp h
    exact hj0mem (h ▸ Finset.mem_image_of_mem coordOf hp)
  refine Finset.sum_ninvolution (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun x => ∏ p ∈ s, oneHotVec (dup x) p)
    (g := fun x => Function.update x j0 (!x j0)) ?_ ?_ ?_ ?_
  · intro a
    rw [prod_flip_invariant s j0 hj0 a]
    exact CharTwo.add_self_eq_zero _
  · intro a _ hga
    exact flip_ne j0 a hga
  · intro a
    exact Finset.mem_univ _
  · intro a
    exact flip_involutive j0 a

/-- DISCHARGED: any monomial-list gate of degree `< n` sums to `0` over the full
cube of `dup`-one-hot inputs. -/
theorem poly_sum_zero {n : Nat} (G : PolyF2Gate ((Fin n ⊕ Fin n) × Fin 2))
    {D : Nat} (hdeg : G.DegreeBound D) (hD : D < n) :
    (∑ x : Fin n → Bool, G.eval (oneHotVec (dup x))) = 0 := by
  unfold PolyF2Gate.eval
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun s hs =>
    mono_sum_zero s ((hdeg s hs).trans_lt hD))

def andCoordGate {n : Nat} (j : Fin n) : ThrGate n :=
  ⟨fun i => if i = j then 1 else 0, 1⟩

/-- The refuter circuit: `n` coordinate gates per side, output AND of all `n`
(weights `1`, threshold `n`). -/
def andCircuit (n : Nat) : XorThrThr2 n n where
  left := ⟨fun j => andCoordGate j, fun _ => 1, (n : Int)⟩
  right := ⟨fun j => andCoordGate j, fun _ => 1, (n : Int)⟩

theorem coordGate_eval {n : Nat} (j : Fin n) (x : Fin n → Bool) :
    (andCoordGate j).eval x = x j := by
  unfold andCoordGate ThrGate.eval
  have hsum : (∑ i : Fin n,
      (if i = j then (1 : Int) else 0) * (if x i then (1 : Int) else 0))
      = (if x j then (1 : Int) else 0) := by
    simp only [ite_mul, zero_mul, one_mul]
    rw [Finset.sum_ite_eq']
    simp
  rw [hsum]
  cases x j <;> simp

theorem hiddenBits_andCircuit {n : Nat} (x : Fin n → Bool) :
    (transform (andCircuit n)).hiddenBits x = dup x := by
  funext k
  rcases k with j | j <;>
    simp [TransformedCircuit.hiddenBits, transform, andCircuit, coordGate_eval]

theorem sum_ite_eq_card_int {n : Nat} (x : Fin n → Bool) :
    (∑ j : Fin n, (if x j then (1 : Int) else 0)) =
      ((Finset.univ.filter (fun j => x j)).card : Int) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : x j <;> simp [h]

theorem le_sum_ite_iff {n : Nat} (x : Fin n → Bool) :
    ((n : Int) ≤ ∑ j : Fin n, (if x j then (1 : Int) else 0)) ↔
      ∀ j, x j = true := by
  rw [sum_ite_eq_card_int]
  have hle : (Finset.univ.filter (fun j => x j)).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
        (p := fun j => x j))
  constructor
  · intro h
    have h2 : (Finset.univ.filter (fun j => x j)).card = n := by
      have hle' : ((Finset.univ.filter (fun j => x j)).card : Int) ≤ (n : Int) := by
        exact_mod_cast hle
      omega
    have huniv : Finset.univ.filter (fun j => x j) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [h2, Finset.card_univ, Fintype.card_fin])
    intro j
    have := Finset.eq_univ_iff_forall.mp huniv j
    simpa using this
  · intro h
    have huniv : Finset.univ.filter (fun j => x j) = Finset.univ := by
      ext j; simp [h j]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

theorem outPredL_andCircuit {n : Nat} (x : Fin n → Bool) :
    outPredL (andCircuit n) (dup x) ↔ ∀ j, x j = true := by
  unfold outPredL andCircuit
  simp only [dup_inl, one_mul]
  exact le_sum_ite_iff x

theorem andTarget_eval {n : Nat} (x : Fin n → Bool) :
    ((transform (andCircuit n)).poly 0).eval (oneHotVec (dup x)) =
      (if (∀ j, x j = true) then (1 : ZMod 2) else 0) := by
  have hp : (transform (andCircuit n)).poly 0 = indicatorPoly (outPredL (andCircuit n)) := by
    simp [transform]
  rw [hp, eval_indicatorPoly_oneHot]
  by_cases h : ∀ j, x j = true
  · rw [if_pos ((outPredL_andCircuit x).mpr h), if_pos h]
  · rw [if_neg (fun hp' => h ((outPredL_andCircuit x).mp hp')), if_neg h]

theorem andTarget_sum {n : Nat} :
    (∑ x : Fin n → Bool, (if (∀ j, x j = true) then (1 : ZMod 2) else 0)) = 1 := by
  rw [sum_ite_eq_card_cast]
  have hsingle : (Finset.univ.filter (fun x : Fin n → Bool => ∀ j, x j = true))
      = {(fun _ => true : Fin n → Bool)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext j; exact h j
    · intro h; rw [h]; intro j; rfl
  rw [hsingle, Finset.card_singleton, Nat.cast_one]

theorem eventually_two_mul_self_le_boundBSeq {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    ∀ᶠ (n : Nat) in atTop, 2 * n ≤ boundBSeq ε n := by
  have hexp : (0 : ℝ) < 1 - ε / 2 := by linarith
  have hge := ((tendsto_rpow_atTop hexp).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hge, eventually_ge_atTop 1] with n hn2 hn1
  unfold boundBSeq
  apply Nat.le_floor
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hgoal : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) := by
    rw [show (2 - ε / 2) = 1 + (1 - ε / 2) by ring, Real.rpow_add hnR, Real.rpow_one]
    have h1 : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (1 - ε / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hn2 (le_of_lt hnR)
    calc (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (1 - ε / 2) * (n : ℝ) := h1
      _ = (n : ℝ) * (n : ℝ) ^ (1 - ε / 2) := by ring
  exact_mod_cast hgoal

theorem eventually_two_mul_add_two_le_sizeBoundSeq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, 2 * n + 2 ≤ sizeBoundSeq ε n := by
  have hexp : (0 : ℝ) < 3 / 2 - ε := by linarith
  have hge := ((tendsto_rpow_atTop hexp).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 : ℝ)
  filter_upwards [hge, eventually_ge_atTop 2] with n hn3 hn2
  unfold sizeBoundSeq
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hgoal : ((2 * n + 2 : Nat) : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) := by
    rw [show (5 / 2 - ε) = 1 + (3 / 2 - ε) by ring, Real.rpow_add hnR, Real.rpow_one]
    have hcast : ((2 * n + 2 : Nat) : ℝ) ≤ 3 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      push_cast
      linarith
    have h3n : (3 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hn3 (le_of_lt hnR)
    calc ((2 * n + 2 : Nat) : ℝ) ≤ 3 * (n : ℝ) := hcast
      _ ≤ (n : ℝ) ^ (3 / 2 - ε) * (n : ℝ) := h3n
      _ = (n : ℝ) * (n : ℝ) ^ (3 / 2 - ε) := by ring
  have hceil := Nat.ceil_le_ceil hgoal
  rwa [Nat.ceil_natCast] at hceil

theorem eventually_rpow_lt_self {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ (n : Nat) in atTop, (n : ℝ) ^ (1 - ε / 6) < (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  calc (n : ℝ) ^ (1 - ε / 6) < (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hnR (by linarith)
    _ = (n : ℝ) := Real.rpow_one _

/-- REFUTED (mint_23): mint_22's engine def `MissingLemma_AlmanWilliamsLowDegList`
is FALSE for `0 < ε < 1`. The AND circuit's target on the full column is an AND of
`n` one-hot variables (degree `n`); no degree-`≤ n^{1-ε/6} < n` monomial-list gate
matches it on the whole column, so the r-fraction is `0` and `errProb n ≥ 1`
eventually. Hence `thm52SpecOnly_of_almanWilliams` is vacuous, and the paper's true
engine (the Alman-Williams 1hotSUM list approximation) is a NEW named residue. -/
theorem not_missingLemma_AlmanWilliamsLowDegList {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ MissingLemma_AlmanWilliamsLowDegList ε := by
  rintro ⟨errProb, herr, hev⟩
  have hev_lt1 : ∀ᶠ n in atTop, errProb n < 1 :=
    herr.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hev_ge1 : ∀ᶠ n in atTop, 1 ≤ errProb n := by
    filter_upwards [hev, eventually_two_mul_self_le_boundBSeq hε0 (by linarith),
      eventually_two_mul_add_two_le_sizeBoundSeq hε0 hε1,
      eventually_rpow_lt_self hε0] with n hn hB hS hD
    have hC : sizeOf (andCircuit n) ≤ sizeBoundSeq ε n := by
      simpa [sizeOf] using hS
    obtain ⟨D, Rr, Aa, hRr, P, achoice, hdeg, hDmax, hcol⟩ := hn (andCircuit n) hC
    let w0 : Spec (Finset.univ : Finset (Fin n)) := fun _ => false
    have hg : GoodColumn (andCircuit n) Finset.univ (extendSpec w0) (boundBSeq ε n) :=
      goodColumn_of_two_h_le (andCircuit n) Finset.univ (extendSpec w0) hB
    have hb := hcol Finset.univ w0 hg
    have hfilter : ((Finset.univ : Finset (Fin Rr)).filter
        (fun r => ∀ x ∈ Column n Finset.univ (extendSpec w0), ∀ i : Fin 3,
          (P r (achoice Finset.univ w0 r) i).eval
              (oneHotVec ((transform (andCircuit n)).hiddenBits x)) =
            ((transform (andCircuit n)).poly i).eval
              (oneHotVec ((transform (andCircuit n)).hiddenBits x)))) = ∅ := by
      apply Finset.filter_false_of_mem
      intro r _ hr
      have hDlt : D < n := by
        have hlt : (D : ℝ) < (n : ℝ) := lt_of_le_of_lt hDmax hD
        exact_mod_cast hlt
      have hsum0 := poly_sum_zero (P r (achoice Finset.univ w0 r) 0)
        (hdeg r (achoice Finset.univ w0 r) 0) hDlt
      have hall : ∀ x : Fin n → Bool,
          (P r (achoice Finset.univ w0 r) 0).eval (oneHotVec (dup x)) =
            (if (∀ j, x j = true) then (1 : ZMod 2) else 0) := by
        intro x
        have h1 := hr x (by simp [Column]) (0 : Fin 3)
        rw [hiddenBits_andCircuit] at h1
        exact h1.trans (andTarget_eval x)
      have hsum_eq : (∑ x : Fin n → Bool,
            (P r (achoice Finset.univ w0 r) 0).eval (oneHotVec (dup x)))
          = ∑ x : Fin n → Bool, (if (∀ j, x j = true) then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl (fun x _ => hall x)
      rw [hsum_eq, andTarget_sum] at hsum0
      exact zero_ne_one hsum0.symm
    rw [hfilter, Finset.card_empty, Nat.cast_zero, zero_div] at hb
    linarith
  obtain ⟨n, h1, h2⟩ := (hev_ge1.and hev_lt1).exists
  linarith

end AlmanWilliams

section RefuteSpecOnly

/-- REFUTED (mint_23): mint_24's `MissingLemma_AlmanWilliamsLowDegListSpecOnly` is
DEFINITIONALLY equal to mint_22's `MissingLemma_AlmanWilliamsLowDegList`
(`almanWilliamsSpecOnly_iff`), so it is FALSE for `0 < ε < 1` as well. mint_24's
"well-formed named field" is thus uninhabited, not merely open. -/
theorem not_missingLemma_AlmanWilliamsLowDegListSpecOnly {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ MissingLemma_AlmanWilliamsLowDegListSpecOnly ε :=
  fun h => not_missingLemma_AlmanWilliamsLowDegList hε0 hε1
    ((almanWilliamsSpecOnly_iff ε).mpr h)

/-- `1hotSUM` of `m` bits: the `m+1` bits of the integer sum `∑ x_i`. -/
noncomputable def oneHotSumBits (m : Nat) (x : Fin m → Bool) : Fin (m + 1) → ZMod 2 :=
  fun k => (((∑ i : Fin m, (if x i then 1 else 0)) / 2 ^ (k.val)) % 2 : Nat)

/-- NAMED (the paper's ACTUAL engine; NOT proved, no instance claimed). The
Alman-Williams 2015 pointwise LIST approximation of `1hotSUM` of `m` bits by
degree-`Õ(√m)` `F₂` polynomials, on every subcube: a list `{P_r}` of degree-
`≤ ⌈m^{1/2}⌉` gates such that, for each subcube spec, `≥ 1-errProb` of the list
indices `r` match `oneHotSumBits m` on the WHOLE subcube. This is CTW STOC2026
Lemma 5.1's engine (slides: "1hotSUM of m bits can be approximated by
degree-Õ(√m) polynomials over F₂", pointwise, list size `n^{10 log n}`), which
composes with the transform to give Thm 5.2 — and is DIFFERENT from mint_22's
`MissingLemma_AlmanWilliamsLowDegList` (whose target is the transform's THRESHOLD
OUTPUT, refuted above). -/
def MissingLemma_AlmanWilliams1hotSUM : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (D Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2)),
        (∀ r k, (P r k).DegreeBound D) ∧
        (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) ∧
        ∀ (I : Finset (Fin m)) (w : Spec I),
          (1 : ℝ) - errProb m ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => ∀ x ∈ Column m I (extendSpec w),
                (fun k => (P r k).eval (oneHotVec x)) = oneHotSumBits m x)).card : ℝ)
              / (Rr : ℝ)

#print axioms not_missingLemma_AlmanWilliamsLowDegList
#print axioms not_missingLemma_AlmanWilliamsLowDegListSpecOnly
#print axioms mono_sum_zero
#print axioms poly_sum_zero

end RefuteSpecOnly

end FrontierB3bMint
