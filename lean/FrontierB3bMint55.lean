/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_55.

  VERDICT (kernel-checked): REFUTED — Mint50's `RhoAverageField`
  (`Mint53.RhoAverageField_ineq`) is FALSE as stated, by an explicit
  1-hot weight family and a DIRECT SUM (no Jensen, no convex-rpow, no
  averaging inequality anywhere in this file).

  The counterfamily: for `n ≥ 2`, the 1-hot gate `w_0 = 1`, `w_j = 0`
  (`j ≠ 0`). For every singleton column `I = {j}`, `j ≠ 0`, the outside
  weight vector is exactly the 1-hot vector, so `σ_J = 1`, `L3_J = 1`
  and `ρ_J = L3_J / σ_J³ = 1` (Mint53's identity
  `ρ_J = L3_J·(σ_J²)^{-3/2}` evaluates to the same value). Hence, by
  the direct sum over the `n - 1` such columns (all other summands are
  nonnegative), `∑_{|I|=1} ρ_J ≥ n - 1`. But the claimed bound at
  `k = 1` is `Cρ·(1/√n)·n = Cρ·√n`, and `n - 1 > Cρ·√n` once
  `√n > Cρ + 2`. So no constant `Cρ` works for all `n`: the uncapped
  Stein-ratio average does NOT decay like `k/√n` in the `k < √n`
  regime. The `√n ≤ k` regime (Mint50 `rhoAverage_trivial_regime`,
  from `ρ_J ≤ 1`) is the only regime where the bound is true as
  stated.

  CORRECTED HYPOTHESIS (named field `PerColumnMomentRatioCap` below):
  a per-column moment-ratio cap `ρ_J ≤ M·(|I|/√n)`. Under it, the
  average bound follows by direct sum alone
  (`rhoAverageField_of_cap`, no Jensen). The cap is itself false
  unrestricted (`momentRatioCap_false`): the same 1-hot family has
  `ρ_J = 1 > M/√n` for `√n > M`. It is therefore a genuine extra
  assumption on the gate family (a Berry–Esseen decay assumption),
  not a theorem.

  No P=NP / P!=NP claim. No cslib-frontier imports. Imports: in-repo
  `FrontierB3bMint53` (hence Mint50/44/37/35) only.
-/
import FrontierB3bMint53

namespace FrontierB3bMint

namespace Mint55

open FrontierB3bShadow
open Finset

/-! ## 1. The 1-hot counterfamily -/

/-- The 1-hot gate on `Fin n`: weight `1` at index `0`, `0` elsewhere.
`hn : 0 < n` supplies the index `⟨0, hn⟩`. -/
def oneHotGate {n : Nat} (hn : 0 < n) : ThrGate n :=
  ⟨fun j => if j = ⟨0, hn⟩ then 1 else 0, 0⟩

/-- Per-column Stein ratio of the 1-hot gate at a singleton `I = {j}`,
`j ≠ 0`: exactly `1`. Direct evaluation: the outside sums are both
`1` (single contributing index `0`), so `σ_J = √1 = 1` and
`ρ_J = 1/1³ = 1`. -/
theorem rhoOutside_singleton_oneHot {n : Nat} (hn : 0 < n) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) :
    Mint37.rhoOutside (oneHotGate hn) {j} = 1 := by
  set z : Fin n := ⟨0, hn⟩ with hz
  have hz_mem : z ∈ Finset.univ \ {j} := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    exact fun h => hj h.symm
  have hsum2 : (∑ t ∈ Finset.univ \ {j}, ((oneHotGate hn).w t : ℝ) ^ 2) = 1 := by
    rw [Finset.sum_eq_single_of_mem z hz_mem
      (fun b _ hbz => by
        have hbz' : b ≠ ⟨0, hn⟩ := by rwa [hz] at hbz
        simp [oneHotGate, hbz'])]
    simp [oneHotGate, hz]
  have hl3 : Mint37.l3Outside (oneHotGate hn) {j} = 1 := by
    unfold Mint37.l3Outside
    rw [Finset.sum_eq_single_of_mem z hz_mem
      (fun b _ hbz => by
        have hbz' : b ≠ ⟨0, hn⟩ := by rwa [hz] at hbz
        simp [oneHotGate, hbz'])]
    simp [oneHotGate, hz]
  have hσ : Mint37.outsideL2 (oneHotGate hn) {j} = 1 := by
    rw [Mint37.outsideL2_eq, hsum2]
    exact Real.sqrt_one
  unfold Mint37.rhoOutside
  simp only [hσ]
  rw [hl3]
  norm_num

/-- DIRECT SUM lower bound for the counterfamily at `k = 1`: the
`n - 1` columns `{j}`, `j ≠ 0`, each contribute `ρ = 1`, and every
other summand is nonnegative (`Mint37.rhoOutside_nonneg`). So
`∑_{|I|=1} ρ_J ≥ n - 1` — by `Finset.sum_le_sum_of_subset_of_nonneg`
over the image of the `n - 1` singletons, no Jensen step. -/
theorem sum_rho_oneHot_ge {n : Nat} (hn : 0 < n) :
    (n : ℝ) - 1 ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside (oneHotGate hn) I := by
  set z : Fin n := ⟨0, hn⟩ with hz
  set S := (Finset.univ.erase z).image
    (fun j : Fin n => ({j} : Finset (Fin n))) with hS
  have hsub : S ⊆ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) := by
    intro I hI
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_singleton j⟩
  have hsumS : (∑ I ∈ S, Mint37.rhoOutside (oneHotGate hn) I) = (n : ℝ) - 1 := by
    have hinj : Function.Injective
        (fun j : Fin n => ({j} : Finset (Fin n))) := by
      intro a b hab
      simpa using hab
    rw [hS, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have hterm : ∀ j ∈ Finset.univ.erase z,
        Mint37.rhoOutside (oneHotGate hn) {j} = 1 := by
      intro j hj
      have hjz : j ≠ z := (Finset.mem_erase.mp hj).1
      exact rhoOutside_singleton_oneHot hn hjz
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn1 : 1 ≤ n := hn
    rw [Nat.cast_sub hn1]
    simp
  calc (n : ℝ) - 1
      = ∑ I ∈ S, Mint37.rhoOutside (oneHotGate hn) I := hsumS.symm
    _ ≤ ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          Mint37.rhoOutside (oneHotGate hn) I :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun I _ _ => Mint37.rhoOutside_nonneg (oneHotGate hn) I)

/-! ## 2. Refutation of the uncapped average field -/

/-- REFUTED: Mint50's `RhoAverageField` is false. Given any candidate
constant `Cρ`, choose `n` with `√n > Cρ + 2` (possible since
`(Cρ + 2)² < n` is attainable) and apply the bound at `k = 1` to the
1-hot gate: the direct-sum lower bound `n - 1` exceeds the claimed
`Cρ·(1/√n)·n = Cρ·√n`. -/
theorem rhoAverageField_false : ¬ Mint50.RhoAverageField := by
  rintro ⟨Cρ, hCρ, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((Cρ + 2) ^ 2)
  have hn4 : (4 : ℝ) ≤ (Cρ + 2) ^ 2 := by nlinarith [hCρ, sq_nonneg Cρ]
  have hn0 : 0 < n := by
    have h : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast h
  have hn1 : 1 ≤ n := hn0
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrt_gt : Cρ + 2 < Real.sqrt (n : ℝ) := by
    by_contra h
    push Not at h
    have hle : (Real.sqrt (n : ℝ)) ^ 2 ≤ (Cρ + 2) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤
          ((Cρ + 2) - Real.sqrt (n : ℝ)) * ((Cρ + 2) + Real.sqrt (n : ℝ)) :=
        mul_nonneg (by linarith)
          (add_nonneg (by linarith) (Real.sqrt_nonneg _))
      nlinarith [hnonneg]
    nlinarith [hn, hle, hsq]
  have hbound' := hbound (oneHotGate hn0) (k := 1) (by norm_num) hn1
  simp only [Nat.cast_one] at hbound'
  have hchoose : ((n.choose 1 : ℕ) : ℝ) = (n : ℝ) := by simp
  have hRHS : Cρ * ((1 : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose 1 : ℕ) : ℝ)
      = Cρ * Real.sqrt (n : ℝ) := by
    rw [hchoose]
    have hdiv : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
      rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt (by positivity)]
    calc Cρ * ((1 : ℝ) / Real.sqrt (n : ℝ)) * (n : ℝ)
        = Cρ * ((n : ℝ) / Real.sqrt (n : ℝ)) := by ring
      _ = Cρ * Real.sqrt (n : ℝ) := by rw [hdiv]
  rw [hRHS] at hbound'
  have hsum_ge := sum_rho_oneHot_ge hn0
  have hprod : Cρ * Real.sqrt (n : ℝ) <
      (Real.sqrt (n : ℝ) - 2) * Real.sqrt (n : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) hsqrt_pos
  nlinarith [hbound', hsum_ge, hprod, hsq, hsqrt_pos]

/-- The Mint53 corrected field name is the same uncapped statement, hence
likewise refuted. -/
theorem rhoAverageField_ineq_false : ¬ Mint53.RhoAverageField_ineq :=
  rhoAverageField_false

/-! ## 3. Corrected hypothesis: per-column moment-ratio cap -/

/-- CORRECTED NAMED FIELD (moment-ratio cap): every column's Stein
ratio decays like `|I|/√n`. This is a genuine assumption on the gate
family — it excludes the 1-hot counterfamily (see
`momentRatioCap_false`) and is NOT discharged here. Under it, the
average bound follows by direct sum alone. -/
def PerColumnMomentRatioCap (M : ℝ) : Prop :=
  ∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
    Mint37.rhoOutside g I ≤ M * ((I.card : ℝ) / Real.sqrt (n : ℝ))

/-- DISCHARGED modulo `PerColumnMomentRatioCap` (direct sum, no
Jensen): if every column satisfies the moment-ratio cap, then
`∑_{|I|=k} ρ_J ≤ M·(k/√n)·choose(n,k)` by `Finset.sum_le_card_nsmul`
— the average is at most `#columns` times the per-column cap, with
the same constant `M`. This is the only route that closes the Stein
average without convexity, and it needs the cap as an explicit
hypothesis. -/
theorem rhoAverageField_of_cap {M : ℝ} (hM : 0 ≤ M)
    (hcap : PerColumnMomentRatioCap M) : Mint50.RhoAverageField := by
  refine ⟨M, hM, ?_⟩
  intro n k g _ _
  have hterm : ∀ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      Mint37.rhoOutside g I ≤ M * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
    intro I hI
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have h := hcap g I
    rwa [hkI] at h
  have h1 := Finset.sum_le_card_nsmul
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))) _ _ hterm
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  refine h1.trans_eq ?_
  ring

/-- The cap is false unrestricted: for every `M ≥ 0`, the 1-hot family
at `n` with `√n > M + 1` has a column `{j}`, `j ≠ 0`, with
`ρ_J = 1 > M·(1/√n)`. So `PerColumnMomentRatioCap` cannot be proved
for all gate families — it must be carried as a hypothesis. -/
theorem momentRatioCap_false {M : ℝ} (hM : 0 ≤ M) :
    ¬ PerColumnMomentRatioCap M := by
  intro hcap
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) ^ 2)
  have hn0 : 0 < n := by
    have h : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast h
  have hn2 : 2 ≤ n := by
    have h1 : (1 : ℝ) ≤ (M + 1) ^ 2 := by nlinarith [hM, sq_nonneg M]
    have h : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 hn
    have h' : 1 < n := by exact_mod_cast h
    omega
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrt_gt : M + 1 < Real.sqrt (n : ℝ) := by
    by_contra h
    push Not at h
    have hle : (Real.sqrt (n : ℝ)) ^ 2 ≤ (M + 1) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤
          ((M + 1) - Real.sqrt (n : ℝ)) * ((M + 1) + Real.sqrt (n : ℝ)) :=
        mul_nonneg (by linarith)
          (add_nonneg (by linarith) (Real.sqrt_nonneg _))
      nlinarith [hnonneg]
    nlinarith [hn, hle, hsq]
  set j : Fin n := ⟨1, hn2⟩ with hj
  have hjz : j ≠ ⟨0, hn0⟩ := by
    intro h
    have : (1 : Nat) = 0 := congrArg Fin.val h
    exact one_ne_zero this
  have hcap' := hcap (oneHotGate hn0) {j}
  rw [rhoOutside_singleton_oneHot hn0 hjz, Finset.card_singleton] at hcap'
  simp only [Nat.cast_one] at hcap'
  have hlt : M * ((1 : ℝ) / Real.sqrt (n : ℝ)) < 1 := by
    have hMlt : M < Real.sqrt (n : ℝ) := by linarith
    have heq : M * ((1 : ℝ) / Real.sqrt (n : ℝ)) = M / Real.sqrt (n : ℝ) := by
      ring
    rw [heq, div_lt_one hsqrt_pos]
    exact hMlt
  linarith

/-- Verdict record for Mint55. -/
theorem mint55_verdict : True := by trivial

#print axioms oneHotGate
#print axioms rhoOutside_singleton_oneHot
#print axioms sum_rho_oneHot_ge
#print axioms rhoAverageField_false
#print axioms rhoAverageField_ineq_false
#print axioms rhoAverageField_of_cap
#print axioms momentRatioCap_false
#print axioms mint55_verdict

end Mint55

end FrontierB3bMint
