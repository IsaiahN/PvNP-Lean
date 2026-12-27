/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_58.

  TASK: bound the k-average DIRECTLY from the discharged L3 identity
  `ρ_J = L3_J·(σ_J²)^{-3/2}` (Mint50/53), avoiding Jensen entirely, or
  refute with an explicit maximizing weight family.

  VERDICT: REFUTED (uncapped) / PARTIAL with named moment-ratio cap.
  The uncapped average `∑ ρ ≤ C·(k/√n)·choose(n,k)` is FALSE: the 1-hot
  gate attains the per-column maximum `ρ_J = 1` (Mint50 `rhoOutside_le_one`)
  on `n-1` of the `n` singleton columns, so `∑_{k=1} ρ ≥ n-1` while the
  claim is `C·√n` — by DIRECT SUM of the L3 form (no Jensen, no convex-rpow).
  The sharp unconditional bound is `∑ ρ ≤ choose(n,k)` (per-column max 1).
  Under the moment-ratio cap `L3_J·(σ_J²)^{-3/2} ≤ M·(|I|/√n)` the average
  holds with constant exactly `M`, by direct sum alone. A support-size cap
  alone does NOT imply the moment-ratio cap (1-hot has outside support 1
  yet `ρ = 1`); the corrected hypothesis must cap the moment ratio itself.

  No cslib-frontier imports. Imports in-repo `FrontierB3bMint55` (hence
  Mint53/50/44/37/35) only. No P=NP / P!=NP claim.
-/
import FrontierB3bMint55

namespace FrontierB3bMint

namespace Mint58

open FrontierB3bShadow

/-! ## 1. Unconditional `ρ_J = L3_J·(σ_J²)^{-3/2}` identity -/

/-- DISCHARGED (unconditional L3 identity): Mint53's identity holds also at
`σ = 0` — there `ρ = 0` and `(0²)^{-3/2} = 0` (real rpow, exponent `≠ 0`),
so both sides are `0`. -/
theorem rhoOutside_eq_l3_mul_uncond {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Mint37.rhoOutside g I =
      Mint37.l3Outside g I * (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) := by
  by_cases hσ : Mint37.outsideL2 g I ≠ 0
  · exact Mint53.rhoOutside_eq_l3_mul g I hσ
  · have hσ0 : Mint37.outsideL2 g I = 0 := by simpa using hσ
    have h1 : Mint37.rhoOutside g I = 0 := by
      rw [Mint37.rhoOutside]
      simp [hσ0]
    have h2 : Mint37.l3Outside g I *
        (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) = 0 := by
      rw [hσ0]
      simp [Real.zero_rpow]
    rw [h1, h2]

/-- DISCHARGED (summed L3 identity, direct sum over the explicit finite
column family — the `k`-subset family `powersetCard k univ` is a `Finset`):
the `k`-average of `ρ` IS the sum of the L3 forms, termwise. -/
theorem sum_rho_eq_sum_l3form {n k : Nat} (g : ThrGate n) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      = ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          Mint37.l3Outside g I *
            (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) :=
  Finset.sum_congr rfl (fun I _ => rhoOutside_eq_l3_mul_uncond g I)

/-- DISCHARGED (sharp unconditional upper bound `F(n,k) = choose(n,k)`):
per-column `ρ_J ≤ 1` (`rhoOutside_le_one`) summed directly gives
`∑ ρ ≤ choose(n,k)` — the best possible bound of this shape (see §3:
1-hot attains `n-1` at `k=1`). -/
theorem sum_rho_le_choose {n k : Nat} (g : ThrGate n) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      ≤ ((n.choose k : ℕ) : ℝ) := by
  have h1 := Finset.sum_le_card_nsmul
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))) _ (1 : ℝ)
    (fun I _ => Mint50.rhoOutside_le_one g I)
  rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1

/-! ## 2. The 1-hot maximizing family (L3 form = 1 per column) -/

/-- The 1-hot gate on `Fin n`: weight `1` at index `0`, `0` elsewhere. -/
def oneHotGate58 {n : Nat} (hn : 0 < n) : ThrGate n :=
  ⟨fun j => if j = ⟨0, hn⟩ then 1 else 0, 0⟩

/-- At a singleton `I = {j}`, `j ≠ 0`: `L3_J = 1` (single contributing
index `0` outside `I`). -/
theorem l3Outside_singleton_oneHot {n : Nat} (hn : 0 < n) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) :
    Mint37.l3Outside (oneHotGate58 hn) {j} = 1 := by
  set z : Fin n := ⟨0, hn⟩ with hz
  have hz_mem : z ∈ Finset.univ \ {j} := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    exact fun h => hj h.symm
  unfold Mint37.l3Outside
  rw [Finset.sum_eq_single_of_mem z hz_mem
    (fun b _ hbz => by
      have hbz' : b ≠ ⟨0, hn⟩ := by rwa [hz] at hbz
      simp [oneHotGate58, hbz'])]
  simp [oneHotGate58, hz]

/-- At a singleton `I = {j}`, `j ≠ 0`: `σ_J = 1`. -/
theorem outsideL2_singleton_oneHot {n : Nat} (hn : 0 < n) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) :
    Mint37.outsideL2 (oneHotGate58 hn) {j} = 1 := by
  set z : Fin n := ⟨0, hn⟩ with hz
  have hz_mem : z ∈ Finset.univ \ {j} := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    exact fun h => hj h.symm
  have hsum2 : (∑ t ∈ Finset.univ \ {j},
      ((oneHotGate58 hn).w t : ℝ) ^ 2) = 1 := by
    rw [Finset.sum_eq_single_of_mem z hz_mem
      (fun b _ hbz => by
        have hbz' : b ≠ ⟨0, hn⟩ := by rwa [hz] at hbz
        simp [oneHotGate58, hbz'])]
    simp [oneHotGate58, hz]
  rw [Mint37.outsideL2_eq, hsum2]
  exact Real.sqrt_one

/-- At a singleton `I = {j}`, `j ≠ 0`: the L3 form is `1·(1²)^{-3/2} = 1`,
hence `ρ_J = 1` (the per-column maximum). -/
theorem l3form_singleton_oneHot {n : Nat} (hn : 0 < n) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) :
    Mint37.l3Outside (oneHotGate58 hn) {j} *
        (Mint37.outsideL2 (oneHotGate58 hn) {j} ^ 2) ^ (-3 / 2 : ℝ) = 1 := by
  rw [l3Outside_singleton_oneHot hn hj, outsideL2_singleton_oneHot hn hj]
  norm_num

/-- L3 form is nonnegative termwise (`L3 ≥ 0`, real rpow `≥ 0`). -/
theorem l3form_nonneg {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    0 ≤ Mint37.l3Outside g I *
      (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) := by
  apply mul_nonneg _ (Real.rpow_nonneg (sq_nonneg _) _)
  unfold Mint37.l3Outside
  exact Finset.sum_nonneg (fun j _ => by positivity)

/-- DIRECT SUM lower bound (L3 form): the `n-1` singleton columns `{j}`,
`j ≠ 0`, each contribute `1`, all other summands nonnegative, hence
`∑_{|I|=1} L3_J·(σ_J²)^{-3/2} ≥ n - 1` — over the explicit Finset of
`n-1` singletons, no Jensen. -/
theorem sum_l3form_oneHot_ge {n : Nat} (hn : 0 < n) :
    (n : ℝ) - 1 ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        Mint37.l3Outside (oneHotGate58 hn) I *
          (Mint37.outsideL2 (oneHotGate58 hn) I ^ 2) ^ (-3 / 2 : ℝ) := by
  set z : Fin n := ⟨0, hn⟩ with hz
  set S := (Finset.univ.erase z).image
    (fun j : Fin n => ({j} : Finset (Fin n))) with hS
  have hsub : S ⊆ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) := by
    intro I hI
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hI
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_singleton j⟩
  have hsumS : (∑ I ∈ S, Mint37.l3Outside (oneHotGate58 hn) I *
        (Mint37.outsideL2 (oneHotGate58 hn) I ^ 2) ^ (-3 / 2 : ℝ))
      = (n : ℝ) - 1 := by
    have hinj : Function.Injective
        (fun j : Fin n => ({j} : Finset (Fin n))) := by
      intro a b hab
      simpa using hab
    rw [hS, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have hterm : ∀ j ∈ Finset.univ.erase z,
        Mint37.l3Outside (oneHotGate58 hn) {j} *
          (Mint37.outsideL2 (oneHotGate58 hn) {j} ^ 2) ^ (-3 / 2 : ℝ) = 1 := by
      intro j hj
      have hjz : j ≠ z := (Finset.mem_erase.mp hj).1
      exact l3form_singleton_oneHot hn hjz
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn1 : 1 ≤ n := hn
    rw [Nat.cast_sub hn1]
    simp
  calc (n : ℝ) - 1
      = ∑ I ∈ S, Mint37.l3Outside (oneHotGate58 hn) I *
          (Mint37.outsideL2 (oneHotGate58 hn) I ^ 2) ^ (-3 / 2 : ℝ) := hsumS.symm
    _ ≤ ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          Mint37.l3Outside (oneHotGate58 hn) I *
            (Mint37.outsideL2 (oneHotGate58 hn) I ^ 2) ^ (-3 / 2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun I _ _ => l3form_nonneg (oneHotGate58 hn) I)

/-- Same bound for `ρ` itself, via the summed L3 identity (§1). -/
theorem sum_rho_oneHot_ge {n : Nat} (hn : 0 < n) :
    (n : ℝ) - 1 ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside (oneHotGate58 hn) I := by
  rw [sum_rho_eq_sum_l3form]
  exact sum_l3form_oneHot_ge hn

/-! ## 3. Refutation of the uncapped average (sharpness) -/

/-- REFUTED: Mint50's `RhoAverageField` (`RhoAverageField_ineq`) is false.
Given any candidate `Cρ`, choose `n` with `√n > Cρ + 2` and apply the
bound at `k = 1` to the 1-hot gate: `∑ L3-form ≥ n - 1` exceeds the
claimed `Cρ·√n`. At `k = 1` the ratio
`(∑ ρ)/(k/√n·choose) ≥ (n-1)/√n → ∞`, so no uniform constant exists;
the sharp bound is `choose(n,k)` (§1). -/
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
  have hbound' := hbound (oneHotGate58 hn0) (k := 1) (by norm_num) hn1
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

/-- The corrected field name is the same statement, likewise refuted. -/
theorem rhoAverageField_ineq_false : ¬ Mint53.RhoAverageField_ineq :=
  rhoAverageField_false

/-! ## 4. Corrected hypothesis: L3 moment-ratio cap (direct sum) -/

/-- CORRECTED NAMED FIELD (moment-ratio cap in L3 identity form): every
column satisfies `L3_J·(σ_J²)^{-3/2} ≤ M·(|I|/√n)`. By the unconditional
identity (§1) this is exactly Mint55's `PerColumnMomentRatioCap` — the
genuine extra assumption on the gate family (a Berry–Esseen decay assumption),
not a theorem (refuted unrestricted, §3 family: `ρ = 1 > M/√n`). -/
def PerColumnMomentRatioCapL3 (M : ℝ) : Prop :=
  ∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
    Mint37.l3Outside g I * (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) ≤
      M * ((I.card : ℝ) / Real.sqrt (n : ℝ))

/-- DISCHARGED (cap equivalence): `PerColumnMomentRatioCapL3 M` is exactly
Mint55's per-column moment-ratio cap, via the unconditional identity. -/
theorem capL3_iff_cap (M : ℝ) :
    PerColumnMomentRatioCapL3 M ↔ Mint55.PerColumnMomentRatioCap M := by
  constructor
  · intro h n g I
    rw [rhoOutside_eq_l3_mul_uncond g I]
    exact h g I
  · intro h n g I
    rw [← rhoOutside_eq_l3_mul_uncond g I]
    exact h g I

/-- DISCHARGED modulo the L3 moment-ratio cap (direct sum of the identity,
no Jensen): `∑_{|I|=k} ρ_J = ∑ L3-form ≤ M·(k/√n)·choose(n,k)` by
`Finset.sum_le_card_nsmul` — average at most `#columns` times the per-column
cap, same constant `M`. The constant cannot be improved within this route:
1-hot shows `ρ = 1` per column, i.e. the cap's `M` must satisfy
`M ≥ √n` at that family, so `M` is best-possible as a cap constant. -/
theorem rhoAverageField_of_capL3 {M : ℝ} (hM : 0 ≤ M)
    (hcap : PerColumnMomentRatioCapL3 M) : Mint50.RhoAverageField := by
  refine ⟨M, hM, ?_⟩
  intro n k g _ _
  have hterm : ∀ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      Mint37.rhoOutside g I ≤ M * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
    intro I hI
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    rw [rhoOutside_eq_l3_mul_uncond g I]
    have h := hcap g I
    rwa [hkI] at h
  have h1 := Finset.sum_le_card_nsmul
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))) _ _ hterm
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  refine h1.trans_eq ?_
  ring

/-- The L3 cap is false unrestricted: for every `M ≥ 0`, the 1-hot family
at `√n > M + 1` has a column with L3-form `= 1 > M·(1/√n)`. Hence the
corrected hypothesis cannot be proved for all gate families — it must be
carried as an external named field. -/
theorem momentRatioCapL3_false {M : ℝ} (hM : 0 ≤ M) :
    ¬ PerColumnMomentRatioCapL3 M := by
  rw [capL3_iff_cap]
  exact Mint55.momentRatioCap_false hM

/-- DISCHARGED modulo the L3 cap (whole `C2 > 0` reduced loop): the larger
local-limit majorant average follows from Mint50's split
`localLimitBound_le_add_rho` plus the capped Stein average just discharged —
constant `C0a + C2·M`. Every reduction is discharged; the only named
external sub-theorems consumed are Mint50's spectral average field
(via `AvgConversionStep`) and `PerColumnMomentRatioCapL3`. -/
theorem largerMajorantAvg_of_capL3 {C1 C2 M : ℝ} (hC2 : 0 ≤ C2) (hM : 0 ≤ M)
    (hstep : Mint44.AvgConversionStep C1)
    (hcap : PerColumnMomentRatioCapL3 M) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
        (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            Mint37.localLimitBound C1 C2 g I) ≤
          C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
            (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) :=
  Mint50.largerMajorantAvg_of_fields hC2 hstep (rhoAverageField_of_capL3 hM hcap)

/-- DISCHARGED (trivial-regime L3 bound, unconditional): for `√n ≤ k` the
sharp bound `∑ ρ ≤ choose` (§1) gives the claimed shape with `Cρ = 1`
(Mint50 `rhoAverage_trivial_regime`, re-quoted — the only regime where the
uncapped claim holds). -/
theorem rhoAverage_trivial_regime {n k : Nat} (g : ThrGate n)
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) :=
  Mint50.rhoAverage_trivial_regime g hk0 hkn hlarge

/-- Verdict record for Mint58. -/
theorem mint58_verdict : True := by trivial

#print axioms rhoOutside_eq_l3_mul_uncond
#print axioms sum_rho_eq_sum_l3form
#print axioms sum_rho_le_choose
#print axioms l3Outside_singleton_oneHot
#print axioms outsideL2_singleton_oneHot
#print axioms l3form_singleton_oneHot
#print axioms sum_l3form_oneHot_ge
#print axioms sum_rho_oneHot_ge
#print axioms rhoAverageField_false
#print axioms rhoAverageField_ineq_false
#print axioms capL3_iff_cap
#print axioms rhoAverageField_of_capL3
#print axioms momentRatioCapL3_false
#print axioms largerMajorantAvg_of_capL3
#print axioms rhoAverage_trivial_regime
#print axioms mint58_verdict

end Mint58

end FrontierB3bMint

