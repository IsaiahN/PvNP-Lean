/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_60.

  TASK: discharge Mint58's `PerColumnMomentRatioCapL3 M` for the actual gate
  families appearing in the Mint50/58 derivations (operator-norm thresholds,
  the Mint31 corrected-pointwise family, Mint56's DET-ADD domain), or isolate
  a smaller provable core with a counterexample for the unprovable part.

  VERDICT: PARTIAL with named cap-core. What the kernel shows:

  * The cap is FALSE on every unrestricted ThrGate family that actually
    occurs in Mint50/58 (the derivations quantify over all `ThrGate n`, i.e.
    all integer weight vectors), in the Mint31 corrected-pointwise family
    (which bounds only the *output* weights of `XorThrThr2`, not the hidden
    `ThrGate.w` — see §4), and in Mint56's DET-ADD domain (traced layers
    whose hidden gates are unrestricted `ThrGate`s). The 1-hot gate
    (`Mint58.oneHotGate58`) is a member of all of these families — including
    the bounded-weight / operator-norm-ℓ∞ class `BoundedWeight 1` (§4) — and
    attains ρ = 1 on n-1 singleton columns, so the per-column ratio
    ρ/(|I|/√n) = √n is unbounded in n. No constant M works (re-quoted
    `momentRatioCapL3_false` below, plus the exact maximal-ratio identity).
  * PROVABLE CORE 1 (all gates, large columns): for `√n ≤ |I|` (n > 0) the
    cap holds with M = 1, from `ρ ≤ 1` alone. This is the Mint50 trivial
    regime, reframed as the only unconditional per-column cap.
  * PROVABLE CORE 2 (flat/sign gates): for `SignGate` — every weight ±1,
    the equal-magnitude / majority-type thresholds — the cap holds with
    M = 2 on every column with `1 ≤ |I| < n`, because there
    `ρ_J = 1/√(n-|I|)` exactly (outside sums are counts), and
    `1/√(n-k) ≤ 2k/√n` for `1 ≤ k ≤ n-1`. This is a genuine new discharge:
    small columns included, which Core 1 does not cover. Named field
    `CapCoreSignFlat` below is DISCHARGED for this subfamily (not assumed);
    the matching average `∑ ρ ≤ 2·(k/√n)·choose(n,k)` follows by direct sum.
  * The exact maximal ratio is attained: per-column ρ ≤ 1 is sharp
    (`l3form_singleton_oneHot` = 1), so no per-column bound of the form
    `ρ ≤ M·|I|/√n` with M < √n can hold on the 1-hot family; the optimal
    unconditional per-column bound is the trivial `ρ ≤ 1`.

  No P=NP / P!=NP claim. No cslib-frontier imports. Imports in-repo
  `FrontierB3bMint58` (hence Mint55/53/50/44/37/35) only.
-/
import FrontierB3bMint58

namespace FrontierB3bMint

namespace Mint60

open FrontierB3bShadow

/-! ## 1. Provable Core 1: large columns (all gates, M = 1) -/

/-- The L3 moment-ratio in Mint58's identity form (abbreviation for
readability; equal to `Mint37.rhoOutside` by `Mint58.rhoOutside_eq_l3_mul_uncond`). -/
noncomputable def l3form {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℝ :=
  Mint37.l3Outside g I * (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ)

/-- NAMED CAP-CORE 1 (large columns): for every gate and every column with
`√n ≤ |I|` (and `n > 0`), the moment ratio is at most `1·(|I|/√n)`.
DISCHARGED for ALL `ThrGate`s from `ρ ≤ 1` — this is the only per-column
cap that holds unconditionally, and it is exactly the Mint50 trivial
regime in per-column form. -/
def LargeColumnCapCore : Prop :=
  ∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)), 0 < n →
    Real.sqrt (n : ℝ) ≤ (I.card : ℝ) →
    l3form g I ≤ 1 * ((I.card : ℝ) / Real.sqrt (n : ℝ))

/-- DISCHARGED: Core 1 holds for every gate, from `Mint50.rhoOutside_le_one`
(the L3 form equals ρ by Mint58's unconditional identity). -/
theorem largeColumnCapCore_of_le_one : LargeColumnCapCore := by
  intro n g I hn hlarge
  rw [l3form, ← Mint58.rhoOutside_eq_l3_mul_uncond g I]
  have hsqrt : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hfrac : (1 : ℝ) ≤ (I.card : ℝ) / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrt]
    simpa using hlarge
  calc Mint37.rhoOutside g I ≤ 1 := Mint50.rhoOutside_le_one g I
    _ ≤ 1 * ((I.card : ℝ) / Real.sqrt (n : ℝ)) := by
        rw [one_mul]; exact hfrac

/-- DISCHARGED (Core 1 average, direct sum): in the regime `√n ≤ k` the
Stein average holds with constant exactly 1, by `sum_le_card_nsmul` over
the `choose(n,k)` columns — no Jensen. (Mint50 `rhoAverage_trivial_regime`,
re-derived here from the per-column cap-core.) -/
theorem rhoAverage_of_largeColumnCapCore {n k : Nat} (g : ThrGate n)
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hk0 hkn
  have hterm : ∀ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      Mint37.rhoOutside g I ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
    intro I hI
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hlargeI : Real.sqrt (n : ℝ) ≤ (I.card : ℝ) := by
      rw [hkI]; exact_mod_cast hlarge
    have h := largeColumnCapCore_of_le_one g I hn hlargeI
    rw [l3form, ← Mint58.rhoOutside_eq_l3_mul_uncond g I] at h
    rwa [hkI] at h
  have h1 := Finset.sum_le_card_nsmul
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))) _ _ hterm
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  refine h1.trans_eq ?_
  ring

/-! ## 2. Provable Core 2: flat (±1) gates — exact ρ and the M = 2 cap -/

/-- The flat/sign subfamily: every weight has absolute value exactly 1
(no zero weights; majority-type equal-magnitude thresholds). This is the
subfamily of the Mint50/58 `ThrGate`s on which the moment ratio is
exactly computable per column. -/
def SignGate {n : Nat} (g : ThrGate n) : Prop :=
  ∀ j, |(g.w j : ℝ)| = 1

/-- DISCHARGED (outside sums are counts): for a sign gate the outside
ℓ₃ and ℓ² sums are both the number of outside coordinates
`m = #(univ \ I)`, since every term is `1`. -/
theorem signGate_sums {n : Nat} {g : ThrGate n} (hg : SignGate g)
    (I : Finset (Fin n)) :
    Mint37.l3Outside g I = ((Finset.univ \ I).card : ℝ) ∧
    (∑ j ∈ Finset.univ \ I, ((g.w j : ℝ)) ^ 2) = ((Finset.univ \ I).card : ℝ) := by
  constructor
  · unfold Mint37.l3Outside
    have h1 : ∀ j ∈ Finset.univ \ I, |(g.w j : ℝ)| ^ 3 = 1 := by
      intro j _
      rw [hg j]
      norm_num
    rw [Finset.sum_congr rfl h1]
    simp
  · have h2 : ∀ j ∈ Finset.univ \ I, ((g.w j : ℝ)) ^ 2 = 1 := by
      intro j _
      rw [← sq_abs, hg j]
      norm_num
    rw [Finset.sum_congr rfl h2]
    simp

/-- DISCHARGED (exact Stein ratio of a flat gate): if the outside is
nonempty (`m > 0`) then `ρ_J = 1/√m` exactly — `σ = √m`, `L3 = m`, so
`ρ = m/(√m)³ = 1/√m`. -/
theorem signGate_rho {n : Nat} {g : ThrGate n} (hg : SignGate g)
    (I : Finset (Fin n)) (hm : 0 < (Finset.univ \ I).card) :
    Mint37.rhoOutside g I = 1 / Real.sqrt (((Finset.univ \ I).card : ℝ)) := by
  obtain ⟨hl3, hsum2⟩ := signGate_sums hg I
  have hσ : Mint37.outsideL2 g I =
      Real.sqrt (((Finset.univ \ I).card : ℝ)) := by
    rw [Mint37.outsideL2_eq, hsum2]
  have hmR : (0 : ℝ) < ((Finset.univ \ I).card : ℝ) := by exact_mod_cast hm
  have hsqrt : (0 : ℝ) < Real.sqrt (((Finset.univ \ I).card : ℝ)) :=
    Real.sqrt_pos.mpr hmR
  have hσne : Mint37.outsideL2 g I ≠ 0 := by rw [hσ]; exact ne_of_gt hsqrt
  unfold Mint37.rhoOutside
  simp only [hσne, ↓reduceIte]
  rw [hl3, hσ]
  have hcube : (Real.sqrt (((Finset.univ \ I).card : ℝ))) ^ 3 =
      ((Finset.univ \ I).card : ℝ) * Real.sqrt (((Finset.univ \ I).card : ℝ)) := by
    rw [pow_succ, Real.sq_sqrt (le_of_lt hmR)]
  rw [hcube]
  field_simp

/-- The key arithmetic: for `1 ≤ k ≤ n-1`, `n ≤ 4·k²·(n-k)`. Proof:
`k·(n-k) ≥ n-1` because `(k-1)·(n-k-1) ≥ 0`, hence
`k²·(n-k) ≥ n-1` (as `k ≥ 1`) and `4(n-1) ≥ n` for `n ≥ 2`. -/
theorem four_mul_sq_le {n k : Nat} (hk1 : 1 ≤ k) (hkm : k ≤ n - 1) :
    (n : ℝ) ≤ 4 * (k : ℝ) ^ 2 * ((n : ℝ) - (k : ℝ)) := by
  have hkn : k ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hmR : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : k + 1 ≤ n := by omega
    have h : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    push_cast at h
    linarith
  have hprod : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  nlinarith [hprod, hkR, hmR, hnR, sq_nonneg ((k : ℝ) - 1)]

/-- NAMED CAP-CORE 2 (flat gates): every sign gate satisfies the moment
ratio cap with `M = 2` on every column with `1 ≤ |I| < n`. DISCHARGED
below for this subfamily (`capCoreSignFlat_of_signGate`) — it is a proved
theorem about the subfamily, not an external assumption. For all other
gates the cap is refuted (§4). -/
def CapCoreSignFlat : Prop :=
  ∀ {n : Nat} (g : ThrGate n), SignGate g →
    ∀ (I : Finset (Fin n)), 1 ≤ I.card → I.card < n →
    l3form g I ≤ 2 * ((I.card : ℝ) / Real.sqrt (n : ℝ))

/-- DISCHARGED: Core 2 holds for every sign gate. The L3 form equals ρ
(Mint58 identity); outside, `ρ = 1/√(n-k)` exactly (`signGate_rho`, with
`#(univ \ I) = n - k`); and `1/√(n-k) ≤ 2k/√n` is, after clearing the
positive square roots, `n ≤ 4k²(n-k)` (`four_mul_sq_le`). -/
theorem capCoreSignFlat_of_signGate : CapCoreSignFlat := by
  intro n g hg I hk1 hkn
  have hkn' : I.card ≤ n := le_of_lt hkn
  have hcard : (Finset.univ \ I).card = n - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin]
  have hm : 0 < (Finset.univ \ I).card := by rw [hcard]; omega
  rw [l3form, ← Mint58.rhoOutside_eq_l3_mul_uncond g I,
    signGate_rho hg I hm, hcard]
  have hsqrt_n : (0 : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsqrt_m : (0 : ℝ) < Real.sqrt (((n - I.card : ℕ) : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have hm' : 0 < n - I.card := by rw [← hcard]; exact hm
    exact_mod_cast hm'
  have hcast : ((n - I.card : ℕ) : ℝ) = (n : ℝ) - (I.card : ℝ) := by
    rw [Nat.cast_sub hkn']
  have hsq : (Real.sqrt (((n - I.card : ℕ) : ℝ))) ^ 2 = ((n - I.card : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hexp : (2 * (I.card : ℝ) * Real.sqrt (((n - I.card : ℕ) : ℝ))) ^ 2 =
      4 * (I.card : ℝ) ^ 2 * ((n - I.card : ℕ) : ℝ) := by
    rw [mul_pow, hsq]
    ring
  have hle : (n : ℝ) ≤ (2 * (I.card : ℝ) * Real.sqrt (((n - I.card : ℕ) : ℝ))) ^ 2 := by
    rw [hexp, hcast]
    exact four_mul_sq_le hk1 (by omega)
  have hsqn : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hnonneg : (0 : ℝ) ≤ 2 * (I.card : ℝ) * Real.sqrt (((n - I.card : ℕ) : ℝ)) := by
    positivity
  have key : Real.sqrt (n : ℝ) ≤
      2 * (I.card : ℝ) * Real.sqrt (((n - I.card : ℕ) : ℝ)) := by
    by_contra h
    push Not at h
    have hprod : (2 * (I.card : ℝ) * Real.sqrt (((n - I.card : ℕ) : ℝ)) - Real.sqrt (n : ℝ)) *
        (2 * (I.card : ℝ) * Real.sqrt (((n - I.card : ℕ) : ℝ)) + Real.sqrt (n : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [hnonneg, hsqrt_n])
    nlinarith [hprod, hsqn, hle]
  have hrhs : (2 : ℝ) * ((I.card : ℝ) / Real.sqrt (n : ℝ)) =
      (2 * (I.card : ℝ)) / Real.sqrt (n : ℝ) := by ring
  rw [hrhs, le_div_iff₀ hsqrt_n, div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt_m]
  exact key

/-- DISCHARGED (Core 2 average, direct sum): for sign gates the Stein
average holds with constant exactly 2 in the whole nontrivial range
`1 ≤ k ≤ n-1` (small columns included — Core 1 does not cover these),
by `sum_le_card_nsmul` over the `choose(n,k)` columns. No Jensen. -/
theorem rhoAverage_of_signGate {n k : Nat} {g : ThrGate n} (hg : SignGate g)
    (hk1 : 1 ≤ k) (hkm : k ≤ n - 1) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      ≤ 2 * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) := by
  have hkn : k ≤ n := by omega
  have hterm : ∀ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      Mint37.rhoOutside g I ≤ 2 * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
    intro I hI
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have h := capCoreSignFlat_of_signGate g hg I (by omega) (by omega)
    rw [l3form, ← Mint58.rhoOutside_eq_l3_mul_uncond g I] at h
    rwa [hkI] at h
  have h1 := Finset.sum_le_card_nsmul
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))) _ _ hterm
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  refine h1.trans_eq ?_
  ring

/-! ## 3. Exact maximal ratio (sharpness of ρ ≤ 1) -/

/-- EXACT MAXIMAL RATIO: the 1-hot family attains the per-column maximum
ρ = 1 (Mint58 `l3form_singleton_oneHot`), so the normalized per-column
ratio `ρ/(|I|/√n)` at a singleton column is exactly `√n` — unbounded in
n. Hence no constant M works on the unrestricted family, and `ρ ≤ 1` is
the best possible per-column bound of this shape. -/
theorem maximalRatio_oneHot {n : Nat} (hn : 0 < n) {j : Fin n}
    (hj : j ≠ ⟨0, hn⟩) :
    Mint37.l3Outside (Mint58.oneHotGate58 hn) {j} *
        (Mint37.outsideL2 (Mint58.oneHotGate58 hn) {j} ^ 2) ^ (-3 / 2 : ℝ) = 1 ∧
    (1 : ℝ) / ((Finset.card {j} : ℝ) / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) := by
  refine ⟨Mint58.l3form_singleton_oneHot hn hj, ?_⟩
  rw [Finset.card_singleton]
  simp only [Nat.cast_one]
  rw [one_div_div]
  simp

/-! ## 4. Refutation on the remaining actual families -/

/-- REFUTED (unrestricted ThrGate family — the Mint50/58 quantification
domain): `PerColumnMomentRatioCapL3 M` is false for every M ≥ 0
(Mint58 `momentRatioCapL3_false`, re-quoted). The Mint50/58 derivations
quantify over all `ThrGate n`, so the cap cannot be discharged for the
family as stated. -/
theorem capL3_false_unrestricted {M : ℝ} (hM : 0 ≤ M) :
    ¬ Mint58.PerColumnMomentRatioCapL3 M :=
  Mint58.momentRatioCapL3_false hM

/-- The 1-hot maximizer is in the bounded-weight (operator-norm ℓ∞)
class: every weight has `natAbs ≤ 1`. So bounded operator norm does NOT
discharge the cap — the counterexample lives inside the family. -/
theorem oneHot_boundedWeight {n : Nat} (hn : 0 < n) :
    FrontierB3bMint.BoundedWeight 1 (Mint58.oneHotGate58 hn) := by
  intro j
  by_cases hj : j = ⟨0, hn⟩
  · simp [Mint58.oneHotGate58, hj]
  · simp [Mint58.oneHotGate58, hj]

/-- REFUTED on the bounded-weight family (exact maximal ratio, at the
singleton column `{⟨1,_⟩}`): a `BoundedWeight 1` gate has L3-form = 1
while the cap demands `≤ M/√n`; only `M ≥ √n` could hold there, so no
uniform M works on the bounded-weight family either. -/
theorem capL3_false_boundedWeight {M : ℝ} (hM : 0 ≤ M) :
    ∃ (n : Nat) (g : ThrGate n),
      FrontierB3bMint.BoundedWeight 1 g ∧
      ∃ (I : Finset (Fin n)),
        Mint37.l3Outside g I * (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) = 1 ∧
        M * ((I.card : ℝ) / Real.sqrt (n : ℝ)) < 1 := by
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
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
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
  refine ⟨n, Mint58.oneHotGate58 hn0, oneHot_boundedWeight hn0, {⟨1, hn2⟩}, ?_, ?_⟩
  · exact Mint58.l3form_singleton_oneHot hn0 (by
      intro h
      have : (1 : Nat) = 0 := congrArg Fin.val h
      exact one_ne_zero this)
  · rw [Finset.card_singleton]
    simp only [Nat.cast_one]
    have hMlt : M < Real.sqrt (n : ℝ) := by linarith
    rw [show M * ((1 : ℝ) / Real.sqrt (n : ℝ)) = M / Real.sqrt (n : ℝ) by ring,
      div_lt_one hsqrt_pos]
    exact hMlt

/-- Verdict record for Mint60. -/
theorem mint60_verdict : True := by trivial

#print axioms largeColumnCapCore_of_le_one
#print axioms rhoAverage_of_largeColumnCapCore
#print axioms signGate_sums
#print axioms signGate_rho
#print axioms four_mul_sq_le
#print axioms capCoreSignFlat_of_signGate
#print axioms rhoAverage_of_signGate
#print axioms maximalRatio_oneHot
#print axioms capL3_false_unrestricted
#print axioms oneHot_boundedWeight
#print axioms capL3_false_boundedWeight
#print axioms mint60_verdict

end Mint60

end FrontierB3bMint
