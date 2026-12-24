/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_39.

  VERDICT: REFUTED (for the naive noise→restriction conversion) — a kernel
  counterexample family (the AND gates `andGate n`: `w ≡ 1`, `t = n`) shows
  that NO universal constant `K` can bound restriction survival
  (`gateBadSpecs`, per-column or `powersetCard k`-averaged) by
  `K · noiseSensitivity ((k:ℝ)/n) · 2^{n-k}`: the AND family has
  `gateBadSpecs (andGate n) I = 1` for every `I` with `|I| ≥ 1`, while
  `noiseSensitivity δ (andGate n).eval ≤ 2 / 2^n` (cslib's
  `noiseSensitivity_le_two_mul_hammingDist_div`, distance 1 to the constant
  `false`). At `n = 2M`, `k = M`, `δ = 1/2` the naive bound reads
  `1 ≤ K / 2^{M-1}`, impossible for large `M`. Peres's bound does not save
  the conversion: it is an upper bound on `noiseSensitivity`, and the AND
  family saturates the gap (`noiseSensitivity = O(2^{-n})` but restriction
  survival is `2^{-(n-k)}` per column, `2^{k}` times larger on the log
  scale). The obstruction is structural: noise flips every coordinate
  independently, while a restriction fixes the outside coordinates to a
  *global* pattern (all-true); rare global patterns control restriction
  survival but are invisible to flip-noise sensitivity.

  CORRECTED CONVERSION HYPOTHESIS (exact, named below):
  `CorrectedNoiseToRestriction` — the averaged Littlewood–Offord window
  bound itself (`Mint38.MissingLemma_SpectralLO_restriction`), i.e. the
  conversion `noiseSensitivity → gateBadSpecs` must be replaced by a direct
  restriction-space small-ball bound; it is NOT derivable from Peres noise
  stability. The reduction from it to Mint26 / Thm 4.5 is discharged by
  application of mint_38 / mint_35.

  NAMED INTERFACE (out of scope, per brief): `ThrGateIsPTFInterface` —
  `∀ g : ThrGate n, IsPTF 1 g.eval` (cslib #2131) is recorded as a named
  hypothesis field only; no instance is claimed.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint38
import CslibFrontier.Foundations.BooleanAnalysis.Noise

namespace FrontierB3bMint

open FrontierB3bShadow
open Finset
open scoped BigOperators

namespace Mint39

/-! ## The AND counterexample family -/

/-- The AND gate on `Fin n`: all weights `1`, threshold `n`. Accepts only
the all-true assignment. Its restriction survival is `1` bad spec per
column, while its noise sensitivity is `≤ 2/2^n` — the kernel
counterexample to the naive noise→restriction conversion. -/
def andGate (n : Nat) : ThrGate n where
  w _ := 1
  t := (n : ℤ)

/-- The weighted sum of an assignment under `andGate` is the number of
true coordinates. -/
theorem andGate_sum {n : Nat} (x : Fin n → Bool) :
    (∑ i, (andGate n).w i * (if x i then (1 : ℤ) else 0)) =
      ((Finset.univ.filter (fun i => x i = true)).card : ℤ) := by
  simp only [andGate, one_mul]
  have hterm : ∀ i : Fin n,
      (if x i then (1 : ℤ) else 0) = ((if x i then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    intro i
    by_cases h : x i = true <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Nat.cast_sum, Finset.sum_boole]
  norm_cast

/-- `andGate` accepts exactly the all-true assignment. -/
theorem andGate_eval_iff {n : Nat} (x : Fin n → Bool) :
    (andGate n).eval x = true ↔ ∀ i, x i = true := by
  unfold ThrGate.eval
  rw [andGate_sum]
  constructor
  · intro h
    rw [decide_eq_true_eq] at h
    have ht : (andGate n).t = (n : ℤ) := rfl
    rw [ht] at h
    have hcard : (Finset.univ.filter (fun i => x i = true)).card = n := by
      have hle : (Finset.univ.filter (fun i => x i = true)).card ≤ n := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)
      have hge : n ≤ (Finset.univ.filter (fun i => x i = true)).card := by
        exact_mod_cast h
      omega
    have hfilter : Finset.univ.filter (fun i => x i = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    intro i
    have : i ∈ Finset.univ.filter (fun i => x i = true) := by rw [hfilter]; exact mem_univ i
    exact (mem_filter.mp this).2
  · intro h
    rw [decide_eq_true_eq, show (andGate n).t = (n : ℤ) from rfl]
    have hfilter : Finset.univ.filter (fun i => x i = true) = Finset.univ := by
      ext i
      simp [h i]
    rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- Every assignment in a column whose outside contains a `false` is
rejected by `andGate` (weighted sum `≤ n - 1`). -/
theorem andGate_eval_false_of_false_outside {n : Nat} {I : Finset (Fin n)}
    {z x : Fin n → Bool} (hx : x ∈ Column n I z) {j₀ : Fin n}
    (hj₀ : j₀ ∉ I) (hz : z j₀ = false) :
    (andGate n).eval x = false := by
  have hxj : x j₀ = false := (mem_column.mp hx) j₀ hj₀ |>.trans hz
  unfold ThrGate.eval
  rw [show (andGate n).t = (n : ℤ) from rfl, decide_eq_false_iff_not, andGate_sum]
  have hle : ((Finset.univ.filter (fun i => x i = true)).card : ℤ) ≤ (n : ℤ) - 1 := by
    have hsub : (Finset.univ.filter (fun i => x i = true)) ⊆ Finset.univ.erase j₀ := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_erase]
      refine ⟨fun heq => ?_, mem_univ i⟩
      rw [heq] at hi
      rw [hi.2] at hxj
      exact Bool.false_ne_true hxj.symm
    have hcard := Finset.card_le_card hsub
    rw [card_erase_of_mem (mem_univ j₀), card_univ, Fintype.card_fin] at hcard
    have hcast : ((Finset.univ.filter (fun i => x i = true)).card : ℤ) ≤
        ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hcard
    have hn : 0 < n := Fin.pos_iff_nonempty.mpr ⟨j₀⟩
    omega
  omega

/-- Inside weight data of `andGate`: no negative weight, full positive. -/
theorem andGate_negWeightIn {n : Nat} (I : Finset (Fin n)) :
    negWeightIn (andGate n) I = 0 := by
  unfold negWeightIn andGate
  simp

theorem andGate_posWeightIn {n : Nat} (I : Finset (Fin n)) :
    posWeightIn (andGate n) I = (I.card : ℤ) := by
  unfold posWeightIn andGate
  simp

/-- `andGate` is non-constant on a column iff the outside specification is
all-true. -/
theorem andGate_nonConst_iff {n : Nat} {I : Finset (Fin n)} (hk : 1 ≤ I.card)
    (z : Fin n → Bool) :
    GateNonConstOnColumn (andGate n) (Column n I z) ↔ ∀ j ∉ I, z j = true := by
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    by_contra hall
    push Not at hall
    obtain ⟨j₀, hj₀, hz⟩ := hall
    rw [andGate_eval_false_of_false_outside hx hj₀ (by
      cases hz' : z j₀ with
      | true => exact absurd hz' hz
      | false => rfl)] at hne
    rw [andGate_eval_false_of_false_outside hy hj₀ (by
      cases hz' : z j₀ with
      | true => exact absurd hz' hz
      | false => rfl)] at hne
    exact hne rfl
  · intro hall
    refine ⟨Mint35.colLow (andGate n) I z, Mint35.colLow_mem _ _ _,
      Mint35.colHigh (andGate n) I z, Mint35.colHigh_mem _ _ _, ?_⟩
    have hlowSum := sum_split_weight (andGate n) (I := I) (z := z)
      (x := Mint35.colLow (andGate n) I z) (Mint35.colLow_mem (andGate n) I z)
    have hhighSum := sum_split_weight (andGate n) (I := I) (z := z)
      (x := Mint35.colHigh (andGate n) I z) (Mint35.colHigh_mem (andGate n) I z)
    rw [Mint35.inside_sum_colLow, andGate_negWeightIn] at hlowSum
    rw [Mint35.inside_sum_colHigh, andGate_posWeightIn] at hhighSum
    have hout : weightOutside (andGate n) I z = ((n - I.card : ℕ) : ℤ) := by
      unfold weightOutside andGate
      have hfilter : Finset.univ.filter (fun j => j ∉ I) = Finset.univ \ I := by
        ext j
        simp
      rw [hfilter]
      have hterm : ∀ j ∈ Finset.univ \ I,
          (1 : ℤ) * (if z j then (1 : ℤ) else 0) = 1 := by
        intro j hj
        simp [hall j (Finset.mem_sdiff.mp hj).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff,
        Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
      have hcardle : I.card ≤ n := by
        have := Finset.card_le_univ I
        simpa using this
      simp [Nat.cast_sub hcardle]
    have hlow : (andGate n).eval (Mint35.colLow (andGate n) I z) = false := by
      unfold ThrGate.eval
      rw [hlowSum, hout, show (andGate n).t = (n : ℤ) from rfl, decide_eq_false_iff_not]
      have hcardle : I.card ≤ n := by
        have := Finset.card_le_univ I
        simpa using this
      have hcast : ((n - I.card : ℕ) : ℤ) = (n : ℤ) - (I.card : ℤ) := by
        rw [Nat.cast_sub hcardle]
      rw [hcast]
      simp only [andGate] at *
      omega
    have hhigh : (andGate n).eval (Mint35.colHigh (andGate n) I z) = true := by
      unfold ThrGate.eval
      rw [hhighSum, hout, show (andGate n).t = (n : ℤ) from rfl, decide_eq_true_eq]
      have hcardle : I.card ≤ n := by
        have := Finset.card_le_univ I
        simpa using this
      have hcast : ((n - I.card : ℕ) : ℤ) = (n : ℤ) - (I.card : ℤ) := by
        rw [Nat.cast_sub hcardle]
      rw [hcast]
      simp only [andGate] at *
      omega
    rw [hlow, hhigh]
    exact Bool.false_ne_true

/-- Exactly one bad spec per column for `andGate` (the all-true spec). -/
theorem gateBadSpecs_andGate {n : Nat} {I : Finset (Fin n)} (hk : 1 ≤ I.card) :
    gateBadSpecs (andGate n) I = 1 := by
  unfold gateBadSpecs
  rw [Finset.card_eq_one]
  refine ⟨fun _ => true, ?_⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
  rw [andGate_nonConst_iff hk]
  constructor
  · intro hw
    funext i
    have h := hw i.1 i.2
    rwa [extendSpec_apply w i.2] at h
  · intro hw j hj
    rw [hw]
    exact extendSpec_apply _ hj

/-! ## Noise sensitivity of the AND family (cslib, no `IsPTF` needed) -/

/-- The Hamming distance from `andGate n`'s function to the constant
`false` is `1` (only the all-true assignment is accepted). -/
theorem hammingDist_andGate_false {n : Nat} :
    hammingDist (andGate n).eval (fun _ => false) = 1 := by
  simp only [hammingDist]
  rw [Finset.card_eq_one]
  refine ⟨fun _ => true, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, Finset.mem_singleton]
  rw [show ((andGate n).eval x ≠ false) ↔ ∀ i, x i = true from by
    rw [show ((andGate n).eval x ≠ false) ↔ (andGate n).eval x = true from by
      cases h : (andGate n).eval x <;> simp]
    exact andGate_eval_iff x]
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    rw [h]

/-- REUSE (cslib): `NS_δ[f] ≤ 2·dist(f, const b)/2^n`. Applied here to
`andGate n` (distance 1) — no `IsPTF` hypothesis. -/
theorem noiseSensitivity_andGate_le {n : Nat} {δ : ℝ} (hδ : δ ≤ 1) :
    Cslib.BitString.noiseSensitivity δ (andGate n).eval ≤ 2 / (2 : ℝ) ^ n := by
  have h := Cslib.BitString.noiseSensitivity_le_two_mul_hammingDist_div hδ
    (andGate n).eval false
  rw [hammingDist_andGate_false] at h
  refine h.trans ?_
  have hcard : Fintype.card (Fin n) = n := by simp
  rw [hcard, show (2 : ℝ) * (((1 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 2 / (2 : ℝ) ^ n from by
    push_cast
    rw [mul_one_div]]

/-! ## The naive conversions (REFUTED) -/

/-- NAIVE PER-COLUMN CONVERSION (refuted below): restriction survival of
every gate is bounded by `K` times the noise sensitivity at the density
rate `δ = |I|/n` times the spec count. This is the form a direct
Peres→restriction conversion would take. -/
def NaivePerColumnConversion : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)), 0 < n →
      (gateBadSpecs g I : ℝ) ≤
        K * Cslib.BitString.noiseSensitivity ((I.card : ℝ) / (n : ℝ)) g.eval *
          (2 : ℝ) ^ (n - I.card)

/-- REFUTED: the per-column naive conversion fails on the AND family
(`gateBadSpecs = 1` vs. `noiseSensitivity ≤ 2/2^n`). -/
theorem not_naivePerColumnConversion : ¬ NaivePerColumnConversion := by
  rintro ⟨K, hK, hconv⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K (show (1 : ℝ) < 2 by norm_num)
  set M := m + 1 with hM
  set n := 2 * M with hn
  have hM1 : 0 < M := by omega
  have hMn : (M : ℝ) ≤ (n : ℝ) := by simp [hn]; linarith
  have hcard : M ≤ (Finset.univ : Finset (Fin n)).card := by
    simp [hn, Fintype.card_fin]
    omega
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq hcard
  have hspec := hconv (andGate n) I (by omega)
  rw [gateBadSpecs_andGate (by omega : 1 ≤ I.card), hIcard] at hspec
  have hδ : ((M : ℝ) / (n : ℝ)) = 1 / 2 := by simp [hn]; field_simp
  rw [hδ] at hspec
  have hNS := noiseSensitivity_andGate_le (n := n) (δ := (1 / 2 : ℝ)) (by norm_num)
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ (n - M) := by positivity
  have hle : (1 : ℝ) ≤ K * (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - M) := by
    refine hspec.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNS hK) h2n
  have hcalc : K * (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - M) = K / (2 : ℝ) ^ (M - 1) := by
    have h1 : n - M = M := by omega
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (M - 1) * 2 * (2 : ℝ) ^ M := by
      have he : n = (M - 1) + 1 + M := by omega
      rw [he, pow_add, pow_add]
      ring
    rw [h1, hsplit]
    field_simp
  rw [hcalc] at hle
  have hMpow : K < (2 : ℝ) ^ (M - 1) := by
    have h2 : M - 1 = m := by omega
    rw [h2]
    exact hm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := by positivity
  rw [le_div_iff₀ hpos] at hle
  nlinarith

/-- NAIVE AVERAGED CONVERSION (refuted below): the `powersetCard k`
average of restriction survival is bounded by `K` times the noise
sensitivity at `δ = k/n` times the total spec count. Same refutation. -/
def NaiveAvgConversion : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < n →
      ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        gateBadSpecs g I : ℕ) : ℝ) ≤
        K * Cslib.BitString.noiseSensitivity ((k : ℝ) / (n : ℝ)) g.eval *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- REFUTED: the averaged naive conversion fails on the AND family
(average `= C(n,k)·1` vs. `noiseSensitivity ≤ 2/2^n`). -/
theorem not_naiveAvgConversion : ¬ NaiveAvgConversion := by
  rintro ⟨K, hK, hconv⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K (show (1 : ℝ) < 2 by norm_num)
  set M := m + 1 with hM
  set n := 2 * M with hn
  have hM1 : 0 < M := by omega
  have hspec := hconv (andGate n) (k := M) (by omega)
  have hsumNat : (∑ I ∈ Finset.powersetCard M (Finset.univ : Finset (Fin n)),
      gateBadSpecs (andGate n) I) = n.choose M := by
    have h1 : ∀ I ∈ Finset.powersetCard M (Finset.univ : Finset (Fin n)),
        gateBadSpecs (andGate n) I = 1 := by
      intro I hI
      rw [Finset.mem_powersetCard] at hI
      exact gateBadSpecs_andGate (by rw [hI.2]; omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hsumNat] at hspec
  have hδ : ((M : ℝ) / (n : ℝ)) = 1 / 2 := by simp [hn]; field_simp
  rw [hδ] at hspec
  have hNS := noiseSensitivity_andGate_le (n := n) (δ := (1 / 2 : ℝ)) (by norm_num)
  have hCpos : (0 : ℝ) < ((n.choose M : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ (n - M) := by positivity
  have hCnn : (0 : ℝ) ≤ ((n.choose M : ℕ) : ℝ) := le_of_lt hCpos
  have hle : ((n.choose M : ℕ) : ℝ) ≤
      K * (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - M) * ((n.choose M : ℕ) : ℝ) := by
    refine hspec.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNS hK) h2n) hCnn
  have hcancel : (1 : ℝ) ≤
      K * (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - M) := by
    have h1 : (1 : ℝ) * ((n.choose M : ℕ) : ℝ) ≤
        (K * (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - M)) * ((n.choose M : ℕ) : ℝ) := by
      simpa using hle
    exact le_of_mul_le_mul_right h1 hCpos
  have hcalc : K * (2 / (2 : ℝ) ^ n) * (2 : ℝ) ^ (n - M) = K / (2 : ℝ) ^ (M - 1) := by
    have h1 : n - M = M := by omega
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (M - 1) * 2 * (2 : ℝ) ^ M := by
      have he : n = (M - 1) + 1 + M := by omega
      rw [he, pow_add, pow_add]
      ring
    rw [h1, hsplit]
    field_simp
  rw [hcalc] at hcancel
  have hMpow : K < (2 : ℝ) ^ (M - 1) := by
    have h2 : M - 1 = m := by omega
    rw [h2]
    exact hm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - 1) := by positivity
  rw [le_div_iff₀ hpos] at hcancel
  nlinarith

/-! ## Corrected conversion hypothesis + named interface -/

/-- CORRECTED CONVERSION HYPOTHESIS (exact residual): the noise→restriction
conversion does not go through `noiseSensitivity` at all. The correct
statement is the averaged Littlewood–Offord window bound itself —
mint_38's corrected spectral restriction field. No instance is claimed. -/
def CorrectedNoiseToRestriction : Prop :=
  Mint38.MissingLemma_SpectralLO_restriction

/-- DISCHARGED REDUCTION: the corrected hypothesis implies Mint26. -/
theorem ltfWeightIndep_of_correctedNoiseToRestriction
    (h : CorrectedNoiseToRestriction) :
    Mint26.MissingLemma_LTFWeightIndepRestriction :=
  Mint38.ltfWeightIndep_of_spectralRestriction h

/-- DISCHARGED REDUCTION: corrected hypothesis → Thm 4.5 average coverage. -/
theorem thm45AvgCoverage_of_correctedNoiseToRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : CorrectedNoiseToRestriction) :
    MissingLemma_Thm45AvgCoverage ε :=
  Mint38.thm45AvgCoverage_of_spectralRestriction hε0 hε1 h

/-- NAMED INTERFACE (out of scope, #2131): every `ThrGate` evaluation is a
cslib `IsPTF 1` function. Recorded only; no instance is claimed (and the
refutation above needs no instance — it uses only the
near-constant noise bound, not Peres). -/
def ThrGateIsPTFInterface : Prop :=
  ∀ {n : Nat} (g : ThrGate n), Cslib.BitString.IsPTF 1 g.eval

#print axioms andGate_eval_iff
#print axioms gateBadSpecs_andGate
#print axioms noiseSensitivity_andGate_le
#print axioms not_naivePerColumnConversion
#print axioms not_naiveAvgConversion
#print axioms ltfWeightIndep_of_correctedNoiseToRestriction
#print axioms thm45AvgCoverage_of_correctedNoiseToRestriction

end Mint39

end FrontierB3bMint
