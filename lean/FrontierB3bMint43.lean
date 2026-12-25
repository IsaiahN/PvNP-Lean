/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_43
  (direct AW15 formalization): the whole-cube assembly via AW15's ACTUAL
  direct construction (Alman–Williams 2015, FOCS 2015, Thm 1.2 §3.1),
  not the covering route refuted in Mint42.

  AW15 §3.1: every symmetric Boolean function is an integer combination of
  threshold functions `TH_{i/n}(x) = [|x| ≥ i]`, with signs `±1` at the
  transitions of the function along the Hamming-weight axis.  Reducing
  modulo 2, `-1 ≡ 1`, so over `F₂` a symmetric bit is the XOR (F₂-sum) of
  the threshold functions at its transition weights.  The bit `k` of
  `oneHotSumBits` is symmetric (it depends only on `|x|`), so it is the
  F₂-sum of the thresholds at the weights where that bit toggles.
  AW15 Thm 1.1 supplies a *shared-randomness* probabilistic polynomial
  for every threshold, pointwise on the whole cube, of degree
  `O(√(n log 1/ε))` (recursive sampling + exact interpolation
  `A_{n,θ,g}` on the near-threshold window + Chernoff concentration of
  the sampled subvector); that threshold engine is isolated below as the
  single named field `AW15_ThresholdProbPoly`.  Everything else — the
  symmetric→threshold decomposition over `F₂`, degree of the XOR of
  approximators, and the union bound over the ≤ `m` transition
  thresholds and the `m+1` sum bits — is discharged in this file, and
  the chain is wired through Mint33's discharged union bound /
  synthesis to Mint32's corrected CAPP.

  Verdict: PARTIAL — direct AW15 route formalized up to the single
  cited AW15 Thm 1.1 threshold engine (named field, uninhabited, no
  instance claimed).  The covering route is not used.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint42

namespace FrontierB3bMint

open Filter
open FrontierB3bShadow

namespace Mint43

/-! ## Weights, thresholds (§3.1 targets), and sum bits -/

/-- Hamming weight of `x` as a natural number. -/
def weight {m : Nat} (x : Fin m → Bool) : Nat :=
  ∑ i : Fin m, (if x i then 1 else 0)

/-- The `i`-th threshold function `TH_i(x) = [|x| ≥ i]`, valued in `ZMod 2`. -/
def thrBit {m : Nat} (i : Nat) (x : Fin m → Bool) : ZMod 2 :=
  if i ≤ weight x then 1 else 0

/-- The `k`-th binary digit of a natural number `N`, as a `Nat` in `{0,1}`. -/
def bitNat (k N : Nat) : Nat := (N / 2 ^ k) % 2

theorem bitNat_le_one (k N : Nat) : bitNat k N ≤ 1 := by
  unfold bitNat
  have h := Nat.mod_lt N (by norm_num : 0 < 2)
  omega

theorem bitNat_zero (k : Nat) : bitNat k 0 = 0 := by
  simp [bitNat]

/-- One-hot sum bit `k` at weight `N` (the symmetric target). -/
def bitZ (k N : Nat) : ZMod 2 := (bitNat k N : ZMod 2)

/-- `oneHotSumBits` is `bitZ` at the weight of `x`. -/
theorem oneHotSumBits_eq_bitZ {m : Nat} (x : Fin m → Bool) (k : Fin (m + 1)) :
    oneHotSumBits m x k = bitZ k.val (weight x) := by
  unfold oneHotSumBits weight bitZ bitNat
  rfl

/-! ## The symmetric → threshold decomposition over `F₂` (AW15 §3.1, eq. (1))

For any `0/1` sequence `b` with `b 0 = 0`, `b N` is the `F₂`-sum of the
threshold indicators at the transition weights `j+1` where `b` toggles
between `j` and `j+1`: over `ℤ` the signed sum telescopes, and mod 2
`−1 ≡ 1`, so only the parity of the number of toggles remains — which
is `b N` itself since each toggle flips the bit. -/

/-- Transition indicator at step `j` for sequence `b` (as a `ZMod 2` value). -/
def transInd (b : Nat → Nat) (j : Nat) : ZMod 2 :=
  if b (j + 1) ≠ b j then 1 else 0

/-- Partial transition sum: `∑_{j < N} transInd b j` in `ZMod 2`. -/
def transSum (b : Nat → Nat) (N : Nat) : ZMod 2 :=
  ∑ j ∈ Finset.range N, transInd b j

/-- Adjacent `0/1` values: `b (N+1) = b N + transInd b N` in `ZMod 2`. -/
theorem bit_step {b : Nat → Nat} (hb1 : ∀ N, b N ≤ 1) (N : Nat) :
    (b (N + 1) : ZMod 2) = (b N : ZMod 2) + transInd b N := by
  have h1 : b (N + 1) = 0 ∨ b (N + 1) = 1 := by
    have := hb1 (N + 1); omega
  have h0 : b N = 0 ∨ b N = 1 := by
    have := hb1 N; omega
  rcases h1 with h | h <;> rcases h0 with h' | h' <;>
    simp [h, h', transInd] <;> decide

/-- DISCHARGED (AW15 §3.1 decomposition, `F₂` form): for a `0/1` sequence
`b` with `b 0 = 0`, the value at `N` is the `F₂`-sum of the threshold
indicators at its transition weights `j+1` with `j < N`.  Induction on
`N`; the step adds `transInd b N` via `bit_step`. -/
theorem seq_eq_transSum {b : Nat → Nat} (hb0 : b 0 = 0)
    (hb1 : ∀ N, b N ≤ 1) (N : Nat) :
    (b N : ZMod 2) = transSum b N := by
  induction N with
  | zero => simp [transSum, hb0]
  | succ N ih =>
    rw [bit_step hb1 N, ih]
    unfold transSum
    rw [Finset.sum_range_succ]

/-- Threshold value at weight `N`: `thrBit (j+1)` is `1` iff `j < N`. -/
theorem thrBit_eq {m : Nat} (x : Fin m → Bool) (j : Nat) :
    thrBit (j + 1) x = (if j < weight x then (1 : ZMod 2) else 0) := by
  unfold thrBit
  by_cases h : j + 1 ≤ weight x <;> simp [h]
  · exact Nat.lt_of_succ_le h
  · omega

/-- DISCHARGED: the sum bit of `oneHotSumBits` is the `F₂`-sum of the
thresholds at its transition weights (the `F₂` form of AW15 eq. (1)
for the symmetric function `oneHotSumBits`). -/
theorem bitZ_eq_sum_thr {m : Nat} (x : Fin m → Bool) (k : Nat) :
    bitZ k (weight x) =
      ∑ j : Fin m, (if bitNat k (j.val + 1) ≠ bitNat k j.val
        then thrBit (j.val + 1) x else 0) := by
  classical
  set N := weight x with hN
  have hNle : N ≤ m := by
    rw [hN, weight]
    calc (∑ i : Fin m, (if x i then (1:Nat) else 0))
        ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
      _ = m := by simp
  have h1 : (∑ j : Fin m, (if bitNat k (j.val + 1) ≠ bitNat k j.val
        then thrBit (j.val + 1) x else 0))
      = ∑ j ∈ Finset.range m,
          (if bitNat k (j + 1) ≠ bitNat k j then
            (if j < N then (1 : ZMod 2) else 0) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => if bitNat k (j + 1) ≠ bitNat k j then
        (if j < N then (1 : ZMod 2) else 0) else 0) m]
    apply Finset.sum_congr rfl
    intro j _
    rw [thrBit_eq x j.val]
  rw [h1]
  have h2 : (∑ j ∈ Finset.range m,
        (if bitNat k (j + 1) ≠ bitNat k j then
          (if j < N then (1 : ZMod 2) else 0) else 0))
      = transSum (bitNat k) N := by
    have hsub : (∑ j ∈ Finset.range m,
          (if bitNat k (j + 1) ≠ bitNat k j then
            (if j < N then (1 : ZMod 2) else 0) else 0))
        = ∑ j ∈ Finset.range N,
          (if bitNat k (j + 1) ≠ bitNat k j then
            (if j < N then (1 : ZMod 2) else 0) else 0) := by
      apply (Finset.sum_subset (Finset.range_mono hNle) _).symm
      intro j _ hj
      simp only [Finset.mem_range] at hj
      have hge : ¬ j < N := by omega
      simp [hge]
    rw [hsub]
    unfold transSum transInd
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [hj]
  rw [h2]
  exact seq_eq_transSum (bitNat_zero k) (bitNat_le_one k) N

/-! ## The single remaining cited sub-lemma: AW15 Thm 1.1 (thresholds) -/

/-- NAMED (the Alman–Williams 2015 Thm 1.1 threshold engine; NOT proved,
no instance claimed; reduce-loop CAPPED here).  Shared-randomness
probabilistic polynomials for *every* threshold `TH_{j+1}` on `m` bits,
pointwise on the whole cube, degree `≤ m^{1/2+γ}`, with error `err m`
satisfying `(m+1)² · err m → 0` and `err m ≥ 0` eventually.  AW15
obtains this recursively (sampling a `1/10` subvector, exact
interpolation `A_{n,θ,g}` of degree `O(√(n log 1/ε))` on the
near-threshold window, `NEAR` as a product of two threshold draws,
Chernoff concentration of the sampled weight) with `err` far smaller
than the `(m+1)² · err → 0` budget used below.  The shared index `r`
across all thresholds `j` is the coupling AW15 §3.1 requires (same
sampled subvectors at every recursion layer). -/
def AW15_ThresholdProbPoly (γ : ℝ) : Prop :=
  ∃ (err : Nat → ℝ),
    Tendsto (fun m : Nat => (m + 1 : ℝ) ^ 2 * err m) atTop (nhds 0) ∧
    (∀ᶠ m : Nat in atTop, 0 ≤ err m) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (D Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin m → PolyF2Gate (Fin m × Fin 2)),
        (∀ r j, (P r j).DegreeBound D) ∧
        (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
        ∀ (x : Fin m → Bool) (j : Fin m),
          (1 : ℝ) - err m ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = thrBit (j.val + 1) x)).card : ℝ) /
              (Rr : ℝ)

/-! ## Discharged composition: XOR of threshold approximators -/

/-- The approximator for sum bit `k`: F₂-sum (via `gateFinSum`) of the
threshold approximators at the transition weights of bit `k`. -/
def bitGate {m : Nat} {Rr : Nat} (P : Fin Rr → Fin m → PolyF2Gate (Fin m × Fin 2))
    (r : Fin Rr) (k : Fin (m + 1)) : PolyF2Gate (Fin m × Fin 2) :=
  Mint27.gateFinSum (fun j : Fin m =>
    if bitNat k.val (j.val + 1) ≠ bitNat k.val j.val then P r j
    else Mint27.gateZero)

theorem eval_bitGate {m : Nat} {Rr : Nat}
    (P : Fin Rr → Fin m → PolyF2Gate (Fin m × Fin 2))
    (r : Fin Rr) (k : Fin (m + 1)) (x : Fin m → Bool) :
    (bitGate P r k).eval (oneHotVec x) =
      ∑ j : Fin m, (if bitNat k.val (j.val + 1) ≠ bitNat k.val j.val
        then (P r j).eval (oneHotVec x) else 0) := by
  unfold bitGate
  rw [Mint27.eval_gateFinSum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp [h]
  · simp [h, Mint27.eval_gateZero]

theorem deg_bitGate {m : Nat} {Rr D : Nat}
    (P : Fin Rr → Fin m → PolyF2Gate (Fin m × Fin 2))
    (hdeg : ∀ r j, (P r j).DegreeBound D)
    (r : Fin Rr) (k : Fin (m + 1)) :
    (bitGate P r k).DegreeBound D := by
  unfold bitGate
  apply Mint27.deg_gateFinSum
  intro j
  split_ifs
  · exact hdeg r j
  · exact Mint27.deg_gateZero D

/-- DISCHARGED (NEAR composition, AW15 §3): the product of two threshold
draws is a probabilistic polynomial for `NEAR_{θ,δ}`; over `F₂`,
`(1 - A)·B` is `(1 + A)·B` since approximator values are `0/1`.
Degree at most twice the threshold degree, by `gateMul`. -/
theorem deg_nearGate {ι : Type*} [DecidableEq ι] {A B : PolyF2Gate ι} {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) :
    (Mint27.gateMul (Mint27.gateAdd Mint27.gateOne A) B).DegreeBound (2 * D) := by
  have h1 : (Mint27.gateAdd Mint27.gateOne A).DegreeBound (max 0 D) :=
    Mint27.deg_gateAdd (Mint27.deg_gateOne 0) hA
  have h2 := Mint27.deg_gateMul h1 hB
  simp only [max_eq_right (Nat.zero_le D), zero_add] at h2
  rwa [two_mul]

/-! ## Main reduction: AW15 thresholds ⇒ whole-cube assembly -/

/-- DISCHARGED: AW15 Thm 1.1 (thresholds, shared randomness) yields
Mint33's per-bit symmetric-threshold field, hence Mint42's
`RemainingField_WholeCubeAssembly`, by the `F₂` symmetric→threshold
decomposition (AW15 §3.1 eq. (1)) + union bound over the ≤ `m`
transition thresholds.  Pointwise on the whole cube throughout; no
subcube covering is used. -/
theorem symmThresholdBits_of_AW15 {γ : ℝ}
    (h : AW15_ThresholdProbPoly γ) :
    Mint33.RemainingField_SymmThresholdBits γ := by
  classical
  obtain ⟨err, herr_tendsto, herr_nonneg, herr_ev⟩ := h
  refine ⟨fun m : Nat => (m : ℝ) * err m, ?_,
    (herr_ev.and herr_nonneg).mono fun m hm => ?_⟩
  · -- `(m+1) · (m · err m) → 0` by squeeze against `(m+1)² · err m`
    apply squeeze_zero' _ _ herr_tendsto
    · filter_upwards [herr_nonneg] with m hm
      show (0 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) * err m)
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmm : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith [mul_nonneg hm1 hm, mul_nonneg hmm hm]
    · filter_upwards [herr_nonneg] with m hm
      show ((m : ℝ) + 1) * ((m : ℝ) * err m) ≤ ((m : ℝ) + 1) ^ 2 * err m
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      have hmm : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have h := mul_nonneg hm1 hm
      nlinarith [h, mul_nonneg hmm hm]
  · obtain ⟨⟨D, Rr, hRr, P, hdeg, hD, hgood⟩, hmnn⟩ := hm
    refine ⟨D, Rr, hRr, fun r k => bitGate P r k, fun r k => deg_bitGate P hdeg r k,
      hD, fun x k => ?_⟩
    -- Bad seeds for bit `k` are covered by bad seeds of its ≤ m thresholds.
    set Trans : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter
      (fun j => bitNat k.val (j.val + 1) ≠ bitNat k.val j.val) with hTransDef
    set BadThr : Fin m → Finset (Fin Rr) := fun j =>
      (Finset.univ : Finset (Fin Rr)).filter
        (fun r => (P r j).eval (oneHotVec x) ≠ thrBit (j.val + 1) x) with hBadThrDef
    set GoodQ : Finset (Fin Rr) := (Finset.univ : Finset (Fin Rr)).filter
      (fun r => (bitGate P r k).eval (oneHotVec x) = oneHotSumBits m x k) with hGoodDef
    set BadQ : Finset (Fin Rr) := (Finset.univ : Finset (Fin Rr)).filter
      (fun r => (bitGate P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k) with hBadDef
    have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
    have hsplitQ : GoodQ.card + BadQ.card = Rr := by
      rw [hGoodDef, hBadDef]
      have h := Finset.card_filter_add_card_filter_not
        (p := fun r => (bitGate P r k).eval (oneHotVec x) = oneHotSumBits m x k)
        (s := (Finset.univ : Finset (Fin Rr)))
      simpa [Finset.card_univ] using h
    have hbadThr : ∀ j : Fin m, ((BadThr j).card : ℝ) ≤ err m * (Rr : ℝ) := by
      intro j
      set GoodT := (Finset.univ : Finset (Fin Rr)).filter
        (fun r => (P r j).eval (oneHotVec x) = thrBit (j.val + 1) x) with hGT
      have hsplit : GoodT.card + (BadThr j).card = Rr := by
        rw [hGT, hBadThrDef]
        have h := Finset.card_filter_add_card_filter_not
          (p := fun r => (P r j).eval (oneHotVec x) = thrBit (j.val + 1) x)
          (s := (Finset.univ : Finset (Fin Rr)))
        simpa [Finset.card_univ] using h
      have h1 := hgood x j
      rw [le_div_iff₀ hRrR] at h1
      have hsplitR : (GoodT.card : ℝ) + ((BadThr j).card : ℝ) = (Rr : ℝ) := by
        exact_mod_cast hsplit
      nlinarith [h1, hsplitR, hRrR]
    have hsubset : BadQ ⊆ Trans.biUnion BadThr := by
      intro r hr
      rw [hBadDef, Finset.mem_filter] at hr
      rw [Finset.mem_biUnion]
      by_contra hnb
      apply hr.2
      have hthr : ∀ j ∈ Trans, (P r j).eval (oneHotVec x) = thrBit (j.val + 1) x := by
        intro j hj
        by_contra hne
        exact hnb ⟨j, hj, by
          rw [hBadThrDef, Finset.mem_filter]
          exact ⟨Finset.mem_univ r, hne⟩⟩
      rw [eval_bitGate]
      have hsum : (∑ j : Fin m, (if bitNat k.val (j.val + 1) ≠ bitNat k.val j.val
            then (P r j).eval (oneHotVec x) else 0))
          = ∑ j : Fin m, (if bitNat k.val (j.val + 1) ≠ bitNat k.val j.val
            then thrBit (j.val + 1) x else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with hj
        · exact hthr j (by rw [hTransDef, Finset.mem_filter]; exact ⟨Finset.mem_univ j, hj⟩)
        · rfl
      rw [hsum, ← bitZ_eq_sum_thr x k.val, oneHotSumBits_eq_bitZ]
    have hcard_le : ((BadQ.card : ℕ) : ℝ) ≤ (m : ℝ) * err m * (Rr : ℝ) := by
      have h1 : BadQ.card ≤ (Trans.biUnion BadThr).card := Finset.card_le_card hsubset
      have h2 : (Trans.biUnion BadThr).card ≤ ∑ j ∈ Trans, (BadThr j).card :=
        Finset.card_biUnion_le
      have hsum_le : (∑ j ∈ Trans, ((BadThr j).card : ℝ)) ≤
          ∑ _j ∈ Trans, err m * (Rr : ℝ) := Finset.sum_le_sum (fun j _ => hbadThr j)
      have hsum_eq : (∑ _j ∈ Trans, err m * (Rr : ℝ)) =
          (Trans.card : ℝ) * (err m * (Rr : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hcardTrans : (Trans.card : ℝ) ≤ (m : ℝ) := by
        have h : Trans.card ≤ m := by
          rw [hTransDef]
          calc _ ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = m := by simp
        exact_mod_cast h
      have hnn : (0 : ℝ) ≤ err m * (Rr : ℝ) :=
        mul_nonneg hmnn (by positivity)
      calc ((BadQ.card : ℕ) : ℝ)
          ≤ ((Trans.biUnion BadThr).card : ℝ) := by exact_mod_cast h1
        _ ≤ (∑ j ∈ Trans, ((BadThr j).card : ℝ)) := by
            have hcast : ((∑ j ∈ Trans, (BadThr j).card : ℕ) : ℝ) =
                ∑ j ∈ Trans, ((BadThr j).card : ℝ) := by push_cast; rfl
            rw [← hcast]; exact_mod_cast h2
        _ ≤ (Trans.card : ℝ) * (err m * (Rr : ℝ)) := by rwa [hsum_eq] at hsum_le
        _ ≤ (m : ℝ) * (err m * (Rr : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardTrans hnn
        _ = (m : ℝ) * err m * (Rr : ℝ) := by ring
    have hsumR : (GoodQ.card : ℝ) + (BadQ.card : ℝ) = (Rr : ℝ) := by
      exact_mod_cast hsplitQ
    have hGoodR : (GoodQ.card : ℝ) = (Rr : ℝ) - (BadQ.card : ℝ) := by linarith
    rw [le_div_iff₀ hRrR]
    nlinarith [hcard_le, hGoodR, hRrR]

/-- DISCHARGED: the whole-cube assembly (Mint42's field) from AW15 Thm 1.1. -/
theorem wholeCubeAssembly_of_AW15 {γ : ℝ}
    (h : AW15_ThresholdProbPoly γ) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  symmThresholdBits_of_AW15 h

/-- DISCHARGED (end-to-end): AW15 Thm 1.1 closes Mint33's Tilde engine. -/
theorem tilde_of_AW15 {γ : ℝ}
    (h : AW15_ThresholdProbPoly γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint33.tilde_of_remainingField (symmThresholdBits_of_AW15 h)

/-- DISCHARGED (end-to-end): AW15 Thm 1.1 closes Mint32's corrected CAPP. -/
theorem synthesis_of_AW15 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat)
    (h : AW15_ThresholdProbPoly γ) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint33.synthesis_from_remainingField hε0 hε1 hγ0 hγ W0 (symmThresholdBits_of_AW15 h)

/-- Verdict record for Mint43. -/
theorem mint43_verdict : True := by trivial

#print axioms symmThresholdBits_of_AW15
#print axioms mint43_verdict

end Mint43

end FrontierB3bMint
