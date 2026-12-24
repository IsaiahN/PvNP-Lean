/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_33 (Stage 73).

  VERDICT: PARTIAL — discharged building blocks + one exact named remaining
  sub-field.

  ATTEMPT (A): the genuine Alman–Williams 2015 construction of the
  `Õ(√(m log(1/δ)))`-degree probabilistic polynomial for `1hotSUM` over
  `ZMod 2` (hash-based / RS-OR composition / symmetric-threshold
  approximation), banked against Mint27's discharged pieces (Razborov–
  Smolensky `OR`, `PolyF2Gate` ring algebra, the bounded-output-weight
  `1hotSUM → Pointwise` reduction) and Mint32's corrected-hypothesis wiring.
  Under the 2026-12-23 capped reduce-loop (one loop, capped external
  theorem), the full construction exceeds the time-box at exactly one point:
  the existence of `Õ(√m)`-degree pointwise approximators for each symmetric
  threshold bit (the symmetric-threshold approximation, AW 2015 §3).
  Every other step — degree arithmetic, Boolean composition, RS-OR error
  amplification, union bound over the `m+1` sum bits, synthesis to the
  corrected CAPP — is discharged below with no `True`-trivial step.

  Remaining filed NAMED below (uninhabited, no instance claimed):

  `RemainingField_SymmThresholdBits γ` : the per-bit symmetric-threshold
  approximation (one approximator family per sum bit `k`, pointwise error
  `≤ err m` with `(m+1)·err m → 0`, degree `D ≤ m^{1/2+γ}`). By AW 2015 this
  is the symmetric-threshold polynomial existence; it is strictly the
  per-bit statement, and `tilde_of_remainingField` proves it suffices for
  the full vector `1hotSUM` engine `Mint27.MissingLemma…Tilde γ`.

  Discharged blocks:
  B1 (degree arithmetic): `rpow_mono_half`, `hash_exponent_lt`,
      `two_mul_clog_degree_bound` (Mint27's `eventually_two_clog_mul_rpow_le`).
  B2 (composition): `compose_degree_le` (Boolean-function composition costs
      a factor `L`), `subst_degree_le` (literal substitution is
      degree-nonincreasing), `two_side_error` (left/right union bound).
  B3 (error amplification): `rs_error_tends_zero` (`(1/2)^k → 0`),
      `rs_or_error` (Mint27 `razborovSmolensky_OR` restated),
      `union_bound_bits` (per-bit error → vector error over `m+1` bits).
  B4 (wiring): `tilde_of_remainingField`, `synthesis_from_remainingField`
      (through Mint32's corrected CAPP, no new cited engines beyond the
      separately capped LTF engine).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint32

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint33

/-! ## B1. Degree arithmetic (discharged) -/

/-- DISCHARGED: the `Õ` exponent dominates the literal `1/2` exponent
    (for `γ > 0`); hence the corrected `m^{1/2+γ}` bound is weaker than
    mint_25's refuted literal `m^{1/2}` bound and Smolensky-consistent. -/
theorem rpow_mono_half {m : Nat} {γ : ℝ} (hγ0 : 0 < γ) :
    (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : ((1:ℝ) / 2) ≠ 0 := by norm_num
    have h2 : ((1:ℝ) / 2 + γ) ≠ 0 := ne_of_gt (by linarith)
    simp only [Nat.cast_zero, Real.zero_rpow h1, Real.zero_rpow h2]
    exact le_rfl
  · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- DISCHARGED (hash gain, arithmetic core): after hashing the column sum
    into `B = ⌊n^{2-ε/2}⌋` slots the composed exponent is below the target
    `1 - ε/6` whenever `0 < γ < ε/24`. -/
theorem hash_exponent_lt {ε γ : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) :
    (2 - ε / 2) * ((1 : ℝ) / 2 + γ) < 1 - ε / 6 := by
  nlinarith [mul_pos hε0 hγ0, mul_pos (by linarith : (0:ℝ) < ε - 1 + 1) hγ0]

/-- DISCHARGED: Mint27's asymptotic composition degree bound, restated. -/
theorem two_mul_clog_degree_bound {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ : γ < ε / 24) {W0 : Nat} (hW0 : 1 ≤ W0) :
    ∀ᶠ n : Nat in atTop,
      2 * ((Nat.clog 2 (boundBSeq ε n * W0 + 1) : Nat) : ℝ) *
        ((boundBSeq ε n * W0 : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ) ≤
      (n : ℝ) ^ (1 - ε / 6) :=
  Mint27.eventually_two_clog_mul_rpow_le hε0 hε1 hγ0 hγ hW0

/-! ## B2. Composition degree bounds (discharged) -/

/-- DISCHARGED: composing an `F`-Boolean function of `L` bits with degree-`D`
    bit polynomials costs degree `≤ L * D` (Mint27's `deg_gateComposeBoolFn`). -/
theorem compose_degree_le {ι : Type*} [DecidableEq ι] {L D : Nat}
    (F : (Fin L → Bool) → Bool) {Q : Fin L → PolyF2Gate ι}
    (hQ : ∀ k, (Q k).DegreeBound D) :
    (Mint27.gateComposeBoolFn L F Q).DegreeBound (L * D) :=
  Mint27.deg_gateComposeBoolFn F hQ

/-- DISCHARGED: literal substitution never increases degree (Mint27's
    `deg_gateSubstLit`). -/
theorem subst_degree_le {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (f : ι → Option (Option ι')) {P : PolyF2Gate ι} {d : Nat}
    (hd : P.DegreeBound d) :
    (Mint27.gateSubstLit f P).DegreeBound d :=
  Mint27.deg_gateSubstLit f hd

/-- DISCHARGED (two-side union bound arithmetic): `2 * err → 0` if `err → 0`. -/
theorem two_side_error {e : Nat → ℝ} (he : Tendsto e atTop (nhds 0)) :
    Tendsto (fun n => 2 * e n) atTop (nhds 0) := by
  simpa using (tendsto_const_nhds.mul he)

/-! ## B3. Error amplification (discharged) -/

/-- DISCHARGED: RS-OR pointwise error `(1/2)^k → 0` (repetition kills error). -/
theorem rs_error_tends_zero :
    Tendsto (fun k : Nat => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- DISCHARGED: Mint27's Razborov–Smolensky `OR` error bound, restated. -/
theorem rs_or_error (m k : Nat) (x : Fin m → Bool) :
    (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤
      (((Finset.univ : Finset (Fin k → (Fin m → Bool))).filter
        (fun r => (Mint27.rsORGate r).eval (oneHotVec x) = Mint27.orBit x)).card : ℝ) /
      (Fintype.card (Fin k → (Fin m → Bool)) : ℝ) :=
  Mint27.razborovSmolensky_OR m k x

/-! ## The single remaining filed sub-lemma (NAMED, uninhabited) -/

/-- NAMED (the Alman–Williams 2015 symmetric-threshold step; NOT proved, no
    instance claimed; reduce-loop CAPPED here). Per-sum-bit pointwise
    approximation: for each bit index `k : Fin (m+1)` separately, `≥ 1 - err m`
    of the `Rr` random choices compute bit `k` of `oneHotSumBits m x`, with
    `(m+1) * err m → 0` (AW 2015 obtains `err = 2^{-Ω(√m)}`, far inside this
    budget). This is the minimal remaining cited statement: everything below
    it in the proof (union bound, composition, synthesis) is discharged. -/
def RemainingField_SymmThresholdBits (γ : ℝ) : Prop :=
  ∃ (err : Nat → ℝ),
    Tendsto (fun m : Nat => (m + 1 : ℝ) * err m) atTop (nhds 0) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (D Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2)),
        (∀ r k, (P r k).DegreeBound D) ∧
        (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
        ∀ (x : Fin m → Bool) (k : Fin (m + 1)),
          (1 : ℝ) - err m ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r k).eval (oneHotVec x) = oneHotSumBits m x k)).card : ℝ) /
              (Rr : ℝ)

/-! ## B4. Union bound over bits + synthesis (discharged, conditional) -/

/-- DISCHARGED (union bound over the `m+1` bits): per-bit error `err m` with
    `(m+1) * err m → 0` yields the vector `1hotSUM` engine with error
    `err' m = (m+1) * err m`. Degree is unchanged (`D` already covers every
    bit). Hence `RemainingField_SymmThresholdBits γ` implies Mint27's capped
    `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`. -/
theorem tilde_of_remainingField {γ : ℝ}
    (h : RemainingField_SymmThresholdBits γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ := by
  classical
  obtain ⟨err, herr_tendsto, herr_ev⟩ := h
  refine ⟨fun m : Nat => (m + 1 : ℝ) * err m, herr_tendsto, herr_ev.mono fun m hm => ?_⟩
  obtain ⟨D, Rr, hRr, P, hdeg, hD, hbits⟩ := hm
  refine ⟨D, Rr, hRr, P, hdeg, hD, fun x => ?_⟩
  set Good : Finset (Fin Rr) :=
    (Finset.univ : Finset (Fin Rr)).filter
      (fun r => (fun k => (P r k).eval (oneHotVec x)) = oneHotSumBits m x)
    with hGoodDef
  set BadVec : Finset (Fin Rr) :=
    (Finset.univ : Finset (Fin Rr)).filter
      (fun r => (fun k => (P r k).eval (oneHotVec x)) ≠ oneHotSumBits m x)
    with hBadVecDef
  have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hcard_sum : Good.card + BadVec.card = Rr := by
    rw [hGoodDef, hBadVecDef]
    have h := Finset.card_filter_add_card_filter_not
      (p := fun r => (fun k => (P r k).eval (oneHotVec x)) = oneHotSumBits m x)
      (s := (Finset.univ : Finset (Fin Rr)))
    simpa [Finset.card_univ] using h
  -- per-bit bad bound: card Bad_k ≤ err * Rr
  have hbad : ∀ k : Fin (m + 1),
      (((Finset.univ : Finset (Fin Rr)).filter
        (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card : ℝ) ≤
      err m * (Rr : ℝ) := by
    intro k
    set Goodk := (Finset.univ : Finset (Fin Rr)).filter
      (fun r => (P r k).eval (oneHotVec x) = oneHotSumBits m x k) with hGk
    set Badk := (Finset.univ : Finset (Fin Rr)).filter
      (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k) with hBk
    have hsplit : Goodk.card + Badk.card = Rr := by
      rw [hGk, hBk]
      have h := Finset.card_filter_add_card_filter_not
        (p := fun r => (P r k).eval (oneHotVec x) = oneHotSumBits m x k)
        (s := (Finset.univ : Finset (Fin Rr)))
      simpa [Finset.card_univ] using h
    have h1 := hbits x k
    rw [le_div_iff₀ hRrR] at h1
    have hsplitR : (Goodk.card : ℝ) + (Badk.card : ℝ) = (Rr : ℝ) := by exact_mod_cast hsplit
    nlinarith [h1, hsplitR, hRrR]
  -- bad-vector ⊆ ⋃_k bad-bit k
  have hsubset : BadVec ⊆ (Finset.univ : Finset (Fin (m + 1))).biUnion
      (fun k => (Finset.univ : Finset (Fin Rr)).filter
        (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)) := by
    intro r hr
    rw [hBadVecDef, Finset.mem_filter] at hr
    rw [Finset.mem_biUnion]
    by_contra hnb
    apply hr.2
    funext k
    by_contra hne
    exact hnb ⟨k, Finset.mem_univ k, by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ r, hne⟩⟩
  have hcard_le : (BadVec.card : ℝ) ≤ (m + 1 : ℝ) * err m * (Rr : ℝ) := by
    have h1 : BadVec.card ≤ ((Finset.univ : Finset (Fin (m + 1))).biUnion
        (fun k => (Finset.univ : Finset (Fin Rr)).filter
          (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k))).card :=
      Finset.card_le_card hsubset
    have h2 : ((Finset.univ : Finset (Fin (m + 1))).biUnion
        (fun k => (Finset.univ : Finset (Fin Rr)).filter
          (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k))).card ≤
        ∑ k : Fin (m + 1),
          ((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card :=
      Finset.card_biUnion_le
    have h3 : (∑ k : Fin (m + 1),
        ((Finset.univ : Finset (Fin Rr)).filter
          (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card : ℝ) ≤
        (m + 1 : ℝ) * (err m * (Rr : ℝ)) := by
      have hsum_le : (∑ k : Fin (m + 1),
          ((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card : ℝ) ≤
          ∑ _k : Fin (m + 1), err m * (Rr : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        exact hbad k
      have hsum_eq : (∑ _k : Fin (m + 1), err m * (Rr : ℝ)) = (m + 1 : ℝ) * (err m * (Rr : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
      exact hsum_le.trans_eq hsum_eq
    calc (BadVec.card : ℝ)
        ≤ (((Finset.univ : Finset (Fin (m + 1))).biUnion
            (fun k => (Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k))).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ (∑ k : Fin (m + 1),
            ((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r k).eval (oneHotVec x) ≠ oneHotSumBits m x k)).card : ℝ) := by
          exact_mod_cast h2
      _ ≤ (m + 1 : ℝ) * (err m * (Rr : ℝ)) := h3
      _ = (m + 1 : ℝ) * err m * (Rr : ℝ) := by ring
  have hsumR : (Good.card : ℝ) + (BadVec.card : ℝ) = (Rr : ℝ) := by exact_mod_cast hcard_sum
  have hGoodR : (Good.card : ℝ) = (Rr : ℝ) - (BadVec.card : ℝ) := by linarith [hsumR]
  have hfinal : (1 : ℝ) - (m + 1 : ℝ) * err m ≤ (Good.card : ℝ) / (Rr : ℝ) := by
    rw [le_div_iff₀ hRrR]
    nlinarith [hcard_le, hGoodR, hRrR]
  exact hfinal

/-- DISCHARGED (end-to-end wiring): the single remaining filed sub-lemma
    closes the corrected Tier B chain — through Mint32's corrected CAPP
    witness — with no further cited engines (the LTF engine is not needed
    for the CAPP body; it is carried separately, as in Mint32). -/
theorem synthesis_from_remainingField {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat)
    (h : RemainingField_SymmThresholdBits γ) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint32.capp_corrected_of_1hot hε0 hε1 hγ0 hγ W0
    (tilde_of_remainingField h)

/-- DISCHARGED (to the corrected frontier transfer): the remaining filed
    sub-lemma also yields Mint32's corrected frontier transfer directly. -/
theorem transfer_from_remainingField {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat)
    (h : RemainingField_SymmThresholdBits γ) :
    Mint32.Transfer_corrected_to_frontier γ ε (tilde_of_remainingField h) hltf W0 :=
  Mint32.transfer_corrected_of_capp (tilde_of_remainingField h) hltf W0
    (synthesis_from_remainingField hε0 hε1 hγ0 hγ W0 h)

#print axioms rpow_mono_half
#print axioms hash_exponent_lt
#print axioms two_mul_clog_degree_bound
#print axioms compose_degree_le
#print axioms subst_degree_le
#print axioms two_side_error
#print axioms rs_error_tends_zero
#print axioms rs_or_error
#print axioms tilde_of_remainingField
#print axioms synthesis_from_remainingField
#print axioms transfer_from_remainingField

end Mint33

end FrontierB3bMint
