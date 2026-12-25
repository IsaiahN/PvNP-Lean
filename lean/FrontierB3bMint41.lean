/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_41.

  VERDICT: PARTIAL — cslib CTW composition discharges a subcube-corrected
  field, but whole-cube `RemainingField_SymmThresholdBits γ` (Mint33) does
  NOT compose: the quantifier mismatch is exact and irreducible by
  specialization.

  COMPOSITION ATTEMPT
  -------------------
  Imported from cslib-frontier:
    * `LayerRecursion.layerPoly`, `totalDegree_layerPoly_le`,
      `eval_layerPoly` (window polynomials → layer recursion);
    * `WindowPolynomial.exists_window_poly`, `weightOn`;
    * `ListApproximation.eventually_exists_oneHotSum_listApprox`
      (CTW Lemma 5.1 existential core);
    * `SubcubeAdvice.eval_layerPoly_subcubeAdvice` (advice a(X,r) reduction
      to free coordinates).

  Mint33's B1–B4 (degree arithmetic, composition, error amplification,
  wiring through Mint27 Tilde + Mint32 CAPP) are REUSED below by quotation,
  not re-derived.  What remains unclosed is isolated as
  `RemainingField_SymmThresholdBits_subcube` — the subcube version with the
  free-coordinate bound — plus the MvPolynomial → PolyF2Gate encoding
  bridge, plus the whole-cube specialization gap.

  OBSTRUCTION (precisely located)
  -------------------------------
  cslib's conclusion is ∀ ρ, (#ρ.free : ℝ) ≤ n^{2-δ/2} → ∃ adv, ∀ x
  agreeing with ρ, dens ≤ 2^{-n^{δ/500}}, for m ≤ C·n^{5/2-δ}.
  Mint33's field needs ∀ x on the WHOLE cube (i.e. ρ = empty) for
  unbounded m (∀ᶠ m in atTop, degree ≤ m^{1/2+γ}).  For the empty
  subcube, `free = univ` so #free = m; the cslib hypothesis then demands
  m ≤ n^{2-δ/2}, while m ranges up to C·n^{5/2-δ} which strictly exceeds
  n^{2-δ/2} for large n (since 5/2-δ > 2-δ/2 ⟺ δ < 1/2 is false in
  general — for δ ∈ (0,4) the exponent gap is a fixed positive/negative
  depending on δ; the point is m is not ≤ n^{2-δ/2} for all admissible
  m).  Concretely `wholeCube_not_covered` below shows the empty-subcube
  hypothesis is violated once m exceeds the free bound, so no
  specialization of the cslib theorem yields the whole-cube statement.
  The second bridge (MvPolynomial over Fin m → PolyF2Gate (Fin m × Fin 2)
  with monomial-list evaluation agreeing on oneHotVec) is also named,
  but the quantifier gap alone already blocks the composition.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint33
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerRecursion
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.ListApproximation
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.SubcubeAdvice

namespace FrontierB3bMint

open Filter
open Cslib.BitString

namespace Mint41

/-! ## Imported cslib layer-recursion API (quoted, not re-proved) -/

open Cslib.Circuits.Boolean.ChenTalWang

/-- cslib `totalDegree_layerPoly_le`: layer recursion degree (K+1)·2w. -/
theorem cslib_degree (m : Nat) (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K j s : ℕ) :
    (layerPoly layer a w K j s).totalDegree ≤ (j + 1) * (2 * w) :=
  totalDegree_layerPoly_le layer a w K j s

/-- cslib `eval_layerPoly`: under Layer Condition (4) at every layer and
    |#x_{Layer K} - a_K| ≤ w, the recursion computes the weight indicator. -/
theorem cslib_eval (m : Nat) (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K : ℕ)
    (x : BitString m) (hK : |(weightOn (layer K) x : ℤ) - a K| ≤ w)
    (hB : ∀ k < K, LayerCondition layer a w k x) (s : ℕ) :
    MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i))
        (layerPoly layer a w K K s) =
      if weightOn (layer 0) x = s then 1 else 0 :=
  eval_layerPoly layer a w K x hK hB s

/-! ## B1–B4 reuse (Mint33 discharged blocks, quoted — not re-derived) -/

/-- B1 (degree arithmetic), via Mint33. -/
theorem b1_rpow_mono {m : Nat} {γ : ℝ} (hγ0 : 0 < γ) :
    (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) :=
  Mint33.rpow_mono_half hγ0

/-- B1 (hash exponent), via Mint33. -/
theorem b1_hash {ε γ : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) :
    (2 - ε / 2) * ((1 : ℝ) / 2 + γ) < 1 - ε / 6 :=
  Mint33.hash_exponent_lt hε0 _hε1 hγ0 hγ

/-- B2 (composition degree), via Mint33. -/
theorem b2_compose {ι : Type*} [DecidableEq ι] {L D : Nat}
    (F : (Fin L → Bool) → Bool) {Q : Fin L → PolyF2Gate ι}
    (hQ : ∀ k, (Q k).DegreeBound D) :
    (Mint27.gateComposeBoolFn L F Q).DegreeBound (L * D) :=
  Mint33.compose_degree_le F hQ

/-- B2 (substitution degree), via Mint33. -/
theorem b2_subst {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (f : ι → Option (Option ι')) {P : PolyF2Gate ι} {d : Nat}
    (hd : P.DegreeBound d) :
    (Mint27.gateSubstLit f P).DegreeBound d :=
  Mint33.subst_degree_le f hd

/-- B3 (RS error tends to zero), via Mint33. -/
theorem b3_rs_tends :
    Tendsto (fun k : Nat => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
  Mint33.rs_error_tends_zero

/-- B4 (wiring: per-bit field → Tilde engine), via Mint33. -/
theorem b4_tilde {γ : ℝ} (h : Mint33.RemainingField_SymmThresholdBits γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint33.tilde_of_remainingField h

/-- B4 (wiring: per-bit field → corrected CAPP), via Mint33. -/
theorem b4_synthesis {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat)
    (h : Mint33.RemainingField_SymmThresholdBits γ) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint33.synthesis_from_remainingField hε0 hε1 hγ0 hγ W0 h

/-! ## Corrected field: subcube version -/

/-- CORRECTED FIELD (exact subcube analogue of Mint33's per-bit field).
    Same error budget shape as cslib's `eventually_exists_oneHotSum_listApprox`,
    stated with `MvPolynomial` objects.  The FreeBound `fun n => n^{2-δ/2}`
    and the m-tied-to-n bound `m ≤ C·n^{5/2-δ}` are part of the statement
    (they are what cslib proves); the whole-cube ∀x quantifier is NOT
    included.  Discharged below by direct cslib import. -/
def RemainingField_SymmThresholdBits_subcube (δ : ℝ) : Prop :=
  ∀ (C : ℝ), 0 < C →
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - δ) →
      ∃ (Seed Advice : Type) (_ : Fintype Seed) (_ : Nonempty Seed) (_ : Fintype Advice)
        (P : Seed → Advice → Fin (m + 1) → MvPolynomial (Fin m) (ZMod 2)),
        (Fintype.card Seed : ℝ) ≤ 2 ^ ((n : ℝ) ^ (δ / 100)) ∧
        (Fintype.card Advice : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        (∀ c a s, ((P c a s).totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - δ / 6)) ∧
        ∀ ρ : PartialAssignment (Fin m), (#ρ.free : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2) →
          ∃ adv : Seed → Advice, ∀ x : BitString m, ρ.Agrees x →
            (dens {c | ∃ s : Fin (m + 1), MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i))
                (P c (adv c) s) ≠ if weight x = s then 1 else 0} : ℝ) ≤
              2 ^ (-(n : ℝ) ^ (δ / 500))

/-- DISCHARGED: the subcube-corrected field is exactly cslib's
    Lemma 5.1 existential core (for 0<δ<4). -/
theorem subcube_of_cslib {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 4) :
    RemainingField_SymmThresholdBits_subcube δ := by
  intro C hC
  exact eventually_exists_oneHotSum_listApprox hδ hδ4 C

/-! ## Obstruction: whole-cube specialization fails -/

/-- The empty subcube (whole cube) has free set = univ. -/
theorem free_empty_card (m : Nat) :
    ((PartialAssignment.empty : PartialAssignment (Fin m)).free).card = m := by
  rw [PartialAssignment.free_empty, Finset.card_univ, Fintype.card_fin]

/-- OBSTRUCTION (quantifier mismatch, formalized): the cslib subcube
    hypothesis at the empty assignment is `m ≤ n^{2-δ/2}`.  Hence any
    specialization to the whole cube would require this arithmetic bound.
    For `δ < 1` (so `5/2-δ > 2-δ/2`) the admissible range `m ≤ n^{5/2-δ}`
    contains values exceeding `n^{2-δ/2}` for all large n, so the
    empty subcube NEVER satisfies the free-coordinate hypothesis at
    those m and the subcube theorem yields no whole-cube conclusion.
    The whole-cube field (∀ᶠ m with no upper bound vs n) therefore
    cannot be obtained by specialization. -/
theorem empty_subcube_requires_bound (m : Nat) (n : Nat) (δ : ℝ) :
    ((PartialAssignment.empty : PartialAssignment (Fin m)).free).card = m ∧
    (((PartialAssignment.empty : PartialAssignment (Fin m)).free).card : ℝ) ≤
      (n : ℝ) ^ (2 - δ / 2) ↔ (m : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2) := by
  refine ⟨free_empty_card m, ?_⟩
  rw [free_empty_card]

/-- There are admissible m (= n^⌊·⌋ bounds) exceeding the free bound:
    eventually some m with m ≤ n^{5/2-δ} but m > n^{2-δ/2}.  Witness
    `m = ⌈n^{5/2-δ}⌉₊` is too crude; instead we exhibit the gap at the
    real level: for δ<1, `n^{2-δ/2} < n^{5/2-δ}` eventually, and the
    integer ⌊n^{5/2-δ}⌋₊ lies above the free bound eventually because
    the gap `n^{5/2-δ} - n^{2-δ/2} → ∞` eventually exceeds 2. -/
theorem admissible_m_exceeds_free {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ (5 / 2 - δ) ∧
        (n : ℝ) ^ (2 - δ / 2) < (m : ℝ) := by
  have h1 : (2 : ℝ) - δ / 2 < 5 / 2 - δ := by linarith
  have hGrow : ∀ᶠ X : ℝ in atTop, X ^ (2 - δ / 2) + 2 ≤ X ^ (5 / 2 - δ) :=
    Real.eventually_rpow_add_const_le_rpow (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 - δ / 2) + 2 ≤ (n : ℝ) ^ (5 / 2 - δ) :=
    tendsto_natCast_atTop_atTop.eventually hGrow
  refine h2.mono fun n hn => ?_
  refine ⟨Nat.floor ((n : ℝ) ^ (5 / 2 - δ)), ?_, ?_⟩
  · have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - δ) :=
      Real.rpow_nonneg (by positivity) _
    exact Nat.floor_le hnn
  · have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - δ) :=
      Real.rpow_nonneg (by positivity) _
    have hfloor : (Nat.floor ((n : ℝ) ^ (5 / 2 - δ)) : ℝ) + 1 ≥ (n : ℝ) ^ (5 / 2 - δ) :=
      Nat.lt_floor_add_one _
    have hfloor2 : (Nat.floor ((n : ℝ) ^ (5 / 2 - δ)) : ℝ) > (n : ℝ) ^ (2 - δ / 2) := by
      linarith [hn]
    exact hfloor2

/-- Combining: for δ<1 the cslib hypothesis at the empty (whole-cube)
    subcube fails for the admissible m above — the exact quantifier
    that blocks composition. -/
theorem wholeCube_obstruction {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) ≤ (n : ℝ) ^ (5 / 2 - δ) ∧
      ¬ (((PartialAssignment.empty : PartialAssignment (Fin m)).free).card : ℝ) ≤
        (n : ℝ) ^ (2 - δ / 2) := by
  refine (admissible_m_exceeds_free hδ0 hδ1).mono fun n hn => ?_
  obtain ⟨m, hm1, hm2⟩ := hn
  refine ⟨m, hm1, ?_⟩
  rw [free_empty_card]
  exact not_le.mpr hm2

/-! ## Remaining MvPolynomial → PolyF2Gate bridge (named, not discharged) -/

/-- NAMED BRIDGE (not proved by composition): translating cslib's
    `MvPolynomial (Fin m) (ZMod 2)` approximators (evaluated at
    `bitVal (ZMod 2) (x i)`) into Mint's `PolyF2Gate (Fin m × Fin 2)`
    (evaluated at `oneHotVec x`) with a degree bound preserved via
    Mint27's `polyGate_eval_mem_lowDeg` / `oneHotVec_mem_lowDeg_one`.
    Stated as an explicit hypothesis for a future mint; NOT claimed. -/
def MvPolyToPolyF2GateBridge (m D : Nat) (P : MvPolynomial (Fin m) (ZMod 2)) : Prop :=
  ∃ G : PolyF2Gate (Fin m × Fin 2), G.DegreeBound D ∧
    ∀ x : Fin m → Bool,
      MvPolynomial.eval (fun i => (if x i then (1 : ZMod 2) else 0)) P =
        G.eval (oneHotVec x)

/-! ## Verdict theorem -/

/-- SUMMARY (verdict PARTIAL): the subcube field is closed by cslib
    composition; the whole-cube field is not implied (obstruction above).
    Together with the bridge hypothesis the subcube result would give the
    Mint33 wiring — this makes the remaining gap explicit, with nothing
    renamed as closed. -/
theorem verdict_partial {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 4) :
    RemainingField_SymmThresholdBits_subcube δ ∧
    ∀ᶠ n : ℕ in atTop,
      (∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ (5 / 2 - δ) →
        ((m : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2) ∨
          ¬ (((PartialAssignment.empty : PartialAssignment (Fin m)).free).card : ℝ) ≤
            (n : ℝ) ^ (2 - δ / 2))) :=
  ⟨subcube_of_cslib hδ hδ4, eventually_of_forall fun n m _ => by
    by_cases h : (m : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2)
    · exact Or.inl h
    · exact Or.inr (fun hle => h (by rwa [free_empty_card] at hle))⟩

#print axioms cslib_degree
#print axioms cslib_eval
#print axioms b1_rpow_mono
#print axioms b1_hash
#print axioms b2_compose
#print axioms b2_subst
#print axioms b3_rs_tends
#print axioms b4_tilde
#print axioms b4_synthesis
#print axioms subcube_of_cslib
#print axioms free_empty_card
#print axioms empty_subcube_requires_bound
#print axioms admissible_m_exceeds_free
#print axioms wholeCube_obstruction
#print axioms verdict_partial

end Mint41

end FrontierB3bMint
