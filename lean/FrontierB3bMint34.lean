/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_34 (Stage 74).

  VERDICT: PARTIAL — discharged RS/DNF building blocks + one exact named
  remaining sub-field (distinct from Mint33's capped field).

  ATTEMPT (B): a DISTINCT construction of `RemainingField_SymmThresholdBits γ`
  (Mint33, `88be76a6`) via the Razborov–Smolensky OR + DNF-expansion route
  (Smolensky-style), respecting one-loop-per-closure: Mint33 attempted the
  hash-based construction path and capped it; this run does NOT re-derive
  Mint33's discharged blocks B1–B4 (imported and reused below) but builds the
  DNF-route reduction around a NEW minimal sub-lemma.

    * DNF encoding of the sum-bit threshold function: `DNFComputes k Q` says
      the OR over the `T` DNF terms of `Q` computes sum bit `k` of
      `oneHotSumBits m x`. Exact pattern terms `dnfTermGate a` (conjunction
      of literals for pattern `a`) are discharged, and an exact width-`m`
      DNF for every sum bit is discharged (`exists_exact_DNF_width_m`).
    * RS approximation of the DNF OR: `dnfRSGate` substitutes the DNF terms
      into Mint27's RS-OR polynomial shape
      `1 + ∏_{t<k} (1 + ∑_{i∈S_t} Q_i)`. Its degree is `≤ k * w` when every
      term has degree `≤ w` (discharged), and its pointwise error is
      `≤ (1/2)^k` (discharged `dnfRS_or_error`, via the flip counting lemma
      `card_dnfLinGate_eq_zero`).
    * Union bound over the `m+1` bits: reused from Mint33
      (`tilde_of_remainingField`).
    * Wiring: `dnfField_implies_summ` (the DNF-width field implies Mint33's
      `RemainingField_SymmThresholdBits γ`, discharged) and the Mint33
      synthesis / transfer theorems.

  Remaining filed NAMED below (uninhabited, no instance claimed):

  `RemainingField_DNFThresholdWidth γ` : per sum bit, an exact DNF whose
  terms have degree (width) `w` with `k * w ≤ m^{1/2+γ}` and RS repetition
  `k` with `(1/2)^k ≤ err m`, `(m+1) * err m → 0`. The exact width-`m` DNF
  above shows the encoding itself is real; only the width/degree budget
  (the AW 2015 symmetric-threshold DNF width bound) is missing. Everything
  above it — RS-OR error, degree `k*w`, union bound, synthesis — is
  discharged below with no `True`-trivial step.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint33

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint34

/-! ## D0. Reuse of Mint33's discharged blocks (imported, not re-derived) -/

/-- REUSED (Mint33 B2): exact Boolean composition costs degree `≤ L * D`. -/
theorem compose_degree_le {ι : Type*} [DecidableEq ι] {L D : Nat}
    (F : (Fin L → Bool) → Bool) {Q : Fin L → PolyF2Gate ι}
    (hQ : ∀ k, (Q k).DegreeBound D) :
    (Mint27.gateComposeBoolFn L F Q).DegreeBound (L * D) :=
  Mint33.compose_degree_le F hQ

/-- REUSED (Mint33 B3): Mint27's RS-OR error bound, restated. -/
theorem rs_or_error (m k : Nat) (x : Fin m → Bool) :
    (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤
      (((Finset.univ : Finset (Fin k → (Fin m → Bool))).filter
        (fun r => (Mint27.rsORGate r).eval (oneHotVec x) = Mint27.orBit x)).card : ℝ) /
      (Fintype.card (Fin k → (Fin m → Bool)) : ℝ) :=
  Mint33.rs_or_error m k x

/-- REUSED (Mint33 B3): `(1/2)^k → 0`. -/
theorem rs_error_tends_zero :
    Tendsto (fun k : Nat => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
  Mint33.rs_error_tends_zero

/-! ## D1. DNF encoding of the sum-bit threshold function (discharged) -/

/-- DNF semantics: the OR over the `T` terms of `Q` computes sum bit `kbit`
    of `oneHotSumBits m x`, i.e. some term evaluates to `1` exactly on the
    inputs whose sum bit is `1`. -/
def DNFComputes {m T : Nat} (kbit : Fin (m + 1))
    (Q : Fin T → PolyF2Gate (Fin m × Fin 2)) : Prop :=
  ∀ x : Fin m → Bool,
    (∃ i, (Q i).eval (oneHotVec x) = 1) ↔ oneHotSumBits m x kbit = 1

/-- OR over the DNF terms, valued in `ZMod 2`. -/
def dnfOrBit {T m : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (x : Fin m → Bool) : ZMod 2 :=
  if ∃ i, (Q i).eval (oneHotVec x) = 1 then 1 else 0

/-- Exact conjunction (DNF term) for one pattern `a : Fin m → Bool`:
    `∏ i, (if a i then x_i else 1 + x_i)` over the one-hot variables. -/
def dnfTermGate {m : Nat} (a : Fin m → Bool) : PolyF2Gate (Fin m × Fin 2) :=
  Mint27.gateFinProd
    (fun i : Fin m => if a i then Mint27.gateVar (i, 1)
      else Mint27.gateAdd Mint27.gateOne (Mint27.gateVar (i, 1)))

theorem eval_dnfTermGate {m : Nat} (a x : Fin m → Bool) :
    (dnfTermGate a).eval (oneHotVec x) = (if x = a then 1 else 0) := by
  unfold dnfTermGate
  rw [Mint27.eval_gateFinProd]
  by_cases hxa : x = a
  · rw [hxa]
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    by_cases hai : a i = true <;>
      simp [hai, Mint27.eval_gateVar, Mint27.eval_gateAdd, Mint27.eval_gateOne, oneHotVec]
  · rw [if_neg hxa]
    have hex : ∃ i : Fin m, x i ≠ a i := by
      by_contra hall
      push Not at hall
      exact hxa (funext hall)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hai : a i
    · have hxi : x i = true := by
        cases h : x i
        · exact absurd (h.trans hai.symm) hi
        · rfl
      simp [hai, Mint27.eval_gateVar, Mint27.eval_gateAdd, Mint27.eval_gateOne,
        oneHotVec, hxi]
      decide
    · have hxi : x i = false := by
        cases h : x i
        · rfl
        · exact absurd (h.trans hai.symm) hi
      simp [hai, Mint27.eval_gateVar, oneHotVec, hxi]

theorem deg_dnfTermGate {m : Nat} (a : Fin m → Bool) :
    (dnfTermGate a).DegreeBound m := by
  unfold dnfTermGate
  have h : ∀ i : Fin m,
      (if a i then Mint27.gateVar (i, (1 : Fin 2))
        else Mint27.gateAdd Mint27.gateOne (Mint27.gateVar (i, (1 : Fin 2)))).DegreeBound 1 := by
    intro i
    split_ifs
    · exact Mint27.deg_gateVar (i, (1 : Fin 2)) le_rfl
    · have h1 := Mint27.deg_gateAdd (Mint27.deg_gateOne 1)
        (Mint27.deg_gateVar (i, (1 : Fin 2)) le_rfl)
      simpa only [max_self] using h1
  have hprod := Mint27.deg_gateFinProd h
  simpa using hprod

/-- DISCHARGED (exact encoding exists): every sum bit has an exact DNF of
    width `m` (pattern terms for all patterns whose sum bit is `1`, else the
    zero gate). Hence the DNF route is real; only the width budget below is
    missing. -/
theorem exists_exact_DNF_width_m (m : Nat) (kbit : Fin (m + 1)) :
    ∃ (T : Nat) (Q : Fin T → PolyF2Gate (Fin m × Fin 2)),
      (∀ i, (Q i).DegreeBound m) ∧ DNFComputes kbit Q := by
  classical
  set e := Fintype.equivFin (Fin m → Bool)
  refine ⟨Fintype.card (Fin m → Bool),
    fun i => if oneHotSumBits m (e.symm i) kbit = 1 then dnfTermGate (e.symm i)
      else Mint27.gateZero, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact deg_dnfTermGate _
    · exact Mint27.deg_gateZero m
  · intro x
    constructor
    · rintro ⟨i, hi⟩
      dsimp only at hi
      by_cases hbit : oneHotSumBits m (e.symm i) kbit = 1
      · have hev : (dnfTermGate (e.symm i)).eval (oneHotVec x) = 1 := by
          simpa [hbit] using hi
        rw [eval_dnfTermGate] at hev
        by_cases hxa : x = e.symm i
        · rw [hxa]; exact hbit
        · rw [if_neg hxa] at hev; exact absurd hev zero_ne_one
      · have h0 : (Mint27.gateZero : PolyF2Gate (Fin m × Fin 2)).eval (oneHotVec x) = 0 :=
          Mint27.eval_gateZero _
        rw [if_neg hbit] at hi
        exact absurd (h0 ▸ hi) zero_ne_one
    · intro hbit
      refine ⟨e x, ?_⟩
      dsimp only
      have hmem : oneHotSumBits m (e.symm (e x)) kbit = 1 := by
        rw [Equiv.symm_apply_apply]; exact hbit
      rw [if_pos hmem, Equiv.symm_apply_apply, eval_dnfTermGate]
      simp

/-! ## D2. RS approximation of the DNF OR (discharged) -/

/-- Linear form over the DNF terms selected by `s` (the RS inner gate). -/
def dnfLinGate {T m : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (s : Fin T → Bool) : PolyF2Gate (Fin m × Fin 2) :=
  Mint27.gateFinSum (fun i : Fin T => if s i then Q i else Mint27.gateZero)

theorem eval_dnfLinGate {T m : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (s : Fin T → Bool) (x : Fin m → Bool) :
    (dnfLinGate Q s).eval (oneHotVec x) =
      ∑ i : Fin T, (if s i then (Q i).eval (oneHotVec x) else 0) := by
  unfold dnfLinGate
  rw [Mint27.eval_gateFinSum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rfl
  · exact Mint27.eval_gateZero _

theorem deg_dnfLinGate {T m w : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (hQ : ∀ i, (Q i).DegreeBound w) (s : Fin T → Bool) :
    (dnfLinGate Q s).DegreeBound w := by
  unfold dnfLinGate
  apply Mint27.deg_gateFinSum
  intro i
  split_ifs
  · exact hQ i
  · exact Mint27.deg_gateZero w

/-- RS-OR polynomial over the DNF terms: `1 + ∏_{t<k} (1 + ∑_{i∈S_t} Q_i)`. -/
def dnfRSGate {T m k : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (r : Fin k → (Fin T → Bool)) : PolyF2Gate (Fin m × Fin 2) :=
  Mint27.gateAdd Mint27.gateOne
    (Mint27.gateFinProd (fun t : Fin k => Mint27.gateAdd Mint27.gateOne (dnfLinGate Q (r t))))

theorem eval_dnfRSGate {T m k : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (r : Fin k → (Fin T → Bool)) (x : Fin m → Bool) :
    (dnfRSGate Q r).eval (oneHotVec x) =
      1 + ∏ t : Fin k, (1 + (dnfLinGate Q (r t)).eval (oneHotVec x)) := by
  unfold dnfRSGate
  rw [Mint27.eval_gateAdd, Mint27.eval_gateOne, Mint27.eval_gateFinProd]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  rw [Mint27.eval_gateAdd, Mint27.eval_gateOne]

/-- DISCHARGED (degree): substituting width-`w` DNF terms into the RS-OR
    polynomial costs degree `≤ k * w`. -/
theorem deg_dnfRSGate {T m k w : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (hQ : ∀ i, (Q i).DegreeBound w) (r : Fin k → (Fin T → Bool)) :
    (dnfRSGate Q r).DegreeBound (k * w) := by
  unfold dnfRSGate
  have hprod : (Mint27.gateFinProd
      (fun t : Fin k => Mint27.gateAdd Mint27.gateOne (dnfLinGate Q (r t)))).DegreeBound (k * w) := by
    apply Mint27.deg_gateFinProd
    intro t
    have h := Mint27.deg_gateAdd (Mint27.deg_gateOne w) (deg_dnfLinGate Q hQ (r t))
    simpa only [max_self] using h
  have h := Mint27.deg_gateAdd (Mint27.deg_gateOne (k * w)) hprod
  simpa only [max_self] using h

/-- DISCHARGED (flip counting): for any DNF whose term `j0` fires at `x`,
    exactly half of the term selections `s` make the linear form vanish —
    the same involution as Mint27's `card_rsLinGate_eq_zero`, for arbitrary
    term gates. -/
theorem card_dnfLinGate_eq_zero {T m : Nat}
    (Q : Fin T → PolyF2Gate (Fin m × Fin 2)) (x : Fin m → Bool)
    {j0 : Fin T} (hj0 : (Q j0).eval (oneHotVec x) = 1) :
    2 * ((Finset.univ : Finset (Fin T → Bool)).filter
      (fun s => (dnfLinGate Q s).eval (oneHotVec x) = 0)).card = 2 ^ T := by
  classical
  set Z0 := (Finset.univ : Finset (Fin T → Bool)).filter
    (fun s => (dnfLinGate Q s).eval (oneHotVec x) = 0)
  set Z1 := (Finset.univ : Finset (Fin T → Bool)).filter
    (fun s => (dnfLinGate Q s).eval (oneHotVec x) = 1)
  have hflip_eval : ∀ s : Fin T → Bool,
      (dnfLinGate Q (Function.update s j0 (!s j0))).eval (oneHotVec x) =
        (dnfLinGate Q s).eval (oneHotVec x) + 1 := by
    intro s
    rw [eval_dnfLinGate, eval_dnfLinGate]
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun i => if Function.update s j0 (!s j0) i then (Q i).eval (oneHotVec x) else 0)
      (Finset.mem_univ j0)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun i => if s i then (Q i).eval (oneHotVec x) else 0)
      (Finset.mem_univ j0)
    rw [← hsplit1, ← hsplit2]
    have hrest : ∑ i ∈ Finset.univ.erase j0,
          (if Function.update s j0 (!s j0) i then (Q i).eval (oneHotVec x) else 0) =
        ∑ i ∈ Finset.univ.erase j0,
          (if s i then (Q i).eval (oneHotVec x) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
      rw [Function.update_of_ne hne]
    rw [hrest, Function.update_self, hj0]
    cases hs : s j0
    · simp [hs, add_comm]
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_right_comm, h11, zero_add]
  have hcard_eq : Z0.card = Z1.card := by
    refine Finset.card_bij (fun s _ => Function.update s j0 (!s j0)) ?_ ?_ ?_
    · intro s hs
      have h0 : (dnfLinGate Q s).eval (oneHotVec x) = 0 := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_eval s, h0, zero_add]
    · intro a _ b _ hab
      have hinv := congrArg (fun f => Function.update f j0 (!f j0)) hab
      simpa [flip_involutive] using hinv
    · intro s hs
      have h1 : (dnfLinGate Q s).eval (oneHotVec x) = 1 := (Finset.mem_filter.mp hs).2
      refine ⟨Function.update s j0 (!s j0), ?_, flip_involutive j0 s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_eval s, h1]
      decide
  have hdisj : Disjoint Z0 Z1 := by
    rw [Finset.disjoint_left]
    intro s h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1
    exact zero_ne_one e1
  have hunion : Z0 ∪ Z1 = Finset.univ := by
    ext s
    simp only [Z0, Z1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize hv : (dnfLinGate Q s).eval (oneHotVec x) = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htot : Z0.card + Z1.card = 2 ^ T := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-- DISCHARGED (RS error for the DNF OR): the composed gate `dnfRSGate` has
    pointwise error `≤ (1/2)^k` for the DNF OR `dnfOrBit` — the DNF-route
    analogue of Mint27's `razborovSmolensky_OR`. -/
theorem dnfRS_or_error {T m k : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (x : Fin m → Bool) :
    (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤
      (((Finset.univ : Finset (Fin k → (Fin T → Bool))).filter
        (fun r => (dnfRSGate Q r).eval (oneHotVec x) = dnfOrBit Q x)).card : ℝ) /
      (Fintype.card (Fin k → (Fin T → Bool)) : ℝ) := by
  classical
  have hcard_all : Fintype.card (Fin k → (Fin T → Bool)) = (2 ^ T) ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → (Fin T → Bool)) : ℝ) := by
    rw [hcard_all]; positivity
  by_cases hx : ∃ j0, (Q j0).eval (oneHotVec x) = 1
  · have hor : dnfOrBit Q x = 1 := by simp [dnfOrBit, hx]
    obtain ⟨j0, hj0⟩ := hx
    set Z0 : Finset (Fin T → Bool) := (Finset.univ : Finset (Fin T → Bool)).filter
      (fun s => (dnfLinGate Q s).eval (oneHotVec x) = 0)
    set Bad : Finset (Fin k → (Fin T → Bool)) :=
      Finset.univ.filter (fun r => (dnfRSGate Q r).eval (oneHotVec x) ≠ 1)
    set Good : Finset (Fin k → (Fin T → Bool)) :=
      Finset.univ.filter (fun r => (dnfRSGate Q r).eval (oneHotVec x) = 1)
    have hBad_eq : Bad = Fintype.piFinset (fun _ : Fin k => Z0) := by
      ext r
      simp only [Bad, Z0, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eval_dnfRSGate]
      constructor
      · intro hne t
        have hprod1 : (∏ s : Fin k, (1 + (dnfLinGate Q (r s)).eval (oneHotVec x))) = 1 := by
          generalize hp : (∏ s : Fin k, (1 + (dnfLinGate Q (r s)).eval (oneHotVec x))) = p at hne ⊢
          fin_cases p
          · exfalso; exact hne (by decide)
          · rfl
        have ht : 1 + (dnfLinGate Q (r t)).eval (oneHotVec x) = 1 := by
          by_contra hnt
          have ht0 : 1 + (dnfLinGate Q (r t)).eval (oneHotVec x) = 0 := by
            generalize hv : (1 + (dnfLinGate Q (r t)).eval (oneHotVec x)) = v at hnt ⊢
            fin_cases v
            · rfl
            · exact absurd rfl hnt
          have h0 : (∏ s : Fin k, (1 + (dnfLinGate Q (r s)).eval (oneHotVec x))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) ht0
          rw [h0] at hprod1
          exact zero_ne_one hprod1
        generalize hv : (dnfLinGate Q (r t)).eval (oneHotVec x) = v at ht ⊢
        fin_cases v
        · rfl
        · exfalso; exact absurd ht (by decide)
      · intro hall
        have hprod1 : (∏ s : Fin k, (1 + (dnfLinGate Q (r s)).eval (oneHotVec x))) = 1 := by
          apply Finset.prod_eq_one
          intro s _
          rw [hall s, add_zero]
        rw [hprod1]
        decide
    have hBad_card : Bad.card = Z0.card ^ k := by
      rw [hBad_eq, Fintype.card_piFinset_const]
    have hBad_mul : 2 ^ k * Bad.card = (2 ^ T) ^ k := by
      rw [hBad_card, ← mul_pow, card_dnfLinGate_eq_zero Q x hj0]
    have hcompl : Good.card + Bad.card = (2 ^ T) ^ k := by
      rw [← hcard_all, ← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not _
    rw [hor]
    change (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤ (Good.card : ℝ) / (Fintype.card (Fin k → (Fin T → Bool)) : ℝ)
    rw [hcard_all]
    have hBad_R : (Bad.card : ℝ) = ((2 ^ T : Nat) : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      have h1 : (2 : ℝ) ^ k * (Bad.card : ℝ) = ((2 ^ T : Nat) : ℝ) ^ k := by
        exact_mod_cast hBad_mul
      have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc (Bad.card : ℝ) = ((2 ^ T : Nat) : ℝ) ^ k / (2 : ℝ) ^ k := by
            rw [eq_div_iff h2, mul_comm]; exact h1
        _ = ((2 ^ T : Nat) : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
            rw [one_div, inv_pow, div_eq_mul_inv]
    have hGood_R : (Good.card : ℝ) = ((2 ^ T : Nat) : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) := by
      have h1 : (Good.card : ℝ) + (Bad.card : ℝ) = ((2 ^ T : Nat) : ℝ) ^ k := by
        exact_mod_cast hcompl
      linarith
    rw [show (((2 ^ T) ^ k : Nat) : ℝ) = ((2 ^ T : Nat) : ℝ) ^ k by push_cast; rfl]
    rw [hGood_R, mul_div_cancel_left₀ _ (by positivity)]
  · have hor : dnfOrBit Q x = 0 := by simp [dnfOrBit, hx]
    have hlin0 : ∀ (r : Fin k → (Fin T → Bool)) (t : Fin k),
        (dnfLinGate Q (r t)).eval (oneHotVec x) = 0 := by
      intro r t
      rw [eval_dnfLinGate]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hqi : (Q i).eval (oneHotVec x) = 1
      · exact absurd ⟨i, hqi⟩ hx
      · generalize hv : (Q i).eval (oneHotVec x) = v at hqi ⊢
        fin_cases v
        · by_cases hrt : r t i = true <;> simp [hrt] <;> rfl
        · exact absurd rfl hqi
    have hall_good : (Finset.univ : Finset (Fin k → (Fin T → Bool))).filter
        (fun r => (dnfRSGate Q r).eval (oneHotVec x) = dnfOrBit Q x) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro r _
      rw [hor, eval_dnfRSGate]
      have hprod1 : (∏ t : Fin k, (1 + (dnfLinGate Q (r t)).eval (oneHotVec x))) = 1 := by
        apply Finset.prod_eq_one
        intro t _
        rw [hlin0 r t, add_zero]
      rw [hprod1]
      decide
    rw [hall_good, Finset.card_univ, div_self (ne_of_gt hcard_pos)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith

/-! ## The single remaining filed sub-lemma (NAMED, uninhabited) -/

/-- NAMED (the DNF-route symmetric-threshold width bound; NOT proved, no
    instance claimed; reduce-loop CAPPED here). Per sum bit, an exact DNF
    whose terms have degree (width) `w` with `k * w ≤ m^{1/2+γ}`, and RS
    repetition `k` with `(1/2)^k ≤ err m`, `(m+1) * err m → 0`. The exact
    width-`m` DNF above shows the encoding is discharged; the missing
    content is exactly this width budget (AW 2015 symmetric thresholds in
    DNF form). -/
def RemainingField_DNFThresholdWidth (γ : ℝ) : Prop :=
  ∃ (err : Nat → ℝ),
    Tendsto (fun m : Nat => (m + 1 : ℝ) * err m) atTop (nhds 0) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (k w : Nat),
        (1 / 2 : ℝ) ^ k ≤ err m ∧
        (k : ℝ) * (w : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
        ∀ (kbit : Fin (m + 1)),
          ∃ (T : Nat) (Q : Fin T → PolyF2Gate (Fin m × Fin 2)),
            (∀ i, (Q i).DegreeBound w) ∧ DNFComputes kbit Q

/-! ## D3. DNF route ⇒ Mint33's capped field (discharged, conditional) -/

/-- DISCHARGED (union bound over bits is Mint33's): the DNF-width field
    implies Mint33's `RemainingField_SymmThresholdBits γ`, by padding each
    bit's DNF to a common term count, seeding the RS randomness through the
    `Fintype.equivFin` enumeration, and applying `dnfRS_or_error` pointwise
    (degree `k * w`, error `(1/2)^k ≤ err m`). -/
theorem dnfField_implies_summ {γ : ℝ}
    (h : RemainingField_DNFThresholdWidth γ) :
    Mint33.RemainingField_SymmThresholdBits γ := by
  classical
  obtain ⟨err, herr_tendsto, herr_ev⟩ := h
  refine ⟨err, herr_tendsto, herr_ev.mono fun m hm => ?_⟩
  obtain ⟨k, w, hkerr, hkw, hDNF⟩ := hm
  choose T Q hdeg hcomp using hDNF
  set Tstar : Nat := ∑ b : Fin (m + 1), T b with hTstar
  have hTle : ∀ b : Fin (m + 1), T b ≤ Tstar := by
    intro b
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (T i)) (Finset.mem_univ b)
  set Qpad : Fin (m + 1) → Fin Tstar → PolyF2Gate (Fin m × Fin 2) := fun b i =>
    if hi : i.val < T b then Q b ⟨i.val, hi⟩ else Mint27.gateZero with hQpad
  have hdegpad : ∀ b i, (Qpad b i).DegreeBound w := by
    intro b i
    simp only [hQpad]
    split_ifs
    · exact hdeg b ⟨i.val, ‹_›⟩
    · exact Mint27.deg_gateZero w
  have hcomppad : ∀ b, DNFComputes b (Qpad b) := by
    intro b x
    constructor
    · rintro ⟨i, hi⟩
      simp only [hQpad] at hi
      by_cases hit : i.val < T b
      · have hqi : (Q b ⟨i.val, hit⟩).eval (oneHotVec x) = 1 := by
          simpa [hit] using hi
        exact (hcomp b x).mp ⟨⟨i.val, hit⟩, hqi⟩
      · have h0 : (Mint27.gateZero : PolyF2Gate (Fin m × Fin 2)).eval (oneHotVec x) = 0 :=
          Mint27.eval_gateZero _
        rw [dif_neg hit] at hi
        exact absurd (h0 ▸ hi) zero_ne_one
    · intro hbit
      obtain ⟨i, hi⟩ := (hcomp b x).mpr hbit
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (hTle b)⟩, ?_⟩
      have hval : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (hTle b)⟩ : Fin Tstar).val = i.val := rfl
      simp only [hQpad]
      simpa [hval, i.isLt] using hi
  set E := Fintype.equivFin (Fin k → (Fin Tstar → Bool)) with hE
  set Rr : Nat := Fintype.card (Fin k → (Fin Tstar → Bool)) with hRr
  have hRrpos : 0 < Rr := Fintype.card_pos
  refine ⟨k * w, Rr, hRrpos,
    fun r b => dnfRSGate (Qpad b) (E.symm r), fun r b => deg_dnfRSGate (Qpad b) (hdegpad b) (E.symm r), ?_, ?_⟩
  · have hcast : ((k * w : Nat) : ℝ) = (k : ℝ) * (w : ℝ) := by push_cast; ring
    rw [hcast]; exact hkw
  · intro x b
    have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRrpos
    have hcard_eq : ((Finset.univ : Finset (Fin Rr)).filter
          (fun r => (dnfRSGate (Qpad b) (E.symm r)).eval (oneHotVec x) =
            oneHotSumBits m x b)).card =
        ((Finset.univ : Finset (Fin k → (Fin Tstar → Bool))).filter
          (fun s => (dnfRSGate (Qpad b) s).eval (oneHotVec x) =
            oneHotSumBits m x b)).card := by
      apply Finset.card_bij (fun r _ => E.symm r)
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨Finset.mem_univ _, hr.2⟩
      · intro a _ c _ hac
        exact E.symm.injective hac
      · intro s hs
        refine ⟨E s, ?_, E.symm_apply_apply s⟩
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, by simpa using hs.2⟩
    have htarget : dnfOrBit (Qpad b) x = oneHotSumBits m x b := by
      unfold dnfOrBit
      by_cases hex : ∃ i, (Qpad b i).eval (oneHotVec x) = 1
      · rw [if_pos hex, (hcomppad b x).mp hex]
      · rw [if_neg hex]
        have hne : oneHotSumBits m x b ≠ 1 := by
          intro hb
          exact hex ((hcomppad b x).mpr hb)
        generalize hv : oneHotSumBits m x b = v at hne ⊢
        fin_cases v
        · rfl
        · exact absurd rfl hne
    have hfilter_eq : ((Finset.univ : Finset (Fin k → (Fin Tstar → Bool))).filter
          (fun s => (dnfRSGate (Qpad b) s).eval (oneHotVec x) =
            oneHotSumBits m x b)) =
        ((Finset.univ : Finset (Fin k → (Fin Tstar → Bool))).filter
          (fun s => (dnfRSGate (Qpad b) s).eval (oneHotVec x) =
            dnfOrBit (Qpad b) x)) := by
      congr 1
      ext s
      simp [htarget]
    have hRS := dnfRS_or_error (k := k) (Qpad b) x
    rw [hfilter_eq] at hcard_eq
    rw [hcard_eq]
    have hcardR : (Fintype.card (Fin k → (Fin Tstar → Bool)) : ℝ) = (Rr : ℝ) := rfl
    rw [hcardR] at hRS
    linarith [hRS, hkerr]

/-! ## D4. Wiring to the corrected Tier B chain (discharged, conditional) -/

/-- DISCHARGED: the DNF-route field yields Mint27's corrected `Õ(√m)`
    `1hotSUM` engine, through Mint33's union bound. -/
theorem tilde_of_dnfField {γ : ℝ}
    (h : RemainingField_DNFThresholdWidth γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint33.tilde_of_remainingField (dnfField_implies_summ h)

/-- DISCHARGED (end-to-end wiring): the DNF-route field closes the corrected
    Tier B chain through Mint32's corrected CAPP witness. -/
theorem synthesis_from_dnfField {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat)
    (h : RemainingField_DNFThresholdWidth γ) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint33.synthesis_from_remainingField hε0 hε1 hγ0 hγ W0 (dnfField_implies_summ h)

/-- DISCHARGED (corrected frontier transfer). -/
theorem transfer_from_dnfField {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat)
    (h : RemainingField_DNFThresholdWidth γ) :
    Mint32.Transfer_corrected_to_frontier γ ε (tilde_of_dnfField h) hltf W0 :=
  Mint33.transfer_from_remainingField hε0 hε1 hγ0 hγ hltf W0 (dnfField_implies_summ h)

#print axioms compose_degree_le
#print axioms rs_or_error
#print axioms rs_error_tends_zero
#print axioms eval_dnfTermGate
#print axioms deg_dnfTermGate
#print axioms exists_exact_DNF_width_m
#print axioms eval_dnfLinGate
#print axioms deg_dnfLinGate
#print axioms eval_dnfRSGate
#print axioms deg_dnfRSGate
#print axioms card_dnfLinGate_eq_zero
#print axioms dnfRS_or_error
#print axioms dnfField_implies_summ
#print axioms tilde_of_dnfField
#print axioms synthesis_from_dnfField
#print axioms transfer_from_dnfField

end Mint34

end FrontierB3bMint
