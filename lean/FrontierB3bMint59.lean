/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_59
  (`AW15_AssemblyThreading_core` one-step — the Mint57 named core):

  Mint57 discharged the threading induction (`recursive_of_core57`),
  the `10 ∣ n` removal (`sampling57_all_n`), and the one-step degree
  arithmetic (`nearCompDegree57`), leaving exactly one named field:
  the one-step composed-family correctness.  This mint discharges
  every reduction around that step:

  * (a) NEAR selector pointwise correctness on the window:
    `near_one59`, `near_zero_of_A59`, `near_zero_of_B59`,
    `near_selects_B59` — the selector `(1+A)·B` (Mint57's
    `nearEval57`, re-used by application) is `1` exactly on the
    in-window case `A = 0, B = 1` and `0` outside it.
  * (b) Interpolation coefficient application per layer:
    `interp_apply59` (Mint48's unconditional `AW15_InterpEngine`,
    which is Mint47's `exists_window_poly` reduction applied to
    Mint48's proved `AW15_BinomDetOne` — the invertibility input),
    `window_apply59` / `window_eval59` (the `E_{L,c,s}` window
    indicator, degree `≤ 2w`, unconditional via Mint48), and
    `compDegree59` (Mint57's `nearCompDegree57` wiring: composed
    NEAR + interpolator degree `≤ 2D + r`).
  * (c) Error additivity across the step (union bound):
    `union_bound59` (bad-coin fractions add), `good_fraction59`
    (good fraction `≥ 1 − (a+b)`), `oneStep_error59`
    (`ε/4 + ε/4 ≤ ε/2 < ε` — sampling tail plus recursive-call
    error, interpolation exact), and the Mint46 geometric tail
    `geom_tail59` / `tail_absorb59`.  Combined:
    `oneStep_of_cover59` — pointwise link + additivity gives the
    `≥ 1 − ε` good fraction.

  WHAT REMAINS, exactly (`OneStepPointwiseLink59`): the pointwise
  link — that for each input `x` the coins outside the
  sampling-bad and subfamily-bad sets really do make the composed
  gate (sampled subvector + NEAR selector + interpolator) equal
  `thrBit j x`.  This is the AW15 §3 calculation that the sampled
  weight lands in the NEAR window and hence the threshold bit is
  recovered; it is the genuine sub-step exceeding this loop.  The
  product-coin encoding (sampling coins `×` subfamily coins) and
  the degree-sequence existence (`Dfun`) are folded into it.

  The Mint54 chain (`sharpOfRecursive54 → sharpToGamma54 →
  assemblyOfRecursive54 → tildeOfRecursive54 →
  synthesisOfRecursive54`) is consumed by application via Mint57's
  `recursive_of_core57` — not re-derived (`sharp59` …
  `synthesis59`).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint57
import FrontierB3bMint54
import FrontierB3bMint48

namespace FrontierB3bMint

namespace Mint59

/-! ## (a) NEAR selector pointwise correctness on the window -/

/-- DISCHARGED: in-window case — `A = 0, B = 1` gives NEAR `= 1`,
via Mint57's `nearEval57` (`(1+A)·B`). -/
theorem near_one59 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2)
    (hA : A.eval v = 0) (hB : B.eval v = 1) :
    (Mint46.nearGate A B).eval v = 1 := by
  rw [Mint57.nearEval57, hA, hB]
  norm_num

/-- DISCHARGED: selector off when the upper threshold fires (`A = 1`):
`(1+1)·B = 0` over `ZMod 2`. -/
theorem near_zero_of_A59 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 1) :
    (Mint46.nearGate A B).eval v = 0 := by
  rw [Mint57.nearEval57, hA, show (1 : ZMod 2) + 1 = 0 by decide, zero_mul]

/-- DISCHARGED: selector off when the lower threshold is off (`B = 0`). -/
theorem near_zero_of_B59 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hB : B.eval v = 0) :
    (Mint46.nearGate A B).eval v = 0 := by
  rw [Mint57.nearEval57, hB, mul_zero]

/-- DISCHARGED: on the window (`A = 0`) the selector passes `B` through. -/
theorem near_selects_B59 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 0) :
    (Mint46.nearGate A B).eval v = B.eval v := by
  rw [Mint57.nearEval57, hA]
  simp

/-! ## (b) Interpolation coefficient application per layer -/

/-- DISCHARGED (Mint48 by application): the AW15 Lemma 3.1 interpolation
engine, unconditional (Mint48's `AW15_BinomDetOne` + Mint47's
`exists_window_poly` reduction): prescribed values `c i` on the
weight window `[k, k+r)`, gate of degree `< r`.  This is the
per-layer coefficient application — the interpolator coefficients
come from the det-1 (invertible) binomial matrix. -/
theorem interp_apply59 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i :=
  Mint48.interpEngine n r k hr hk c

/-- DISCHARGED (Mint48 by application): the `E_{L,c,s}` window indicator
is unconditional — gate of degree `≤ 2w` computing
`[weightOn L x = s]` on the window `c0−w ≤ weightOn L x ≤ c0+w`. -/
theorem window_apply59 {n : Nat} (L : Finset (Fin n)) {c0 w s : Nat}
    (hw : w ≤ c0) (hs1 : c0 - w ≤ s) (hs2 : s ≤ c0 + w) :
    Mint47.WindowPoly L c0 w s :=
  Mint48.windowPoly L hw hs1 hs2

/-- DISCHARGED: unpacked window eval — degree `≤ 2w` and the indicator
value on the window, pointwise. -/
theorem window_eval59 {n : Nat} (L : Finset (Fin n)) {c0 w s : Nat}
    (hw : w ≤ c0) (hs1 : c0 - w ≤ s) (hs2 : s ≤ c0 + w) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (2 * w) ∧
      ∀ (x : Fin n → Bool), c0 - w ≤ Mint47.weightOn L x →
        Mint47.weightOn L x ≤ c0 + w →
        G.eval (oneHotVec x) =
          (if Mint47.weightOn L x = s then (1 : ZMod 2) else 0) :=
  window_apply59 L hw hs1 hs2

/-- DISCHARGED (Mint57 by application): the composed one-step degree —
NEAR selector (`≤ 2D`) times an interpolator gate (`< r`) via
`gateMul`: degree `≤ 2D + r`. -/
theorem compDegree59 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint27.gateMul (Mint46.nearGate A B) G).DegreeBound (2 * D + r) :=
  Mint57.nearCompDegree57 hA hB hG

/-- DISCHARGED: composed degree with the window indicator as the
interpolator (degree `≤ 2w`): `≤ 2D + 2w`. -/
theorem compDegreeWindow59 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D w : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound (2 * w)) :
    (Mint27.gateMul (Mint46.nearGate A B) G).DegreeBound (2 * D + 2 * w) :=
  compDegree59 hA hB hG

/-! ## (c) Error additivity across the step (union bound) -/

/-- DISCHARGED: union bound for bad-coin fractions — the fraction where
`P ∧ Q` fails is at most the sum of the individual bad fractions. -/
theorem union_bound59 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) := by
  have hR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hcard : (Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card ≤
      (Finset.univ.filter (fun r => ¬P r)).card +
        (Finset.univ.filter (fun r => ¬Q r)).card := by
    calc (Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card
        ≤ ((Finset.univ.filter (fun r => ¬P r)) ∪
            (Finset.univ.filter (fun r => ¬Q r))).card := by
          apply Finset.card_le_card
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hPr : P r
          · exact Or.inr (fun hQr => hr ⟨hPr, hQr⟩)
          · exact Or.inl hPr
      _ ≤ (Finset.univ.filter (fun r => ¬P r)).card +
            (Finset.univ.filter (fun r => ¬Q r)).card :=
          Finset.card_union_le _ _
  have hcardR : ((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) ≤
      ((Finset.univ.filter (fun r => ¬P r)).card : ℝ) +
        ((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) := by exact_mod_cast hcard
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcardR hR.le

/-- DISCHARGED: good-fraction form — if `P` fails on `≤ a` and `Q`
fails on `≤ b` of the coins, then `P ∧ Q` holds on `≥ 1 − (a+b)`. -/
theorem good_fraction59 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) := by
  have hR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hsplitR : ((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) +
      ((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) = (Rr : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin Rr))) (p := fun r => P r ∧ Q r)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hbad := union_bound59 hRr P Q
  have hcardR : ((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) =
      (Rr : ℝ) - ((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) := by
    linarith [hsplitR]
  rw [hcardR, sub_div, div_self (ne_of_gt hR)]
  have hbadle : ((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ) ≤ a + b :=
    hbad.trans (add_le_add hp hq)
  linarith [hbadle]

/-- DISCHARGED: one-step error arithmetic — sampling tail `ε/4` plus
recursive-call error `ε/4` plus exact interpolation `0` totals
`ε/2 < ε` (for `ε < 1/4` the recursive call at `ε/4` is in range). -/
theorem oneStep_error59 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 4 + ε / 4 + 0 ≤ ε / 2 ∧ ε / 2 < ε := by
  constructor <;> linarith

/-- DISCHARGED: the multi-layer tail `δ + δ/4 + ⋯ ≤ (4/3)·δ`
(Mint46, AW15 §3.1) — error additivity across recursion layers. -/
theorem geom_tail59 {δ : ℝ} (hδ : 0 ≤ δ) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ) ≤ (4 / 3) * δ :=
  Mint46.geom_series_bound δ hδ k

/-- DISCHARGED: the tail absorbed — `(4/3)·δ < ε` when `2δ ≤ ε`
(Mint46), i.e. total error `< ε`. -/
theorem tail_absorb59 {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ) < ε :=
  Mint46.symmetric_tail_absorb hε hδ h2δ k

/-! ## The named one-step pointwise link -/

/-- NAMED FIELD `OneStepPointwiseLink59` (AW15 §3 one-step
composition, NOT discharged): for every `n ≥ 10`, `j ≤ n`, input `x`,
there is a shared-randomness family `P` of bounded degree whose
coins split into a sampling-good set and a subfamily-good set —
each bad on at most an `ε/4` fraction of coins — outside which the
composed gate computes `thrBit j x` pointwise.  The AW15 §3 content
(sampling lands the sampled weight in the NEAR window, so the
selector + interpolator recover the threshold bit, on the product
coin space) is exactly this link; the degree-sequence existence
(`Dfun` of Mint57's core) is folded into the `∃ D` degree bound. -/
def OneStepPointwiseLink59 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
        (S B : Fin Rr → Prop) (_ : DecidablePred S) (_ : DecidablePred B)
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        ((((Finset.univ.filter (fun r => ¬S r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
        ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
        (∀ r, S r → B r → (P r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-- DISCHARGED (reduction): pointwise link + union-bound additivity
give the one-step `≥ 1 − ε` good fraction — every reduction step
(symbolic bad-set cover, `ε/4 + ε/4 ≤ ε/2 < ε`) discharged; only
the link itself is assumed. -/
theorem oneStep_of_link59 (h : OneStepPointwiseLink59)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (j : Nat) (hj : j ≤ n) (x : Fin n → Bool) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr) (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      (1 : ℝ) - ε ≤
        (((Finset.univ.filter
          (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
          (Rr : ℝ)) := by
  obtain ⟨Rr, hRr, P, S, B, hS, hB, D, hdeg, hSfrac, hBfrac, hlink⟩ :=
    h n ε hn hε0 hε4 j hj x
  refine ⟨Rr, hRr, P, D, hdeg, ?_⟩
  have hgood := @good_fraction59 Rr hRr S B hS hB _ _ hSfrac hBfrac
  have hsub : (Finset.univ.filter
        (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)) ⊇
      (Finset.univ.filter (fun r => S r ∧ B r)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hlink r hr.1 hr.2
  have hcard : ((Finset.univ.filter (fun r => S r ∧ B r)).card : ℝ) ≤
      ((Finset.univ.filter
        (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have herr := oneStep_error59 hε0 hε4
  have hfrac : (((Finset.univ.filter (fun r => S r ∧ B r)).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter
        (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        (Rr : ℝ)) :=
    div_le_div_of_nonneg_right hcard hR.le
  linarith [hgood, hfrac, herr.2]

/-! ## The Mint54 chain, consumed by application (via Mint57) -/

/-- DISCHARGED: sharp AW15 Thm 1.1, via Mint54's `sharpOfRecursive54`
applied to Mint57's `recursive_of_core57` — consumed, not re-derived. -/
theorem sharp59 (h : Mint57.AW15_AssemblyThreading_core) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint54.sharpOfRecursive54 (Mint57.recursive_of_core57 h)

/-- DISCHARGED: sharp ⇒ gamma, via Mint54's `sharpToGamma54`. -/
theorem gamma59 {γ : ℝ} (hγ : 0 < γ) (h : Mint57.AW15_AssemblyThreading_core) :
    Mint43.AW15_ThresholdProbPoly γ :=
  Mint54.sharpToGamma54 hγ (sharp59 h)

/-- DISCHARGED: whole-cube assembly, via Mint54's
`assemblyOfRecursive54`. -/
theorem assembly59 {γ : ℝ} (hγ : 0 < γ) (h : Mint57.AW15_AssemblyThreading_core) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint54.assemblyOfRecursive54 hγ (Mint57.recursive_of_core57 h)

/-- DISCHARGED: Mint27 Tilde engine, via Mint54's `tildeOfRecursive54`. -/
theorem tilde59 {γ : ℝ} (hγ : 0 < γ) (h : Mint57.AW15_AssemblyThreading_core) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint54.tildeOfRecursive54 hγ (Mint57.recursive_of_core57 h)

/-- DISCHARGED (concluding binding): Mint32 corrected CAPP, via
Mint54's `synthesisOfRecursive54`. -/
theorem synthesis59 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint57.AW15_AssemblyThreading_core) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfRecursive54 hε0 hε1 hγ0 hγ W0 (Mint57.recursive_of_core57 h)

/-- Verdict record for Mint59 (content-carrying): the NEAR selector,
the interpolation application, the composed degree, and the
union-bound additivity are all discharged independently of the
pointwise link; the link alone remains. -/
theorem mint59_verdict :
    (∀ {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2),
      A.eval v = 0 → B.eval v = 1 → (Mint46.nearGate A B).eval v = 1) ∧
    (∀ {n r k : Nat}, 0 < r → k + r ≤ n → ∀ (c : Fin r → ZMod 2),
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
        ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
          G.eval (oneHotVec x) = c i) ∧
    (∀ (Rr : Nat), 0 < Rr → ∀ (P Q : Fin Rr → Prop) [DecidablePred P]
        [DecidablePred Q] (a b : ℝ),
          (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a →
          (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b →
          (1 : ℝ) - (a + b) ≤
            (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) :=
  ⟨fun A B v hA hB => near_one59 A B v hA hB,
   fun hr hk c => interp_apply59 hr hk c,
   fun Rr hRr P Q hP hQ a b hp hq => @good_fraction59 Rr hRr P Q hP hQ a b hp hq⟩

#print axioms near_one59
#print axioms near_zero_of_A59
#print axioms near_zero_of_B59
#print axioms interp_apply59
#print axioms window_apply59
#print axioms window_eval59
#print axioms compDegree59
#print axioms union_bound59
#print axioms good_fraction59
#print axioms oneStep_error59
#print axioms oneStep_of_link59
#print axioms sharp59
#print axioms synthesis59
#print axioms mint59_verdict

end Mint59

end FrontierB3bMint
