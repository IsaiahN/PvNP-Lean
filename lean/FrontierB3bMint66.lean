/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_66
  (`WindowPointwiseLink65` closure attempt — the final threading step):

  Mint65 discharged the window-event facts (sampled-window bad fraction
  `≤ ε/4` in budget form, layer tails) and the wiring `window_gives_good65`
  (pointwise link ⇒ per-bit `≥ 1 − ε` good fraction).  Mint63 discharged
  the product reduction `product_good_fraction63` and the composed
  selector/interpolation panel (`selector_mul_thr63`,
  `selector_mul_window63`, `composed_correct63`, `interp_thr63`,
  `composedDegree63`).  Mint54 discharged the chain assembly → tilde →
  Mint32 corrected CAPP from the recursive construction.  This mint
  threads those three discharged panels into the final one-step
  pointwise link:

  * (a) pointwise correctness of the interpolated/composed family on
    window-good coins (DISCHARGED as a reduction): the composed gate
    `Mint63.composedGate63 A B G` computes `thrBit` whenever the NEAR
    input fires `A = 0` and the subfamily/interpolator panel is correct
    (both AW15 orientations, `composed_on_window_thr66` /
    `composed_on_window_win66` / `composed_correct_on_window66` via
    Mint63's selector theorems), and the interpolator carries `thrBit`
    on the weight window (`interp_carries_thr66` via
    `Mint63.interp_thr_value63`), with composed degree `≤ 2D + r`
    (`composed_degree66` via `Mint63.composedDegree63`).  This is the
    Mint63 panel consumed by application.
  * (b) error additivity into the detectable `∀ x` claim (DISCHARGED):
    on window-good coins pointwise correctness + the discharged
    window-good fraction (`Mint65.window_good_frac65`) give the
    per-bit `≥ 1 − ε` good fraction (`window_pointwise_good_allx66`,
    via `Mint65.window_gives_good65`); on the product coin space the
    same transfer is `product_pointwise66` (Mint63's
    `product_good_fraction63`); and the `∀ x` window-good fraction
    itself is `window_good_frac_allx66`.  The Mint54 chain binding is
    threaded as `synthesis_threading66` (by application of
    `Mint54.synthesisOfThreading`).

  WHAT REMAINS, exactly: the single analytic sub-step
  `SampledWeightToWindow66` — on window-good coins the sampled weight
  really makes the NEAR input `A = 0` (and the subfamily draws correct),
  so that the discharged panel above yields `thrBit`.  Its AW15-strength
  uniform form (`UniformWindowPointwise66`, family fixed *before* `x`)
  is the genuine remaining field: the transfer from sampled weight
  inside the window to threshold-bit recovery exceeds this loop, and
  the weakened per-`(j,x)` form `WindowPointwiseLink66` (Mint65's
  `WindowPointwiseLink65`) is not closed by an `x`-dependent
  constant-gate cheat.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint65
import FrontierB3bMint63

namespace FrontierB3bMint

namespace Mint66

/-! ## Named sub-fields (the analytic input that remains) -/

/-- NAMED FIELD `WindowPointwiseLink66` (the weakened per-`(j,x)` form):
    Mint65's `WindowPointwiseLink65` — on window-good coins the composed
    gate computes `thrBit j x` pointwise, with the family allowed to
    depend on `x`.  This is the reduction target of the discharged
    panels above; its AW15-strength uniform form is below. -/
def WindowPointwiseLink66 : Prop :=
  Mint65.WindowPointwiseLink65

/-- NAMED FIELD `SampledWeightToWindow66` (the single analytic sub-step,
    NOT discharged): window-good sampled weight makes the NEAR input
    fire `A = 0` and the subfamily draws correct, so the discharged
    selector/interpolator panel yields `thrBit`.  Concretely: for the
    composed triple `(A,B,G)` presented by the construction, every
    window-good coin `σ` has `A.eval (oneHotVec x) = 0` and the
    disjunctive panel of `composed_correct_on_window66`.  This is the
    AW15 §3 window-filter restriction. -/
def SampledWeightToWindow66 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (A B G : PolyF2Gate (Fin n × Fin 2)),
        ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n), Mint65.windowGood n ε x σ →
          A.eval (oneHotVec x) = 0 ∧
          ((B.eval (oneHotVec x) = Mint43.thrBit j x ∧ G.eval (oneHotVec x) = 1) ∨
           (B.eval (oneHotVec x) = 1 ∧ G.eval (oneHotVec x) = Mint43.thrBit j x))

/-- NAMED FIELD `UniformWindowPointwise66` (NOT discharged — the
    AW15-strength uniform form `AW15_AssemblyThreading_core` needs):
    a shared family fixed BEFORE the input, pointwise correct on every
    window-good coin with `thrBit`, degree `≤ D`.  This is the genuine
    remaining sub-step: `SampledWeightToWindow66` + the discharged
    panel gives it pointwise, and the uniform quantifier order is what
    the assembly threading (Mint54's `AW15_AssemblyThreading`) needs. -/
def UniformWindowPointwise66 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool)
        (σ : Fin (Mint57.ceilDiv10 n) → Fin n), Mint65.windowGood n ε x σ →
          (P σ j).eval (oneHotVec x) = Mint43.thrBit j x

/-! ## (a) Pointwise correctness of the composed/interpolated family on window-good coins -/

/-- DISCHARGED (pointwise, orientation 1): in the window (`A = 0`,
    subfamily bit `B = thrBit`, interpolator `G = 1`) the composed gate
    computes `thrBit` — Mint63's `selector_mul_thr63` by application. -/
theorem composed_on_window_thr66 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = t) (hG : G.eval v = 1) :
    (Mint63.composedGate63 A B G).eval v = t :=
  Mint63.selector_mul_thr63 hA hB hG

/-- DISCHARGED (pointwise, orientation 2): the NEAR selector is `1` in
    the window (`A = 0, B = 1`) and the interpolator carries `thrBit`. -/
theorem composed_on_window_win66 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = 1) (hG : G.eval v = t) :
    (Mint63.composedGate63 A B G).eval v = t :=
  Mint63.selector_mul_window63 hA hB hG

/-- DISCHARGED (the full window panel): on any window-good coin
    presenting the panel hypotheses, the composed gate computes
    `thrBit` pointwise — Mint63's `composed_correct63` by application. -/
theorem composed_correct_on_window66 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (h : (B.eval v = t ∧ G.eval v = 1) ∨ (B.eval v = 1 ∧ G.eval v = t)) :
    (Mint63.composedGate63 A B G).eval v = t :=
  Mint63.composed_correct63 hA h

/-- DISCHARGED (interpolator): the interpolator carries `thrBit` on the
    weight window — Mint63's `interp_thr_value63` by application
    (Mint59/Mint48 interpolation engine). -/
theorem interp_carries_thr66 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (c : Fin r → ZMod 2) (i : Fin r) (x : Fin n → Bool) {t : ZMod 2}
    (hwx : Mint43.weight x = k + i.val) (ht : c i = t) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = t :=
  Mint63.interp_thr_value63 hr hk c i x hwx ht

/-- DISCHARGED (degree): the composed gate on window-good coins has
    degree `≤ 2D + r` — Mint63's `composedDegree63` by application. -/
theorem composed_degree66 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint63.composedGate63 A B G).DegreeBound (2 * D + r) :=
  Mint63.composedDegree63 hA hB hG

/-- DISCHARGED (threading the analytic sub-step through the panel):
    `SampledWeightToWindow66` + the Mint63 panel give a composed gate
    that computes `thrBit` on every window-good coin.  This is the
    reduction `SampledWeightToWindow66` is designed to feed. -/
theorem window_panel_pointwise66 (h : SampledWeightToWindow66)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (j : Nat) (hj : j ≤ n) (x : Fin n → Bool) :
    ∃ (A B G : PolyF2Gate (Fin n × Fin 2)),
      ∀ σ, Mint65.windowGood n ε x σ →
        (Mint63.composedGate63 A B G).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨A, B, G, hpanel⟩ := h n ε hn hε0 hε4 j hj x
  exact ⟨A, B, G, fun σ hσ => composed_correct_on_window66 (hpanel σ hσ).1 (hpanel σ hσ).2⟩

/-! ## (b) Error additivity into the detectable pointwise ∀ x claim -/

/-- DISCHARGED (the `∀ x` window-good fraction): for every input `x`,
    the window-good coins are `≥ 1 − ε/2` — Mint65's
    `window_good_frac65`, restated over all `x`. -/
theorem window_good_frac_allx66 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (x : Fin n → Bool) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint65.windowGood n ε x σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint65.window_good_frac65 n hn x ε hε0 hε4

/-- DISCHARGED (the `∀ x` good-fraction claim, weakened): assuming the
    pointwise link `WindowPointwiseLink66`, every input `x` and bit
    `j` have a bounded-degree family whose pointwise-correct coins are
    `≥ 1 − ε` — Mint65's `window_gives_good65` restated with the
    `∀ j x` quantifiers made explicit (detectable pointwise claim). -/
theorem window_pointwise_good_allx66 (h : WindowPointwiseLink66)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  fun j hj x => Mint65.window_gives_good65 h n ε hn hε0 hε4 j hj x

/-- DISCHARGED (the product-space error additivity, re-exported):
    Mint63's `product_good_fraction63` — pointwise correctness outside
    the two bad sets + `ε/4 + ε/4` budgets ⇒ `≥ 1 − ε` on product coins. -/
theorem product_pointwise66 {n Rs Rt : Nat} {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hRs : 0 < Rs) (hRt : 0 < Rt) (j : Nat)
    (P : Fin Rs × Fin Rt → Nat → PolyF2Gate (Fin n × Fin 2))
    (S : Fin Rs → Prop) (B : Fin Rt → Prop) [DecidablePred S] [DecidablePred B]
    (D : Nat) (hdeg : ∀ p j, (P p j).DegreeBound D)
    (hSfrac : (((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) / (Rs : ℝ)) ≤ ε / 4)
    (hBfrac : (((Finset.univ.filter (fun i => ¬ B i)).card : ℝ) / (Rt : ℝ)) ≤ ε / 4)
    (x : Fin n → Bool)
    (hlink : ∀ (p : Fin Rs × Fin Rt), S p.1 → B p.2 →
      (P p j).eval (oneHotVec x) = Mint43.thrBit j x) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter
        (fun p => (P p j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        ((Rs * Rt : Nat) : ℝ)) ∧ (∀ p j, (P p j).DegreeBound D) :=
  Mint63.product_good_fraction63 hε0 hε4 hRs hRt j P S B D hdeg hSfrac hBfrac x hlink

/-- DISCHARGED (uniform `∀ x` error additivity): the uniform pointwise
    field implies the `∀ j x` good-fraction claim on the sampled coin
    space (window-good coins are pointwise-correct coins; their
    fraction is `≥ 1 − ε/2` by `window_good_frac_allx66`). -/
theorem uniform_pointwise_good_allx66 (h : UniformWindowPointwise66)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
  obtain ⟨P, D, hdeg, hlink⟩ := h n ε hn hε0 hε4
  intro j hj x
  refine ⟨P, D, hdeg, ?_⟩
  classical
  have hn0 : 0 < n := by omega
  have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast hn0) _
  have hsub : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint65.windowGood n ε x σ) ⊆
      (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hlink j hj x σ hσ
  have hcard : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint65.windowGood n ε x σ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfrac : ((((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint65.windowGood n ε x σ)).card : ℝ)) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
    div_le_div_of_nonneg_right hcard hR.le
  have hwg := Mint65.window_good_frac65 n hn x ε hε0 hε4
  linarith [hfrac, hwg, hε0]

/-! ## The Mint54 chain binding (consumed by application) -/

/-- DISCHARGED (concluding binding): Mint32's corrected CAPP from the
    named assembly step — Mint54's `synthesisOfThreading` by
    application (sharp → gamma → Mint43 → Mint32). -/
theorem synthesis_threading66 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint54.AW15_AssemblyThreading) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfThreading hε0 hε1 hγ0 hγ W0 h

/-- Verdict record for Mint66 (content-carrying): the composed panel
    (both orientations), the interpolator carrying `thrBit`, and the
    `∀ x` window-good fraction are discharged independently of the
    named analytic fields. -/
theorem mint66_verdict :
    (∀ {ι : Type*} [DecidableEq ι] {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2},
      A.eval v = 0 → B.eval v = t → G.eval v = 1 →
        (Mint63.composedGate63 A B G).eval v = t) ∧
    (∀ {ι : Type*} [DecidableEq ι] {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2},
      A.eval v = 0 → B.eval v = 1 → G.eval v = t →
        (Mint63.composedGate63 A B G).eval v = t) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (x : Fin n → Bool), (1 : ℝ) - ε / 2 ≤
        (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
          (fun σ => Mint65.windowGood n ε x σ)).card : ℝ) /
          ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
  ⟨fun hA hB hG => composed_on_window_thr66 hA hB hG,
   fun hA hB hG => composed_on_window_win66 hA hB hG,
   fun n hn ε hε0 hε4 x => window_good_frac_allx66 n hn ε hε0 hε4 x⟩

#print axioms composed_on_window_thr66
#print axioms composed_on_window_win66
#print axioms composed_correct_on_window66
#print axioms interp_carries_thr66
#print axioms composed_degree66
#print axioms window_panel_pointwise66
#print axioms window_good_frac_allx66
#print axioms window_pointwise_good_allx66
#print axioms product_pointwise66
#print axioms uniform_pointwise_good_allx66
#print axioms synthesis_threading66
#print axioms mint66_verdict

end Mint66

end FrontierB3bMint
