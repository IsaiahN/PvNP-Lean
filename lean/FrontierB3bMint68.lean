/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_68
  (`UniformWindowFilter68` — the AW15-strength uniform statistical
  transfer, mint_67's remaining named step):

  Mint67 discharged every reduction around Mint66's pointwise
  window-filter field (`WindowFilterRestriction67`): explicit cardinal
  degree accounting (`2n` / `2*(2n) + 2n`), the outside-window two-tail
  characterisation and filtering bound (`≤ ε/2`), the degree-accounted
  reduction to Mint65's `WindowPointwiseLink65`, error additivity into
  Mint66's pointwise `∀ x` claim, and the wiring to Mint66's uniform
  form — leaving the AW15-strength uniform form
  `UniformWindowFilter67` underived from the per-`(j,x)` field.

  WHAT THIS MINT DOES (PARTIAL, with one named sub-field):

  * (named field, NOT discharged) `UniformGluing68` — the exact
    remaining sub-step: the quantifier swap that turns the per-`(j,x)`
    pointwise presentation into the one family fixed *before* `x`
    (the uniform form `AW15_AssemblyThreading` needs).  The
    sampled-weight stability of the window event across the family
    (`SampledWeightStability68`) is DISCHARGED below, but it does not
    supply this swap: a per-`(j,x)` presentation can be satisfied by
    `x`-dependent witnesses whose choice is not a single
    `x`-independent family of bounded degree, so the swap is a genuine
    extra strength.  It is isolated here as the single named field,
    not discharged, and everything else is discharged.
  * (conditional upgrade, DISCHARGED) `upgrade68` — the per-`(j,x)`
    field together with `UniformGluing68` implies the uniform form
    `UniformWindowFilter68` (definitionally Mint67's
    `UniformWindowFilter67`): the gluing hypothesis is applied to the
    pointwise presentation produced by Mint67's degree-accounted
    reduction (`filter_to_pointwiseLink67`) for the fixed `(n, ε)`.
  * (sampled weight stability across the family, DISCHARGED)
    `sampled_weight_stability68` — the window-good sampled weight
    fraction is `≥ 1 − ε/2` for *every* input `x` (Mint65's
    `window_good_frac65`); the two tails are `≤ ε/2` outside the
    window (`window_bad_fraction68` via Mint67).  This uniformity in
    `x` of the sampling bound is proved; only the family choice order
    is not.
  * (products/compositions preserved, DISCHARGED modulo the same
    field) the composed gate keeps the explicit degree bound
    (`composed_degree68` via Mint67), pointwise correctness on
    window-good coins (`composed_correct68` via Mint66's panel), the
    product-coin degree transfer (`product_degree68` via Mint63),
    and the product-space error additivity
    (`product_preserved68` via Mint66); the uniform `∀ x` error
    additivity follows from the uniform form (`uniform_to_good_allx68`
    via Mint67), and the pointwise one from the pointwise field
    (`pointwise_to_good_allx68` via Mint67).  Under the conditional
    upgrade, products and compositions are preserved verbatim: the
    same `D` works on the product family and in the selector panel.
  * (chain binding, DISCHARGED) `AW15_AssemblyThreading` (Mint54) ⇒
    Mint32's corrected CAPP (`synthesis_threading68` via Mint67),
    and the Mint48 interpolation engine is re-exported
    unconditionally (`binomDetOne68`, `interpEngine68`).

  VERDICT: PARTIAL with the single named sub-field
  `UniformGluing68` (target uniform form `UniformWindowFilter68`).
  Everything else (definitions, sampled-weight stability, conditional
  upgrade, products/compositions preserved, error additivity, Mint54
  chain binding) is discharged.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint67
import FrontierB3bMint48

namespace FrontierB3bMint

namespace Mint68

/-! ## Named sub-fields (the upgrade that remains) -/

/-- The pointwise (per-`(j,x)`) source field: definitionally Mint67's
    `WindowFilterRestriction67` (the window-filter restriction of
    AW15 §3). -/
def PointwiseWindowFilter68 : Prop :=
  Mint67.WindowFilterRestriction67

/-- The definitional identification (reduction, no content lost). -/
theorem pointwiseWindowFilter68_def : PointwiseWindowFilter68 =
    Mint67.WindowFilterRestriction67 := rfl

/-- NAMED FIELD `UniformWindowFilter68` (NOT discharged — the
    AW15-strength uniform form): definitionally Mint67's
    `UniformWindowFilter67` (Mint66's `UniformWindowPointwise66`):
    a shared family fixed BEFORE the input, pointwise correct on
    every window-good coin with `thrBit`, degree `≤ D`.  This is
    what `AW15_AssemblyThreading` needs. -/
def UniformWindowFilter68 : Prop :=
  Mint67.UniformWindowFilter67

/-- The definitional identification with Mint67's uniform field. -/
theorem uniformWindowFilter68_def : UniformWindowFilter68 =
    Mint67.UniformWindowFilter67 := rfl

/-- NAMED FIELD `UniformGluing68` (the exact remaining sub-step,
    NOT discharged): the quantifier swap itself — for fixed
    `(n, ε)`, a per-`(j,x)` pointwise presentation (each `x` may
    present its own family of degree `≤ D`) is glued into one
    family fixed *before* `x` with the same uniform degree bound.
    This is precisely the strength of `UniformWindowFilter68`
    over `PointwiseWindowFilter68`; the sampled-weight stability
    proved below does not supply it. -/
def UniformGluing68 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    (∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n), Mint65.windowGood n ε x σ →
          (P σ j).eval (oneHotVec x) = Mint43.thrBit j x) →
    ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool)
        (σ : Fin (Mint57.ceilDiv10 n) → Fin n), Mint65.windowGood n ε x σ →
          (P σ j).eval (oneHotVec x) = Mint43.thrBit j x

/-! ## Sampled weight stability across the family (discharged) -/

/-- Sampled weight stability across the family: the window-good
    sampled-weight fraction is `≥ 1 − ε/2` uniformly over *every*
    input `x` — the sampling bound does not depend on the family
    member.  This is Mint65's `window_good_frac65`. -/
def SampledWeightStability68 : Prop :=
  ∀ (n : Nat), 10 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 → ∀ (x : Fin n → Bool),
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint65.windowGood n ε x σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n))

/-- DISCHARGED (sampled weight stability): the window-good fraction
    is `≥ 1 − ε/2` for every `x` — Mint65's `window_good_frac65`
    by application. -/
theorem sampled_weight_stability68 : SampledWeightStability68 :=
  fun n hn ε hε0 hε4 x => Mint65.window_good_frac65 n hn x ε hε0 hε4

/-- DISCHARGED (the two outside-window tails, still `≤ ε/2`): the
    sampled mean is at most `μ − d` or at least `μ + d` on every
    non-window-good coin — Mint67's `window_bad_cases67` by
    application. -/
theorem window_bad_cases68 (n : Nat) (ε : ℝ) (x : Fin n → Bool)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬ Mint65.windowGood n ε x σ) :
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε ∨
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) :=
  Mint67.window_bad_cases67 n ε x σ h

/-- DISCHARGED (the filtering bound): the outside-window fraction is
    `≤ ε/2` — Mint67's `window_bad_fraction67` by application. -/
theorem window_bad_fraction68 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => ¬ Mint65.windowGood n ε x σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 2 :=
  Mint67.window_bad_fraction67 n hn x ε hε0 hε4

/-! ## The conditional upgrade: pointwise field + gluing ⇒ uniform -/

/-- DISCHARGED (the reduction the pointwise field feeds): the
    per-`(j,x)` field gives Mint65's `WindowPointwiseLink65` —
    Mint67's `filter_to_pointwiseLink67` by application. -/
theorem pointwise_to_link68 (h : PointwiseWindowFilter68) :
    Mint65.WindowPointwiseLink65 :=
  Mint67.filter_to_pointwiseLink67 h

/-- DISCHARGED (the conditional upgrade): the per-`(j,x)` field
    together with `UniformGluing68` implies the uniform form
    `UniformWindowFilter68`.  The pointwise presentation (Mint67's
    `filter_to_pointwiseLink67` for the fixed `(n, ε)`) is glued
    by `UniformGluing68` into the family fixed before `x`; the
    degree bound and the window-good pointwise correctness are
    carried through unchanged. -/
theorem upgrade68 (h : PointwiseWindowFilter68) (g : UniformGluing68) :
    UniformWindowFilter68 := by
  intro n ε hn hε0 hε4
  exact g n ε hn hε0 hε4 (Mint67.filter_to_pointwiseLink67 h n ε hn hε0 hε4)

/-! ## Products and compositions preserved (discharged) -/

/-- DISCHARGED (compositions preserved — degree): the composed gate
    on window-good coins has the explicit degree bound
    `2*(2n) + 2n` — Mint67's `composed_degree67` by application. -/
theorem composed_degree68 {n : Nat} (A B G : PolyF2Gate (Fin n × Fin 2)) :
    (Mint63.composedGate63 A B G).DegreeBound (2 * (2 * n) + 2 * n) :=
  Mint67.composed_degree67 A B G

/-- DISCHARGED (compositions preserved — correctness): on any
    window-good coin presenting the panel hypotheses, the composed
    gate computes `thrBit` pointwise — Mint66's
    `composed_correct_on_window66` by application. -/
theorem composed_correct68 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (h : (B.eval v = t ∧ G.eval v = 1) ∨ (B.eval v = 1 ∧ G.eval v = t)) :
    (Mint63.composedGate63 A B G).eval v = t :=
  Mint66.composed_correct_on_window66 hA h

/-- DISCHARGED (products preserved — degree): from a degree-`D`
    composed family on `Fin Rs` coins there is a degree-`D` product
    family on `Fin Rs × Fin Rt` coins (same gates, reindexed) —
    Mint63's `product_degree63` by application. -/
theorem product_degree68 {ι : Type*} [DecidableEq ι] {Rs Rt D : Nat}
    (P : Fin Rs → Nat → PolyF2Gate ι) (hdeg : ∀ r j, (P r j).DegreeBound D) :
    ∃ D' : Nat, ∀ (p : Fin Rs × Fin Rt) (j : Nat), (P p.1 j).DegreeBound D' :=
  Mint63.product_degree63 P hdeg

/-- DISCHARGED (products preserved — error additivity): given a
    product family whose composed gates compute `thrBit` pointwise
    outside the sampling-bad (`S`) and subfamily-bad (`B`) sets,
    sampling / subfamily bad fractions `≤ ε/4` each, and bounded
    degree, the good fraction on the product coins is `≥ 1 − ε` —
    Mint66's `product_pointwise66` by application. -/
theorem product_preserved68 {n Rs Rt : Nat} {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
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
  Mint66.product_pointwise66 hε0 hε4 hRs hRt j P S B D hdeg hSfrac hBfrac x hlink

/-! ## Error additivity (discharged modulo the named field) -/

/-- DISCHARGED (error additivity, pointwise form): the per-`(j,x)`
    field ⇒ per-bit `≥ 1 − ε` good fraction for every `j, x` on
    the sampled coin space — Mint67's `filter_to_good_allx67` by
    application. -/
theorem pointwise_to_good_allx68 (h : PointwiseWindowFilter68)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint67.filter_to_good_allx67 h n ε hn hε0 hε4

/-- DISCHARGED (error additivity, uniform form): the uniform field
    ⇒ the uniform `∀ x` good-fraction claim — Mint67's
    `uniform_to_good_allx67` by application. -/
theorem uniform_to_good_allx68 (h : UniformWindowFilter68)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint67.uniform_to_good_allx67 h n ε hn hε0 hε4

/-! ## Mint48 / Mint54 reuse (discharged by application) -/

/-- DISCHARGED (Mint48): AW15 Lemma 3.2, `det = 1` unimodularity
    (`AW15_BinomDetOne`), unconditional. -/
theorem binomDetOne68 : Mint47.AW15_BinomDetOne :=
  Mint67.binomDetOne67

/-- DISCHARGED (Mint48): AW15 Lemma 3.1 window interpolation, closed
    unconditionally — `Mint46.AW15_InterpEngine`. -/
theorem interpEngine68 : Mint46.AW15_InterpEngine :=
  Mint67.interpEngine67

/-- DISCHARGED (concluding binding): `AW15_AssemblyThreading` (Mint54)
    ⇒ Mint32's corrected CAPP — Mint67's `synthesis_threading67` by
    application (sharp → gamma → Mint43 → Mint32).  The uniform
    window-filter form above is the per-bit input the assembly
    threading still needs; this binding is the chain it feeds. -/
theorem synthesis_threading68 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint54.AW15_AssemblyThreading) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint67.synthesis_threading67 hε0 hε1 hγ0 hγ W0 h

/-- Verdict record for Mint68 (content-carrying): sampled-weight
    stability across the family is discharged (uniformly over `x`),
    the conditional upgrade is discharged, products/compositions are
    preserved, and error additivity is discharged in both forms —
    all independently of the named field `UniformGluing68` (which is
    the hypothesis, not the conclusion). -/
theorem mint68_verdict :
    SampledWeightStability68 ∧
    (∀ (_h : PointwiseWindowFilter68) (_g : UniformGluing68), UniformWindowFilter68) ∧
    (∀ (_h : UniformWindowFilter68) (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε →
      ε < 1 / 4 → ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat →
            PolyF2Gate (Fin n × Fin 2)) (D : Nat),
          (∀ r j, (P r j).DegreeBound D) ∧
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
              (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
  ⟨sampled_weight_stability68,
   fun h g => upgrade68 h g,
   fun h n ε hn hε0 hε4 => uniform_to_good_allx68 h n ε hn hε0 hε4⟩

#print axioms pointwise_to_link68
#print axioms upgrade68
#print axioms sampled_weight_stability68
#print axioms window_bad_cases68
#print axioms window_bad_fraction68
#print axioms composed_degree68
#print axioms composed_correct68
#print axioms product_degree68
#print axioms product_preserved68
#print axioms pointwise_to_good_allx68
#print axioms uniform_to_good_allx68
#print axioms binomDetOne68
#print axioms interpEngine68
#print axioms synthesis_threading68
#print axioms mint68_verdict

end Mint68

end FrontierB3bMint
