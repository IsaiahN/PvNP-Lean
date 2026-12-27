/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_67
  (`SampledWeightToWindow66` — the AW15 §3 window-filter restriction):

  Mint66 discharged the window-good sampled-weight fraction
  (`window_good_frac_allx66`), the composed selector/interpolator panel
  on window-good coins (`window_panel_pointwise66`, via Mint63), and the
  Mint54 chain binding (`synthesis_threading66`), leaving exactly one
  named analytic field: `SampledWeightToWindow66` (window-good sampled
  weight ⇒ NEAR selector `A = 0` + subfamily draws correct), whose
  AW15-strength uniform form is `UniformWindowPointwise66`.

  WHAT THIS MINT DOES (PARTIAL, with one named sub-field):

  * (named field, NOT discharged) `WindowFilterRestriction67` — the
    window-filter restriction itself: on every window-good coin the
    composed NEAR selector fires `A = 0` and the subfamily/interpolator
    panel of Mint66 is presented, for the composed family.  This is
    definitionally Mint66's `SampledWeightToWindow66`; the statistical
    transfer (sampled weight inside the window ⇒ threshold-window /
    NEAR-window identification) exceeds this loop and is left as the
    single named field.
  * (degree bound, DISCHARGED) every gate over `Fin n × Fin 2` has
    `DegreeBound (2*n)` (`gate_degreeBound_card67`), since every monomial
    is a subset of the `2n`-element index type.  Hence the composed gate
    has the *explicit* degree bound `2*(2n) + 2n = 6n`
    (`composed_degree67`), with no unbounded-existence cheat.
  * (reduction, DISCHARGED) `WindowFilterRestriction67` ⇒ Mint65's
    `WindowPointwiseLink65` (`filter_to_pointwiseLink67`): the constant-
    in-`σ` family `P σ j := composedGate63 A B G` with `D = 6n` is
    pointwise correct on window-good coins by Mint66's
    `composed_correct_on_window66`.  This is a genuine reduction: the
    degree bound is proved, not assumed.
  * (error additivity, DISCHARGED) `WindowFilterRestriction67` ⇒ the
    Mint66 pointwise `∀ x` claim (`filter_to_good_allx67`): per-bit
    `≥ 1 − ε` good fraction on the sampled coin space, via Mint65's
    `window_gives_good65` fed by the reduction above, and the
    window-good fraction itself (`window_good_frac_allx67` via Mint66).
    The outside-window coins are exactly the two tails
    (`window_bad_cases67`, `window_bad_fraction67`).
  * (uniform wiring, DISCHARGED modulo the uniform field) the
    AW15-strength uniform field `UniformWindowFilter67` (definitionally
    Mint66's `UniformWindowPointwise66`) ⇒ the uniform `∀ x` good
    fraction (`uniform_to_good_allx67` via Mint66's
    `uniform_pointwise_good_allx66`).  It is NOT derived from the
    per-`(j,x)` field: the uniform quantifier order (family fixed
    before `x`) is the genuine remaining strength, recorded as the
    same named field, not discharged here.
  * (chain binding, DISCHARGED) `AW15_AssemblyThreading` (Mint54) ⇒
    Mint32's corrected CAPP (`synthesis_threading67` via Mint66 /
    Mint54), and the Mint48 interpolation engine is re-exported
    unconditionally (`binomDetOne67`, `interpEngine67`).

  VERDICT: PARTIAL with the single named sub-field
  `WindowFilterRestriction67` (plus its uniform form
  `UniformWindowFilter67` for the `AW15_AssemblyThreading` strength).
  Everything else (definition, degree accounting, wiring to Mint66's
  uniform form, error additivity, Mint54 chain binding) is discharged.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint66
import FrontierB3bMint48

namespace FrontierB3bMint

namespace Mint67

/-! ## Named sub-fields (the analytic input that remains) -/

/-- NAMED FIELD `WindowFilterRestriction67` (the AW15 §3 window-filter
    restriction, NOT discharged): a sampled weight outside the
    window-filter bad set — i.e. on every window-good coin — makes the
    NEAR input fire `A = 0` and the subfamily draws correct, for the
    composed family.  Definitionally Mint66's
    `SampledWeightToWindow66`: for the composed triple `(A,B,G)`
    presented by the construction, every window-good coin `σ` has
    `A.eval (oneHotVec x) = 0` and the disjunctive subfamily/interpolator
    panel of `Mint66.composed_correct_on_window66`.  The transfer from
    sampled weight inside the window to this selector behaviour is the
    statistical argument that exceeds this loop; it is isolated here
    as the single named field. -/
def WindowFilterRestriction67 : Prop :=
  Mint66.SampledWeightToWindow66

/-- The definitional identification (reduction, no content lost). -/
theorem windowFilterRestriction67_def : WindowFilterRestriction67 =
    Mint66.SampledWeightToWindow66 := rfl

/-- NAMED FIELD `UniformWindowFilter67` (NOT discharged — the
    AW15-strength uniform form): definitionally Mint66's
    `UniformWindowPointwise66`, a shared family fixed BEFORE the input,
    pointwise correct on every window-good coin with `thrBit`, degree
    `≤ D`.  This is what `AW15_AssemblyThreading` needs; it is not
    derived from `WindowFilterRestriction67` here. -/
def UniformWindowFilter67 : Prop :=
  Mint66.UniformWindowPointwise66

/-- The definitional identification with Mint66's uniform field. -/
theorem uniformWindowFilter67_def : UniformWindowFilter67 =
    Mint66.UniformWindowPointwise66 := rfl

/-! ## Degree accounting (explicit, no unbounded cheat) -/

/-- DISCHARGED: every gate over `Fin n × Fin 2` has degree bound `2*n` —
    every monomial is a finset of the `2n`-element index type. -/
theorem gate_degreeBound_card67 {n : Nat} (G : PolyF2Gate (Fin n × Fin 2)) :
    G.DegreeBound (2 * n) := by
  intro s hs
  have hle : s.card ≤ Fintype.card (Fin n × Fin 2) := Finset.card_le_univ s
  have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by
    simp [Fintype.card_prod, mul_comm]
  omega

/-- DISCHARGED: the composed gate on window-good coins has the explicit
    degree bound `2*(2n) + 2n` — Mint66's `composed_degree66` with the
    cardinal degree bound above. -/
theorem composed_degree67 {n : Nat} (A B G : PolyF2Gate (Fin n × Fin 2)) :
    (Mint63.composedGate63 A B G).DegreeBound (2 * (2 * n) + 2 * n) :=
  Mint66.composed_degree66 (gate_degreeBound_card67 A)
    (gate_degreeBound_card67 B) (gate_degreeBound_card67 G)

/-! ## The window-filter restriction outside the window (the bad coins) -/

/-- DISCHARGED (outside-window characterisation): a coin outside the
    window-filter good set lies in one of the two sampled tails —
    sampled mean at most `μ − d` or at least `μ + d`.  This is the
    two-sided form Mint65 uses for `window_bad65`. -/
theorem window_bad_cases67 (n : Nat) (ε : ℝ) (x : Fin n → Bool)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬ Mint65.windowGood n ε x σ) :
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε ∨
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
  have h' : ¬ ((Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε) := h
  by_cases hA : (Mint43.weight x : ℝ) / n - Mint65.windowDev n ε <
      (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ)
  · exact Or.inr (le_of_not_gt (fun hB => h' ⟨hA, hB⟩))
  · exact Or.inl (le_of_not_gt hA)

/-- DISCHARGED (the window-filter bad fraction): the outside-window
    coins are `≤ ε/2` of the sample space — Mint65's `window_bad65`
    re-exported.  This is the filtering bound the restriction acts
    inside of; the selector behaviour on the complementary good set is
    the named field above. -/
theorem window_bad_fraction67 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => ¬ Mint65.windowGood n ε x σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 2 :=
  Mint65.window_bad65 n hn x ε hε0 hε4

/-- DISCHARGED (the `ε/4`-budget form): Mint65's `window_bad_quarter65`. -/
theorem window_bad_quarter67 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => ¬ Mint65.windowGood n (ε / 2) x σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint65.window_bad_quarter65 n hn x ε hε0 hε4

/-! ## The reduction: window-filter restriction ⇒ pointwise link -/

/-- DISCHARGED (threading the named field through the Mint66 panel):
    `WindowFilterRestriction67` gives the composed gate computing
    `thrBit` on every window-good coin — Mint66's
    `window_panel_pointwise66` by application. -/
theorem window_panel_pointwise67 (h : WindowFilterRestriction67)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (j : Nat) (hj : j ≤ n) (x : Fin n → Bool) :
    ∃ (A B G : PolyF2Gate (Fin n × Fin 2)),
      ∀ σ, Mint65.windowGood n ε x σ →
        (Mint63.composedGate63 A B G).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint66.window_panel_pointwise66 h n ε hn hε0 hε4 j hj x

/-- DISCHARGED (the pointwise link, degree-accounted): the named field
    gives Mint65's `WindowPointwiseLink65` — the constant-in-`σ`
    composed family with the explicit degree bound `2*(2n) + 2n`.
    This is the reduction `SampledWeightToWindow66` is designed to
    feed; the degree bound is proved from the cardinal bound, not
    assumed. -/
theorem filter_to_pointwiseLink67 (h : WindowFilterRestriction67) :
    Mint65.WindowPointwiseLink65 := by
  intro n ε hn hε0 hε4 j hj x
  obtain ⟨A, B, G, hpanel⟩ := h n ε hn hε0 hε4 j hj x
  refine ⟨fun _ _ => Mint63.composedGate63 A B G, 2 * (2 * n) + 2 * n,
    fun _ _ => composed_degree67 A B G, ?_⟩
  intro σ hσ
  exact Mint66.composed_correct_on_window66 (hpanel σ hσ).1 (hpanel σ hσ).2

/-! ## Error additivity into the detectable pointwise ∀ x claim -/

/-- DISCHARGED (the `∀ x` window-good fraction): Mint66's
    `window_good_frac_allx66` re-exported. -/
theorem window_good_frac_allx67 (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (x : Fin n → Bool) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint65.windowGood n ε x σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint66.window_good_frac_allx66 n hn ε hε0 hε4 x

/-- DISCHARGED (error additivity into Mint66's `∀ x` bound): the named
    field ⇒ per-bit `≥ 1 − ε` good fraction for every `j, x` on the
    sampled coin space — Mint66's `window_pointwise_good_allx66`
    fed by the degree-accounted reduction above. -/
theorem filter_to_good_allx67 (h : WindowFilterRestriction67)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint66.window_pointwise_good_allx66 (filter_to_pointwiseLink67 h)
    n ε hn hε0 hε4

/-! ## Wiring to Mint66's uniform form -/

/-- DISCHARGED (uniform error additivity): Mint66's uniform field
    `UniformWindowFilter67` ⇒ the uniform `∀ x` good-fraction claim —
    Mint66's `uniform_pointwise_good_allx66` by application. -/
theorem uniform_to_good_allx67 (h : UniformWindowFilter67)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint66.uniform_pointwise_good_allx66 h n ε hn hε0 hε4

/-! ## Mint48 / Mint54 reuse (discharged by application) -/

/-- DISCHARGED (Mint48): AW15 Lemma 3.2, `det = 1` unimodularity
    (`AW15_BinomDetOne`), unconditional. -/
theorem binomDetOne67 : Mint47.AW15_BinomDetOne :=
  Mint48.AW15_BinomDetOne_proved

/-- DISCHARGED (Mint48): AW15 Lemma 3.1 window interpolation, closed
    unconditionally — `Mint46.AW15_InterpEngine`. -/
theorem interpEngine67 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- DISCHARGED (concluding binding): `AW15_AssemblyThreading` (Mint54)
    ⇒ Mint32's corrected CAPP — Mint66's `synthesis_threading66` by
    application (sharp → gamma → Mint43 → Mint32).  The uniform
    window-filter field above is the per-bit input the assembly
    threading still needs; this binding is the chain it feeds. -/
theorem synthesis_threading67 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint54.AW15_AssemblyThreading) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint66.synthesis_threading66 hε0 hε1 hγ0 hγ W0 h

/-- Verdict record for Mint67 (content-carrying): the degree-accounted
    reduction to Mint65's pointwise link, the error additivity into
    the `∀ x` claim, and the uniform wiring are discharged
    independently of the named field `WindowFilterRestriction67`
    (the field is the hypothesis, not the conclusion). -/
theorem mint67_verdict :
    (∀ (h : WindowFilterRestriction67), Mint65.WindowPointwiseLink65) ∧
    (∀ (h : WindowFilterRestriction67) (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε →
      ε < 1 / 4 → ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat →
            PolyF2Gate (Fin n × Fin 2)) (D : Nat),
          (∀ r j, (P r j).DegreeBound D) ∧
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
              (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              ((n : ℝ) ^ (Mint57.ceilDiv10 n))) ∧
    (∀ (h : UniformWindowFilter67) (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε →
      ε < 1 / 4 → ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat →
            PolyF2Gate (Fin n × Fin 2)) (D : Nat),
          (∀ r j, (P r j).DegreeBound D) ∧
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
              (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
  ⟨fun h => filter_to_pointwiseLink67 h,
   fun h n ε hn hε0 hε4 => filter_to_good_allx67 h n ε hn hε0 hε4,
   fun h n ε hn hε0 hε4 => uniform_to_good_allx67 h n ε hn hε0 hε4⟩

#print axioms gate_degreeBound_card67
#print axioms composed_degree67
#print axioms window_bad_cases67
#print axioms window_bad_fraction67
#print axioms window_bad_quarter67
#print axioms window_panel_pointwise67
#print axioms filter_to_pointwiseLink67
#print axioms window_good_frac_allx67
#print axioms filter_to_good_allx67
#print axioms uniform_to_good_allx67
#print axioms binomDetOne67
#print axioms interpEngine67
#print axioms synthesis_threading67
#print axioms mint67_verdict

end Mint67

end FrontierB3bMint
