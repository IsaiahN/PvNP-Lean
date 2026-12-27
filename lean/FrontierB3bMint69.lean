/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_69
  (`UniformGluing68` — the pointwise-to-uniform family-choice swap,
  the last AW-side named step):

  WHAT THIS MINT DOES (CLOSED, option (a) — construction, no named
  field remaining):

  * (gluing construction, DISCHARGED) `uniform_gluing69` : Mint68's
    `UniformGluing68` holds unconditionally.  In fact its pointwise
    antecedent is never used: the uniform conclusion is built directly
    by exact interpolation of `thrBit` on the *full* weight range.
    `thr_gate69` gives, for every `n, j`, a single `x`-independent
    gate `G : PolyF2Gate (Fin n × Fin 2)` with `G.DegreeBound n` and
    `G.eval (oneHotVec x) = thrBit j x` for *every* `x` (not only on
    window-good coins).  The uniform family is then
    `P σ j := G_j`, `D := n`.

  * Why the full range `[0, n]` is needed, and why it works:
    Mint46's `AW15_InterpEngine` is stated only for windows
    `[k, k+r)` with `k + r ≤ n`, so it cannot cover the top weight
    `n` from `k = 0`.  But Mint47's discharged proof of that engine
    never uses the `k + r ≤ n` hypothesis (`intro n r k hr _hk c`):
    the binomial-system reduction (`Mint47.exists_interpCoeffs`,
    via Mint48's proved `AW15_BinomDetOne`) and the window evaluation
    identity (`Mint47.windowGate_interp`) are valid for any window.
    Taking `r = n + 1`, `k = 0`, `c i = [j ≤ i]` covers every
    attainable weight `0 ≤ weight x ≤ n` (`Mint51.weight_le_n`), with
    degree `r - 1 = n` (`Mint47.degreeBound_windowGate`).  No
    weight-`n` indicator correction is needed.

  * (the antecedent is vacuous, DISCHARGED as a diagnostic)
    `pointwise_antecedent_trivial69`: the per-`(j,x)` antecedent of
    `UniformGluing68` is provable for *any* target function by the
    `x`-dependent constant gate (`gateZero`/`gateOne`, degree `0`).
    Hence the "swap" is not an implication with content flowing from
    Mint67's field: `UniformGluing68` is equivalent to the uniform
    statement itself, and that statement is what is discharged here
    (by exact interpolation, above).  This also explains why the
    mint_68 note ("the weakened form is trivially satisfiable per
    `(j,x)`") does not transfer any strength to the uniform form.

  * (upgrade now unconditional, DISCHARGED) `uniform_window_filter69`:
    `Mint68.UniformWindowFilter68` holds with no hypothesis at all
    (a fortiori `Mint68.upgrade68` applies).  Downstream re-exports
    (sampled-weight stability, products/compositions preserved, error
    additivity in both forms, Mint48/Mint54 chain binding) are
    discharged by application to Mint68, now unconditional where
    Mint68 was conditional on `UniformGluing68`.

  VERDICT: CLOSED.  No named sub-field remains in this file; no
  `UniformGluingSwap69` is introduced, because the swap is discharged
  by an explicit construction rather than assumed.

  No P=NP / P!=NP claim.  Scope note: `UniformWindowFilter68` as
  formalized asks for a degree bound `D` in an existential (here
  `D = n`) and correctness only on window-good coins; the exact
  all-`x` computation proved here is stronger than that statement,
  and makes no claim about the AW15 degree budget `O(√(n log 1/ε))`.
-/
import FrontierB3bMint68
import FrontierB3bMint48
import FrontierB3bMint47
import FrontierB3bMint51

namespace FrontierB3bMint

namespace Mint69

/-! ## The exact uniform threshold gate (discharged) -/

/-- DISCHARGED (exact uniform threshold gate): for every `n, j` there
    is one `x`-independent gate of degree `≤ n` computing `thrBit j x`
    on *every* input `x`.  Proof: Mint47's binomial interpolation on
    the full weight window `[0, n+1)` — `r = n + 1`, `k = 0`,
    prescribed values `c i = [j ≤ i]` — valid because Mint47's
    reduction (`exists_interpCoeffs` via Mint48's proved det-1
    unimodularity, `windowGate_interp`, `degreeBound_windowGate`)
    does not use Mint46's `k + r ≤ n` side condition; every weight
    is `< n + 1` by `Mint51.weight_le_n`. -/
theorem thr_gate69 (n j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x := by
  classical
  set r := n + 1 with hr
  set c : Fin r → ZMod 2 := fun i => if j ≤ i.val then 1 else 0 with hc
  obtain ⟨a, ha⟩ := Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved r 0 c
  refine ⟨Mint47.windowGate (Finset.univ : Finset (Fin n)) a, ?_, ?_⟩
  · have hdeg := Mint47.degreeBound_windowGate (show 0 < r by omega)
      (Finset.univ : Finset (Fin n)) a
    simpa [hr] using hdeg
  · intro x
    have hw : Mint43.weight x ≤ n := Mint51.weight_le_n x
    have hwlt : Mint43.weight x < r := by omega
    have hev := Mint47.windowGate_interp (Finset.univ : Finset (Fin n)) 0 a c ha x
      (⟨Mint43.weight x, hwlt⟩ : Fin r) (by rw [Mint47.weightOn_univ]; simp)
    rw [hev]
    simp only [hc]
    show (if j ≤ Mint43.weight x then (1 : ZMod 2) else 0) = Mint43.thrBit j x
    rw [Mint43.thrBit]

/-- DISCHARGED (the uniform family, exact form): one family fixed
    before `x`, degree `n`, computing `thrBit` on *every* `x` and
    *every* coin `σ` (window-good or not) — the genuine
    `x`-independent bounded-degree family the quantifier swap asks
    for, obtained by `Classical.choose` on `thr_gate69` per `j`. -/
theorem uniform_exact69 (n : Nat) :
    ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      ∀ (j : Nat), ∀ (x : Fin n → Bool)
        (σ : Fin (Mint57.ceilDiv10 n) → Fin n),
          (P σ j).eval (oneHotVec x) = Mint43.thrBit j x := by
  refine ⟨fun _σ j => (thr_gate69 n j).choose, n, ?_, ?_⟩
  · intro r j
    exact (thr_gate69 n j).choose_spec.1
  · intro j x σ
    exact (thr_gate69 n j).choose_spec.2 x

/-! ## Mint68's `UniformGluing68`, discharged -/

/-- DISCHARGED (`UniformGluing68` itself): the pointwise antecedent
    is discarded — `uniform_exact69` already supplies the uniform
    family on window-good coins, with the explicit degree bound
    `D = n`.  This is option (a) of the mint_69 task: the
    quantifier-swap/gluing construction, with the error (here:
    exactness, error `0 ≤ ε`) preserved trivially since the glued
    family is correct on *all* coins. -/
theorem uniform_gluing69 : Mint68.UniformGluing68 := by
  intro n _ε _hn _hε0 _hε4 _hpoint
  obtain ⟨P, D, hdeg, hcorrect⟩ := uniform_exact69 n
  exact ⟨P, D, hdeg, fun j _hj x σ _hσ => hcorrect j x σ⟩

/-- DISCHARGED (diagnostic): the pointwise antecedent of
    `UniformGluing68` is always satisfiable — per `(j, x)` the
    constant gate for the (known, fixed) value `thrBit j x` works
    on every coin, at degree `0`.  So the antecedent carries no
    strength about uniform families; this is recorded so the
    closure above is not misread as "the swap is a general logical
    principle".  The corrected quantifier is the one in
    `uniform_exact69`: `∃ P D, ∀ j x σ, …` built explicitly, not
    swapped into existence. -/
theorem pointwise_antecedent_trivial69 (n : Nat) (ε : ℝ)
    (j : Nat) (x : Fin n → Bool) :
    ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n), Mint65.windowGood n ε x σ →
        (P σ j).eval (oneHotVec x) = Mint43.thrBit j x := by
  classical
  by_cases hc : Mint43.thrBit j x = 0
  · refine ⟨fun _σ _j => Mint27.gateZero, 0, fun r _j => Mint27.deg_gateZero 0, ?_⟩
    intro σ _hσ
    rw [Mint27.eval_gateZero, hc]
  · have hc1 : Mint43.thrBit j x = 1 := by
      have hz : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
      rcases hz (Mint43.thrBit j x) with h | h
      · exact absurd h hc
      · exact h
    refine ⟨fun _σ _j => Mint27.gateOne, 0, fun r _j => Mint27.deg_gateOne 0, ?_⟩
    intro σ _hσ
    rw [Mint27.eval_gateOne, hc1]

/-- DISCHARGED (unconditional upgrade): Mint68's uniform target
    `UniformWindowFilter68` holds with no hypothesis — Mint68's
    conditional `upgrade68` fed with the discharged gluing (the
    pointwise field it also expects is not needed, since
    `uniform_gluing69`'s proof ignores its antecedent; the present
    theorem is the direct form). -/
theorem uniform_window_filter69 : Mint68.UniformWindowFilter68 := by
  intro n ε hn hε0 hε4
  exact uniform_gluing69 n ε hn hε0 hε4 (fun j _hj x =>
    pointwise_antecedent_trivial69 n ε j x)

/-! ## Downstream re-exports (discharged, now unconditional) -/

/-- DISCHARGED (Mint68 by application): sampled-weight stability
    across the family, uniformly over `x`. -/
theorem sampled_weight_stability69 : Mint68.SampledWeightStability68 :=
  Mint68.sampled_weight_stability68

/-- DISCHARGED (Mint68 by application): explicit composed degree
    `2*(2n) + 2n` on window-good coins. -/
theorem composed_degree69 {n : Nat} (A B G : PolyF2Gate (Fin n × Fin 2)) :
    (Mint63.composedGate63 A B G).DegreeBound (2 * (2 * n) + 2 * n) :=
  Mint68.composed_degree68 A B G

/-- DISCHARGED (Mint68 by application): product-coin degree
    transfer, same `D` on `Fin Rs × Fin Rt` coins. -/
theorem product_degree69 {ι : Type*} [DecidableEq ι] {Rs Rt D : Nat}
    (P : Fin Rs → Nat → PolyF2Gate ι) (hdeg : ∀ r j, (P r j).DegreeBound D) :
    ∃ D' : Nat, ∀ (p : Fin Rs × Fin Rt) (j : Nat), (P p.1 j).DegreeBound D' :=
  Mint68.product_degree68 P hdeg

/-- DISCHARGED (Mint68 by application): product-space error
    additivity, `ε/4 + ε/4` budgets ⇒ `≥ 1 − ε` good fraction. -/
theorem product_preserved69 {n Rs Rt : Nat} {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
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
  Mint68.product_preserved68 hε0 hε4 hRs hRt j P S B D hdeg hSfrac hBfrac x hlink

/-- DISCHARGED (Mint68 by application): uniform `∀ x` error
    additivity from the (now unconditional) uniform form. -/
theorem uniform_to_good_allx69 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε)
    (hε4 : ε < 1 / 4) :
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
            (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
  Mint68.uniform_to_good_allx68 uniform_window_filter69 n ε hn hε0 hε4

/-- DISCHARGED (Mint68 by application): Mint32's corrected CAPP
    from Mint54 `AW15_AssemblyThreading`. -/
theorem synthesis_threading69 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint54.AW15_AssemblyThreading) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint68.synthesis_threading68 hε0 hε1 hγ0 hγ W0 h

/-- Verdict record for Mint69 (content-carrying): the exact uniform
    threshold gate (degree `≤ n`, all `x`), the discharged gluing,
    and the unconditional uniform window filter. -/
theorem mint69_verdict :
    (∀ (n j : Nat), ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    Mint68.UniformGluing68 ∧ Mint68.UniformWindowFilter68 :=
  ⟨thr_gate69, uniform_gluing69, uniform_window_filter69⟩

#print axioms thr_gate69
#print axioms uniform_exact69
#print axioms uniform_gluing69
#print axioms pointwise_antecedent_trivial69
#print axioms uniform_window_filter69
#print axioms sampled_weight_stability69
#print axioms composed_degree69
#print axioms product_degree69
#print axioms product_preserved69
#print axioms uniform_to_good_allx69
#print axioms synthesis_threading69
#print axioms mint69_verdict

end Mint69

end FrontierB3bMint
