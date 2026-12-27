/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_120
  (`UniformPointwise119` attack: the deterministic, x-dependent
  selector route over the t-quotient — escaping Mint119's
  arbitrary-distribution no-go, which assumed an x-INDEPENDENT
  mass on the quotient):

  Mint119 certified the distribution route over the t-quotient
  dead for every reweighting: any x-independent mass `μ` on
  `Fin (s+1)` has an atom `≤ 1/2` at a window-good cube extreme.
  That no-go does NOT touch a deterministic family `P r j`,
  because there the quotient coordinate `t` is selected as a
  function OF `x` (by the gate itself), not drawn from an
  x-independent distribution.  This mint discharges exactly
  that deterministic route, with its degree cost made
  explicit:

  * THE SAMPLED-WEIGHT SELECTOR (DISCHARGED, new in this mint):
    `sampleSelector120 n r t` — the indicator, as a
    `PolyF2Gate`, of `sampleWeight x σ_r = t`, built as the
    literal substitution (Mint27 `gateSubstLit`, along
    `i ↦ (σ_r i, ·)`) of the exact indicator polynomial
    (`indicatorPoly`) of the predicate
    `[∑ i, b i = t]` on the sampled bits `b i = x (σ_r i)`.
    It evaluates to `1` iff `sampleWeight = t`, `0` otherwise
    (`selector_eval120`), at degree `≤ s = ceilDiv10 n`
    (`selector_degree120`, via `degreeBound_indicatorPoly` +
    `deg_gateSubstLit`).

  * THE DETERMINISTIC UNIFORM GATE (DISCHARGED, new in this
    mint): `uniformGate120 n eps r j`, the finite sum
    (Mint27 `gateFinSum`) over `t ∈ Fin (s+1)` of
    `selector_t * tGate119 n eps t j` (`gateMul`).  Exactly one
    summand fires at any `x` — the one at
    `t = sampleWeight x σ_r` — so the sum reads `thrBit j x`
    on every window-good `(x, r)` (`uniformGate_reads120`,
    via Mint119 `quotient_correct119`); it is a single gate
    per `(r, j)`, fixed before `x`, OUTSIDE Mint119's no-go
    (the selector is x-dependent).  Its degree is
    `≤ s + swinSup120 n eps` (`uniformGate_degree120`), where
    `swinSup120` is the sup of the slice widths — the
    selector degree `s ≈ n/10` is the visible cost.

  * THE DEGREE OBSTRUCTION, ISOLATED (NAMED, not discharged):
    a `Dfun89`-bounded uniform family follows from a
    low-degree selector (`LowDegreeSelector120`): a selector
    family of degree `Dsel` with
    `Dsel + swinSup120 n eps ≤ Dfun89 n eps`
    (`uniformPointwise120_of_selector120`).  The discharged
    selector has `Dsel = s`, and the inequality
    `s + swinSup120 ≤ Dfun89` is NOT discharged — that
    numeric/algebraic step, in selector form, is the minimal
    remaining field.  `UniformPointwise120` (definitionally
    Mint119's) is retained as the original minimal field and
    is implied by `LowDegreeSelector120`.

  Verdict: PARTIAL with named sub-fields `LowDegreeSelector120`
  (selector form of the residue; implies `UniformPointwise120`)
  and `UniformPointwise120` itself (plus numeric
  `WindowWidth120` and panel alias `ProductCoin120`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint119

namespace FrontierB3bMint

open Filter Classical

namespace Mint120

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint119's `OneStep119`. -/
def OneStep120 : Prop :=
  Mint119.OneStep119

/-- DISCHARGED: `OneStep120` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep120_iff :
    OneStep120 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint119.oneStep119_iff

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise120` (NOT
discharged): Mint119's `UniformPointwise119`. -/
def UniformPointwise120 : Prop :=
  Mint119.UniformPointwise119

/-- DISCHARGED: `UniformPointwise120` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise120_iff :
    UniformPointwise120 ↔ Mint112.PointwiseOnWindow112 :=
  Mint119.uniformPointwise119_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep120`. -/
theorem onestep120_of_uniform120 (h : UniformPointwise120) :
    OneStep120 :=
  Mint119.onestep119_of_uniform119 h

/-- NAMED SUB-FIELD `ComposedPointwise120` (NOT discharged):
Mint119's `ComposedPointwise119`. Retained as the original
alias field. -/
def ComposedPointwise120 : Prop :=
  Mint119.ComposedPointwise119

/-- DISCHARGED: `ComposedPointwise120` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise120_iff :
    ComposedPointwise120 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint119.composedPointwise119_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise120`. -/
theorem composed120_of_uniform120 (h : UniformPointwise120) :
    ComposedPointwise120 :=
  Mint119.composed119_of_uniform119 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth120` (NOT discharged):
Mint119's `WindowWidth119`. -/
def WindowWidth120 : Prop :=
  Mint119.WindowWidth119

/-- NAMED PANEL ALIAS `ProductCoin120` (NOT discharged):
Mint119's `ProductCoin119`. -/
def ProductCoin120 : Prop :=
  Mint119.ProductCoin119

/-- THE ATTEMPTED FIELD `PerCoinSelector120` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector120 : Prop :=
  Mint119.PerCoinSelector119

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector120 : ¬ PerCoinSelector120 :=
  Mint119.not_perCoinSelector119

/-! ## The sampled-weight selector (DISCHARGED, new) -/

/-- The literal substitution along the sample map `σ`:
sampled-bit variable `(i, c)` maps to the one-hot variable
`(σ i, c)`. -/
noncomputable def substOf120 {n s : Nat} (σ : Fin s → Fin n) :
    (Fin s × Fin 2) → Option (Option (Fin n × Fin 2)) :=
  fun p => some (some (σ p.1, p.2))

/-- DISCHARGED, NEW in this mint (the selector gate): the
exact indicator of `sampleWeight x σ = t`, as a gate on the
one-hot variables of `x`. -/
noncomputable def sampleSelector120 (n : Nat)
    (r : Fin (Mint111.RrCanon n)) (t : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint27.gateSubstLit (substOf120 (Mint111.σOfCanon n r))
    (indicatorPoly (fun b : Fin (Mint57.ceilDiv10 n) → Bool =>
      (∑ i, if b i then 1 else 0) = t))

/-- DISCHARGED, NEW in this mint (the selector evaluates to
the sampled-weight indicator): on `oneHotVec x`, the
selector is `1` iff `sampleWeight x σ_r = t`.  Proof: the
literal substitution evaluates as the indicator polynomial
on the sampled bits `b = fun i => x (σ_r i)`
(`eval_gateSubstLit` + `eval_indicatorPoly_oneHot`), and
`sampleWeight` is by definition the count of ones in `b`. -/
theorem selector_eval120 (n : Nat) (r : Fin (Mint111.RrCanon n))
    (x : Fin n → Bool) (t : Nat) :
    (sampleSelector120 n r t).eval (oneHotVec x) =
      (if Mint46.sampleWeight x (Mint111.σOfCanon n r) = t then 1 else 0) := by
  unfold sampleSelector120
  rw [Mint27.eval_gateSubstLit]
  have hlit : Mint27.evalLitMap (substOf120 (Mint111.σOfCanon n r))
        (oneHotVec x) =
      oneHotVec (fun i => x (Mint111.σOfCanon n r i)) := by
    funext p
    simp [Mint27.evalLitMap, substOf120, oneHotVec]
  rw [hlit, eval_indicatorPoly_oneHot]
  rfl

/-- DISCHARGED, NEW in this mint (the selector degree):
`≤ s = ceilDiv10 n` — the indicator polynomial has degree
`≤ |Fin s| = s` (`degreeBound_indicatorPoly`), and the
literal substitution preserves degree (`deg_gateSubstLit`).
The `s ≈ n/10` degree is the cost of x-dependent selection. -/
theorem selector_degree120 (n : Nat) (r : Fin (Mint111.RrCanon n))
    (t : Nat) :
    (sampleSelector120 n r t).DegreeBound (Mint57.ceilDiv10 n) := by
  unfold sampleSelector120
  have h := degreeBound_indicatorPoly
    (fun b : Fin (Mint57.ceilDiv10 n) → Bool =>
      (∑ i, if b i then 1 else 0) = t)
  have h' := Mint27.deg_gateSubstLit (substOf120 (Mint111.σOfCanon n r)) h
  simpa using h'

/-! ## The slice-width sup and the deterministic uniform gate -/

/-- The sup of the Mint117 slice widths over the quotient
`Fin (s+1)`: a common degree bound for every `tGate119`
slice. -/
noncomputable def swinSup120 (n : Nat) (ε : ℝ) : Nat :=
  Finset.sup Finset.univ
    (fun t : Fin (Mint57.ceilDiv10 n + 1) => Mint117.swinW117 n ε t.val)

/-- DISCHARGED, NEW in this mint: every quotient slice has
degree `≤ swinSup120`. -/
theorem tGate_supDegree120 (n : Nat) (ε : ℝ)
    (t : Fin (Mint57.ceilDiv10 n + 1)) (j : Nat) :
    (Mint119.tGate119 n ε t.val j).DegreeBound (swinSup120 n ε) := by
  intro s hs
  exact le_trans (Mint119.tGate_degree119 n ε t.val j s hs)
    (Finset.le_sup (f := fun u : Fin (Mint57.ceilDiv10 n + 1) =>
      Mint117.swinW117 n ε u.val) (Finset.mem_univ t))

/-- DISCHARGED, NEW in this mint (the deterministic uniform
gate): the x-dependent selection over the t-quotient — a
finite sum of `selector_t * slice_t`.  Fixed before `x`;
its Mint119-no-go escape is that `t` is chosen by the gate
as a function of `x`, not drawn x-independently. -/
noncomputable def uniformGate120 (n : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint27.gateFinSum (fun t : Fin (Mint57.ceilDiv10 n + 1) =>
    Mint27.gateMul (sampleSelector120 n r t.val)
      (Mint119.tGate119 n ε t.val j))

/-- DISCHARGED, NEW in this mint (the uniform gate's
degree): `≤ s + swinSup120 n eps` — each summand has degree
`≤ s + swinSup120` (`selector_degree120` + `tGate_supDegree120`
via `deg_gateMul`), and the finite sum preserves it
(`deg_gateFinSum`). -/
theorem uniformGate_degree120 (n : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) :
    (uniformGate120 n ε r j).DegreeBound
      (Mint57.ceilDiv10 n + swinSup120 n ε) := by
  unfold uniformGate120
  apply Mint27.deg_gateFinSum
  intro t
  exact Mint27.deg_gateMul (selector_degree120 n r t.val)
    (tGate_supDegree120 n ε t j)

/-- DISCHARGED, NEW in this mint (the uniform gate reads
`thrBit` on window-good coins): exactly one summand fires —
the one at `t = sampleWeight x σ_r` — so the sum equals that
slice's value, which is `thrBit j x` by Mint119
`quotient_correct119`.  This is the pointwise reading
`UniformPointwise120` asks for, at degree
`≤ s + swinSup120` rather than `≤ Dfun89`. -/
theorem uniformGate_reads120 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (j : Nat)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (uniformGate120 n ε r j).eval (oneHotVec x) =
      Mint43.thrBit j x := by
  set tstar : Fin (Mint57.ceilDiv10 n + 1) :=
    ⟨Mint46.sampleWeight x (Mint111.σOfCanon n r),
      by have := Mint119.sampleWeight_le119 x (Mint111.σOfCanon n r); omega⟩ with htstar
  unfold uniformGate120
  rw [Mint27.eval_gateFinSum]
  rw [Finset.sum_eq_single tstar]
  · rw [Mint27.eval_gateMul, selector_eval120 n r x tstar.val]
    have hsel : Mint46.sampleWeight x (Mint111.σOfCanon n r) = tstar.val := by
      rw [htstar]
    simp only [hsel, ite_true, one_mul]
    exact Mint119.quotient_correct119 n hn x ε hε0 hε4 r j h
  · intro t _ htne
    rw [Mint27.eval_gateMul, selector_eval120 n r x t.val]
    have hne : Mint46.sampleWeight x (Mint111.σOfCanon n r) ≠ t.val := by
      intro hbad
      apply htne
      rw [htstar]
      exact Fin.ext hbad.symm
    simp only [hne, ite_false, zero_mul]
  · intro hcon
    exact absurd (Finset.mem_univ tstar) hcon

/-! ## The low-degree selector field (the isolated residue) -/

/-- NAMED SUB-FIELD `LowDegreeSelector120` (NOT discharged):
a sampled-weight selector family, per `(n, eps)`, whose
degree `Dsel` leaves room for the slices inside `Dfun89`:
`Dsel + swinSup120 n eps ≤ Dfun89 n eps`.  The discharged
selector above has `Dsel = s`; whether a selector of the
required small degree exists is exactly the remaining
analytic step, in selector form. -/
def LowDegreeSelector120 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Dsel : Nat)
      (S : Fin (Mint111.RrCanon n) → Fin (Mint57.ceilDiv10 n + 1) →
        PolyF2Gate (Fin n × Fin 2)),
      Dsel + swinSup120 n ε ≤ Mint89.Dfun89 n ε ∧
      (∀ r t, (S r t).DegreeBound Dsel) ∧
      ∀ (r : Fin (Mint111.RrCanon n)) (t : Fin (Mint57.ceilDiv10 n + 1))
        (x : Fin n → Bool),
        (S r t).eval (oneHotVec x) =
          (if Mint46.sampleWeight x (Mint111.σOfCanon n r) = t.val
            then 1 else 0)

/-- DISCHARGED (reduction, NEW in this mint): a low-degree
selector gives `UniformPointwise120` — the same
`selector * slice` finite sum as `uniformGate120`, now with
degree `≤ Dsel + swinSup120 ≤ Dfun89`, reading `thrBit` on
window-good coins by the single-firing sum argument. -/
theorem uniformPointwise120_of_selector120
    (h : LowDegreeSelector120) : UniformPointwise120 := by
  intro n ε hn hε0 hε4
  obtain ⟨Dsel, S, hbudget, hSdeg, hSeval⟩ := h n ε hn hε0 hε4
  refine ⟨fun r j => Mint27.gateFinSum (fun t : Fin (Mint57.ceilDiv10 n + 1) =>
      Mint27.gateMul (S r t) (Mint119.tGate119 n ε t.val j)), ?_, ?_⟩
  · intro r j
    have hterm : ∀ t : Fin (Mint57.ceilDiv10 n + 1),
        (Mint27.gateMul (S r t) (Mint119.tGate119 n ε t.val j)).DegreeBound
          (Dsel + swinSup120 n ε) :=
      fun t => Mint27.deg_gateMul (hSdeg r t) (tGate_supDegree120 n ε t j)
    have hsum := Mint27.deg_gateFinSum hterm
    intro s hs
    exact le_trans (hsum s hs) hbudget
  · intro j _hj x r hwg
    set tstar : Fin (Mint57.ceilDiv10 n + 1) :=
      ⟨Mint46.sampleWeight x (Mint111.σOfCanon n r),
        by have := Mint119.sampleWeight_le119 x (Mint111.σOfCanon n r); omega⟩ with htstar
    rw [Mint27.eval_gateFinSum]
    rw [Finset.sum_eq_single tstar]
    · rw [Mint27.eval_gateMul, hSeval r tstar x]
      have hsel : Mint46.sampleWeight x (Mint111.σOfCanon n r) = tstar.val := by
        rw [htstar]
      simp only [hsel, ite_true, one_mul]
      exact Mint119.quotient_correct119 n hn x ε hε0 hε4 r j hwg
    · intro t _ htne
      rw [Mint27.eval_gateMul, hSeval r t x]
      have hne : Mint46.sampleWeight x (Mint111.σOfCanon n r) ≠ t.val := by
        intro hbad
        apply htne
        rw [htstar]
        exact Fin.ext hbad.symm
      simp only [hne, ite_false, zero_mul]
    · intro hcon
      exact absurd (Finset.mem_univ tstar) hcon

/-- DISCHARGED (reduction): `LowDegreeSelector120` implies
`OneStep120`. -/
theorem onestep120_of_selector120 (h : LowDegreeSelector120) :
    OneStep120 :=
  onestep120_of_uniform120 (uniformPointwise120_of_selector120 h)

/-- DISCHARGED (reduction): `LowDegreeSelector120` implies
the recursive construction. -/
theorem recursive120_of_selector120 (h : LowDegreeSelector120) :
    Mint46.AW15_RecursiveConstruction :=
  Mint119.recursive119_of_uniform119 (uniformPointwise120_of_selector120 h)

/-- DISCHARGED (reduction): `LowDegreeSelector120` implies
Mint42 whole-cube assembly. -/
theorem assembly120_of_selector120 {I3 : ℝ} (hI3 : 0 < I3)
    (h : LowDegreeSelector120) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint119.assembly119_of_uniform119 hI3 (uniformPointwise120_of_selector120 h)

/-! ## Carried reductions (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep120` (Mint119 by application). -/
theorem onestep120_of_uniform120' (h : UniformPointwise120) :
    OneStep120 :=
  Mint119.onestep119_of_uniform119 h

/-- DISCHARGED (reduction): the panel alias implies
`OneStep120`. -/
theorem onestep120_of_productCoin120 (h : ProductCoin120) :
    OneStep120 :=
  Mint119.onestep119_of_productCoin119 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction120 (hstep : OneStep120) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint119.construction119 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_120 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep120) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint119.assemblyVia54_119 hI3 hstep

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint119 by application). -/
theorem uniformFamilyDegreeN120 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint119.uniformFamilyDegreeN119 n

/-- Verdict record for Mint120 (content-carrying): the
selector gate and its degree, the deterministic uniform
gate and its degree, its pointwise reading on window-good
coins (escaping Mint119's x-independent-distribution no-go),
the no-go itself carried, and the selector-form residue
`LowDegreeSelector120` implying the whole chain. -/
theorem mint120_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector120) ∧
    (∀ (n : Nat) (r : Fin (Mint111.RrCanon n)) (x : Fin n → Bool) (t : Nat),
      (sampleSelector120 n r t).eval (oneHotVec x) =
        (if Mint46.sampleWeight x (Mint111.σOfCanon n r) = t then 1 else 0)) ∧
    (∀ (n : Nat) (r : Fin (Mint111.RrCanon n)) (t : Nat),
      (sampleSelector120 n r t).DegreeBound (Mint57.ceilDiv10 n)) ∧
    (∀ (n : Nat) (ε : ℝ) (r : Fin (Mint111.RrCanon n)) (j : Nat),
      (uniformGate120 n ε r j).DegreeBound
        (Mint57.ceilDiv10 n + swinSup120 n ε)) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      Mint112.WindowGood112 n x (ε / 2) r →
      (uniformGate120 n ε r j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (LowDegreeSelector120 → UniformPointwise120) ∧
    (UniformPointwise120 → OneStep120) ∧
    (ProductCoin120 → OneStep120) ∧
    (UniformPointwise120 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise120 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_perCoinSelector120,
    fun n r x t => selector_eval120 n r x t,
    fun n r t => selector_degree120 n r t,
    fun n ε r j => uniformGate_degree120 n ε r j,
    fun n hn x ε h0 h4 r j hwg => uniformGate_reads120 n hn x ε h0 h4 r j hwg,
    fun h => uniformPointwise120_of_selector120 h,
    fun h => onestep120_of_uniform120 h,
    fun h => onestep120_of_productCoin120 h,
    fun h => Mint119.recursive119_of_uniform119 h,
    fun h => Mint119.assembly119_of_uniform119 hI3 h⟩

#print axioms oneStep120_iff
#print axioms composedPointwise120_iff
#print axioms composed120_of_uniform120
#print axioms uniformPointwise120_iff
#print axioms onestep120_of_uniform120
#print axioms not_perCoinSelector120
#print axioms selector_eval120
#print axioms selector_degree120
#print axioms tGate_supDegree120
#print axioms uniformGate_degree120
#print axioms uniformGate_reads120
#print axioms uniformPointwise120_of_selector120
#print axioms onestep120_of_selector120
#print axioms recursive120_of_selector120
#print axioms assembly120_of_selector120
#print axioms onestep120_of_productCoin120
#print axioms construction120
#print axioms assemblyVia54_120
#print axioms uniformFamilyDegreeN120
#print axioms mint120_verdict

end Mint120

end FrontierB3bMint
