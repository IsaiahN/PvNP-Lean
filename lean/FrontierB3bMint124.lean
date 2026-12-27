/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_124
  (`UniformPointwise123` attack: a selector-free direct family
  through the panel — the last direct-AW15 analytic residue is
  isolated, not closed):

  Mint122 REFUTED the exact-selector route: any gate computing
  the sampled-weight indicator at `t = 0` exactly on all `x`
  has degree `≥ s`.  Mint123 REFUTED the single full-range
  gate at large `n` and certified every x-independent mixture
  over the `t`-quotient insufficient (`≤ 1/2`).  What remains
  is a selector-free direct uniform family, and the panel
  `ProductCoin123 = Mint75.ProductCoin75 Dfun89` is the only
  live selector-free track.  This mint exhibits that family
  explicitly and wires its degree accounting into the Mint54
  chain:

  * THE SELECTOR-FREE UNIFORM PANEL FAMILY (DISCHARGED as an
    explicit construction conditional on `ProductCoin124`):
    for every admissible `(n, eps)`, the panel supplies
    `A, B, G` and a coin map `sigmaOf`.  The gates
    `P r j := ComposedGate74 (A r j) (B r j) (G r j)` are a
    single family per `(r, j)`, fixed before `x`.  They use no
    sampled-weight selector indexed by `t` and no probability
    mass on `Fin (s+1)`: the whole family reads the Mint74
    NEAR panel, `A = 0`, `B = 1`, with the interpolator `G`.
    Its degree is `≤ Dfun89 n eps` componentwise
    (`panelFamily124`), and it reads `thrBit j x` whenever
    the coin is two-sided-good and lies in the exhibited
    subfamily-good set `Bset` (Mint74 `perStep_correct74`
    and `near_fires74`).

  * THE EXACT GAP (named, not discharged): the panel family
    reads on `(¬BandBad) ∩ Bset`, with bad fractions
    `≤ eps/8`, `≤ eps/4` (lower) and `≤ eps/8` (upper), over
    its existential coin map `sigmaOf`.  `UniformPointwise124`
    is stronger: exact reading on EVERY window-good
    canonical coin (`Mint112.PointwiseOnWindow112`).
    Upgrading the panel's fractional, `sigmaOf`-relative
    reading to that exact canonical reading is the single
    minimal remaining step.

  * DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED, by
    application): the panel composed gates are already
    `Dfun89`-bounded; Mint112's `2·D + r ≤ Dfun89` budget
    chain is carried for any absorbed pieces.

  * MINT54 COMPOSITION (DISCHARGED, by application):
    `UniformPointwise124 → OneStep124 →` Mint72 construction,
    Mint46 recursive construction, Mint42 whole-cube
    assembly; the same chain from `ProductCoin124`.

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise124` (plus numeric `WindowWidth124` and
  panel alias `ProductCoin124`); the selector, full-range and
  certified-mixture tracks are DISCHARGED (refuted/countered);
  no P=NP / P!=NP claim.
-/
import FrontierB3bMint123
import FrontierB3bMint75

namespace FrontierB3bMint

open Filter Classical

namespace Mint124

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint123's `OneStep123`. -/
def OneStep124 : Prop :=
  Mint123.OneStep123

/-- DISCHARGED: `OneStep124` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep124_iff :
    OneStep124 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint123.oneStep123_iff

/-- NAMED SUB-FIELD `ComposedPointwise124` (NOT discharged):
Mint123's `ComposedPointwise123`. Retained as the original
alias field. -/
def ComposedPointwise124 : Prop :=
  Mint123.ComposedPointwise123

/-- DISCHARGED: `ComposedPointwise124` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise124_iff :
    ComposedPointwise124 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint123.composedPointwise123_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep124`. -/
theorem onestep124_of_composed124 (h : ComposedPointwise124) :
    OneStep124 :=
  Mint123.onestep123_of_composed123 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise124` (NOT
discharged): Mint123's `UniformPointwise123` — the uniform
pointwise reading with `P` fixed before `x`.  The selector,
full-range, and certified-mixture routes are all dead; the
panel route of this mint is the surviving selector-free
candidate and is stated below in its fractional form. -/
def UniformPointwise124 : Prop :=
  Mint123.UniformPointwise123

/-- DISCHARGED: `UniformPointwise124` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise124_iff :
    UniformPointwise124 ↔ Mint112.PointwiseOnWindow112 :=
  Mint123.uniformPointwise123_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise124`. -/
theorem composed124_of_uniform124 (h : UniformPointwise124) :
    ComposedPointwise124 :=
  Mint123.composed123_of_uniform123 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep124`. -/
theorem onestep124_of_uniform124 (h : UniformPointwise124) :
    OneStep124 :=
  Mint123.onestep123_of_uniform123 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth124` (NOT discharged):
Mint123's `WindowWidth123`. -/
def WindowWidth124 : Prop :=
  Mint123.WindowWidth123

/-- NAMED PANEL ALIAS `ProductCoin124` (NOT discharged): the
selector-free panel — Mint75's `ProductCoin75 Dfun89`
(= Mint123's `ProductCoin123`). -/
def ProductCoin124 : Prop :=
  Mint75.ProductCoin75 Mint89.Dfun89

/-- DISCHARGED: `ProductCoin124` is definitionally
Mint123's `ProductCoin123`. -/
theorem productCoin124_iff :
    ProductCoin124 ↔ Mint123.ProductCoin123 :=
  Iff.rfl

/-- THE ATTEMPTED FIELD `PerCoinSelector124` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector124 : Prop :=
  Mint123.PerCoinSelector123

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector124 : ¬ PerCoinSelector124 :=
  Mint123.not_perCoinSelector123

/-- THE DISCHARGED-SELECTOR BUDGET (REFUTED, carried). -/
def BudgetDischarged124 : Prop :=
  Mint123.BudgetDischarged123

/-- DISCHARGED (Mint121 by application):
the discharged-selector budget is still FALSE. -/
theorem not_budget_discharged124 : ¬ BudgetDischarged124 :=
  Mint123.not_budget_discharged123

/-- THE ATTEMPTED FIELD `LowDegreeSelector124` (REFUTED by
Mint122, carried here). -/
def LowDegreeSelector124 : Prop :=
  Mint123.LowDegreeSelector123

/-- DISCHARGED (Mint122 by application): no low-degree
exact selector exists. -/
theorem not_lowDegree124 : ¬ LowDegreeSelector124 :=
  Mint123.not_lowDegree123

/-! ## The explicit selector-free uniform panel family (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (the selector-free uniform
panel family, conditional on `ProductCoin124`): for every
admissible `(n, eps)`,
`P r j = Mint74.ComposedGate74 (A r j) (B r j) (G r j)` is a
single family per `(r, j)`, fixed before `x`, with degree
`≤ Dfun89 n eps`, and it reads `thrBit j x` whenever the
panel coin is two-sided-good (`¬BandBad75 n x eps (σOf r)`)
and in the exhibited subfamily-good set `Bset`.

The construction selects no `t`-slice and uses no probability
mass on the quotient: `A`, `B`, and `G` are the panel gates
themselves, with the NEAR panel `A = 0`, `B = 1` and the
interpolator reading `G`.  The result is stated exactly as
the panel gives it: `Bset` depends on `x`, its bad fraction
is `≤ eps/8`, and the coin map is the existential `σOf`,
not the canonical `σOfCanon`. -/
theorem panelFamily124 (hP : ProductCoin124)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin Rr → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint75.UpperBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (σOf r) → Bset r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x) := by
  obtain ⟨Rr, hRr, A, B, G, σOf, _hAdeg, _hBdeg, _hGdeg, hPdeg, hper⟩ :=
    hP n ε hn hε0 hε4
  refine ⟨Rr, hRr, fun r j => Mint74.ComposedGate74 (A r j) (B r j) (G r j),
    σOf, fun r j => hPdeg r j, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, hSfrac, hUfrac, hband, hread⟩ := hper j hj x
  refine ⟨Bset, hBdec, hBfrac, hSfrac, hUfrac, ?_⟩
  intro r hBandr hBset
  obtain ⟨hA, hB⟩ := hband r hBandr hBset
  exact Mint74.perStep_correct74 (A r j) (B r j) (G r j) (oneHotVec x)
    (Mint43.thrBit j x)
    (Mint74.near_fires74 (A r j) (B r j) (oneHotVec x) hA hB)
    (hread r hBandr hBset)

/-- DISCHARGED: the panel family is `Dfun89`-bounded —
the degree absorption of the one-step panel is already
certified by Mint75, with no `2·D + r` loss at the
composition step itself. -/
theorem panelFamily_degree124 (hP : ProductCoin124)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε) := by
  obtain ⟨Rr, hRr, P, _σOf, hdeg, _hread⟩ := panelFamily124 hP n ε hn hε0 hε4
  exact ⟨Rr, hRr, P, hdeg⟩

/-! ## The certified-mixture no-go (DISCHARGED, carried) -/

/-- The quotient gate of Mint123, carried for the
mixture no-go below (no new slice is constructed here;
`quotientGate123` is the Mint119 t-quotient gate depending
only on `(n, eps, t, j)`). -/
noncomputable def quotientGate124 (n : Nat) (ε : ℝ) (t j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint123.quotientGate123 n ε t j

/-- DISCHARGED (by application): every probability mass on
the t-quotient has an atom of mass `≤ 1/(s+1)`. -/
theorem minProb_le124 (s : Nat) (μ : Fin (s + 1) → ℝ)
    (hμ : Mint119.ProbMass119 s μ) :
    ∃ t, μ t ≤ 1 / ((s + 1 : Nat) : ℝ) :=
  Mint123.minProb_le123 s μ hμ

/-- DISCHARGED (by application): on `{0, …, s}`, `s ≥ 1`,
some extreme atom has mass `≤ 1/2`. -/
theorem twoAtom_min124 (s : Nat) (hs : 0 < s)
    (μ : Fin (s + 1) → ℝ) (hμ : Mint119.ProbMass119 s μ) :
    ∃ a : Fin (s + 1), (a.val = 0 ∨ a.val = s) ∧ μ a ≤ 1 / 2 :=
  Mint123.twoAtom_min123 s hs μ hμ

/-- DISCHARGED (Mint119/Mint123 by application): the
arbitrary-distribution no-go over the t-quotient — for every
x-independent probability mass `μ` on `{0, …, s}` there is a
window-good cube extreme `x` and a coin `r` whose certified
quotient atom `μ t` (`t` the sampled weight of `x`) is
`≤ 1/2 < 1 − eps`.  Hence no x-independent mixture certifies
the `1 − eps` bar at `eps < 1/4`; the panel family above is
the surviving selector-free candidate. -/
theorem mixture_noGo124 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint123.mixture_noGo123 n hn ε hε0 hε4 μ hμ

/-! ## The full-range no-go (DISCHARGED, carried) -/

/-- DISCHARGED (key numeric, Mint122 by application):
`Dfun89 10^9 (1/5) < 100000000`. -/
theorem dfun_lt_s124 :
    Mint89.Dfun89 1000000000 (1 / 5) < 100000000 :=
  Mint123.dfun_lt_s123

/-- DISCHARGED (by application, Mint123): at `(10^9, 1/5)`
the full-range degree `n = 10^9` exceeds the `Dfun89`
budget. -/
theorem fullRange_overBudget124 :
    ¬ 1000000000 ≤ Mint89.Dfun89 (1000000000 : Nat) (1 / 5 : ℝ) :=
  Mint123.fullRange_overBudget123

/-- DISCHARGED (by application, Mint123): the full-range
sufficient condition `∀ n eps, n ≤ Dfun89 n eps` is FALSE;
uniformity, if it holds, is NOT the single full-range
degree-`n` gate. -/
theorem not_fullRange124 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint123.not_fullRange123

/-! ## Degree absorption into `Dfun89` (DISCHARGED, by application) -/

/-- DISCHARGED (degree absorption into `Dfun89`). -/
theorem degreeAbsorption124 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint123.degreeAbsorption123 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`). -/
theorem degreeBudget124 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint123.degreeBudget123 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget). -/
theorem degreeAbsorptionChain124 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint123.degreeAbsorptionChain123 hn hε0 hε4 hD hr

/-! ## The panel chain (DISCHARGED reductions) -/

/-- DISCHARGED (reduction): the panel alias implies
`OneStep124` — the selector-free sufficient condition. -/
theorem onestep124_of_productCoin124 (h : ProductCoin124) :
    OneStep124 :=
  Mint123.onestep123_of_productCoin123 h

/-- DISCHARGED (reduction): the panel composed-pointwise
field, via the explicit family of `panelFamily124`
reassembled by Mint75. -/
theorem composed124_of_productCoin124 (h : ProductCoin124) :
    ComposedPointwise124 :=
  Mint123.composedPointwise123_iff.mpr
    (Mint75.composedPointwise73_of_productCoin75 h)

/-- DISCHARGED (reduction): the panel implies the recursive
construction. -/
theorem recursive124_of_productCoin124 (h : ProductCoin124) :
    Mint46.AW15_RecursiveConstruction :=
  Mint123.recursive123_of_productCoin123 h

/-- DISCHARGED (reduction): the panel implies Mint42
whole-cube assembly. -/
theorem assembly124_of_productCoin124 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin124) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint123.assembly123_of_productCoin123 hI3 h

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical124_of_uniform124 (h : UniformPointwise124) :
    Mint111.CanonicalComposed111 :=
  Mint123.canonical123_of_uniform123 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction124 (hstep : OneStep124) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint123.construction123 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive124 (hstep : OneStep124) :
    Mint46.AW15_RecursiveConstruction :=
  Mint123.recursive123 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_124 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep124) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint123.assemblyVia54_123 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive124_of_uniform124 (h : UniformPointwise124) :
    Mint46.AW15_RecursiveConstruction :=
  Mint123.recursive123_of_uniform123 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly124_of_uniform124 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise124) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint123.assembly123_of_uniform123 hI3 h

/-- Verdict record for Mint124 (content-carrying): the exact
selector and per-coin selector routes stay dead, the
full-range gate stays over budget, every x-independent
mixture over the quotient is certified `≤ 1/2`, the panel
family is exhibited at degree `≤ Dfun89` reading pointwise
on its two-sided-good coins, the panel alias implies the
one-step field, and `UniformPointwise124` implies the whole
Mint54 chain.  The single remaining step is upgrading the
panel's fractional `sigmaOf`-relative reading to exact
reading on every window-good canonical coin. -/
theorem mint124_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector124) ∧
    (¬ LowDegreeSelector124) ∧
    (¬ BudgetDischarged124) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
      (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ),
      Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ →
      ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
        Mint112.WindowGood112 n x (ε / 2) r ∧
        ∃ t : Fin (Mint57.ceilDiv10 n + 1),
          t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
          μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε) ∧
    (ProductCoin124 → ComposedPointwise124) ∧
    (ProductCoin124 → OneStep124) ∧
    (UniformPointwise124 → OneStep124) ∧
    (ProductCoin124 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise124 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise124 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_perCoinSelector124, not_lowDegree124,
    not_budget_discharged124, not_fullRange124,
    fun n hn ε hε0 hε4 μ hμ => mixture_noGo124 n hn ε hε0 hε4 μ hμ,
    fun h => composed124_of_productCoin124 h,
    fun h => onestep124_of_productCoin124 h,
    fun h => onestep124_of_uniform124 h,
    fun h => recursive124_of_productCoin124 h,
    fun h => recursive124_of_uniform124 h,
    fun h => assembly124_of_uniform124 hI3 h⟩

#print axioms oneStep124_iff
#print axioms composedPointwise124_iff
#print axioms onestep124_of_composed124
#print axioms uniformPointwise124_iff
#print axioms composed124_of_uniform124
#print axioms onestep124_of_uniform124
#print axioms productCoin124_iff
#print axioms not_perCoinSelector124
#print axioms not_budget_discharged124
#print axioms not_lowDegree124
#print axioms panelFamily124
#print axioms panelFamily_degree124
#print axioms minProb_le124
#print axioms twoAtom_min124
#print axioms mixture_noGo124
#print axioms dfun_lt_s124
#print axioms fullRange_overBudget124
#print axioms not_fullRange124
#print axioms degreeAbsorption124
#print axioms degreeBudget124
#print axioms degreeAbsorptionChain124
#print axioms onestep124_of_productCoin124
#print axioms composed124_of_productCoin124
#print axioms recursive124_of_productCoin124
#print axioms assembly124_of_productCoin124
#print axioms canonical124_of_uniform124
#print axioms construction124
#print axioms recursive124
#print axioms assemblyVia54_124
#print axioms recursive124_of_uniform124
#print axioms assembly124_of_uniform124
#print axioms mint124_verdict

end Mint124

end FrontierB3bMint
