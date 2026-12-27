/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_123
  (`UniformPointwise122` attack, selector-free tracks only — the
  uniform pointwise reading with P fixed before x):

  Mint122 REFUTED the selector route completely: any gate computing
  the sampled-weight indicator at `t = 0` exactly on all x, with an
  injective sample map, has degree `≥ s` (`selector_degree_ge122`);
  at `(10^9, 1/5)` any exact selector has `Dsel ≥ s = 10^8` while
  the budget forces `Dsel ≤ Dfun89 ≤ 7.4·10^7`.  Hence
  `LowDegreeSelector122` is FALSE, and Mint120's deterministic
  `selector * slice` gate (`uniformGate120`, degree `s + swinSup120`)
  cannot reach `Dfun89` at large n.  This mint attacks the remaining
  `UniformPointwise122` (= `Mint112.PointwiseOnWindow112`) on
  selector-free tracks only, as three tracks:

  * TRACK 1 — SINGLE FULL-RANGE GATE MODULO THE `Dfun89` BOUND
    (DISCHARGED as implication + refutation of its budget):
    `uniformFamilyDegreeN123` is a `Dfun89`-unbounded uniform family
    at degree `n` (Mint121/Mint120, by application);
    `degreeBound_mono123` is degree monotonicity (new, discharged);
    `uniform_of_fullRange123` (discharged as implication): IF
    `n ≤ Dfun89 n eps` for every admissible `(n, eps)`, THEN the
    full-range family absorbs into `Dfun89` and gives
    `UniformPointwise123`.  Its hypothesis is FALSE:
    `not_fullRange123` (discharged, new) — at `(10^9, 1/5)`,
    `Dfun89 < 10^8 << 10^9` by `Mint121.dfun_lt_s121`, so a
    degree-`n` gate exceeds the budget there
    (`not_n_le_dfun123`, `fullRange_overBudget123`).  So uniformity,
    if it holds, is NOT the full-range gate.

  * TRACK 2 — QUOTIENT-GATE MIXTURE OVER `t` (DISCHARGED as
    quotient construction + conditional absorption + certified
    no-go; the t-selection itself is the minimal remainder):
    the quotient gate `quotientGate123` depends only on
    `(n, eps, t, j)` (Mint117 sampled-weight quotient, Mint119
    `tGate119`), reads `thrBit` on every window-good `x` with
    `sampleWeight = t` (`quotientGate_slice123`,
    `quotientGate_correct123`), with `DegreeBound ≤ swinW117`
    (`quotientGate_degree123`), also via Mint88's unrestricted
    engine (`sampledWindow_engine123`), and under `WindowWidth123`
    is `Dfun89`-bounded per slice (`quotient_absorbed123`).
    But removing `t` (one gate per `(r, j)`) needs an x-dependent
    selector over the quotient — exactly the refuted route.
    An x-independent distribution over the quotient gates
    certifies only `≤ 1/2` at some window-good pair
    (`minProb_le123`, `twoAtom_min123`, `mixture_noGo123` — the
    Mint119 arbitrary-distribution no-go, by application):
    the certified atom at the extreme `t ∈ {0, s}` is `≤ 1/2`,
    below the `1 − eps` bar for `eps < 1/4`.  So the mixture, in
    its certified form, cannot supply `UniformPointwise123`.

  * TRACK 3 — THE PANEL REDUCTION `ProductCoin117` (DISCHARGED
    as reduction, selector-free): `ProductCoin123 = Mint75.ProductCoin75
    Dfun89` implies `OneStep123` (Mint75 via Mint120/Mint117, by
    application) and hence the whole Mint54 chain.  It is the
    selector-free sufficient condition; its analytic tails are
    discharged by Mint111/112, its composition by Mint75.

  DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED, by application):
  `degreeAbsorption123`, `degreeBudget123`,
  `degreeAbsorptionChain123` (Mint112) — the `2·D + r ≤ Dfun89`
  budget chain that assembles any absorbed pieces.

  MINT54 COMPOSITION (DISCHARGED, by application):
  `UniformPointwise123 → OneStep123` (`onestep123_of_uniform123`),
  `→ ComposedPointwise123`, `→ CanonicalComposed111`,
  `construction123`, `recursive123`, `assembly123`,
  `assemblyVia54_123`, and the panel analogues.

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise123` (plus numeric `WindowWidth123` and panel
  alias `ProductCoin123`); the full-range and certified-mixture
  selector-free tracks are DISCHARGED (their budgets/hypotheses
  refuted); no P=NP / P!=NP claim.
-/
import FrontierB3bMint122
import FrontierB3bMint75
import FrontierB3bMint88

namespace FrontierB3bMint

open Filter Classical

namespace Mint123

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint122's `OneStep122`. -/
def OneStep123 : Prop :=
  Mint122.OneStep122

/-- DISCHARGED: `OneStep123` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep123_iff :
    OneStep123 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint122.oneStep122_iff

/-- NAMED SUB-FIELD `ComposedPointwise123` (NOT discharged):
Mint122's `ComposedPointwise122`. Retained as the original
alias field. -/
def ComposedPointwise123 : Prop :=
  Mint122.ComposedPointwise122

/-- DISCHARGED: `ComposedPointwise123` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise123_iff :
    ComposedPointwise123 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint122.composedPointwise122_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep123`. -/
theorem onestep123_of_composed123 (h : ComposedPointwise123) :
    OneStep123 :=
  Mint122.onestep122_of_composed122 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise123` (NOT
discharged): Mint122's `UniformPointwise122` — the uniform
pointwise reading with P fixed before x.  Its per-coin selector
sufficient condition is REFUTED in full by Mint122
(`not_lowDegree122`); this field is attempted here on
selector-free tracks only: the full-range gate (Track 1), the
quotient-gate mixture (Track 2), and the panel
`ProductCoin117` (Track 3). -/
def UniformPointwise123 : Prop :=
  Mint122.UniformPointwise122

/-- DISCHARGED: `UniformPointwise123` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise123_iff :
    UniformPointwise123 ↔ Mint112.PointwiseOnWindow112 :=
  Mint122.uniformPointwise122_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise123`. -/
theorem composed123_of_uniform123 (h : UniformPointwise123) :
    ComposedPointwise123 :=
  Mint122.composed122_of_uniform122 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep123`. -/
theorem onestep123_of_uniform123 (h : UniformPointwise123) :
    OneStep123 :=
  Mint122.onestep122_of_uniform122 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth123` (NOT discharged):
Mint122's `WindowWidth122`. -/
def WindowWidth123 : Prop :=
  Mint122.WindowWidth122

/-- NAMED PANEL ALIAS `ProductCoin123` (NOT discharged): the
selector-free panel — Mint75's `ProductCoin75 Dfun89`
(= Mint117's `ProductCoin117`). -/
def ProductCoin123 : Prop :=
  Mint75.ProductCoin75 Mint89.Dfun89

/-- THE ATTEMPTED FIELD `PerCoinSelector123` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector123 : Prop :=
  Mint122.PerCoinSelector122

/-- DISCHARGED (Mint116/Mint122 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector123 : ¬ PerCoinSelector123 :=
  Mint122.not_perCoinSelector122

/-- THE DISCHARGED-SELECTOR BUDGET (REFUTED, carried). -/
def BudgetDischarged123 : Prop :=
  Mint122.BudgetDischarged122

/-- DISCHARGED (Mint121/Mint122 by application):
the discharged-selector budget is still FALSE. -/
theorem not_budget_discharged123 : ¬ BudgetDischarged123 :=
  Mint122.not_budget_discharged122

/-- THE ATTEMPTED FIELD `LowDegreeSelector123` (REFUTED by
Mint122, carried here) — the selector route is dead in every
form: any exact selector at `t = 0` has degree `≥ s`. -/
def LowDegreeSelector123 : Prop :=
  Mint122.LowDegreeSelector122

/-- DISCHARGED (Mint122 by application): no low-degree
selector exists; the deterministic x-dependent selector route
over the t-quotient cannot reach `Dfun89` at large `n`. -/
theorem not_lowDegree123 : ¬ LowDegreeSelector123 :=
  Mint122.not_lowDegree122

/-! ## Track 1: the single full-range gate (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (degree monotonicity): a gate
bounded at degree `D` is bounded at any larger degree `D'`.
Proof: every monomial card `≤ D ≤ D'`. -/
theorem degreeBound_mono123 {ι : Type*} {G : PolyF2Gate ι} {D D' : Nat}
    (h : G.DegreeBound D) (hle : D ≤ D') : G.DegreeBound D' :=
  fun s hs => le_trans (h s hs) hle

/-- DISCHARGED (by application, Mint122): the full-range uniform
family at degree `n` — one gate per `(r, j)`, fixed before `x`,
reading `thrBit j x` on every `x` and canonical coin `r`. -/
theorem uniformFamilyDegreeN123 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint122.uniformFamilyDegreeN122 n

/-- DISCHARGED (conditional absorption, NEW in this mint as a
Mint123 statement): IF `n ≤ Dfun89 n eps` for every admissible
`(n, eps)`, THEN the full-range family absorbs into `Dfun89`
(by `degreeBound_mono123`) and gives `UniformPointwise123`.
The hypothesis is refuted below (`not_fullRange123`) — this
sufficient condition never fires at large `n`. -/
theorem uniform_of_fullRange123
    (hbig : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) :
    UniformPointwise123 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hread⟩ := uniformFamilyDegreeN123 n
  refine ⟨P, fun r j => degreeBound_mono123 (hdeg r j) (hbig n ε hn hε0 hε4), ?_⟩
  intro j hj x r _hwg
  exact hread j hj x r

/-- DISCHARGED (key numeric, Mint122 by application):
`Dfun89 10^9 (1/5) < 100000000`. -/
theorem dfun_lt_s123 :
    Mint89.Dfun89 1000000000 (1 / 5) < 100000000 :=
  Mint122.dfun_lt_s122

/-- DISCHARGED, NEW in this mint (the full-range budget at the
numeric point): at `(10^9, 1/5)` the full-range degree `n = 10^9`
exceeds the `Dfun89` budget — `10^9 ≤ Dfun89` is FALSE. -/
theorem fullRange_overBudget123 :
    ¬ 1000000000 ≤ Mint89.Dfun89 (1000000000 : Nat) (1 / 5 : ℝ) := by
  have hlt := dfun_lt_s123
  have h1 : ¬ 1000000000 ≤ Mint89.Dfun89 1000000000 (1 / 5 : ℝ) := by omega
  exact h1

/-- DISCHARGED, NEW in this mint (Track 1 refutation): the
full-range sufficient condition `∀ n eps, n ≤ Dfun89 n eps` is
FALSE — it fails at `(10^9, 1/5)`.  So uniformity, if it holds,
is NOT the single full-range degree-`n` gate. -/
theorem not_fullRange123 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε := by
  intro hbig
  have hle := hbig 1000000000 (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  exact fullRange_overBudget123 hle

/-! ## Track 2: the quotient-gate mixture over `t` (DISCHARGED) -/

/-- The quotient gate of this mint: the Mint119 t-quotient gate,
a gate depending only on `(n, eps, t, j)` — never on `x` beyond
`t`, never on `r`.  Alias spelling for Track 2. -/
noncomputable def quotientGate123 (n : Nat) (ε : ℝ) (t j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint119.tGate119 n ε t j

/-- DISCHARGED (the quotient slice degree, by application):
`DegreeBound ≤ swinW117 n eps t`. -/
theorem quotientGate_degree123 (n : Nat) (ε : ℝ) (t j : Nat) :
    (quotientGate123 n ε t j).DegreeBound (Mint117.swinW117 n ε t) :=
  Mint119.tGate_degree119 n ε t j

/-- DISCHARGED (the quotient slice reading, by application):
the gate reads `thrBit` on every window-good `x` with
`sampleWeight x σ_r = t`. -/
theorem quotientGate_slice123 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (quotientGate123 n ε t j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint119.tGate_slice119 n hn x ε hε0 hε4 r t j ht h

/-- DISCHARGED (quotient correctness at the true `t`, by
application): at `t = sampleWeight x σ_r` the (single) quotient
gate reads `thrBit` on window-good `x`. -/
theorem quotientGate_correct123 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (j : Nat)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (quotientGate123 n ε (Mint46.sampleWeight x (Mint111.σOfCanon n r)) j).eval
      (oneHotVec x) = Mint43.thrBit j x :=
  Mint119.quotient_correct119 n hn x ε hε0 hε4 r j h

/-- DISCHARGED (the unrestricted-engine reading, by application,
Mint119 via Mint88): the sampled window of a quotient slice is
read at degree `< swinW117` with NO `k + r ≤ n` hypothesis. -/
theorem sampledWindow_engine123 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      (∀ s ∈ G.mons, s.card < Mint117.swinW117 n ε t) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint119.sampledWindow_engine119 n hn x ε hε0 hε4 r t j ht h

/-- DISCHARGED (the general atom bound, by application):
every probability mass on the t-quotient has an atom of mass
`≤ 1/(s+1)` — no reweighting beats the uniform member in the
minimum. -/
theorem minProb_le123 (s : Nat) (μ : Fin (s + 1) → ℝ)
    (hμ : Mint119.ProbMass119 s μ) :
    ∃ t, μ t ≤ 1 / ((s + 1 : Nat) : ℝ) :=
  Mint119.minProb_le119 s μ hμ

/-- DISCHARGED (the two-extreme-atom bound, by application):
on `{0, …, s}`, `s ≥ 1`, some extreme atom has mass `≤ 1/2`. -/
theorem twoAtom_min123 (s : Nat) (hs : 0 < s)
    (μ : Fin (s + 1) → ℝ) (hμ : Mint119.ProbMass119 s μ) :
    ∃ a : Fin (s + 1), (a.val = 0 ∨ a.val = s) ∧ μ a ≤ 1 / 2 :=
  Mint119.twoAtom_min119 s hs μ hμ

/-- DISCHARGED, NEW in this mint as a Mint123 statement
(Mint119 `tDistribution_noGo119` by application): the
arbitrary-distribution no-go over the t-quotient — for every
x-independent probability mass `μ` on `{0, …, s}` there is a
window-good cube extreme `x` and a coin `r` whose certified
quotient atom `μ t` (`t` the sampled weight of `x`) is
`≤ 1/2 < 1 − eps`.  Hence no x-independent mixture over the
quotient gates CERTIFIES the `1 − eps` bar at `eps < 1/4`;
the quotient route must select `t` from `x` — the selector
(route dead by Mint122) — or be a genuinely new direct gate. -/
theorem mixture_noGo123 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint119.tDistribution_noGo119 n hn ε hε0 hε4 μ hμ

/-- DISCHARGED (conditional quotient absorption, by application):
under `WindowWidth123`, the quotient slice at the true `t` is
`Dfun89`-bounded.  This is PER-SLICE (per `t`, i.e. per `x`):
the `t`-dependence is exactly the minimal remainder
`UniformPointwise123`. -/
theorem quotient_absorbed123 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat) (hw : WindowWidth123)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (quotientGate123 n ε t j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint119.tGate_absorbed119 n hn x ε hε0 hε4 r t j hw ht h

/-! ## Degree absorption into `Dfun89` (DISCHARGED, by application) -/

/-- DISCHARGED (degree absorption into `Dfun89`). -/
theorem degreeAbsorption123 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint112.degreeAbsorption112 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`). -/
theorem degreeBudget123 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint112.degreeBudget112 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget). -/
theorem degreeAbsorptionChain123 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint112.degreeAbsorptionChain112 hn hε0 hε4 hD hr

/-! ## Track 3: the panel reduction (DISCHARGED reductions) -/

/-- DISCHARGED (reduction): the panel alias implies
`OneStep123` — the selector-free sufficient condition, via
Mint75's `ProductCoin75 → ComposedPointwise73 → OneStep72`
carried in Mint117/Mint120. -/
theorem onestep123_of_productCoin123 (h : ProductCoin123) :
    OneStep123 :=
  Mint117.onestep117_of_productCoin117 h

/-- DISCHARGED (reduction): the panel implies the recursive
construction. -/
theorem recursive123_of_productCoin123 (h : ProductCoin123) :
    Mint46.AW15_RecursiveConstruction :=
  Mint117.recursive117_of_productCoin117 h

/-- DISCHARGED (reduction): the panel implies Mint42
whole-cube assembly. -/
theorem assembly123_of_productCoin123 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin123) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint117.assembly117_of_productCoin117 hI3 h

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical123_of_uniform123 (h : UniformPointwise123) :
    Mint111.CanonicalComposed111 :=
  Mint117.canonical117_of_uniform117 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction123 (hstep : OneStep123) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint122.construction122 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive123 (hstep : OneStep123) :
    Mint46.AW15_RecursiveConstruction :=
  Mint117.recursive117 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_123 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep123) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint122.assemblyVia54_122 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive123_of_uniform123 (h : UniformPointwise123) :
    Mint46.AW15_RecursiveConstruction :=
  Mint117.recursive117_of_uniform117 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly123_of_uniform123 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise123) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint117.assembly117_of_uniform117 hI3 h

/-- Verdict record for Mint123 (content-carrying): the selector
route stays dead (`PerCoinSelector123`, `LowDegreeSelector123`
false), the full-range selector-free track's budget is false
(`not_fullRange123` — uniformity is not the degree-`n` gate),
the quotient-gate mixture is certified `≤ 1/2`
(`mixture_noGo123` — no x-independent mixture certifies the
`1 − eps` bar), the panel alias implies the one-step field,
and `UniformPointwise123` implies the whole Mint54 chain. -/
theorem mint123_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector123) ∧
    (¬ LowDegreeSelector123) ∧
    (¬ BudgetDischarged123) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n + 1 ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
      (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ),
      Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ →
      ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
        Mint112.WindowGood112 n x (ε / 2) r ∧
        ∃ t : Fin (Mint57.ceilDiv10 n + 1),
          t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
          μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε) ∧
    (ProductCoin123 → OneStep123) ∧
    (UniformPointwise123 → OneStep123) ∧
    (ProductCoin123 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise123 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise123 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_perCoinSelector123, not_lowDegree123,
    not_budget_discharged123, not_fullRange123,
    Mint117.not_largeDfun117,
    fun n hn ε hε0 hε4 μ hμ => mixture_noGo123 n hn ε hε0 hε4 μ hμ,
    fun h => onestep123_of_productCoin123 h,
    fun h => onestep123_of_uniform123 h,
    fun h => recursive123_of_productCoin123 h,
    fun h => recursive123_of_uniform123 h,
    fun h => assembly123_of_uniform123 hI3 h⟩

#print axioms oneStep123_iff
#print axioms composedPointwise123_iff
#print axioms onestep123_of_composed123
#print axioms uniformPointwise123_iff
#print axioms composed123_of_uniform123
#print axioms onestep123_of_uniform123
#print axioms not_perCoinSelector123
#print axioms not_budget_discharged123
#print axioms not_lowDegree123
#print axioms degreeBound_mono123
#print axioms uniformFamilyDegreeN123
#print axioms uniform_of_fullRange123
#print axioms dfun_lt_s123
#print axioms fullRange_overBudget123
#print axioms not_fullRange123
#print axioms quotientGate_degree123
#print axioms quotientGate_slice123
#print axioms quotientGate_correct123
#print axioms sampledWindow_engine123
#print axioms minProb_le123
#print axioms twoAtom_min123
#print axioms mixture_noGo123
#print axioms quotient_absorbed123
#print axioms degreeAbsorption123
#print axioms degreeBudget123
#print axioms degreeAbsorptionChain123
#print axioms onestep123_of_productCoin123
#print axioms recursive123_of_productCoin123
#print axioms assembly123_of_productCoin123
#print axioms canonical123_of_uniform123
#print axioms construction123
#print axioms recursive123
#print axioms assemblyVia54_123
#print axioms recursive123_of_uniform123
#print axioms assembly123_of_uniform123
#print axioms mint123_verdict

end Mint123

end FrontierB3bMint
