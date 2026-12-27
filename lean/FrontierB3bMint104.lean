/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_104
  (`ComposedPointwise104` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint103 isolated the single named field `ComposedPointwise103`
  (= `Mint103.ComposedPointwise103` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  This mint
  attacks that field pointwise and interfaces everything cleanly
  doable in one loop:

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval104` (Mint103 `perCoinSelectorEval103` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair104` (Mint103
    `perCoinComposedGoodPair103` by application — on every good pair
    a positioned interpolator window exists reading `thrBit`, and
    composing with the selector band yields a gate of degree
    `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound104` (Mint103 `goodFractionBound103` by
    application — two bad fractions `≤ a`, `≤ b` give good
    fraction `≥ 1 − (a+b)` on `Fin Rr` coins),
    `unionBound104` (Mint103 `unionBound103` by application — the
    union bound for bad-coin fractions), and
    `goodFractionOnestep104` (Mint103 `goodFractionOnestep103` by
    application — the explicit `ε/4 + ε/4 ≤ ε` closure giving
    good fraction `≥ 1 − ε`).  Combined with the `ε/4` sampling
    tails (`samplingTail104` and `samplingTailUpper104`, Mint103
    `samplingTail103` / `samplingTailUpper103` by application)
    this is the union-bound bookkeeping converting sampling-good +
    subfamily-good into `≥ 1 − ε` good coins.  NEW in this mint:
    `unionBadFraction104` closes the complementary bad-fraction
    `≤ ε` step explicitly with `linarith` from `unionBound104`
    (a discharged reduction, not a re-export).

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption104` (Mint103 `degreeAbsorption103` by
    application — the composed-gate degree `2D + r` absorbs into
    `Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
    `r ≤ D + ⌈√(n·(L+30))⌉`) and `degreeBudget104` (Mint103
    `degreeBudget103` by application — the sharp
    `400·√(n·(L+30))` budget).  NEW in this mint:
    `degreeAbsorptionChain104` composes the absorption with the
    budget to give the two-sided `2D+r` envelope
    `2D + r ≤ Dfun89 n ε` and `(2D + r : ℝ) ≤ 400·√(n·(L+30))`
    in one discharged step.

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep104_of_composed104` (Mint103 `onestep103_of_composed103`
    by application) shows the single composed-pointwise clause
    implies `OneStep104` (= Mint103 `OneStep103` =
    Mint89 `OneStep89` = `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise104`, NOT
    discharged): Mint103's `ComposedPointwise103` (=
    `Mint103.ComposedPointwise103` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint103 `tollOverflow103` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise104` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint103
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint104

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint103's `OneStep103`,
i.e. Mint102's `OneStep102` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep104 : Prop :=
  Mint103.OneStep103

/-- DISCHARGED: `OneStep104` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep104_iff :
    OneStep104 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise104` (NOT discharged): Mint103's
`ComposedPointwise103` (= Mint103.ComposedPointwise103 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise104 : Prop :=
  Mint103.ComposedPointwise103

/-- DISCHARGED: `ComposedPointwise104` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise104_iff :
    ComposedPointwise104 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep104` (Mint103
`onestep103_of_composed103` by application). -/
theorem onestep104_of_composed104 (h : ComposedPointwise104) :
    OneStep104 :=
  Mint103.onestep103_of_composed103 h

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint103 `perCoinSelectorEval103` by
application). -/
theorem perCoinSelectorEval104 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint103.perCoinSelectorEval103 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint103
`perCoinComposedGoodPair103` by application). -/
theorem perCoinComposedGoodPair104 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint103.perCoinComposedGoodPair103 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint103
`goodFractionBound103` by application). -/
theorem goodFractionBound104 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint103.goodFractionBound103 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint103
`unionBound103` by application). -/
theorem unionBound104 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint103.unionBound103 hRr P Q

/-- DISCHARGED (one-step error, Mint104): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint103 `goodFractionOnestep103`
by application — the explicit `ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep104 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint103.goodFractionOnestep103 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED, NEW in this mint (complementary bad fraction):
two bad fractions `≤ ε/4` each give bad-(good∧good) fraction
`≤ ε` on `Fin Rr` coins — the complementary tail to
`goodFractionOnestep104`, proved by `linarith` from
`unionBound104`.  This is the discharged tail closing the
bad-coin side of the union-bound bookkeeping (not a re-export). -/
theorem unionBadFraction104 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε := by
  have h := unionBound104 hRr P Q
  linarith

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint103 `samplingTail103` by application). -/
theorem samplingTail104 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint103.samplingTail103 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint103 `samplingTailUpper103` by application).
Together with `samplingTail104` this is the tail the
composed-pointwise window event consumes. -/
theorem samplingTailUpper104 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint103.samplingTailUpper103 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint103 `degreeAbsorption103` by
application). -/
theorem degreeAbsorption104 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint103.degreeAbsorption103 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint103 `degreeBudget103` by
application). -/
theorem degreeBudget104 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint103.degreeBudget103 n ε hε0 hε4

/-- DISCHARGED, NEW in this mint (degree absorption chained with
the budget): under `D ≤ Dfun89 (n/10) (ε/4)` and the sized
width `r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` not only absorbs as `2D + r ≤ Dfun89 n ε` (Mint103's
absorption) but as a real envelope is bounded by the sharp
`400·√(n·(L+30))` — absorption plus budget in one discharged
step (proved by `linarith` from `degreeAbsorption104` and
`degreeBudget104`). -/
theorem degreeAbsorptionChain104 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  have habs := degreeAbsorption104 hn hD hr
  have hbud := degreeBudget104 n ε hε0 hε4
  have habsr : ((2 * D + r : Nat) : ℝ) ≤ (Mint89.Dfun89 n ε : ℝ) := by
    exact_mod_cast habs
  exact ⟨habs, by linarith⟩

/-- DISCHARGED, NEW consequence (good-pair absorbed gate chain):
the composed good-pair gate (degree `≤ 2D + r`, reading `thrBit`)
threaded through `degreeAbsorptionChain104` gives the explicit
real envelope on its degree whenever the width is sized
(the Mint103 `perCoinEnvelopeChain103` gate, identically
re-packaged with the chained real envelope). -/
theorem perCoinEnvelopeChain104 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hgood : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4)) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        (r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) →
          C.DegreeBound (Mint89.Dfun89 n ε)) ∧
        (r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) →
          ((2 * D + r : Nat) : ℝ) ≤
            (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint103.perCoinEnvelopeChain103 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint103 `tollOverflow103` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow104 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint103.tollOverflow103 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint103 `construction103` by
application). -/
theorem construction104 (hstep : OneStep104) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint103.construction103 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive104 (hstep : OneStep104) :
    Mint46.AW15_RecursiveConstruction :=
  Mint103.recursive103 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_104 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep104) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint103.assemblyVia54_103 hγ hstep

/-- DISCHARGED, NEW in this mint (two-sided closure): two bad
fractions `≤ ε/4` each give simultaneously good fraction
`≥ 1 − ε` (`goodFractionOnestep104`) and bad-(good∧good)
fraction `≤ ε` (`unionBadFraction104`) on `Fin Rr` coins —
the two-sided coin-space closure of the composed pointwise
attempt, proved by conjunction of the two discharged tails. -/
theorem twoSideClosure104 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  ⟨goodFractionOnestep104 hRr P Q hε0 hε4 hp hq,
   unionBadFraction104 hRr P Q hε0 hε4 hp hq⟩

/-- Verdict record for Mint104 (content-carrying): the per-coin
composed evaluation (selector band + good-pair threading),
the good-fraction bound with the explicit `≥ 1 − ε` closure
and the complementary `≤ ε` bad-fraction closure, the `ε/4`
sampling tails (both sides) and union bound, the degree
absorption/budget into `Dfun89` with the chained real envelope,
and the toll-overflow background hold unconditionally; the whole
chain (recursive → sharp → whole-cube assembly / Tilde / corrected
CAPP) follows from the single named composed-pointwise sub-field
`ComposedPointwise104` (which implies `OneStep104`). -/
theorem mint104_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise104 → OneStep104) ∧
    (ComposedPointwise104 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise104 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep104_of_composed104 h,
   fun h => recursive104 (onestep104_of_composed104 h),
   fun h => assemblyVia54_104 hγ (onestep104_of_composed104 h),
   fun n hn x ε h0 h4 => samplingTail104 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval104
#print axioms perCoinComposedGoodPair104
#print axioms goodFractionBound104
#print axioms unionBound104
#print axioms goodFractionOnestep104
#print axioms unionBadFraction104
#print axioms twoSideClosure104
#print axioms samplingTail104
#print axioms samplingTailUpper104
#print axioms degreeAbsorption104
#print axioms degreeBudget104
#print axioms degreeAbsorptionChain104
#print axioms perCoinEnvelopeChain104
#print axioms tollOverflow104
#print axioms onestep104_of_composed104
#print axioms construction104
#print axioms recursive104
#print axioms assemblyVia54_104
#print axioms mint104_verdict

end Mint104

end FrontierB3bMint
