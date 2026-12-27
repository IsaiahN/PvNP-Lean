/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_105
  (`ComposedPointwise104` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint104 isolated the single named field `ComposedPointwise104`
  (= `Mint104.ComposedPointwise104` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint104
  discharged the per-coin composed evaluation, the
  good-fraction/union-bound accounting with `twoSideClosure104`,
  the degree absorption chain into `Dfun89`, and the composition
  into `OneStep89`, leaving the analytic core itself named.
  This mint re-attacks that field and interfaces everything
  cleanly doable in one loop:

  * THE UNPACK (DISCHARGED, NEW in this mint):
    `composedUnpack105` unfolds `ComposedPointwise105` into its
    explicit existential form — for every `n ≥ 10`, `0 < ε < 1/4`:
    the coin count `Rr > 0`, the degree-`≤ Dfun89 n ε` family
    `P`, the balanced sample map `σOf`, the uniform degree
    bound, and per-`j ≤ n`, per-`x` the subfamily-good set `B`
    with both `ε/4` fractions and the pointwise reading.  This
    is the minimal exact remaining step made explicit: everything
    Mint104 discharged is exactly the bookkeeping around this
    existential.

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval105` (Mint104 `perCoinSelectorEval104` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair105` (Mint104
    `perCoinComposedGoodPair104` by application — on every good
    pair a positioned interpolator window exists reading
    `thrBit`, and composing with the selector band yields a gate
    of degree `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound105` (Mint104 `goodFractionBound104`),
    `unionBound105` (Mint104 `unionBound104`),
    `goodFractionOnestep105` (Mint104 `goodFractionOnestep104`),
    `unionBadFraction105` (Mint104 `unionBadFraction104`),
    `samplingTail105` (Mint104 `samplingTail104`), and
    `samplingTailUpper105` (Mint104 `samplingTailUpper104`), all
    by application — the union-bound bookkeeping converting
    sampling-good + subfamily-good into `≥ 1 − ε` good coins.
    NEW in this mint: `composedClosure105` combines
    Mint104's `twoSideClosure104` with the degree-absorption
    chain in one discharged step (two-sided coin closure plus
    the `2D + r ≤ Dfun89 n ε` / real-envelope absorption),
    proved by conjunction of the two discharged chains.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption105` (Mint104 `degreeAbsorption104`),
    `degreeBudget105` (Mint104 `degreeBudget104`),
    `degreeAbsorptionChain105` (Mint104
    `degreeAbsorptionChain104`), and
    `perCoinEnvelopeChain105` (Mint104
    `perCoinEnvelopeChain104`), all by application.

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep105_of_composed105` (Mint104
    `onestep104_of_composed104` by application) shows the single
    composed-pointwise clause implies `OneStep105`
    (= Mint104 `OneStep104` = Mint103 `OneStep103` =
    Mint89 `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise105`, NOT
    discharged): Mint104's `ComposedPointwise104` (=
    `Mint104.ComposedPointwise104` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint104 `tollOverflow104` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise105` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint104
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint105

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint104's `OneStep104`,
i.e. Mint103's `OneStep103` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep105 : Prop :=
  Mint104.OneStep104

/-- DISCHARGED: `OneStep105` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep105_iff :
    OneStep105 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise105` (NOT discharged): Mint104's
`ComposedPointwise104` (= Mint104.ComposedPointwise104 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise105 : Prop :=
  Mint104.ComposedPointwise104

/-- DISCHARGED: `ComposedPointwise105` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise105_iff :
    ComposedPointwise105 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep105` (Mint104
`onestep104_of_composed104` by application). -/
theorem onestep105_of_composed105 (h : ComposedPointwise105) :
    OneStep105 :=
  Mint104.onestep104_of_composed104 h

/-! ## The unpack (DISCHARGED, NEW in this mint) -/

/-- DISCHARGED, NEW in this mint (the minimal step made explicit):
`ComposedPointwise105` unpacks to the explicit existential — for
every `n ≥ 10`, `0 < ε < 1/4`, a coin count `Rr > 0`, a
degree-`≤ Dfun89 n ε` family `P`, a sample map `σOf`, the degree
bound uniform in `r j`, and per-`j ≤ n`, per-`x` a subfamily-good
set `B` with both bad fractions `≤ ε/4` and the pointwise reading
on `(¬SampleBad) ∩ B`.  Proved by unfolding the definition — this
is the exact content the irreducible analytic core must witness. -/
theorem composedUnpack105 (h : ComposedPointwise105)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (B : Fin Rr → Prop) (_ : DecidablePred B),
          ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          (∀ r, ¬Mint73.SampleBad73 n x ε (σOf r) → B r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x) :=
  h n ε hn hε0 hε4

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint104 `perCoinSelectorEval104` by
application). -/
theorem perCoinSelectorEval105 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint104.perCoinSelectorEval104 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint104
`perCoinComposedGoodPair104` by application). -/
theorem perCoinComposedGoodPair105 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint104.perCoinComposedGoodPair104 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint104
`goodFractionBound104` by application). -/
theorem goodFractionBound105 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint104.goodFractionBound104 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint104
`unionBound104` by application). -/
theorem unionBound105 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint104.unionBound104 hRr P Q

/-- DISCHARGED (one-step error, Mint105): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint104
`goodFractionOnestep104` by application — the explicit
`ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep105 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint104.goodFractionOnestep104 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction): two bad fractions
`≤ ε/4` each give bad-(good∧good) fraction `≤ ε` on `Fin Rr`
coins (Mint104 `unionBadFraction104` by application). -/
theorem unionBadFraction105 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint104.unionBadFraction104 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED, NEW in this mint (composed closure): two bad
fractions `≤ ε/4` each give simultaneously the two-sided
coin-space closure (good fraction `≥ 1 − ε`, bad-(good∧good)
fraction `≤ ε`) and the degree absorption
(`2D + r ≤ Dfun89 n ε` with the real
`400·√(n·(L+30))` envelope) — the full discharged
bookkeeping around the named field in one conjunction, proved
by Mint104's `twoSideClosure104` plus
`degreeAbsorptionChain104`. -/
theorem composedClosure105 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) ∧
    (2 * D + r ≤ Mint89.Dfun89 n ε) ∧
    (((2 * D + r : Nat) : ℝ) ≤
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) := by
  have htwo := Mint104.twoSideClosure104 hRr P Q hε0 hε4 hp hq
  have hdeg := Mint104.degreeAbsorptionChain104 hn hε0 hε4 hD hr
  exact ⟨htwo.1, htwo.2, hdeg.1, hdeg.2⟩

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint104 `samplingTail104` by application). -/
theorem samplingTail105 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint104.samplingTail104 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint104 `samplingTailUpper104` by
application).  Together with `samplingTail105` this is the tail
the composed-pointwise window event consumes. -/
theorem samplingTailUpper105 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint104.samplingTailUpper104 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint104 `degreeAbsorption104` by
application). -/
theorem degreeAbsorption105 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint104.degreeAbsorption104 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint104 `degreeBudget104` by
application). -/
theorem degreeBudget105 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint104.degreeBudget104 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget):
under `D ≤ Dfun89 (n/10) (ε/4)` and the sized width
`r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` absorbs as `2D + r ≤ Dfun89 n ε` and as a real
envelope is bounded by the sharp `400·√(n·(L+30))`
(Mint104 `degreeAbsorptionChain104` by application). -/
theorem degreeAbsorptionChain105 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint104.degreeAbsorptionChain104 hn hε0 hε4 hD hr

/-- DISCHARGED (good-pair absorbed gate chain): the composed
good-pair gate (degree `≤ 2D + r`, reading `thrBit`) threaded
through the absorption chain gives the explicit real envelope
on its degree whenever the width is sized (Mint104
`perCoinEnvelopeChain104` by application). -/
theorem perCoinEnvelopeChain105 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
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
  Mint104.perCoinEnvelopeChain104 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint104 `tollOverflow104` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow105 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint104.tollOverflow104 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint104 `construction104` by
application). -/
theorem construction105 (hstep : OneStep105) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint104.construction104 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive105 (hstep : OneStep105) :
    Mint46.AW15_RecursiveConstruction :=
  Mint104.recursive104 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_105 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep105) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint104.assemblyVia54_104 hγ hstep

/-- DISCHARGED: Mint104's two-sided coin closure (Mint104
`twoSideClosure104` by application). -/
theorem twoSideClosure105 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  Mint104.twoSideClosure104 hRr P Q hε0 hε4 hp hq

/-- Verdict record for Mint105 (content-carrying): the
per-coin composed evaluation (selector band + good-pair
threading), the good-fraction bound with the explicit
`≥ 1 − ε` closure and the complementary `≤ ε` bad-fraction
closure, the `ε/4` sampling tails (both sides) and union
bound, the degree absorption/budget into `Dfun89` with the
chained real envelope, the new four-part composed closure
(`composedClosure105`), the toll-overflow background, and the
unpack of the named field (`composedUnpack105`) hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from the
single named composed-pointwise sub-field
`ComposedPointwise105` (which implies `OneStep105`). -/
theorem mint105_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise105 → OneStep105) ∧
    (ComposedPointwise105 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise105 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep105_of_composed105 h,
   fun h => recursive105 (onestep105_of_composed105 h),
   fun h => assemblyVia54_105 hγ (onestep105_of_composed105 h),
   fun n hn x ε h0 h4 => samplingTail105 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval105
#print axioms perCoinComposedGoodPair105
#print axioms composedUnpack105
#print axioms goodFractionBound105
#print axioms unionBound105
#print axioms goodFractionOnestep105
#print axioms unionBadFraction105
#print axioms composedClosure105
#print axioms twoSideClosure105
#print axioms samplingTail105
#print axioms samplingTailUpper105
#print axioms degreeAbsorption105
#print axioms degreeBudget105
#print axioms degreeAbsorptionChain105
#print axioms perCoinEnvelopeChain105
#print axioms tollOverflow105
#print axioms onestep105_of_composed105
#print axioms construction105
#print axioms recursive105
#print axioms assemblyVia54_105
#print axioms mint105_verdict

end Mint105

end FrontierB3bMint
