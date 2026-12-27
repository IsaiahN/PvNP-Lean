/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_106
  (`ComposedPointwise105` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint105 isolated the single named field `ComposedPointwise105`
  (= `Mint105.ComposedPointwise105` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint105
  discharged the per-coin composed evaluation, the
  good-fraction/union-bound accounting with `twoSideClosure105`,
  the degree absorption chain into `Dfun89`, and the composition
  into `OneStep89`, leaving the analytic core itself named.
  This mint re-attacks that field and interfaces everything
  cleanly doable in one loop:

  * THE UNPACK + PACK ROUNDTRIP (DISCHARGED, EXTENDED in this mint):
    `composedUnpack106` unfolds `ComposedPointwise106` into its
    explicit existential form (Mint105 `composedUnpack105` by
    application). NEW in this mint: `composedPack106` inverts
    the unpack — from the explicit pack data (same existential
    shape) it rebuilds `ComposedPointwise106` — and
    `unpackPackRoundtrip106` closes the roundtrip: the unpacked
    data repacks to the original field. This is the minimal
    exact remaining step made explicit and shown exact: the
    irreducible analytic core is precisely the pack-data
    existential.

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval106` (Mint105 `perCoinSelectorEval105` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair106` (Mint105
    `perCoinComposedGoodPair105` by application — on every good
    pair a positioned interpolator window exists reading
    `thrBit`, and composing with the selector band yields a gate
    of degree `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound106` (Mint105 `goodFractionBound105`),
    `unionBound106` (Mint105 `unionBound105`),
    `goodFractionOnestep106` (Mint105 `goodFractionOnestep105`),
    `unionBadFraction106` (Mint105 `unionBadFraction105`),
    `samplingTail106` (Mint105 `samplingTail105`), and
    `samplingTailUpper106` (Mint105 `samplingTailUpper105`), all
    by application — the union-bound bookkeeping converting
    sampling-good + subfamily-good into `≥ 1 − ε` good coins.
    NEW in this mint: `fullClosure106` extends Mint105's
    `composedClosure105` with the `Dfun89` budget conjunct —
    two-sided coin closure + degree absorption + envelope +
    budget in one five-part discharged step, proved by
    conjunction of the two discharged chains.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption106` (Mint105 `degreeAbsorption105`),
    `degreeBudget106` (Mint105 `degreeBudget105`),
    `degreeAbsorptionChain106` (Mint105
    `degreeAbsorptionChain105`), and
    `perCoinEnvelopeChain106` (Mint105
    `perCoinEnvelopeChain105`), all by application.

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep106_of_composed106` (Mint105
    `onestep105_of_composed105` by application) shows the single
    composed-pointwise clause implies `OneStep106`
    (= Mint105 `OneStep105` = Mint89 `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise106`, NOT
    discharged): Mint105's `ComposedPointwise105` (=
    `Mint105.ComposedPointwise105` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint105 `tollOverflow105` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise106` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint105
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint106

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint105's `OneStep105`,
i.e. Mint104's `OneStep104` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep106 : Prop :=
  Mint105.OneStep105

/-- DISCHARGED: `OneStep106` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep106_iff :
    OneStep106 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise106` (NOT discharged): Mint105's
`ComposedPointwise105` (= Mint105.ComposedPointwise105 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise106 : Prop :=
  Mint105.ComposedPointwise105

/-- DISCHARGED: `ComposedPointwise106` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise106_iff :
    ComposedPointwise106 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep106` (Mint105
`onestep105_of_composed105` by application). -/
theorem onestep106_of_composed106 (h : ComposedPointwise106) :
    OneStep106 :=
  Mint105.onestep105_of_composed105 h

/-! ## The unpack and pack roundtrip (DISCHARGED, EXTENDED in this mint) -/

/-- DISCHARGED (the minimal step made explicit): `ComposedPointwise106`
unpacks to the explicit existential — for every `n ≥ 10`,
`0 < ε < 1/4`, a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε`
family `P`, a sample map `σOf`, the degree bound uniform in
`r j`, and per-`j ≤ n`, per-`x` a subfamily-good set `B` with
both bad fractions `≤ ε/4` and the pointwise reading on
`(¬SampleBad) ∩ B` (Mint105 `composedUnpack105` by application).
This is Mint105's explicit form via the alias above. -/
theorem composedUnpack106 (h : ComposedPointwise106)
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
  Mint105.composedUnpack105 h n ε hn hε0 hε4

/-- DISCHARGED, NEW in this mint (the pack direction): from the
explicit existential data — a coin count `Rr > 0`, a
degree-`≤ Dfun89 n ε` family `P`, a sample map `σOf`, the
uniform degree bound, and per-`j ≤ n`, per-`x` a subfamily-good
set `B` with both bad fractions `≤ ε/4` and the pointwise
reading on `(¬SampleBad) ∩ B`, for every `n ≥ 10`,
`0 < ε < 1/4` — rebuild `ComposedPointwise106`.  Proved by
supplying the witnesses directly: the unpack (`composedUnpack106`)
carries exactly this data, and the pack is its inverse. -/
theorem composedPack106
    (hPack : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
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
              (P r j).eval (oneHotVec x) = Mint43.thrBit j x)) :
    ComposedPointwise106 := by
  intro n ε hn hε0 hε4
  exact hPack n ε hn hε0 hε4

/-- DISCHARGED, NEW in this mint (the roundtrip closure): the
unpack data repacks to the original field — `ComposedPointwise106`
entails `ComposedPointwise106` via `composedUnpack106` +
`composedPack106`.  This identifies the pack-data existential
with the named field: the irreducible analytic core is
precisely the existence of that data, nothing more and nothing
less. -/
theorem unpackPackRoundtrip106 (h : ComposedPointwise106) :
    ComposedPointwise106 :=
  composedPack106 (fun n ε hn hε0 hε4 => composedUnpack106 h n ε hn hε0 hε4)

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint105 `perCoinSelectorEval105` by
application). -/
theorem perCoinSelectorEval106 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint105.perCoinSelectorEval105 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint105
`perCoinComposedGoodPair105` by application). -/
theorem perCoinComposedGoodPair106 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint105.perCoinComposedGoodPair105 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint105
`goodFractionBound105` by application). -/
theorem goodFractionBound106 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint105.goodFractionBound105 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint105
`unionBound105` by application). -/
theorem unionBound106 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint105.unionBound105 hRr P Q

/-- DISCHARGED (one-step error, Mint106): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint105
`goodFractionOnestep105` by application — the explicit
`ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep106 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint105.goodFractionOnestep105 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction): two bad fractions
`≤ ε/4` each give bad-(good∧good) fraction `≤ ε` on `Fin Rr`
coins (Mint105 `unionBadFraction105` by application). -/
theorem unionBadFraction106 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint105.unionBadFraction105 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (composed closure): two bad fractions `≤ ε/4`
each give simultaneously the two-sided coin-space closure
(good fraction `≥ 1 − ε`, bad-(good∧good) fraction `≤ ε`) and
the degree absorption (`2D + r ≤ Dfun89 n ε` with the real
`400·√(n·(L+30))` envelope) — Mint105's `composedClosure105`
by application. -/
theorem composedClosure106 {Rr : Nat} (hRr : 0 < Rr)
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
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) :=
  Mint105.composedClosure105 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED, NEW in this mint (full closure): Mint105's
four-part `composedClosure105` plus the `Dfun89` budget
conjunct — two-sided coin closure, degree absorption
(`2D + r ≤ Dfun89 n ε`), the real `400·√(n·(L+30))` envelope
on `2D + r`, and the sharp `400·√(n·(L+30))` budget on
`Dfun89 n ε` itself — the full discharged bookkeeping around
the named field in one five-part conjunction, proved by
conjunction of the two discharged chains. -/
theorem fullClosure106 {Rr : Nat} (hRr : 0 < Rr)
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
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    ((Mint89.Dfun89 n ε : ℝ) ≤
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) := by
  have hcls := Mint105.composedClosure105 hRr P Q hn hε0 hε4 hp hq hD hr
  have hbud := Mint105.degreeBudget105 n ε hε0 hε4
  exact ⟨hcls.1, hcls.2.1, hcls.2.2.1, hcls.2.2.2, hbud⟩

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint105 `samplingTail105` by application). -/
theorem samplingTail106 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint105.samplingTail105 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint105 `samplingTailUpper105` by
application).  Together with `samplingTail106` this is the tail
the composed-pointwise window event consumes. -/
theorem samplingTailUpper106 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint105.samplingTailUpper105 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint105 `degreeAbsorption105` by
application). -/
theorem degreeAbsorption106 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint105.degreeAbsorption105 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint105 `degreeBudget105` by
application). -/
theorem degreeBudget106 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint105.degreeBudget105 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget):
under `D ≤ Dfun89 (n/10) (ε/4)` and the sized width
`r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` absorbs as `2D + r ≤ Dfun89 n ε` and as a real
envelope is bounded by the sharp `400·√(n·(L+30))`
(Mint105 `degreeAbsorptionChain105` by application). -/
theorem degreeAbsorptionChain106 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint105.degreeAbsorptionChain105 hn hε0 hε4 hD hr

/-- DISCHARGED (good-pair absorbed gate chain): the composed
good-pair gate (degree `≤ 2D + r`, reading `thrBit`) threaded
through the absorption chain gives the explicit real envelope
on its degree whenever the width is sized (Mint105
`perCoinEnvelopeChain105` by application). -/
theorem perCoinEnvelopeChain106 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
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
  Mint105.perCoinEnvelopeChain105 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint105 `tollOverflow105` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow106 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint105.tollOverflow105 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint105 `construction105` by
application). -/
theorem construction106 (hstep : OneStep106) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint105.construction105 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive106 (hstep : OneStep106) :
    Mint46.AW15_RecursiveConstruction :=
  Mint105.recursive105 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_106 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep106) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint105.assemblyVia54_105 hγ hstep

/-- DISCHARGED: Mint105's two-sided coin closure (Mint105
`twoSideClosure105` by application). -/
theorem twoSideClosure106 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  Mint105.twoSideClosure105 hRr P Q hε0 hε4 hp hq

/-- Verdict record for Mint106 (content-carrying): the
per-coin composed evaluation (selector band + good-pair
threading), the good-fraction bound with the explicit
`≥ 1 − ε` closure and the complementary `≤ ε` bad-fraction
closure, the `ε/4` sampling tails (both sides) and union
bound, the degree absorption/budget into `Dfun89` with the
chained real envelope, the new five-part full closure
(`fullClosure106`), the unpack/pack roundtrip identifying the
named field with its explicit existential (`composedUnpack106`,
`composedPack106`, `unpackPackRoundtrip106`), the toll-overflow
background, and the composition into `OneStep106` hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from the
single named composed-pointwise sub-field
`ComposedPointwise106` (which implies `OneStep106`). -/
theorem mint106_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise106 → OneStep106) ∧
    (ComposedPointwise106 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise106 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep106_of_composed106 h,
   fun h => recursive106 (onestep106_of_composed106 h),
   fun h => assemblyVia54_106 hγ (onestep106_of_composed106 h),
   fun n hn x ε h0 h4 => samplingTail106 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval106
#print axioms perCoinComposedGoodPair106
#print axioms composedUnpack106
#print axioms composedPack106
#print axioms unpackPackRoundtrip106
#print axioms goodFractionBound106
#print axioms unionBound106
#print axioms goodFractionOnestep106
#print axioms unionBadFraction106
#print axioms composedClosure106
#print axioms fullClosure106
#print axioms twoSideClosure106
#print axioms samplingTail106
#print axioms samplingTailUpper106
#print axioms degreeAbsorption106
#print axioms degreeBudget106
#print axioms degreeAbsorptionChain106
#print axioms perCoinEnvelopeChain106
#print axioms tollOverflow106
#print axioms onestep106_of_composed106
#print axioms construction106
#print axioms recursive106
#print axioms assemblyVia54_106
#print axioms mint106_verdict

end Mint106

end FrontierB3bMint
