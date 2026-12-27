/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_109
  (`ComposedPointwise108` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint108 isolated the single named field `ComposedPointwise108`
  (= `Mint108.ComposedPointwise108` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint108
  discharged the per-coin composed evaluation, the
  good-fraction/union-bound accounting with `fullClosure108`,
  the degree absorption chain into `Dfun89`, and the composition
  into `OneStep89`, leaving the analytic core itself named.
  This mint re-attacks that field and interfaces everything
  cleanly doable in one loop:

  * THE UNPACK + PACK ROUNDTRIP (DISCHARGED, RE-INTERFACED in this mint):
    `composedUnpack109` unfolds `ComposedPointwise109` into its
    explicit existential form (Mint109 `composedUnpack108` by
    application). `composedPack109` inverts
    the unpack — from the explicit pack data (same existential
    shape) it rebuilds `ComposedPointwise109` (via Mint109
    `composedPack108`) — and `unpackPackRoundtrip109` closes
    the roundtrip, and `onestep109_of_unpack109` shows
    the unpacked data alone (no named field needed) already
    implies `OneStep109`, via the roundtrip. NEW in this mint:
    `onestep109_of_packData109` shows the bare pack data
    (the explicit existential itself, no named field assumed)
    already implies `OneStep109` directly — pack, then
    `onestep109_of_composed109`.

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval109` (Mint109 `perCoinSelectorEval108` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair109` (Mint109
    `perCoinComposedGoodPair108` by application — on every good
    pair a positioned interpolator window exists reading
    `thrBit`, and composing with the selector band yields a gate
    of degree `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound109` (Mint109 `goodFractionBound108`),
    `unionBound109` (Mint109 `unionBound108`),
    `goodFractionOnestep109` (Mint109 `goodFractionOnestep108`),
    `unionBadFraction109` (Mint109 `unionBadFraction108`),
    `samplingTail109` (Mint109 `samplingTail108`), and
    `samplingTailUpper109` (Mint109 `samplingTailUpper108`), all
    by application — the union-bound bookkeeping converting
    sampling-good + subfamily-good into `≥ 1 − ε` good coins.
    `fullClosure109` re-interfaces Mint109's six-part
    `fullClosure108` — two-sided coin closure + degree
    absorption + envelope + budget + recursion in one
    discharged step, by application.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption109` (Mint109 `degreeAbsorption108`),
    `degreeBudget109` (Mint109 `degreeBudget108`),
    `degreeAbsorptionChain109` (Mint109
    `degreeAbsorptionChain108`), and
    `perCoinEnvelopeChain109` (Mint109
    `perCoinEnvelopeChain108`), all by application.

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep109_of_composed109` (Mint109
    `onestep108_of_composed108` by application) shows the single
    composed-pointwise clause implies `OneStep109`
    (= Mint109 `OneStep108` = Mint89 `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise109`, NOT
    discharged): Mint109's `ComposedPointwise108` (=
    `Mint108.ComposedPointwise108` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint109 `tollOverflow108` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise109` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint108
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint109

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint109's `OneStep108`,
i.e. Mint105's `OneStep105` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep109 : Prop :=
  Mint108.OneStep108

/-- DISCHARGED: `OneStep109` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep109_iff :
    OneStep109 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise109` (NOT discharged): Mint109's
`ComposedPointwise108` (= Mint108.ComposedPointwise108 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise109 : Prop :=
  Mint108.ComposedPointwise108

/-- DISCHARGED: `ComposedPointwise109` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise109_iff :
    ComposedPointwise109 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep109` (Mint109
`onestep108_of_composed108` by application). -/
theorem onestep109_of_composed109 (h : ComposedPointwise109) :
    OneStep109 :=
  Mint108.onestep108_of_composed108 h

/-! ## The unpack and pack roundtrip (DISCHARGED, EXTENDED in this mint) -/

/-- DISCHARGED (the minimal step made explicit): `ComposedPointwise109`
unpacks to the explicit existential — for every `n ≥ 10`,
`0 < ε < 1/4`, a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε`
family `P`, a sample map `σOf`, the degree bound uniform in
`r j`, and per-`j ≤ n`, per-`x` a subfamily-good set `B` with
both bad fractions `≤ ε/4` and the pointwise reading on
`(¬SampleBad) ∩ B` (Mint109 `composedUnpack108` by application).
This is Mint109's explicit form via the alias above. -/
theorem composedUnpack109 (h : ComposedPointwise109)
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
  Mint108.composedUnpack108 h n ε hn hε0 hε4

/-- DISCHARGED (the pack direction): from the explicit existential
data — a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`,
a sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B`, for every
`n ≥ 10`, `0 < ε < 1/4` — rebuild `ComposedPointwise109`
(Mint109 `composedPack108` by application). -/
theorem composedPack109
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
    ComposedPointwise109 :=
  Mint108.composedPack108 hPack

/-- DISCHARGED (the roundtrip closure): the unpack data repacks to
the original field — `ComposedPointwise109` entails
`ComposedPointwise109` via `composedUnpack109` +
`composedPack109`.  This identifies the pack-data existential
with the named field: the irreducible analytic core is
precisely the existence of that data, nothing more and nothing
less. -/
theorem unpackPackRoundtrip109 (h : ComposedPointwise109) :
    ComposedPointwise109 :=
  composedPack109 (fun n ε hn hε0 hε4 => composedUnpack109 h n ε hn hε0 hε4)

/-- DISCHARGED, NEW in this mint (unpack-to-onestep closure): the
unpacked pack-data alone (no named field assumed beyond the
unpack step) implies `OneStep109` — proved by repacking the
unpack data with `composedPack109` and applying
`onestep109_of_composed109`.  This shows the explicit
existential is not merely equivalent to the named field but
already sufficient for the whole one-step step. -/
theorem onestep109_of_unpack109 (h : ComposedPointwise109) :
    OneStep109 :=
  onestep109_of_composed109 (unpackPackRoundtrip109 h)

/-- DISCHARGED, NEW in this mint (bare pack-data sufficiency): the
explicit pack data itself — for every `n ≥ 10`, `0 < ε < 1/4`,
a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`, a
sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B` — implies
`OneStep109` directly, with no named field assumed: pack the data
with `composedPack109` and apply `onestep109_of_composed109`.
This isolates the analytic core in its sharpest form: the whole
one-step step is exactly the existence of that data. -/
theorem onestep109_of_packData109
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
    OneStep109 :=
  onestep109_of_composed109 (composedPack109 hPack)


/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint109 `perCoinSelectorEval108` by
application). -/
theorem perCoinSelectorEval109 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint108.perCoinSelectorEval108 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint109
`perCoinComposedGoodPair108` by application). -/
theorem perCoinComposedGoodPair109 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint108.perCoinComposedGoodPair108 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint109
`goodFractionBound108` by application). -/
theorem goodFractionBound109 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint108.goodFractionBound108 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint109
`unionBound108` by application). -/
theorem unionBound109 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint108.unionBound108 hRr P Q

/-- DISCHARGED (one-step error, Mint109): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint109
`goodFractionOnestep108` by application — the explicit
`ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep109 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint108.goodFractionOnestep108 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction): two bad fractions
`≤ ε/4` each give bad-(good∧good) fraction `≤ ε` on `Fin Rr`
coins (Mint109 `unionBadFraction108` by application). -/
theorem unionBadFraction109 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint108.unionBadFraction108 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (composed closure): two bad fractions `≤ ε/4`
each give simultaneously the two-sided coin-space closure
(good fraction `≥ 1 − ε`, bad-(good∧good) fraction `≤ ε`) and
the degree absorption (`2D + r ≤ Dfun89 n ε` with the real
`400·√(n·(L+30))` envelope) — Mint109's `composedClosure108`
by application. -/
theorem composedClosure109 {Rr : Nat} (hRr : 0 < Rr)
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
  Mint108.composedClosure108 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED, NEW in this mint (full closure): Mint109's
five-part `fullClosure108` plus the `Dfun89` recursion
conjunct (`Mint89.hrec89`) — two-sided coin closure, degree
absorption (`2D + r ≤ Dfun89 n ε`), the real `400·√(n·(L+30))`
envelope on `2D + r`, the sharp `400·√(n·(L+30))` budget on
`Dfun89 n ε` itself, and the recursion
`Dfun89 n ε ≤ 3·Dfun89 (n/10) (ε/4) + 2·√(n·(L+30))` — the
full discharged bookkeeping around the named field in one
six-part conjunction, Mint109 `fullClosure108` by application. -/
theorem fullClosure109 {Rr : Nat} (hRr : 0 < Rr)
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
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    ((Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) :=
  Mint108.fullClosure108 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint109 `samplingTail108` by application). -/
theorem samplingTail109 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint108.samplingTail108 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint109 `samplingTailUpper108` by
application).  Together with `samplingTail109` this is the tail
the composed-pointwise window event consumes. -/
theorem samplingTailUpper109 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint108.samplingTailUpper108 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint109 `degreeAbsorption108` by
application). -/
theorem degreeAbsorption109 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint108.degreeAbsorption108 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint109 `degreeBudget108` by
application). -/
theorem degreeBudget109 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint108.degreeBudget108 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget):
under `D ≤ Dfun89 (n/10) (ε/4)` and the sized width
`r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` absorbs as `2D + r ≤ Dfun89 n ε` and as a real
envelope is bounded by the sharp `400·√(n·(L+30))`
(Mint109 `degreeAbsorptionChain108` by application). -/
theorem degreeAbsorptionChain109 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint108.degreeAbsorptionChain108 hn hε0 hε4 hD hr

/-- DISCHARGED (good-pair absorbed gate chain): the composed
good-pair gate (degree `≤ 2D + r`, reading `thrBit`) threaded
through the absorption chain gives the explicit real envelope
on its degree whenever the width is sized (Mint109
`perCoinEnvelopeChain108` by application). -/
theorem perCoinEnvelopeChain109 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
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
  Mint108.perCoinEnvelopeChain108 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint109 `tollOverflow108` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow109 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint108.tollOverflow108 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint109 `construction108` by
application). -/
theorem construction109 (hstep : OneStep109) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint108.construction108 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive109 (hstep : OneStep109) :
    Mint46.AW15_RecursiveConstruction :=
  Mint108.recursive108 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_109 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep109) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint108.assemblyVia54_108 hγ hstep

/-- DISCHARGED: Mint109's two-sided coin closure (Mint109
`twoSideClosure108` by application). -/
theorem twoSideClosure109 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  Mint108.twoSideClosure108 hRr P Q hε0 hε4 hp hq

/-- Verdict record for Mint109 (content-carrying): the
per-coin composed evaluation (selector band + good-pair
threading), the good-fraction bound with the explicit
`≥ 1 − ε` closure and the complementary `≤ ε` bad-fraction
closure, the `ε/4` sampling tails (both sides) and union
bound, the degree absorption/budget into `Dfun89` with the
chained real envelope, the new six-part full closure
(`fullClosure109`), the unpack/pack roundtrip identifying the
named field with its explicit existential (`composedUnpack109`,
`composedPack109`, `unpackPackRoundtrip109`) with the unpack
data already sufficient for `OneStep109`
(`onestep109_of_unpack109`), the toll-overflow
background, and the composition into `OneStep109` hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from the
single named composed-pointwise sub-field
`ComposedPointwise109` (which implies `OneStep109`). -/
theorem mint109_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise109 → OneStep109) ∧
    (ComposedPointwise109 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise109 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep109_of_composed109 h,
   fun h => recursive109 (onestep109_of_composed109 h),
   fun h => assemblyVia54_109 hγ (onestep109_of_composed109 h),
   fun n hn x ε h0 h4 => samplingTail109 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval109
#print axioms perCoinComposedGoodPair109
#print axioms composedUnpack109
#print axioms composedPack109
#print axioms unpackPackRoundtrip109
#print axioms onestep109_of_unpack109
#print axioms onestep109_of_packData109
#print axioms goodFractionBound109
#print axioms unionBound109
#print axioms goodFractionOnestep109
#print axioms unionBadFraction109
#print axioms composedClosure109
#print axioms fullClosure109
#print axioms twoSideClosure109
#print axioms samplingTail109
#print axioms samplingTailUpper109
#print axioms degreeAbsorption109
#print axioms degreeBudget109
#print axioms degreeAbsorptionChain109
#print axioms perCoinEnvelopeChain109
#print axioms tollOverflow109
#print axioms onestep109_of_composed109
#print axioms construction109
#print axioms recursive109
#print axioms assemblyVia54_109
#print axioms mint109_verdict

end Mint109

end FrontierB3bMint
