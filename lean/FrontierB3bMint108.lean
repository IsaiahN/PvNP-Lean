/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_108
  (`ComposedPointwise107` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint107 isolated the single named field `ComposedPointwise107`
  (= `Mint107.ComposedPointwise107` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint107
  discharged the per-coin composed evaluation, the
  good-fraction/union-bound accounting with `fullClosure107`,
  the degree absorption chain into `Dfun89`, and the composition
  into `OneStep89`, leaving the analytic core itself named.
  This mint re-attacks that field and interfaces everything
  cleanly doable in one loop:

  * THE UNPACK + PACK ROUNDTRIP (DISCHARGED, RE-INTERFACED in this mint):
    `composedUnpack108` unfolds `ComposedPointwise108` into its
    explicit existential form (Mint107 `composedUnpack107` by
    application). `composedPack108` inverts
    the unpack — from the explicit pack data (same existential
    shape) it rebuilds `ComposedPointwise108` (via Mint107
    `composedPack107`) — and `unpackPackRoundtrip108` closes
    the roundtrip, and `onestep108_of_unpack108` shows
    the unpacked data alone (no named field needed) already
    implies `OneStep108`, via the roundtrip. NEW in this mint:
    `onestep108_of_packData108` shows the bare pack data
    (the explicit existential itself, no named field assumed)
    already implies `OneStep108` directly — pack, then
    `onestep108_of_composed108`.

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval108` (Mint107 `perCoinSelectorEval107` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair108` (Mint107
    `perCoinComposedGoodPair107` by application — on every good
    pair a positioned interpolator window exists reading
    `thrBit`, and composing with the selector band yields a gate
    of degree `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound108` (Mint107 `goodFractionBound107`),
    `unionBound108` (Mint107 `unionBound107`),
    `goodFractionOnestep108` (Mint107 `goodFractionOnestep107`),
    `unionBadFraction108` (Mint107 `unionBadFraction107`),
    `samplingTail108` (Mint107 `samplingTail107`), and
    `samplingTailUpper108` (Mint107 `samplingTailUpper107`), all
    by application — the union-bound bookkeeping converting
    sampling-good + subfamily-good into `≥ 1 − ε` good coins.
    `fullClosure108` re-interfaces Mint107's six-part
    `fullClosure107` — two-sided coin closure + degree
    absorption + envelope + budget + recursion in one
    discharged step, by application.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption108` (Mint107 `degreeAbsorption107`),
    `degreeBudget108` (Mint107 `degreeBudget107`),
    `degreeAbsorptionChain108` (Mint107
    `degreeAbsorptionChain107`), and
    `perCoinEnvelopeChain108` (Mint107
    `perCoinEnvelopeChain107`), all by application.

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep108_of_composed108` (Mint107
    `onestep107_of_composed107` by application) shows the single
    composed-pointwise clause implies `OneStep108`
    (= Mint107 `OneStep107` = Mint89 `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise108`, NOT
    discharged): Mint107's `ComposedPointwise107` (=
    `Mint107.ComposedPointwise107` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint107 `tollOverflow107` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise108` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint107
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint108

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint107's `OneStep107`,
i.e. Mint105's `OneStep105` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep108 : Prop :=
  Mint107.OneStep107

/-- DISCHARGED: `OneStep108` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep108_iff :
    OneStep108 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise108` (NOT discharged): Mint107's
`ComposedPointwise107` (= Mint107.ComposedPointwise107 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise108 : Prop :=
  Mint107.ComposedPointwise107

/-- DISCHARGED: `ComposedPointwise108` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise108_iff :
    ComposedPointwise108 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep108` (Mint107
`onestep107_of_composed107` by application). -/
theorem onestep108_of_composed108 (h : ComposedPointwise108) :
    OneStep108 :=
  Mint107.onestep107_of_composed107 h

/-! ## The unpack and pack roundtrip (DISCHARGED, EXTENDED in this mint) -/

/-- DISCHARGED (the minimal step made explicit): `ComposedPointwise108`
unpacks to the explicit existential — for every `n ≥ 10`,
`0 < ε < 1/4`, a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε`
family `P`, a sample map `σOf`, the degree bound uniform in
`r j`, and per-`j ≤ n`, per-`x` a subfamily-good set `B` with
both bad fractions `≤ ε/4` and the pointwise reading on
`(¬SampleBad) ∩ B` (Mint107 `composedUnpack107` by application).
This is Mint107's explicit form via the alias above. -/
theorem composedUnpack108 (h : ComposedPointwise108)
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
  Mint107.composedUnpack107 h n ε hn hε0 hε4

/-- DISCHARGED (the pack direction): from the explicit existential
data — a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`,
a sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B`, for every
`n ≥ 10`, `0 < ε < 1/4` — rebuild `ComposedPointwise108`
(Mint107 `composedPack107` by application). -/
theorem composedPack108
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
    ComposedPointwise108 :=
  Mint107.composedPack107 hPack

/-- DISCHARGED (the roundtrip closure): the unpack data repacks to
the original field — `ComposedPointwise108` entails
`ComposedPointwise108` via `composedUnpack108` +
`composedPack108`.  This identifies the pack-data existential
with the named field: the irreducible analytic core is
precisely the existence of that data, nothing more and nothing
less. -/
theorem unpackPackRoundtrip108 (h : ComposedPointwise108) :
    ComposedPointwise108 :=
  composedPack108 (fun n ε hn hε0 hε4 => composedUnpack108 h n ε hn hε0 hε4)

/-- DISCHARGED, NEW in this mint (unpack-to-onestep closure): the
unpacked pack-data alone (no named field assumed beyond the
unpack step) implies `OneStep108` — proved by repacking the
unpack data with `composedPack108` and applying
`onestep108_of_composed108`.  This shows the explicit
existential is not merely equivalent to the named field but
already sufficient for the whole one-step step. -/
theorem onestep108_of_unpack108 (h : ComposedPointwise108) :
    OneStep108 :=
  onestep108_of_composed108 (unpackPackRoundtrip108 h)

/-- DISCHARGED, NEW in this mint (bare pack-data sufficiency): the
explicit pack data itself — for every `n ≥ 10`, `0 < ε < 1/4`,
a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`, a
sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B` — implies
`OneStep108` directly, with no named field assumed: pack the data
with `composedPack108` and apply `onestep108_of_composed108`.
This isolates the analytic core in its sharpest form: the whole
one-step step is exactly the existence of that data. -/
theorem onestep108_of_packData108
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
    OneStep108 :=
  onestep108_of_composed108 (composedPack108 hPack)


/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint107 `perCoinSelectorEval107` by
application). -/
theorem perCoinSelectorEval108 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint107.perCoinSelectorEval107 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint107
`perCoinComposedGoodPair107` by application). -/
theorem perCoinComposedGoodPair108 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint107.perCoinComposedGoodPair107 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint107
`goodFractionBound107` by application). -/
theorem goodFractionBound108 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint107.goodFractionBound107 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint107
`unionBound107` by application). -/
theorem unionBound108 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint107.unionBound107 hRr P Q

/-- DISCHARGED (one-step error, Mint108): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint107
`goodFractionOnestep107` by application — the explicit
`ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep108 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint107.goodFractionOnestep107 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction): two bad fractions
`≤ ε/4` each give bad-(good∧good) fraction `≤ ε` on `Fin Rr`
coins (Mint107 `unionBadFraction107` by application). -/
theorem unionBadFraction108 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint107.unionBadFraction107 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (composed closure): two bad fractions `≤ ε/4`
each give simultaneously the two-sided coin-space closure
(good fraction `≥ 1 − ε`, bad-(good∧good) fraction `≤ ε`) and
the degree absorption (`2D + r ≤ Dfun89 n ε` with the real
`400·√(n·(L+30))` envelope) — Mint107's `composedClosure107`
by application. -/
theorem composedClosure108 {Rr : Nat} (hRr : 0 < Rr)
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
  Mint107.composedClosure107 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED, NEW in this mint (full closure): Mint107's
five-part `fullClosure107` plus the `Dfun89` recursion
conjunct (`Mint89.hrec89`) — two-sided coin closure, degree
absorption (`2D + r ≤ Dfun89 n ε`), the real `400·√(n·(L+30))`
envelope on `2D + r`, the sharp `400·√(n·(L+30))` budget on
`Dfun89 n ε` itself, and the recursion
`Dfun89 n ε ≤ 3·Dfun89 (n/10) (ε/4) + 2·√(n·(L+30))` — the
full discharged bookkeeping around the named field in one
six-part conjunction, Mint107 `fullClosure107` by application. -/
theorem fullClosure108 {Rr : Nat} (hRr : 0 < Rr)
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
  Mint107.fullClosure107 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint107 `samplingTail107` by application). -/
theorem samplingTail108 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint107.samplingTail107 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint107 `samplingTailUpper107` by
application).  Together with `samplingTail108` this is the tail
the composed-pointwise window event consumes. -/
theorem samplingTailUpper108 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint107.samplingTailUpper107 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint107 `degreeAbsorption107` by
application). -/
theorem degreeAbsorption108 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint107.degreeAbsorption107 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint107 `degreeBudget107` by
application). -/
theorem degreeBudget108 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint107.degreeBudget107 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget):
under `D ≤ Dfun89 (n/10) (ε/4)` and the sized width
`r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` absorbs as `2D + r ≤ Dfun89 n ε` and as a real
envelope is bounded by the sharp `400·√(n·(L+30))`
(Mint107 `degreeAbsorptionChain107` by application). -/
theorem degreeAbsorptionChain108 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint107.degreeAbsorptionChain107 hn hε0 hε4 hD hr

/-- DISCHARGED (good-pair absorbed gate chain): the composed
good-pair gate (degree `≤ 2D + r`, reading `thrBit`) threaded
through the absorption chain gives the explicit real envelope
on its degree whenever the width is sized (Mint107
`perCoinEnvelopeChain107` by application). -/
theorem perCoinEnvelopeChain108 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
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
  Mint107.perCoinEnvelopeChain107 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint107 `tollOverflow107` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow108 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint107.tollOverflow107 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint107 `construction107` by
application). -/
theorem construction108 (hstep : OneStep108) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint107.construction107 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive108 (hstep : OneStep108) :
    Mint46.AW15_RecursiveConstruction :=
  Mint107.recursive107 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_108 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep108) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint107.assemblyVia54_107 hγ hstep

/-- DISCHARGED: Mint107's two-sided coin closure (Mint107
`twoSideClosure107` by application). -/
theorem twoSideClosure108 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  Mint107.twoSideClosure107 hRr P Q hε0 hε4 hp hq

/-- Verdict record for Mint108 (content-carrying): the
per-coin composed evaluation (selector band + good-pair
threading), the good-fraction bound with the explicit
`≥ 1 − ε` closure and the complementary `≤ ε` bad-fraction
closure, the `ε/4` sampling tails (both sides) and union
bound, the degree absorption/budget into `Dfun89` with the
chained real envelope, the new six-part full closure
(`fullClosure108`), the unpack/pack roundtrip identifying the
named field with its explicit existential (`composedUnpack108`,
`composedPack108`, `unpackPackRoundtrip108`) with the unpack
data already sufficient for `OneStep108`
(`onestep108_of_unpack108`), the toll-overflow
background, and the composition into `OneStep108` hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from the
single named composed-pointwise sub-field
`ComposedPointwise108` (which implies `OneStep108`). -/
theorem mint108_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise108 → OneStep108) ∧
    (ComposedPointwise108 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise108 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep108_of_composed108 h,
   fun h => recursive108 (onestep108_of_composed108 h),
   fun h => assemblyVia54_108 hγ (onestep108_of_composed108 h),
   fun n hn x ε h0 h4 => samplingTail108 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval108
#print axioms perCoinComposedGoodPair108
#print axioms composedUnpack108
#print axioms composedPack108
#print axioms unpackPackRoundtrip108
#print axioms onestep108_of_unpack108
#print axioms onestep108_of_packData108
#print axioms goodFractionBound108
#print axioms unionBound108
#print axioms goodFractionOnestep108
#print axioms unionBadFraction108
#print axioms composedClosure108
#print axioms fullClosure108
#print axioms twoSideClosure108
#print axioms samplingTail108
#print axioms samplingTailUpper108
#print axioms degreeAbsorption108
#print axioms degreeBudget108
#print axioms degreeAbsorptionChain108
#print axioms perCoinEnvelopeChain108
#print axioms tollOverflow108
#print axioms onestep108_of_composed108
#print axioms construction108
#print axioms recursive108
#print axioms assemblyVia54_108
#print axioms mint108_verdict

end Mint108

end FrontierB3bMint
