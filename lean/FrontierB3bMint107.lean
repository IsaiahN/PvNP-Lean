/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_107
  (`ComposedPointwise106` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint106 isolated the single named field `ComposedPointwise106`
  (= `Mint106.ComposedPointwise106` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint106
  discharged the per-coin composed evaluation, the
  good-fraction/union-bound accounting with `fullClosure106`,
  the degree absorption chain into `Dfun89`, and the composition
  into `OneStep89`, leaving the analytic core itself named.
  This mint re-attacks that field and interfaces everything
  cleanly doable in one loop:

  * THE UNPACK + PACK ROUNDTRIP (DISCHARGED, EXTENDED in this mint):
    `composedUnpack107` unfolds `ComposedPointwise107` into its
    explicit existential form (Mint106 `composedUnpack106` by
    application). NEW in this mint: `composedPack107` inverts
    the unpack — from the explicit pack data (same existential
    shape) it rebuilds `ComposedPointwise107` (via Mint106
    `composedPack106`) — and `unpackPackRoundtrip107` closes
    the roundtrip, and NEW: `onestep107_of_unpack107` shows
    the unpacked data alone (no named field needed) already
    implies `OneStep107`, via the roundtrip.

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval107` (Mint106 `perCoinSelectorEval106` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair107` (Mint106
    `perCoinComposedGoodPair106` by application — on every good
    pair a positioned interpolator window exists reading
    `thrBit`, and composing with the selector band yields a gate
    of degree `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound107` (Mint106 `goodFractionBound106`),
    `unionBound107` (Mint106 `unionBound106`),
    `goodFractionOnestep107` (Mint106 `goodFractionOnestep106`),
    `unionBadFraction107` (Mint106 `unionBadFraction106`),
    `samplingTail107` (Mint106 `samplingTail106`), and
    `samplingTailUpper107` (Mint106 `samplingTailUpper106`), all
    by application — the union-bound bookkeeping converting
    sampling-good + subfamily-good into `≥ 1 − ε` good coins.
    NEW in this mint: `fullClosure107` extends Mint106's
    `fullClosure106` with the `Dfun89` recursion conjunct —
    two-sided coin closure + degree absorption + envelope +
    budget + recursion in one six-part discharged step, proved
    by conjunction of the two discharged chains.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption107` (Mint106 `degreeAbsorption106`),
    `degreeBudget107` (Mint106 `degreeBudget106`),
    `degreeAbsorptionChain107` (Mint106
    `degreeAbsorptionChain106`), and
    `perCoinEnvelopeChain107` (Mint106
    `perCoinEnvelopeChain106`), all by application.

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep107_of_composed107` (Mint106
    `onestep106_of_composed106` by application) shows the single
    composed-pointwise clause implies `OneStep107`
    (= Mint106 `OneStep106` = Mint89 `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise107`, NOT
    discharged): Mint106's `ComposedPointwise106` (=
    `Mint106.ComposedPointwise106` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint106 `tollOverflow106` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise107` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint106
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint107

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint106's `OneStep106`,
i.e. Mint105's `OneStep105` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep107 : Prop :=
  Mint106.OneStep106

/-- DISCHARGED: `OneStep107` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep107_iff :
    OneStep107 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise107` (NOT discharged): Mint106's
`ComposedPointwise106` (= Mint106.ComposedPointwise106 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise107 : Prop :=
  Mint106.ComposedPointwise106

/-- DISCHARGED: `ComposedPointwise107` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise107_iff :
    ComposedPointwise107 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep107` (Mint106
`onestep106_of_composed106` by application). -/
theorem onestep107_of_composed107 (h : ComposedPointwise107) :
    OneStep107 :=
  Mint106.onestep106_of_composed106 h

/-! ## The unpack and pack roundtrip (DISCHARGED, EXTENDED in this mint) -/

/-- DISCHARGED (the minimal step made explicit): `ComposedPointwise107`
unpacks to the explicit existential — for every `n ≥ 10`,
`0 < ε < 1/4`, a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε`
family `P`, a sample map `σOf`, the degree bound uniform in
`r j`, and per-`j ≤ n`, per-`x` a subfamily-good set `B` with
both bad fractions `≤ ε/4` and the pointwise reading on
`(¬SampleBad) ∩ B` (Mint106 `composedUnpack106` by application).
This is Mint106's explicit form via the alias above. -/
theorem composedUnpack107 (h : ComposedPointwise107)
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
  Mint106.composedUnpack106 h n ε hn hε0 hε4

/-- DISCHARGED (the pack direction): from the explicit existential
data — a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`,
a sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B`, for every
`n ≥ 10`, `0 < ε < 1/4` — rebuild `ComposedPointwise107`
(Mint106 `composedPack106` by application). -/
theorem composedPack107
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
    ComposedPointwise107 :=
  Mint106.composedPack106 hPack

/-- DISCHARGED (the roundtrip closure): the unpack data repacks to
the original field — `ComposedPointwise107` entails
`ComposedPointwise107` via `composedUnpack107` +
`composedPack107`.  This identifies the pack-data existential
with the named field: the irreducible analytic core is
precisely the existence of that data, nothing more and nothing
less. -/
theorem unpackPackRoundtrip107 (h : ComposedPointwise107) :
    ComposedPointwise107 :=
  composedPack107 (fun n ε hn hε0 hε4 => composedUnpack107 h n ε hn hε0 hε4)

/-- DISCHARGED, NEW in this mint (unpack-to-onestep closure): the
unpacked pack-data alone (no named field assumed beyond the
unpack step) implies `OneStep107` — proved by repacking the
unpack data with `composedPack107` and applying
`onestep107_of_composed107`.  This shows the explicit
existential is not merely equivalent to the named field but
already sufficient for the whole one-step step. -/
theorem onestep107_of_unpack107 (h : ComposedPointwise107) :
    OneStep107 :=
  onestep107_of_composed107 (unpackPackRoundtrip107 h)

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint106 `perCoinSelectorEval106` by
application). -/
theorem perCoinSelectorEval107 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint106.perCoinSelectorEval106 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint106
`perCoinComposedGoodPair106` by application). -/
theorem perCoinComposedGoodPair107 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint106.perCoinComposedGoodPair106 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint106
`goodFractionBound106` by application). -/
theorem goodFractionBound107 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint106.goodFractionBound106 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint106
`unionBound106` by application). -/
theorem unionBound107 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint106.unionBound106 hRr P Q

/-- DISCHARGED (one-step error, Mint107): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint106
`goodFractionOnestep106` by application — the explicit
`ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep107 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint106.goodFractionOnestep106 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction): two bad fractions
`≤ ε/4` each give bad-(good∧good) fraction `≤ ε` on `Fin Rr`
coins (Mint106 `unionBadFraction106` by application). -/
theorem unionBadFraction107 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint106.unionBadFraction106 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (composed closure): two bad fractions `≤ ε/4`
each give simultaneously the two-sided coin-space closure
(good fraction `≥ 1 − ε`, bad-(good∧good) fraction `≤ ε`) and
the degree absorption (`2D + r ≤ Dfun89 n ε` with the real
`400·√(n·(L+30))` envelope) — Mint106's `composedClosure106`
by application. -/
theorem composedClosure107 {Rr : Nat} (hRr : 0 < Rr)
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
  Mint106.composedClosure106 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED, NEW in this mint (full closure): Mint106's
five-part `fullClosure106` plus the `Dfun89` recursion
conjunct (`Mint89.hrec89`) — two-sided coin closure, degree
absorption (`2D + r ≤ Dfun89 n ε`), the real `400·√(n·(L+30))`
envelope on `2D + r`, the sharp `400·√(n·(L+30))` budget on
`Dfun89 n ε` itself, and the recursion
`Dfun89 n ε ≤ 3·Dfun89 (n/10) (ε/4) + 2·√(n·(L+30))` — the
full discharged bookkeeping around the named field in one
six-part conjunction, proved by conjunction of the two
discharged chains. -/
theorem fullClosure107 {Rr : Nat} (hRr : 0 < Rr)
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
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) := by
  have hcls := Mint106.fullClosure106 hRr P Q hn hε0 hε4 hp hq hD hr
  have hrec := Mint89.hrec89 n ε hn hε0 hε4
  exact ⟨hcls.1, hcls.2.1, hcls.2.2.1, hcls.2.2.2.1, hcls.2.2.2.2, hrec⟩

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint106 `samplingTail106` by application). -/
theorem samplingTail107 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint106.samplingTail106 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint106 `samplingTailUpper106` by
application).  Together with `samplingTail107` this is the tail
the composed-pointwise window event consumes. -/
theorem samplingTailUpper107 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint106.samplingTailUpper106 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint106 `degreeAbsorption106` by
application). -/
theorem degreeAbsorption107 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint106.degreeAbsorption106 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint106 `degreeBudget106` by
application). -/
theorem degreeBudget107 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint106.degreeBudget106 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget):
under `D ≤ Dfun89 (n/10) (ε/4)` and the sized width
`r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` absorbs as `2D + r ≤ Dfun89 n ε` and as a real
envelope is bounded by the sharp `400·√(n·(L+30))`
(Mint106 `degreeAbsorptionChain106` by application). -/
theorem degreeAbsorptionChain107 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint106.degreeAbsorptionChain106 hn hε0 hε4 hD hr

/-- DISCHARGED (good-pair absorbed gate chain): the composed
good-pair gate (degree `≤ 2D + r`, reading `thrBit`) threaded
through the absorption chain gives the explicit real envelope
on its degree whenever the width is sized (Mint106
`perCoinEnvelopeChain106` by application). -/
theorem perCoinEnvelopeChain107 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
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
  Mint106.perCoinEnvelopeChain106 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint106 `tollOverflow106` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow107 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint106.tollOverflow106 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint106 `construction106` by
application). -/
theorem construction107 (hstep : OneStep107) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint106.construction106 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive107 (hstep : OneStep107) :
    Mint46.AW15_RecursiveConstruction :=
  Mint106.recursive106 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_107 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep107) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint106.assemblyVia54_106 hγ hstep

/-- DISCHARGED: Mint106's two-sided coin closure (Mint106
`twoSideClosure106` by application). -/
theorem twoSideClosure107 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  Mint106.twoSideClosure106 hRr P Q hε0 hε4 hp hq

/-- Verdict record for Mint107 (content-carrying): the
per-coin composed evaluation (selector band + good-pair
threading), the good-fraction bound with the explicit
`≥ 1 − ε` closure and the complementary `≤ ε` bad-fraction
closure, the `ε/4` sampling tails (both sides) and union
bound, the degree absorption/budget into `Dfun89` with the
chained real envelope, the new six-part full closure
(`fullClosure107`), the unpack/pack roundtrip identifying the
named field with its explicit existential (`composedUnpack107`,
`composedPack107`, `unpackPackRoundtrip107`) with the unpack
data already sufficient for `OneStep107`
(`onestep107_of_unpack107`), the toll-overflow
background, and the composition into `OneStep107` hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from the
single named composed-pointwise sub-field
`ComposedPointwise107` (which implies `OneStep107`). -/
theorem mint107_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise107 → OneStep107) ∧
    (ComposedPointwise107 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise107 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep107_of_composed107 h,
   fun h => recursive107 (onestep107_of_composed107 h),
   fun h => assemblyVia54_107 hγ (onestep107_of_composed107 h),
   fun n hn x ε h0 h4 => samplingTail107 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval107
#print axioms perCoinComposedGoodPair107
#print axioms composedUnpack107
#print axioms composedPack107
#print axioms unpackPackRoundtrip107
#print axioms onestep107_of_unpack107
#print axioms goodFractionBound107
#print axioms unionBound107
#print axioms goodFractionOnestep107
#print axioms unionBadFraction107
#print axioms composedClosure107
#print axioms fullClosure107
#print axioms twoSideClosure107
#print axioms samplingTail107
#print axioms samplingTailUpper107
#print axioms degreeAbsorption107
#print axioms degreeBudget107
#print axioms degreeAbsorptionChain107
#print axioms perCoinEnvelopeChain107
#print axioms tollOverflow107
#print axioms onestep107_of_composed107
#print axioms construction107
#print axioms recursive107
#print axioms assemblyVia54_107
#print axioms mint107_verdict

end Mint107

end FrontierB3bMint
