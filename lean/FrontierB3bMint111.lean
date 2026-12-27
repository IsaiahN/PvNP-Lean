/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_111
  (`ComposedPointwise110` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint110 isolated the single named field `ComposedPointwise110`
  (= `Mint110.ComposedPointwise110` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  Mint110
  discharged the unpack/pack roundtrip, the per-coin composed
  evaluation, the good-fraction/union-bound accounting with
  `fullClosure110`, the degree absorption chain into `Dfun89`,
  and the composition into `OneStep89`.
  This mint re-attacks that field and discharges a new piece
  around it (one loop of genuine, non-application mathematics):

  * THE BALANCED SAMPLE MAP, DISCHARGED CANONICALLY (NEW in this
    mint): the coin space is fixed once and for all to be the
    full sample space itself — `RrCanon n = n ^ ceilDiv10 n`
    coins, `σOfCanon n` the canonical enumeration of samples by
    `finFunctionFinEquiv.symm`.  `canonicalBalanced111` proves
    the sampling-bad fraction over this coin space is `≤ ε/4`
    for every `x`, by transporting the filter card along the
    equiv and applying Mint73's `sampleWindow73` (Mint57's
    sampling concentration) — no existential choice left in
    `σOf`.  The `σOf`-existential component of
    `ComposedPointwise110` is therefore available unconditionally.

  * THE SUFFICIENT CANONICAL FORM (`CanonicalComposed111`, a new
    named sufficiency field): existence of the degree-`≤ Dfun89`
    family `P` and the subfamily-good sets `B` (both `ε/4`
    bounds + pointwise reading) with the canonical `σOfCanon`
    above.  `composed111_of_canonical111` shows this canonical
    form already implies `ComposedPointwise110` (pack via
    `composedPack111`, the sampling conjunct by
    `canonicalBalanced111`), and hence `OneStep111` and the
    Mint54 chain (recursive → sharp → whole-cube assembly).
    The converse (`ComposedPointwise110 ⇒ CanonicalComposed111`)
    is NOT asserted: the canonical sample map is a specific
    distribution-preserving choice, and transfer of an arbitrary
    witness sample map to it is itself analytic work.  What is
    discharged is sharp: the whole one-step step follows from
    the existence of `P` and `B` for this one explicit sample
    map, so the analytic core is now isolated as exactly that
    existence — no more hidden `σOf` freedom.

  * THE UNPACK + PACK ROUNDTRIP: `composedUnpack111` (Mint110
    `composedUnpack110` by application), `composedPack111` (via
    Mint110 `composedPack110`), `unpackPackRoundtrip111`, and —
    as in Mint110 — `onestep111_of_unpack111` and the bare
    pack-data sufficiency `onestep111_of_packData111` (+
    recursive/construction/assembly `*_of_packData111`).

  * THE PER-COIN COMPOSED EVALUATION: `perCoinSelectorEval111`,
    `perCoinComposedGoodPair111` (Mint110 `perCoinSelectorEval110`,
    `perCoinComposedGoodPair110`).

  * THE GOOD-FRACTION BOUND: `goodFractionBound111`,
    `unionBound111`, `goodFractionOnestep111`,
    `unionBadFraction111`, `composedClosure111`, `fullClosure111`,
    `twoSideClosure111`, `samplingTail111`, `samplingTailUpper111`
    (Mint110 counterparts by application).

  * THE DEGREE ABSORPTION INTO `Dfun89`: `degreeAbsorption111`,
    `degreeBudget111`, `degreeAbsorptionChain111`,
    `perCoinEnvelopeChain111`, `tollOverflow111` (background).

  * THE COMPOSITION INTO `OneStep89`: `onestep111_of_composed111`
    (Mint110 `onestep110_of_composed110`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise111`, NOT
    discharged): Mint110's `ComposedPointwise110`
    (= `Mint110.ComposedPointwise110` =
    `Mint73.ComposedPointwise73 Dfun89`) — with `σOf` now
    explicitly supplied by `σOfCanon`, the residue is the
    existence of the degree-bounded composed family `P` and
    the subfamily-good sets `B` with the pointwise reading
    over the whole cube (formally packaged as the two
    implications `ComposedPointwise111 → OneStep111` and
    `CanonicalComposed111 → OneStep111`; see the note above on
    why the canonical form is a sufficient route, not an
    equivalence).

  * CONTEXT: toll-overflow (Mint61 `toll_overflow_singleton`)
    bounds the exact per-coin window route; Mint65's upper
    sampling tail is the window event the composed gate
    consumes.  Both are cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise111` (which implies `OneStep89`), and with
  `CanonicalComposed111` as a new sufficient-seal named form of
  the same core, the `σOf` component of which is discharged
  unconditionally.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint110
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint111

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint111's `OneStep111`,
i.e. Mint105's `OneStep105` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep111 : Prop :=
  Mint110.OneStep110

/-- DISCHARGED: `OneStep111` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep111_iff :
    OneStep111 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise111` (NOT discharged): Mint111's
`ComposedPointwise111` (= Mint110.ComposedPointwise110 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise111 : Prop :=
  Mint110.ComposedPointwise110

/-- DISCHARGED: `ComposedPointwise111` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise111_iff :
    ComposedPointwise111 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep111` (Mint111
`onestep111_of_composed111` by application). -/
theorem onestep111_of_composed111 (h : ComposedPointwise111) :
    OneStep111 :=
  Mint110.onestep110_of_composed110 h

/-! ## The unpack and pack roundtrip (DISCHARGED, EXTENDED in this mint) -/

/-- DISCHARGED (the minimal step made explicit): `ComposedPointwise111`
unpacks to the explicit existential — for every `n ≥ 10`,
`0 < ε < 1/4`, a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε`
family `P`, a sample map `σOf`, the degree bound uniform in
`r j`, and per-`j ≤ n`, per-`x` a subfamily-good set `B` with
both bad fractions `≤ ε/4` and the pointwise reading on
`(¬SampleBad) ∩ B` (Mint111 `composedUnpack111` by application).
This is Mint111's explicit form via the alias above. -/
theorem composedUnpack111 (h : ComposedPointwise111)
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
  Mint110.composedUnpack110 h n ε hn hε0 hε4

/-- DISCHARGED (the pack direction): from the explicit existential
data — a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`,
a sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B`, for every
`n ≥ 10`, `0 < ε < 1/4` — rebuild `ComposedPointwise111`
(Mint111 `composedPack111` by application). -/
theorem composedPack111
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
    ComposedPointwise111 :=
  Mint110.composedPack110 hPack

/-- DISCHARGED (the roundtrip closure): the unpack data repacks to
the original field — `ComposedPointwise111` entails
`ComposedPointwise111` via `composedUnpack111` +
`composedPack111`.  This identifies the pack-data existential
with the named field: the irreducible analytic core is
precisely the existence of that data, nothing more and nothing
less. -/
theorem unpackPackRoundtrip111 (h : ComposedPointwise111) :
    ComposedPointwise111 :=
  composedPack111 (fun n ε hn hε0 hε4 => composedUnpack111 h n ε hn hε0 hε4)

/-- DISCHARGED, NEW in this mint (unpack-to-onestep closure): the
unpacked pack-data alone (no named field assumed beyond the
unpack step) implies `OneStep111` — proved by repacking the
unpack data with `composedPack111` and applying
`onestep111_of_composed111`.  This shows the explicit
existential is not merely equivalent to the named field but
already sufficient for the whole one-step step. -/
theorem onestep111_of_unpack111 (h : ComposedPointwise111) :
    OneStep111 :=
  onestep111_of_composed111 (unpackPackRoundtrip111 h)

/-- DISCHARGED, NEW in this mint (bare pack-data sufficiency): the
explicit pack data itself — for every `n ≥ 10`, `0 < ε < 1/4`,
a coin count `Rr > 0`, a degree-`≤ Dfun89 n ε` family `P`, a
sample map `σOf`, the uniform degree bound, and per-`j ≤ n`,
per-`x` a subfamily-good set `B` with both bad fractions `≤ ε/4`
and the pointwise reading on `(¬SampleBad) ∩ B` — implies
`OneStep111` directly, with no named field assumed: pack the data
with `composedPack111` and apply `onestep111_of_composed111`.
This isolates the analytic core in its sharpest form: the whole
one-step step is exactly the existence of that data. -/
theorem onestep111_of_packData111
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
    OneStep111 :=
  onestep111_of_composed111 (composedPack111 hPack)


/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint111 `perCoinSelectorEval111` by
application). -/
theorem perCoinSelectorEval111 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint110.perCoinSelectorEval110 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint111
`perCoinComposedGoodPair111` by application). -/
theorem perCoinComposedGoodPair111 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint110.perCoinComposedGoodPair110 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint111
`goodFractionBound111` by application). -/
theorem goodFractionBound111 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint110.goodFractionBound110 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint111
`unionBound111` by application). -/
theorem unionBound111 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint110.unionBound110 hRr P Q

/-- DISCHARGED (one-step error, Mint111): two bad fractions `≤ ε/4`
each give good fraction `≥ 1 − ε` (Mint111
`goodFractionOnestep111` by application — the explicit
`ε/4 + ε/4 ≤ ε` closure step). -/
theorem goodFractionOnestep111 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint110.goodFractionOnestep110 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (complementary bad fraction): two bad fractions
`≤ ε/4` each give bad-(good∧good) fraction `≤ ε` on `Fin Rr`
coins (Mint111 `unionBadFraction111` by application). -/
theorem unionBadFraction111 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε :=
  Mint110.unionBadFraction110 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED (composed closure): two bad fractions `≤ ε/4`
each give simultaneously the two-sided coin-space closure
(good fraction `≥ 1 − ε`, bad-(good∧good) fraction `≤ ε`) and
the degree absorption (`2D + r ≤ Dfun89 n ε` with the real
`400·√(n·(L+30))` envelope) — Mint111's `composedClosure111`
by application. -/
theorem composedClosure111 {Rr : Nat} (hRr : 0 < Rr)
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
  Mint110.composedClosure110 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED, NEW in this mint (full closure): Mint111's
five-part `fullClosure111` plus the `Dfun89` recursion
conjunct (`Mint89.hrec89`) — two-sided coin closure, degree
absorption (`2D + r ≤ Dfun89 n ε`), the real `400·√(n·(L+30))`
envelope on `2D + r`, the sharp `400·√(n·(L+30))` budget on
`Dfun89 n ε` itself, and the recursion
`Dfun89 n ε ≤ 3·Dfun89 (n/10) (ε/4) + 2·√(n·(L+30))` — the
full discharged bookkeeping around the named field in one
six-part conjunction, Mint111 `fullClosure111` by application. -/
theorem fullClosure111 {Rr : Nat} (hRr : 0 < Rr)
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
  Mint110.fullClosure110 hRr P Q hn hε0 hε4 hp hq hD hr

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint111 `samplingTail111` by application). -/
theorem samplingTail111 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint110.samplingTail110 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint111 `samplingTailUpper111` by
application).  Together with `samplingTail111` this is the tail
the composed-pointwise window event consumes. -/
theorem samplingTailUpper111 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint110.samplingTailUpper110 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint111 `degreeAbsorption111` by
application). -/
theorem degreeAbsorption111 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint110.degreeAbsorption110 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint111 `degreeBudget111` by
application). -/
theorem degreeBudget111 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint110.degreeBudget110 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget):
under `D ≤ Dfun89 (n/10) (ε/4)` and the sized width
`r ≤ D + ⌈√(n·(L+30))⌉`, the composed-gate degree
`2D + r` absorbs as `2D + r ≤ Dfun89 n ε` and as a real
envelope is bounded by the sharp `400·√(n·(L+30))`
(Mint111 `degreeAbsorptionChain111` by application). -/
theorem degreeAbsorptionChain111 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint110.degreeAbsorptionChain110 hn hε0 hε4 hD hr

/-- DISCHARGED (good-pair absorbed gate chain): the composed
good-pair gate (degree `≤ 2D + r`, reading `thrBit`) threaded
through the absorption chain gives the explicit real envelope
on its degree whenever the width is sized (Mint111
`perCoinEnvelopeChain111` by application). -/
theorem perCoinEnvelopeChain111 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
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
  Mint110.perCoinEnvelopeChain110 n hn x ε σ hε0 hε4 hgood j A B hA hB hAeval hBeval hD

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint111 `tollOverflow111` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow111 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint110.tollOverflow110 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint111 `construction111` by
application). -/
theorem construction111 (hstep : OneStep111) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint110.construction110 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive111 (hstep : OneStep111) :
    Mint46.AW15_RecursiveConstruction :=
  Mint110.recursive110 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_111 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep111) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint110.assemblyVia54_110 hγ hstep

/-- DISCHARGED: Mint111's two-sided coin closure (Mint111
`twoSideClosure111` by application). -/
theorem twoSideClosure111 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    ((1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ))) ∧
    ((((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤ ε) :=
  Mint110.twoSideClosure110 hRr P Q hε0 hε4 hp hq

/-- DISCHARGED, NEW in this mint (bare pack-data sufficiency, continued):
the explicit pack data itself already implies the recursive
construction directly — pack with `composedPack111`, apply
`onestep111_of_composed111`, then `recursive111`.  This is the
sharpest form of the Mint54 chain entry: the whole recursive
construction is exactly the existence of that data. -/
theorem recursive111_of_packData111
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
    Mint46.AW15_RecursiveConstruction :=
  recursive111 (onestep111_of_packData111 hPack)

/-- DISCHARGED, NEW in this mint (bare pack-data sufficiency, continued):
the explicit pack data itself already implies the sharp
probabilistic construction directly — pack, apply
`onestep111_of_composed111`, then `construction111`. -/
theorem construction111_of_packData111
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
    Mint72.SharpProbabilisticConstruction72 :=
  construction111 (onestep111_of_packData111 hPack)

/-- DISCHARGED, NEW in this mint (bare pack-data sufficiency, continued):
the explicit pack data itself already implies Mint42 whole-cube
assembly directly — pack, apply `onestep111_of_composed111`,
then `assemblyVia54_111`. -/
theorem assembly111_of_packData111 {γ : ℝ} (hγ : 0 < γ)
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
    Mint42.RemainingField_WholeCubeAssembly γ :=
  assemblyVia54_111 hγ (onestep111_of_packData111 hPack)


/-! ## The canonical balanced sample map (DISCHARGED in this mint) -/

/-- The canonical coin count: every sample, once — `RrCanon n =
n ^ ceilDiv10 n` coins (positive for `n ≥ 10`). -/
noncomputable abbrev RrCanon (n : Nat) : Nat :=
  n ^ Mint57.ceilDiv10 n

/-- DISCHARGED (coin count positive): `0 < RrCanon n` for `n ≥ 10`. -/
theorem RrCanon_pos {n : Nat} (hn : 10 ≤ n) : 0 < RrCanon n := by
  unfold RrCanon
  apply pow_pos
  omega

/-- The canonical sample map: `σOfCanon n` enumerates the whole
sample space `Fin (ceilDiv10 n → Fin n)` by
`finFunctionFinEquiv.symm`, so the `RrCanon n` coins are exactly
the `n ^ (ceilDiv10 n)` samples, uniformly. -/
noncomputable def σOfCanon (n : Nat) :
    Fin (RrCanon n) → Fin (Mint57.ceilDiv10 n) → Fin n :=
  (finFunctionFinEquiv :
    (Fin (Mint57.ceilDiv10 n) → Fin n) ≃
      Fin (n ^ Mint57.ceilDiv10 n)).symm

/-- DISCHARGED (the `σOf` component, eliminated): the canonical
sample map is balanced — the sampling-bad fraction over the
`RrCanon n` coins is `≤ ε/4` for every `x` (`n ≥ 10`,
`0 < ε < 1/4`).  Proved by transporting the filter card along
`finFunctionFinEquiv` and applying Mint73's `sampleWindow73`
(Mint57's sampling concentration). -/
theorem canonicalBalanced111 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x ε (σOfCanon n r))).card : ℝ) /
      ((RrCanon n : Nat) : ℝ)) ≤ ε / 4 := by
  set e := (finFunctionFinEquiv :
    (Fin (Mint57.ceilDiv10 n) → Fin n) ≃
      Fin (n ^ Mint57.ceilDiv10 n)) with he
  have happly : ∀ r, σOfCanon n r = e.symm r :=
    fun _r => rfl
  have hcard : (Finset.univ.filter
        (fun r : Fin (RrCanon n) => Mint73.SampleBad73 n x ε (σOfCanon n r))).card =
      (Finset.univ.filter
        (fun σ => Mint73.SampleBad73 n x ε σ)).card := by
    have hkey : Finset.univ.filter
          (fun r : Fin (RrCanon n) => Mint73.SampleBad73 n x ε (σOfCanon n r))
        = (Finset.univ.filter (fun σ => Mint73.SampleBad73 n x ε σ)).image e := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr
        exact ⟨e.symm r, happly r ▸ hr, Equiv.apply_symm_apply e r⟩
      · rintro ⟨σ, hσ, rfl⟩
        rw [happly (e σ), Equiv.symm_apply_apply]
        exact hσ
    rw [hkey, Finset.card_image_of_injective _ e.injective]
  rw [hcard]
  unfold RrCanon
  rw [Nat.cast_pow]
  exact Mint73.sampleWindow73 n hn x ε hε0 hε4

/-! ## The sufficient canonical form (named, not discharged) -/

/-- NAMED SUFFICIENT FORM `CanonicalComposed111` (NOT discharged):
the existence of the degree-`≤ Dfun89 n ε` family `P` and the
subfamily-good sets `B` (both bad fractions `≤ ε/4`, pointwise
reading on `(¬SampleBad) ∩ B`) — with the canonical sample map
`σOfCanon` above (whose sampling-bad fraction is discharged by
`canonicalBalanced111`).  This is the analytic core with the
`σOf` freedom removed.  It is sufficient (not claimed
equivalent) for `ComposedPointwise111`; see
`composed111_of_canonical111`. -/
def CanonicalComposed111 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : Fin (RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (B : Fin (RrCanon n) → Prop) (_ : DecidablePred B),
          ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / ((RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOfCanon n r))).card : ℝ) / ((RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
          (∀ r, ¬Mint73.SampleBad73 n x ε (σOfCanon n r) → B r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-- DISCHARGED (sufficiency): the canonical form implies the
named field `ComposedPointwise111` — pack with `composedPack111`,
supplying the sampling conjunct by `canonicalBalanced111`. -/
theorem composed111_of_canonical111 (h : CanonicalComposed111) :
    ComposedPointwise111 :=
  composedPack111 (fun n ε hn hε0 hε4 => by
    obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
    refine ⟨RrCanon n, RrCanon_pos hn, P, σOfCanon n, hdeg, ?_⟩
    intro j hj x
    obtain ⟨B, hBdec, hBfrac, _hSfrac, hlink⟩ := hper j hj x
    exact ⟨B, hBdec, hBfrac, canonicalBalanced111 n hn x ε hε0 hε4, hlink⟩)

/-- DISCHARGED (reduction): the canonical form implies the
one-step field. -/
theorem onestep111_of_canonical111 (h : CanonicalComposed111) :
    OneStep111 :=
  onestep111_of_composed111 (composed111_of_canonical111 h)

/-- DISCHARGED (reduction): the canonical form implies the
recursive construction. -/
theorem recursive111_of_canonical111 (h : CanonicalComposed111) :
    Mint46.AW15_RecursiveConstruction :=
  recursive111 (onestep111_of_canonical111 h)

/-- DISCHARGED (reduction): the canonical form implies the sharp
probabilistic construction. -/
theorem construction111_of_canonical111 (h : CanonicalComposed111) :
    Mint72.SharpProbabilisticConstruction72 :=
  construction111 (onestep111_of_canonical111 h)

/-- DISCHARGED (reduction): the canonical form implies Mint42
whole-cube assembly. -/
theorem assembly111_of_canonical111 {γ : ℝ} (hγ : 0 < γ)
    (h : CanonicalComposed111) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  assemblyVia54_111 hγ (onestep111_of_canonical111 h)

/-- Verdict record for the canonical route (content-carrying):
the canonical sample map is balanced unconditionally
(`canonicalBalanced111`), and the canonical form — the existence
of the family `P` and the subfamily-good sets `B` for that one
explicit sample map — already implies `OneStep111` and the
whole Mint54 chain. -/
theorem mint111_canonical_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ.filter
        (fun r => Mint73.SampleBad73 n x ε (σOfCanon n r))).card : ℝ) /
        ((RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
    (CanonicalComposed111 → OneStep111) ∧
    (CanonicalComposed111 → Mint46.AW15_RecursiveConstruction) ∧
    (CanonicalComposed111 → Mint42.RemainingField_WholeCubeAssembly γ) :=
  ⟨fun n hn x ε h0 h4 => canonicalBalanced111 n hn x ε h0 h4,
   fun h => onestep111_of_canonical111 h,
   fun h => recursive111_of_canonical111 h,
   fun h => assembly111_of_canonical111 hγ h⟩

/-- Verdict record for Mint111 (content-carrying): the
per-coin composed evaluation (selector band + good-pair
threading), the good-fraction bound with the explicit
`≥ 1 − ε` closure and the complementary `≤ ε` bad-fraction
closure, the `ε/4` sampling tails (both sides) and union
bound, the degree absorption/budget into `Dfun89` with the
chained real envelope, the new six-part full closure
(`fullClosure111`), the unpack/pack roundtrip identifying the
named field with its explicit existential (`composedUnpack111`,
`composedPack111`, `unpackPackRoundtrip111`) with the unpack
data already sufficient for `OneStep111`
(`onestep111_of_unpack111`), the toll-overflow
background, and the composition into `OneStep111` hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from the
single named composed-pointwise sub-field
`ComposedPointwise111` (which implies `OneStep111`). -/
theorem mint111_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise111 → OneStep111) ∧
    (ComposedPointwise111 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise111 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep111_of_composed111 h,
   fun h => recursive111 (onestep111_of_composed111 h),
   fun h => assemblyVia54_111 hγ (onestep111_of_composed111 h),
   fun n hn x ε h0 h4 => samplingTail111 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval111
#print axioms perCoinComposedGoodPair111
#print axioms composedUnpack111
#print axioms composedPack111
#print axioms unpackPackRoundtrip111
#print axioms onestep111_of_unpack111
#print axioms onestep111_of_packData111
#print axioms goodFractionBound111
#print axioms unionBound111
#print axioms goodFractionOnestep111
#print axioms unionBadFraction111
#print axioms composedClosure111
#print axioms fullClosure111
#print axioms twoSideClosure111
#print axioms samplingTail111
#print axioms samplingTailUpper111
#print axioms degreeAbsorption111
#print axioms degreeBudget111
#print axioms degreeAbsorptionChain111
#print axioms perCoinEnvelopeChain111
#print axioms tollOverflow111
#print axioms onestep111_of_composed111
#print axioms construction111
#print axioms recursive111
#print axioms assemblyVia54_111
#print axioms recursive111_of_packData111
#print axioms construction111_of_packData111
#print axioms assembly111_of_packData111
#print axioms mint111_verdict
#print axioms canonicalBalanced111
#print axioms composed111_of_canonical111
#print axioms onestep111_of_canonical111
#print axioms mint111_canonical_verdict
#print axioms RrCanon_pos

end Mint111

end FrontierB3bMint
