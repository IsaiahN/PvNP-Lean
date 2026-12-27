/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_92
  (`ComposedPointwise91` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint91 isolated the single named field `ComposedPointwise91`
  (= `Mint90.ComposedPointwise90` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  This mint
  attacks that field pointwise and interfaces everything cleanly
  doable in one loop:

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval92` (Mint91 `perCoinSelectorEval91` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair92` (Mint91
    `perCoinComposedGoodPair91` by application — on every good pair
    a positioned interpolator window exists reading `thrBit`, and
    composing with the selector band yields a gate of degree
    `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound92` (Mint91 `goodFractionBound91` by
    application — two bad fractions `≤ a`, `≤ b` give good
    fraction `≥ 1 − (a+b)` on `Fin Rr` coins) and
    `unionBound92` (Mint73 `union_bound73` by application — the
    union bound for bad-coin fractions).  Combined with the
    `ε/4` sampling tails (`samplingTail92` and
    `samplingTailUpper92`, Mint91 `samplingTail91` /
    `samplingTailUpper91` by application) this is the
    union-bound bookkeeping converting sampling-good +
    subfamily-good into `≥ 1 − ε` good coins.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption92` (Mint91 `degreeAbsorption91` by
    application — the composed-gate degree `2D + r` absorbs into
    `Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
    `r ≤ D + ⌈√(n·(L+30))⌉`) and `degreeBudget92` (Mint90
    `degreeBudget90` by application — the sharp
    `400·√(n·(L+30))` budget).

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep92_of_composed92` (Mint91 `onestep91_of_composed91`
    by application) shows the single composed-pointwise clause
    implies `OneStep92` (= Mint91 `OneStep91` =
    Mint90 `OneStep90` = `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise92`, NOT
    discharged): Mint91's `ComposedPointwise91` (=
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint91 `tollOverflow91` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise92` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint91
import FrontierB3bMint90
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint92

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint91's `OneStep91`,
i.e. Mint90's `OneStep90` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep92 : Prop :=
  Mint91.OneStep91

/-- DISCHARGED: `OneStep92` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep92_iff :
    OneStep92 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise92` (NOT discharged): Mint91's
`ComposedPointwise91` (= Mint90's `ComposedPointwise90` =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise92 : Prop :=
  Mint91.ComposedPointwise91

/-- DISCHARGED: `ComposedPointwise92` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise92_iff :
    ComposedPointwise92 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep92` (Mint91
`onestep91_of_composed91` by application). -/
theorem onestep92_of_composed92 (h : ComposedPointwise92) :
    OneStep92 :=
  Mint91.onestep91_of_composed91 h

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint91 `perCoinSelectorEval91` by
application). -/
theorem perCoinSelectorEval92 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint91.perCoinSelectorEval91 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint91
`perCoinComposedGoodPair91` by application). -/
theorem perCoinComposedGoodPair92 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint91.perCoinComposedGoodPair91 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint91
`goodFractionBound91` by application). -/
theorem goodFractionBound92 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint91.goodFractionBound91 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint73
`union_bound73` by application). -/
theorem unionBound92 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.union_bound73 hRr P Q

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint91 `samplingTail91` by application). -/
theorem samplingTail92 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint91.samplingTail91 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint91 `samplingTailUpper91` by application).
Together with `samplingTail92` this is the tail the
composed-pointwise window event consumes. -/
theorem samplingTailUpper92 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint91.samplingTailUpper91 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint91 `degreeAbsorption91` by
application). -/
theorem degreeAbsorption92 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint91.degreeAbsorption91 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint90 `degreeBudget90` by
application). -/
theorem degreeBudget92 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint90.degreeBudget90 n ε hε0 hε4

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint91 `tollOverflow91` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow92 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint91.tollOverflow91 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint91 `construction91` by
application). -/
theorem construction92 (hstep : OneStep92) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint91.construction91 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive92 (hstep : OneStep92) :
    Mint46.AW15_RecursiveConstruction :=
  Mint91.recursive91 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_92 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep92) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint91.assemblyVia54_91 hγ hstep

/-- Verdict record for Mint92 (content-carrying): the per-coin
composed evaluation (selector band + good-pair threading),
the good-fraction bound, the `ε/4` sampling tails (both
sides) and union bound, the degree absorption/budget into
`Dfun89`, and the toll-overflow background hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from
the single named composed-pointwise sub-field
`ComposedPointwise92` (which implies `OneStep92`). -/
theorem mint92_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise92 → OneStep92) ∧
    (ComposedPointwise92 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise92 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep92_of_composed92 h,
   fun h => recursive92 (onestep92_of_composed92 h),
   fun h => assemblyVia54_92 hγ (onestep92_of_composed92 h),
   fun n hn x ε h0 h4 => samplingTail92 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval92
#print axioms perCoinComposedGoodPair92
#print axioms goodFractionBound92
#print axioms unionBound92
#print axioms samplingTail92
#print axioms samplingTailUpper92
#print axioms degreeAbsorption92
#print axioms degreeBudget92
#print axioms tollOverflow92
#print axioms onestep92_of_composed92
#print axioms construction92
#print axioms recursive92
#print axioms assemblyVia54_92
#print axioms mint92_verdict

end Mint92

end FrontierB3bMint
