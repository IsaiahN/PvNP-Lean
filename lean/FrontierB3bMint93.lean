/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_93
  (`ComposedPointwise92` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint92 isolated the single named field `ComposedPointwise92`
  (= `Mint91.ComposedPointwise91` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  This mint
  attacks that field pointwise and interfaces everything cleanly
  doable in one loop:

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval93` (Mint92 `perCoinSelectorEval92` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair93` (Mint92
    `perCoinComposedGoodPair92` by application — on every good pair
    a positioned interpolator window exists reading `thrBit`, and
    composing with the selector band yields a gate of degree
    `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound93` (Mint92 `goodFractionBound92` by
    application — two bad fractions `≤ a`, `≤ b` give good
    fraction `≥ 1 − (a+b)` on `Fin Rr` coins) and
    `unionBound93` (Mint73 `union_bound73` by application — the
    union bound for bad-coin fractions).  Combined with the
    `ε/4` sampling tails (`samplingTail93` and
    `samplingTailUpper93`, Mint92 `samplingTail92` /
    `samplingTailUpper92` by application) this is the
    union-bound bookkeeping converting sampling-good +
    subfamily-good into `≥ 1 − ε` good coins.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption93` (Mint92 `degreeAbsorption92` by
    application — the composed-gate degree `2D + r` absorbs into
    `Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
    `r ≤ D + ⌈√(n·(L+30))⌉`) and `degreeBudget93` (Mint90
    `degreeBudget90` by application — the sharp
    `400·√(n·(L+30))` budget).

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep93_of_composed93` (Mint92 `onestep92_of_composed92`
    by application) shows the single composed-pointwise clause
    implies `OneStep93` (= Mint92 `OneStep92` =
    Mint90 `OneStep90` = `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise93`, NOT
    discharged): Mint92's `ComposedPointwise92` (=
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint92 `tollOverflow92` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise93` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint92
import FrontierB3bMint91
import FrontierB3bMint90
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint93

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint92's `OneStep92`,
i.e. Mint91's `OneStep91` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep93 : Prop :=
  Mint92.OneStep92

/-- DISCHARGED: `OneStep93` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep93_iff :
    OneStep93 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise93` (NOT discharged): Mint92's
`ComposedPointwise92` (= Mint91's `ComposedPointwise91` =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise93 : Prop :=
  Mint92.ComposedPointwise92

/-- DISCHARGED: `ComposedPointwise93` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise93_iff :
    ComposedPointwise93 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep93` (Mint92
`onestep92_of_composed92` by application). -/
theorem onestep93_of_composed93 (h : ComposedPointwise93) :
    OneStep93 :=
  Mint92.onestep92_of_composed92 h

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint92 `perCoinSelectorEval92` by
application). -/
theorem perCoinSelectorEval93 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint92.perCoinSelectorEval92 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint92
`perCoinComposedGoodPair92` by application). -/
theorem perCoinComposedGoodPair93 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint92.perCoinComposedGoodPair92 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint92
`goodFractionBound91` by application). -/
theorem goodFractionBound93 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint92.goodFractionBound92 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint73
`union_bound73` by application). -/
theorem unionBound93 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.union_bound73 hRr P Q

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint92 `samplingTail92` by application). -/
theorem samplingTail93 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint92.samplingTail92 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint92 `samplingTailUpper92` by application).
Together with `samplingTail93` this is the tail the
composed-pointwise window event consumes. -/
theorem samplingTailUpper93 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint92.samplingTailUpper92 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint92 `degreeAbsorption92` by
application). -/
theorem degreeAbsorption93 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint92.degreeAbsorption92 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint92 `degreeBudget92` by
application). -/
theorem degreeBudget93 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint92.degreeBudget92 n ε hε0 hε4

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint92 `tollOverflow92` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow93 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint92.tollOverflow92 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint92 `construction92` by
application). -/
theorem construction93 (hstep : OneStep93) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint92.construction92 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive93 (hstep : OneStep93) :
    Mint46.AW15_RecursiveConstruction :=
  Mint92.recursive92 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_93 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep93) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint92.assemblyVia54_92 hγ hstep

/-- Verdict record for Mint93 (content-carrying): the per-coin
composed evaluation (selector band + good-pair threading),
the good-fraction bound, the `ε/4` sampling tails (both
sides) and union bound, the degree absorption/budget into
`Dfun89`, and the toll-overflow background hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from
the single named composed-pointwise sub-field
`ComposedPointwise93` (which implies `OneStep93`). -/
theorem mint93_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise93 → OneStep93) ∧
    (ComposedPointwise93 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise93 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep93_of_composed93 h,
   fun h => recursive93 (onestep93_of_composed93 h),
   fun h => assemblyVia54_93 hγ (onestep93_of_composed93 h),
   fun n hn x ε h0 h4 => samplingTail93 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval93
#print axioms perCoinComposedGoodPair93
#print axioms goodFractionBound93
#print axioms unionBound93
#print axioms samplingTail93
#print axioms samplingTailUpper93
#print axioms degreeAbsorption93
#print axioms degreeBudget93
#print axioms tollOverflow93
#print axioms onestep93_of_composed93
#print axioms construction93
#print axioms recursive93
#print axioms assemblyVia54_93
#print axioms mint93_verdict

end Mint93

end FrontierB3bMint
