/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_98
  (`ComposedPointwise97` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint97 isolated the single named field `ComposedPointwise97`
  (= `Mint96.ComposedPointwise96` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  This mint
  attacks that field pointwise and interfaces everything cleanly
  doable in one loop:

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval98` (Mint96 `perCoinSelectorEval96` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair98` (Mint96
    `perCoinComposedGoodPair96` by application — on every good pair
    a positioned interpolator window exists reading `thrBit`, and
    composing with the selector band yields a gate of degree
    `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound98` (Mint96 `goodFractionBound96` by
    application — two bad fractions `≤ a`, `≤ b` give good
    fraction `≥ 1 − (a+b)` on `Fin Rr` coins) and
    `unionBound98` (Mint96 `unionBound96` by application — the
    union bound for bad-coin fractions).  Combined with the
    `ε/4` sampling tails (`samplingTail98` and
    `samplingTailUpper98`, Mint96 `samplingTail96` /
    `samplingTailUpper96` by application) this is the
    union-bound bookkeeping converting sampling-good +
    subfamily-good into `≥ 1 − ε` good coins.

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption98` (Mint96 `degreeAbsorption96` by
    application — the composed-gate degree `2D + r` absorbs into
    `Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
    `r ≤ D + ⌈√(n·(L+30))⌉`) and `degreeBudget98` (Mint96
    `degreeBudget96` by application — the sharp
    `400·√(n·(L+30))` budget).

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep98_of_composed98` (Mint96 `onestep96_of_composed96`
    by application) shows the single composed-pointwise clause
    implies `OneStep98` (= Mint96 `OneStep96` =
    Mint96 `OneStep96` = Mint95 `OneStep95` = `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise98`, NOT
    discharged): Mint97's `ComposedPointwise97` (=
    `Mint96.ComposedPointwise96` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint96 `tollOverflow96` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise98` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint97
import FrontierB3bMint91
import FrontierB3bMint90
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint98

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint97's `OneStep97`,
i.e. Mint96's `OneStep96` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep98 : Prop :=
  Mint97.OneStep97

/-- DISCHARGED: `OneStep98` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep98_iff :
    OneStep98 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise98` (NOT discharged): Mint97's
`ComposedPointwise97` (= Mint96's `ComposedPointwise96` =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise98 : Prop :=
  Mint97.ComposedPointwise97

/-- DISCHARGED: `ComposedPointwise98` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise98_iff :
    ComposedPointwise98 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep98` (Mint96
`onestep96_of_composed96` by application). -/
theorem onestep98_of_composed98 (h : ComposedPointwise98) :
    OneStep98 :=
  Mint97.onestep97_of_composed97 h

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint96 `perCoinSelectorEval96` by
application). -/
theorem perCoinSelectorEval98 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint97.perCoinSelectorEval97 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint96
`perCoinComposedGoodPair96` by application). -/
theorem perCoinComposedGoodPair98 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint97.perCoinComposedGoodPair97 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint96
`goodFractionBound96` by application). -/
theorem goodFractionBound98 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint97.goodFractionBound97 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint96
`unionBound96` by application). -/
theorem unionBound98 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint97.unionBound97 hRr P Q

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint96 `samplingTail96` by application). -/
theorem samplingTail98 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint97.samplingTail97 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint96 `samplingTailUpper96` by application).
Together with `samplingTail98` this is the tail the
composed-pointwise window event consumes. -/
theorem samplingTailUpper98 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint97.samplingTailUpper97 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint96 `degreeAbsorption96` by
application). -/
theorem degreeAbsorption98 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint97.degreeAbsorption97 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint96 `degreeBudget96` by
application). -/
theorem degreeBudget98 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint97.degreeBudget97 n ε hε0 hε4

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint96 `tollOverflow96` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow98 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint97.tollOverflow97 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint96 `construction96` by
application). -/
theorem construction98 (hstep : OneStep98) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint97.construction97 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive98 (hstep : OneStep98) :
    Mint46.AW15_RecursiveConstruction :=
  Mint97.recursive97 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_98 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep98) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint97.assemblyVia54_97 hγ hstep

/-- Verdict record for Mint98 (content-carrying): the per-coin
composed evaluation (selector band + good-pair threading),
the good-fraction bound, the `ε/4` sampling tails (both
sides) and union bound, the degree absorption/budget into
`Dfun89`, and the toll-overflow background hold
unconditionally; the whole chain (recursive → sharp →
whole-cube assembly / Tilde / corrected CAPP) follows from
the single named composed-pointwise sub-field
`ComposedPointwise98` (which implies `OneStep98`). -/
theorem mint98_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise98 → OneStep98) ∧
    (ComposedPointwise98 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise98 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep98_of_composed98 h,
   fun h => recursive98 (onestep98_of_composed98 h),
   fun h => assemblyVia54_98 hγ (onestep98_of_composed98 h),
   fun n hn x ε h0 h4 => samplingTail98 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval98
#print axioms perCoinComposedGoodPair98
#print axioms goodFractionBound98
#print axioms unionBound98
#print axioms samplingTail98
#print axioms samplingTailUpper98
#print axioms degreeAbsorption98
#print axioms degreeBudget98
#print axioms tollOverflow98
#print axioms onestep98_of_composed98
#print axioms construction98
#print axioms recursive98
#print axioms assemblyVia54_98
#print axioms mint98_verdict

end Mint98

end FrontierB3bMint
