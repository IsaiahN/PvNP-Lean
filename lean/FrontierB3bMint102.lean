/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_102
  (`ComposedPointwise101` attempt — the composed-pointwise fraction
  bound at `Dfun89`, the irreducibly analytic Tier B residue):

  Mint101 isolated the single named field `ComposedPointwise101`
  (= `Mint101.ComposedPointwise101` =
  `Mint73.ComposedPointwise73 Dfun89`): the composed-gate
  pointwise correctness on the product coin space — a balanced
  sample map `σOf` with bad fraction `≤ ε/4`, a degree-`≤ Dfun89 n ε`
  family `P`, a subfamily-good set `B` with bad fraction `≤ ε/4`,
  and `P r j = thrBit j x` on `(¬SampleBad) ∩ B`.  This mint
  attacks that field pointwise and interfaces everything cleanly
  doable in one loop:

  * THE PER-COIN COMPOSED EVALUATION (DISCHARGED):
    `perCoinSelectorEval102` (Mint101 `perCoinSelectorEval101` by
    application — on the selector band `A = 0`, `B = 1` the
    NEAR-composed gate reads the interpolator value exactly) and
    `perCoinComposedGoodPair102` (Mint101
    `perCoinComposedGoodPair101` by application — on every good pair
    a positioned interpolator window exists reading `thrBit`, and
    composing with the selector band yields a gate of degree
    `≤ 2D + r` reading `thrBit` pointwise at the coin).

  * THE GOOD-FRACTION BOUND (DISCHARGED):
    `goodFractionBound102` (Mint101 `goodFractionBound101` by
    application — two bad fractions `≤ a`, `≤ b` give good
    fraction `≥ 1 − (a+b)` on `Fin Rr` coins) and
    `unionBound102` (Mint101 `unionBound101` by application — the
    union bound for bad-coin fractions).  Combined with the
    `ε/4` sampling tails (`samplingTail102` and
    `samplingTailUpper102`, Mint101 `samplingTail101` /
    `samplingTailUpper101` by application) this is the
    union-bound bookkeeping converting sampling-good +
    subfamily-good into `≥ 1 − ε` good coins.  NEW in this mint:
    `goodFractionOnestep102` closes the `ε/4 + ε/4 ≤ ε` step
    explicitly with `linarith` (a discharged reduction, not a
    re-export).

  * THE DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED):
    `degreeAbsorption102` (Mint101 `degreeAbsorption101` by
    application — the composed-gate degree `2D + r` absorbs into
    `Dfun89 n ε` under `D ≤ Dfun89 (n/10) (ε/4)` and
    `r ≤ D + ⌈√(n·(L+30))⌉`) and `degreeBudget102` (Mint101
    `degreeBudget101` by application — the sharp
    `400·√(n·(L+30))` budget).  NEW in this mint:
    `perCoinDegreeAbsorbed102` composes the good-pair gate with
    the absorption to give a single gate already at
    `Dfun89 n ε` reading `thrBit` (discharged composition).

  * THE COMPOSITION INTO `OneStep89` (DISCHARGED reduction):
    `onestep102_of_composed102` (Mint101 `onestep101_of_composed101`
    by application) shows the single composed-pointwise clause
    implies `OneStep102` (= Mint101 `OneStep101` =
    Mint89 `OneStep89` = `OneStep89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise102`, NOT
    discharged): Mint101's `ComposedPointwise101` (=
    `Mint101.ComposedPointwise101` =
    `Mint73.ComposedPointwise73 Dfun89`) — the existence of the
    balanced sample map, the degree-bounded family `P`, and the
    subfamily-good set `B` with the pointwise reading threaded
    over the whole cube.  The gate-level panels (selector
    interpolation + exact reading) and the fraction/degree
    bookkeeping above are discharged; that the composed family
    really exists with the `≤ Dfun89` bound on the product coin
    space is the irreducible analytic core.

  * CONTEXT (discharged background): the flat-spectrum /
    toll-overflow core (Mint101 `tollOverflow101` by application —
    Mint61 `toll_overflow_singleton`) shows the exact per-coin
    window route overflows the budget; the Mint65 upper sampling
    tail shows the two-sided window event.  Neither discharges the
    composed-pointwise existential — they bound the search and are
    cited, not re-proved.

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise102` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint101
import FrontierB3bMint73
import FrontierB3bMint65
import FrontierB3bMint61

namespace FrontierB3bMint

open Filter Classical

namespace Mint102

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint101's `OneStep101`,
i.e. Mint101's `OneStep101` (= `Mint89.OneStep89` =
`Mint72.OneStep72 Dfun89`). -/
def OneStep102 : Prop :=
  Mint101.OneStep101

/-- DISCHARGED: `OneStep102` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep102_iff :
    OneStep102 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise102` (NOT discharged): Mint101's
`ComposedPointwise101` (= Mint101.ComposedPointwise101 =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise composed-gate
correctness on the product coin space.  The per-coin evaluation,
good-fraction bound, and degree absorption below reduce everything
around it; its existence content (balanced `σOf`, degree-bounded
`P`, subfamily-good `B`, pointwise reading over the whole cube)
is the irreducible analytic core. -/
def ComposedPointwise102 : Prop :=
  Mint101.ComposedPointwise101

/-- DISCHARGED: `ComposedPointwise102` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise102_iff :
    ComposedPointwise102 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep102` (Mint101
`onestep101_of_composed101` by application). -/
theorem onestep102_of_composed102 (h : ComposedPointwise102) :
    OneStep102 :=
  Mint101.onestep101_of_composed101 h

/-! ## The per-coin composed evaluation (DISCHARGED) -/

/-- DISCHARGED (per-coin composed evaluation, selector band):
on `A = 0`, `B = 1` the NEAR-composed gate reads the
interpolator value exactly (Mint101 `perCoinSelectorEval101` by
application). -/
theorem perCoinSelectorEval102 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint101.perCoinSelectorEval101 hA hB hG v hAeval hBeval hGeval

/-- DISCHARGED (per-coin composed evaluation on a good pair):
on every good pair (`n ≥ 10`, `¬BandBad75`) a positioned
overshoot window exists and Mint88's unrestricted engine reads
`thrBit` on it; composing that interpolator gate with the
selector band (`A = 0`, `B = 1`) yields a gate of degree
`≤ 2D + r` reading `thrBit` pointwise at the coin (Mint101
`perCoinComposedGoodPair101` by application). -/
theorem perCoinComposedGoodPair102 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint101.perCoinComposedGoodPair101 n hn x ε σ h j A B hA hB hAeval hBeval

/-! ## The good-fraction bound (DISCHARGED) -/

/-- DISCHARGED (good-fraction bound): good fraction `≥ 1 − (a+b)`
from two bad fractions on `Fin Rr` coins (Mint101
`goodFractionBound101` by application). -/
theorem goodFractionBound102 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint101.goodFractionBound101 hRr P Q hp hq

/-- DISCHARGED (union bound): the bad-coin fractions add (Mint101
`unionBound101` by application). -/
theorem unionBound102 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint101.unionBound101 hRr P Q

/-- DISCHARGED (one-step error, new in this mint): two bad
fractions `≤ ε/4` each give good fraction `≥ 1 − ε` on
`Fin Rr` coins — the explicit `ε/4 + ε/4 ≤ ε` closure step
the Mint73 reduction consumes, proved by `linarith` from
`goodFractionBound102`.  This is the discharged tail of the
union-bound bookkeeping (not a re-export). -/
theorem goodFractionOnestep102 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) :
    (1 : ℝ) - ε ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) := by
  have h := goodFractionBound102 hRr P Q hp hq
  linarith

/-- DISCHARGED (sampling tail, lower): sampling-bad fraction
`≤ ε/4` (Mint101 `samplingTail101` by application). -/
theorem samplingTail102 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint101.samplingTail101 n hn x ε hε0 hε4

/-- DISCHARGED (sampling tail, upper): the two-sided window's
upper tail `≤ ε/4` (Mint101 `samplingTailUpper101` by application).
Together with `samplingTail102` this is the tail the
composed-pointwise window event consumes. -/
theorem samplingTailUpper102 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + Mint65.windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint101.samplingTailUpper101 n hn x ε hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED) -/

/-- DISCHARGED (degree absorption into `Dfun89`): the
composed-gate degree `2D + r` absorbs into `Dfun89 n ε`
whenever the subfamily degree `D ≤ Dfun89 (n/10) (ε/4)` and
the interpolation width is sized
`r ≤ D + ⌈√(n·(L+30))⌉` (Mint101 `degreeAbsorption101` by
application). -/
theorem degreeAbsorption102 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint101.degreeAbsorption101 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint101 `degreeBudget101` by
application). -/
theorem degreeBudget102 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint101.degreeBudget101 n ε hε0 hε4

/-- DISCHARGED, NEW in this mint (degree-absorbed good-pair gate):
the composed gate from `perCoinComposedGoodPair102` (degree
`≤ 2D + r`, reading `thrBit`) upgrades to the `Dfun89 n ε`
bound whenever the width meets
`r ≤ D + ⌈√(n·(L+30))⌉` — absorption (`degreeAbsorption102`)
plus monotonicity of `DegreeBound` (a gate of degree `≤ 2D+r`
has degree `≤ Dfun89 n ε` once `2D+r ≤ Dfun89 n ε`). -/
theorem perCoinDegreeAbsorbed102 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4)) :
    ∃ (r : Nat) (C : PolyF2Gate (Fin n × Fin 2)),
      C.DegreeBound (2 * D + r) ∧
        (r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) →
          C.DegreeBound (Mint89.Dfun89 n ε)) ∧
        C.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨r, C, hdeg, heval⟩ :=
    perCoinComposedGoodPair102 n hn x ε σ h j A B hA hB hAeval hBeval
  refine ⟨r, C, hdeg, fun hr => ?_, heval⟩
  have hle : 2 * D + r ≤ Mint89.Dfun89 n ε :=
    degreeAbsorption102 hn hD hr
  exact fun s hs => Nat.le_trans (hdeg s hs) hle

/-- DISCHARGED (flat-spectrum background, cited): the singleton
bond's toll exceeds `(n+1)^3` for `n ≥ 16` — the exact per-coin
window route would need more than the polynomial budget
(Mint101 `tollOverflow101` by application).  This is why the
composed-pointwise bound must be approximate (recursive
family), not exact per coin. -/
theorem tollOverflow102 (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint61.toll (Mint45.singletonCert n) :=
  Mint101.tollOverflow101 n hn

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint101 `construction101` by
application). -/
theorem construction102 (hstep : OneStep102) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint101.construction101 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive102 (hstep : OneStep102) :
    Mint46.AW15_RecursiveConstruction :=
  Mint101.recursive101 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_102 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep102) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint101.assemblyVia54_101 hγ hstep

/-- Verdict record for Mint102 (content-carrying): the per-coin
composed evaluation (selector band + good-pair threading),
the good-fraction bound with the explicit `≥ 1 − ε` closure,
the `ε/4` sampling tails (both sides) and union bound, the
degree absorption/budget into `Dfun89`, and the toll-overflow
background hold unconditionally; the whole chain (recursive →
sharp → whole-cube assembly / Tilde / corrected CAPP) follows
from the single named composed-pointwise sub-field
`ComposedPointwise102` (which implies `OneStep102`). -/
theorem mint102_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise102 → OneStep102) ∧
    (ComposedPointwise102 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise102 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89,
   fun h => onestep102_of_composed102 h,
   fun h => recursive102 (onestep102_of_composed102 h),
   fun h => assemblyVia54_102 hγ (onestep102_of_composed102 h),
   fun n hn x ε h0 h4 => samplingTail102 n hn x ε h0 h4⟩

#print axioms perCoinSelectorEval102
#print axioms perCoinComposedGoodPair102
#print axioms goodFractionBound102
#print axioms unionBound102
#print axioms goodFractionOnestep102
#print axioms samplingTail102
#print axioms samplingTailUpper102
#print axioms degreeAbsorption102
#print axioms degreeBudget102
#print axioms perCoinDegreeAbsorbed102
#print axioms tollOverflow102
#print axioms onestep102_of_composed102
#print axioms construction102
#print axioms recursive102
#print axioms assemblyVia54_102
#print axioms mint102_verdict

end Mint102

end FrontierB3bMint
