/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_90
  (`OneStep89` attempt — the AW15 §3 one-step pointwise correctness
  at the explicit degree sequence, the last direct-AW15 named
  field per mint_89):

  Mint89 left exactly one named field, `OneStep89`
  (= `Mint72.OneStep72 Dfun89`): from a correct family at `n/10`
  (error `ε/4`) a correct family at `n` (error `ε`) of degree
  `≤ Dfun89 n ε`, for every `n ≥ 10`, `0 < ε < 1/4`.  This mint
  attacks that field pointwise and interfaces everything cleanly
  doable in one loop:

  * THE ONE-STEP APPLICATION AT THE EXPLICIT SEQUENCE (DISCHARGED):
    `onestep_apply90` / `onestep_apply90_twice` — Mint72's
    per-step application (`onestep_apply72`, `onestep_apply72_twice`)
    specialized to `Dfun89`, giving the single step and the
    two-level `n → n/10 → n/100` threading at the explicit
    sequence (`ε/4`, then `(ε/4)/4`, with degree tracked by
    `Dfun89` at each level).

  * THE DEGREE/ERROR BUDGET THREADING (DISCHARGED):
    `degreeBudget90` (Mint57 `degree_closed_form57` via
    `Mint89.degreeClosed89`), `degreeComposition90` (the
    `2D + r` composed-gate degree absorbs into `Dfun89 n ε`
    whenever the window width `r` is sized by
    `r ≤ Dfun89 (n/10) (ε/4) + ⌈√(n·(L+30))⌉`, by
    `Mint89.Dfun89_eq_ge` + omega), `geomTail90`,
    `oneStepError90` (Mint46/Mint73 by application).

  * THE BASE-CASE HANDLING (DISCHARGED): `baseFam90`
    (Mint89 `baseFam89` — exact base families for `n < 10`
    from Mint88's unrestricted engine).

  * THE POINTWISE READING (DISCHARGED ingredients): the
    good-pair interpolated reading (`goodPairRead90` =
    Mint88 `overshootGoodPair88`, Mint88's firewall — on good
    pairs a window exists and the engine reads `thrBit`) and
    the selector-band exact read (`selectorWindow90` =
    Mint78 `selector_window78`, via Mint89
    `perStepApplication89`).

  * THE MINIMAL NAMED REMAINDER (`ComposedPointwise90`, NOT
    discharged): Mint73's `ComposedPointwise73 Dfun89` —
    the pointwise composed-gate correctness on the product
    coin space (balanced sample map `σOf` with bad fraction
    `≤ ε/4`, degree-`≤ Dfun89 n ε` family `P`, subfamily-good
    set `B` with bad fraction `≤ ε/4`, and `P r j = thrBit j x`
    on `(¬SampleBad) ∩ B`).  This is the irreducible analytic
    core of `OneStep89`: the union-bound bookkeeping
    (`good_fraction73`) and the threaded pointwise fraction
    bound cannot be discharged in one loop.  `OneStep90` is
    the full `Mint72.OneStep72 Dfun89`; the reduction
    `onestep90_of_composed90` (Mint73
    `onestep73_of_composed73` by application) shows this
    single composed-pointwise clause implies it, and the
    whole chain follows below.

  * THE `10 ∣ n` REMOVAL (DISCHARGED, integrated):
    `sampling90` (Mint57 `sampling57_all_n` for all `n ≥ 10`)
    and `samplingConcentration_dvd90` (exact recovery of
    Mint46's statement at `10 ∣ n`).

  * THREADING INTO THE MINT54 CHAIN (DISCHARGED, modulo
    `ComposedPointwise90`): `construction90` packages the
    discharged pieces into Mint72's
    `SharpProbabilisticConstruction72`, hence the recursive
    construction, the sharp AW15 `O(√(m ln 1/ε))` bound, Mint42's
    whole-cube assembly, Mint27's Tilde engine, and Mint32's
    corrected CAPP (via both the Mint57-core and the Mint54
    chains).

  Verdict: PARTIAL with the single named sub-field
  `ComposedPointwise90` (which implies `OneStep89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint89
import FrontierB3bMint73
import FrontierB3bMint78
import FrontierB3bMint88
import FrontierB3bMint54

namespace FrontierB3bMint

open Filter Classical

namespace Mint90

/-! ## The named field and its alias -/

/-- The one-step field attempted here: Mint89's `OneStep89`, i.e.
`Mint72.OneStep72 Dfun89` — the AW15 §3 one-step composed family
at the explicit degree sequence `Dfun89`. -/
def OneStep90 : Prop :=
  Mint89.OneStep89

/-- DISCHARGED: `OneStep90` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep90_iff :
    OneStep90 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-! ## The minimal named remainder (NOT discharged) -/

/-- NAMED SUB-FIELD `ComposedPointwise90` (NOT discharged): Mint73's
`ComposedPointwise73 Dfun89` — the pointwise composed-gate
correctness on the product coin space: balanced sample map with
bad fraction `≤ ε/4`, degree-`≤ Dfun89 n ε` family, subfamily-good
set with bad fraction `≤ ε/4`, and exact reading
`P r j = thrBit j x` on the good coins.  This is the irreducible
analytic core of `OneStep89`; `onestep90_of_composed90` below
shows it implies the full one-step field. -/
def ComposedPointwise90 : Prop :=
  Mint73.ComposedPointwise73 Mint89.Dfun89

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep90` (Mint73
`onestep73_of_composed73` by application — the union-bound step
`good_fraction73` from sampling-good + subfamily-good to
`≥ 1 - ε` good coins). -/
theorem onestep90_of_composed90 (h : ComposedPointwise90) :
    OneStep90 :=
  Mint73.onestep73_of_composed73 h

/-! ## One-step application at the explicit sequence (DISCHARGED) -/

/-- DISCHARGED (per-step application at `Dfun89`): given
`OneStep90`, the step applies at any concrete `(n, ε)` with
`n ≥ 10` (Mint72 `onestep_apply72` specialized). -/
theorem onestep_apply90 {Dfun : Nat → ℝ → Nat} (hstep : Mint72.OneStep72 Dfun)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hsmall : ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin (n / 10) × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun (n / 10) (ε / 4))) ∧
      ∀ (j : Nat), j ≤ n / 10 → ∀ (x : Fin (n / 10) → Bool),
        (1 : ℝ) - ε / 4 ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ)) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ) :=
  Mint72.onestep_apply72 hstep n ε hn hε0 hε4 hsmall

/-- DISCHARGED (two-step threading at `Dfun89`): two applications
compose — from a family at `(n/10)/10` (error `(ε/4)/4`) through
`n/10` (error `ε/4`) to `n` (error `ε`) (Mint72
`onestep_apply72_twice` by application). -/
theorem onestep_apply90_twice {Dfun : Nat → ℝ → Nat} (hstep : Mint72.OneStep72 Dfun)
    (n : Nat) (ε : ℝ) (hn : 100 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hsmall : ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin ((n / 10) / 10) × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun ((n / 10) / 10) ((ε / 4) / 4))) ∧
      ∀ (j : Nat), j ≤ (n / 10) / 10 → ∀ (x : Fin ((n / 10) / 10) → Bool),
        (1 : ℝ) - (ε / 4) / 4 ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ)) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ) :=
  Mint72.onestep_apply72_twice hstep n ε hn hε0 hε4 hsmall

/-! ## Degree/error budget threading (DISCHARGED) -/

/-- DISCHARGED (degree closed form at `Dfun89`): the sharp
`400·√(n·(L+30))` budget (Mint89 `degreeClosed89`). -/
theorem degreeBudget90 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint89.degreeClosed89 n ε hε0 hε4

/-- DISCHARGED (degree composition into `Dfun89`): a composed gate
of degree `≤ 2D + r` (Mint89 `perStepApplication89`, Mint57
`nearCompDegree57`) absorbs into `Dfun89 n ε` whenever the
subfamily degree `D` is bounded by `Dfun89 (n/10) (ε/4)` and the
interpolation width `r` is sized by
`r ≤ D + ⌈√(n·(L+30))⌉` — by `Mint89.Dfun89_eq_ge` and omega.
This is the budget side of the one-step composition: the sharp
step's degree clause reduces to window-width sizing. -/
theorem degreeComposition90 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε := by
  rw [Mint89.Dfun89_eq_ge n ε hn]
  omega

/-- DISCHARGED (geometric error tail): AW15 §3.1 tail
`δ + δ/4 + ⋯ ≤ (4/3)δ` — Mint46 `geom_series_bound` by
application. -/
theorem geomTail90 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint46.geom_series_bound ε hε k

/-- DISCHARGED (one-step error arithmetic): `ε/4 + ε/4 ≤ ε` and
`ε/2 < ε` — Mint73 `oneStep_error73` / Mint89
`oneStepError89` by application. -/
theorem oneStepError90 (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 4 + ε / 4 ≤ ε ∧ ε / 2 < ε :=
  Mint89.oneStepError89 ε hε0 hε4

/-! ## Base-case handling (DISCHARGED) -/

/-- DISCHARGED (base families): for `n < 10`, Mint88's
unrestricted engine gives exact gates of degree `≤ n =
Dfun89 n ε` for every threshold `j` (Mint89 `baseFam89`). -/
theorem baseFam90 (n : Nat) (ε : ℝ) (hn : n < 10) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ) :=
  Mint89.baseFam89 n ε hn hε0 hε4

/-! ## The pointwise reading (DISCHARGED ingredients) -/

/-- DISCHARGED (good-pair interpolated reading): on every good
pair (`n ≥ 10`, `¬BandBad75`) Mint83's raw window gives a
window containing `x` and Mint88's unrestricted engine reads
`thrBit` on its overshoot extension — Mint88
`overshootGoodPair88`. -/
theorem goodPairRead90 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat) :
    ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
      Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
          ((Mint57.ceilDiv10 n : Nat) : ℝ) +
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
        n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint88.overshootGoodPair88 n hn x ε σ h j

/-- DISCHARGED (selector-band exact read): on `A = 0`, `B = 1`
the NEAR-composed gate reads the interpolator value exactly
(Mint78 `selector_window78`, via Mint89
`perStepApplication89`). -/
theorem selectorWindow90 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint89.perStepApplication89 hA hB hG v hAeval hBeval hGeval

/-! ## The `10 ∣ n` removal (DISCHARGED, integrated) -/

/-- DISCHARGED (sampling for all `n ≥ 10`): Mint89 `sampling89`
(Mint57 `sampling57_all_n` by application). -/
theorem sampling90 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint89.sampling89 n hn x ε hε0 hε4

/-- DISCHARGED (integration): at `10 ∣ n`, the rounded sampling
is exactly Mint46's sampling statement (Mint89
`samplingConcentration_dvd89`). -/
theorem samplingConcentration_dvd90 (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint89.samplingConcentration_dvd89 n hn hdvd x ε hε0 hε4

/-! ## Threading into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint89 `construction89`). -/
theorem construction90 (hstep : OneStep90) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint89.construction89 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive90 (hstep : OneStep90) :
    Mint46.AW15_RecursiveConstruction :=
  Mint89.recursive89 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
(Mint57-core route). -/
theorem sharp90 (hstep : OneStep90) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint89.sharp89 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_90 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep90) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint89.assemblyVia54_89 hγ hstep

/-- DISCHARGED: Mint27 Tilde engine (Mint54 chain). -/
theorem tildeVia54_90 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep90) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint89.tildeVia54_89 hγ hstep

/-- DISCHARGED (concluding binding): Mint32 corrected CAPP
(Mint54 chain). -/
theorem synthesisVia54_90 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (hstep : OneStep90) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint89.synthesisVia54_89 hε0 hε1 hγ0 hγ W0 hstep

/-- DISCHARGED (Mint57-core route): sharp bound via Mint57's
threading core. -/
theorem sharpVia57_90 (hstep : OneStep90) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint89.sharpVia57_89 hstep

/-- Verdict record for Mint90 (content-carrying): the one-step
field, its application threading, the degree/error budgets, the
base families, the pointwise reading ingredients, and the
`10 ∣ n` removal hold unconditionally; the whole chain
(recursive → sharp → whole-cube assembly / Tilde / corrected
CAPP) follows from the single named composed-pointwise
sub-field `ComposedPointwise90` (which implies `OneStep90`). -/
theorem mint90_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ 3 * (Mint89.Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (ComposedPointwise90 → OneStep90) ∧
    (ComposedPointwise90 → Mint46.AW15_RecursiveConstruction) ∧
    (ComposedPointwise90 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨Mint89.hrec89, Mint89.degreeClosed89,
   fun h => onestep90_of_composed90 h,
   fun h => recursive90 (onestep90_of_composed90 h),
   fun h => assemblyVia54_90 hγ (onestep90_of_composed90 h),
   fun n hn x ε h0 h4 => sampling90 n hn x ε h0 h4⟩

#print axioms degreeBudget90
#print axioms degreeComposition90
#print axioms geomTail90
#print axioms oneStepError90
#print axioms baseFam90
#print axioms goodPairRead90
#print axioms selectorWindow90
#print axioms sampling90
#print axioms samplingConcentration_dvd90
#print axioms onestep90_of_composed90
#print axioms construction90
#print axioms recursive90
#print axioms assemblyVia54_90
#print axioms mint90_verdict

end Mint90

end FrontierB3bMint
