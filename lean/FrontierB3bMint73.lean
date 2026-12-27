/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_73
  (`Mint72.OneStep72` attempt — the AW15 §3 one-step pointwise
  correctness of the threaded composed gate family):

  Mint72 isolated `OneStep72 Dfun` (Mint71's
  `SharpProbabilisticConstruction71` = Mint57's
  `AW15_AssemblyThreading_core` step clause) and discharged the
  per-step application, two-step threading, degree/error budgets,
  the `10 ∣ n` removal, and the whole Mint42 chain around it.
  This mint attacks the step itself by splitting its analytic
  content:

  * `SampleWindow73` (DISCHARGED in this file): the
    sampling-window concentration with the concrete
    `sampleWeight` predicate over the canonical sample space
    `Fin (⌈n/10⌉ → Fin n)` — proved from Mint57's
    `sampling57_all_n` (via Mint72 `sampling72_all_n`), all
    `n ≥ 10`, no divisibility.
  * `ComposedPointwise73 Dfun` (NAMED, NOT discharged): the
    composed-gate pointwise correctness on the product coin
    space — a balanced sample map `σOf`, a degree-`≤ Dfun n ε`
    family `P`, and a subfamily-good set `B`, with the sampled
    weight of `σOf r` in the NEAR window (not bad) and `B r`
    implying `P r j` computes `thrBit j x` pointwise.  The NEAR
    selector evaluation (`near_one73`), Mint48's det-1
    interpolation exactness (`interp_apply73`, `interp73`), and
    the degree composition (`compDegree73`) are discharged;
    that the composed gate really recovers the threshold bit on
    good coins (sampled weight in window ⇒ selector plus
    interpolator correct) is the named link.

  DISCHARGED reductions: good-coin union bound (`union_bound73`,
  `good_fraction73`, `oneStep_error73`,
  `onestep73_of_composed73`), degree budget at sharp
  `200·C·√(n·(L+30))` and sharp `O(√(m ln 1/ε))`
  (`degree_budget73_of` via Mint72), error geometric tail
  (`geom_tail73`, `tail_absorb73`, `two_layer_error73`),
  per-step and two-step threading (`onestep_apply73`,
  `onestep_apply73_twice` via Mint72), the Mint54 chain into
  whole-cube assembly / Tilde / corrected CAPP by application,
  and Mint70's exact-route boundary.

  Verdict: PARTIAL with named sub-field `ComposedPointwise73`
  (the Mint72 one-step core).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint72
import FrontierB3bMint48
import FrontierB3bMint59

open Filter Classical

namespace FrontierB3bMint

namespace Mint73

/-- The target: Mint72's one-step field, restated. -/
def OneStep73 (Dfun : Nat → ℝ → Nat) : Prop :=
  Mint72.OneStep72 Dfun

/-- The sampling-bad predicate: the sampled mean of `σ` is at
least `a = √10·√(ln 1/ε)` below the true mean (Mint57/Mint72). -/
noncomputable def SampleBad73 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
    (Mint43.weight x : ℝ) / n -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n

/-- NAMED SUB-FIELD `ComposedPointwise73 Dfun` (NOT discharged):
the composed-gate pointwise correctness on the product coin
space — a balanced sample map `σOf` (bad fraction `≤ ε/4`),
a degree-`≤ Dfun n ε` family `P`, and a subfamily-good set `B`
(bad fraction `≤ ε/4`), pointwise `P r j = thrBit j x` on
(not-bad sampled weight) `∧ B`.  Balancedness is the
product-space form of `SampleWindow73` below. -/
def ComposedPointwise73 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (B : Fin Rr → Prop) (_ : DecidablePred B),
          ((((Finset.univ.filter (fun r => ¬B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          (∀ r, ¬SampleBad73 n x ε (σOf r) → B r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## (a) The sampling window, discharged -/

/-- The sampling-window concentration, in the `SampleBad73`
predicate form (discharged — Mint57 `sampling57_all_n` via
Mint72).  On the canonical sample space the sampling-good set
is bad on at most `ε/4`. -/
theorem sampleWindow73 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => SampleBad73 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint72.sampling72_all_n n hn x ε hε0 hε4

/-- DISCHARGED sampling recovered for `10 ∣ n` (Mint52 form). -/
theorem sampling73_dvd (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint72.sampling72_dvd n hn hdvd x ε hε0 hε4

/-! ## Discharged ingredients (Mint72 / Mint57 / Mint48) -/

/-- DISCHARGED NEAR evaluation (Mint46, via Mint72). -/
theorem near_eval73 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2) :
    (Mint46.nearGate A B).eval v = (1 + A.eval v) * B.eval v :=
  Mint72.near_eval72 A B v

/-- DISCHARGED NEAR one-step case: `A = 0, B = 1` gives NEAR `= 1`. -/
theorem near_one73 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2)
    (hA : A.eval v = 0) (hB : B.eval v = 1) :
    (Mint46.nearGate A B).eval v = 1 :=
  Mint59.near_one59 A B v hA hB

/-- DISCHARGED NEAR off case: upper threshold fires. -/
theorem near_zero_of_A73 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 1) :
    (Mint46.nearGate A B).eval v = 0 :=
  Mint59.near_zero_of_A59 A B v hA

/-- DISCHARGED: Mint48's det-1 binomial unimodularity. -/
theorem binomDetOne73 : Mint47.AW15_BinomDetOne :=
  Mint48.AW15_BinomDetOne_proved

/-- DISCHARGED: Mint48's interpolation engine — exact on the window. -/
theorem interp73 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- DISCHARGED: interpolation applied at a concrete window. -/
theorem interp_apply73 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i :=
  Mint59.interp_apply59 hr hk c

/-- DISCHARGED: composed one-step degree `≤ 2D + r` (Mint57 via Mint72). -/
theorem compDegree73 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint27.gateMul (Mint46.nearGate A B) G).DegreeBound (2 * D + r) :=
  Mint72.near_comp_degree72 hA hB hG

/-! ## Discharged union-bound reduction -/

/-- DISCHARGED: union bound for bad-coin fractions. -/
theorem union_bound73 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint59.union_bound59 hRr P Q

/-- DISCHARGED: good fraction `≥ 1 − (a+b)` from two bad fractions. -/
theorem good_fraction73 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint59.good_fraction59 hRr P Q hp hq

/-- DISCHARGED: one-step error arithmetic `ε/4 + ε/4 ≤ ε`. -/
theorem oneStep_error73 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 4 + ε / 4 ≤ ε ∧ ε / 2 < ε := by
  constructor <;> linarith

/-- DISCHARGED (reduction): the named composed-pointwise link
implies Mint72's one-step field — sampling-good (`¬ SampleBad73`)
plus subfamily-good (`B`) by the union bound gives
`≥ 1 − ε` good coins, degree `≤ Dfun n ε` throughout. -/
theorem onestep73_of_composed73 {Dfun : Nat → ℝ → Nat}
    (hC : ComposedPointwise73 Dfun) :
    Mint72.OneStep72 Dfun := by
  intro n ε hn hε0 hε4 _hsmall
  obtain ⟨Rr, hRr, P, σOf, hdeg, hper⟩ := hC n ε hn hε0 hε4
  refine ⟨Rr, hRr, P, hdeg, ?_⟩
  intro j hj x
  obtain ⟨B, hBdec, hBfrac, hSfrac, hlink⟩ := hper j hj x
  have hSdec : DecidablePred (fun r => ¬SampleBad73 n x ε (σOf r)) := fun r =>
    Classical.propDecidable _
  have hSfrac' : (((Finset.univ.filter
        (fun r => ¬¬SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4 := by
    have hset : (Finset.univ.filter
          (fun r => ¬¬SampleBad73 n x ε (σOf r))) =
        Finset.univ.filter (fun r => SampleBad73 n x ε (σOf r)) := by
      ext r
      simp
    rw [hset]
    exact hSfrac
  have hgood := @good_fraction73 Rr hRr
    (fun r => ¬SampleBad73 n x ε (σOf r)) B hSdec hBdec _ _ hSfrac' hBfrac
  have hsub : (Finset.univ.filter
        (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)) ⊇
      (Finset.univ.filter (fun r => ¬SampleBad73 n x ε (σOf r) ∧ B r)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hlink r hr.1 hr.2
  have hcard : ((Finset.univ.filter
        (fun r => ¬SampleBad73 n x ε (σOf r) ∧ B r)).card : ℝ) ≤
      ((Finset.univ.filter
        (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have herr := oneStep_error73 hε0 hε4
  have hfrac2 : (((Finset.univ.filter
        (fun r => ¬SampleBad73 n x ε (σOf r) ∧ B r)).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter
        (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        (Rr : ℝ)) :=
    div_le_div_of_nonneg_right hcard hR.le
  linarith [hgood, hfrac2, herr.1]

/-! ## Budgets (Mint72 by application) -/

/-- DISCHARGED: degree budget of the named field's sequence. -/
theorem degree_budget73_of_construction
    (h : Mint72.SharpProbabilisticConstruction72) :
    ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
          C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint72.degree_budget72_of_construction h

/-- DISCHARGED: sharp `O(√(m ln 1/ε))` budget (Mint72). -/
theorem sharp73_of_recursive (h : Mint46.AW15_RecursiveConstruction) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint72.sharp72_of_recursive h

/-- DISCHARGED: geometric error tail. -/
theorem geom_tail73 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint72.geom_tail72 ε hε k

/-- DISCHARGED: tail absorbed at `2δ ≤ ε`. -/
theorem tail_absorb73 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (h2δ : 2 * δ ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ) < ε :=
  Mint72.tail_absorb72 hε hδ h2δ k

/-- DISCHARGED: explicit two-layer composition `δ + δ/4 = (5/4)δ`. -/
theorem two_layer_error73 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε :=
  Mint72.two_layer_error72 h

/-! ## Threading (Mint72 by application) -/

/-- DISCHARGED: per-step application of `OneStep72`. -/
theorem onestep_apply73 {Dfun : Nat → ℝ → Nat} (hstep : Mint72.OneStep72 Dfun)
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

/-- DISCHARGED: two-step threading `n → n/10 → n/100`. -/
theorem onestep_apply73_twice {Dfun : Nat → ℝ → Nat} (hstep : Mint72.OneStep72 Dfun)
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

/-! ## The chain (Mint72 by application) -/

/-- DISCHARGED: named field ⇒ recursive construction. -/
theorem recursive73_of_construction
    (h : Mint72.SharpProbabilisticConstruction72) : Mint46.AW15_RecursiveConstruction :=
  Mint72.recursive72_of_construction h

/-- DISCHARGED: named field ⇒ sharp AW15. -/
theorem sharp73_of_construction
    (h : Mint72.SharpProbabilisticConstruction72) : Mint46.AW15_ThresholdPolySharp :=
  Mint72.sharp72_of_construction h

/-- DISCHARGED: named field ⇒ whole-cube assembly. -/
theorem assembly73_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : Mint72.SharpProbabilisticConstruction72) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint72.assembly72_of_construction hγ h

/-- DISCHARGED: named field ⇒ corrected CAPP. -/
theorem synthesis73_of_construction {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint72.SharpProbabilisticConstruction72) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint72.synthesis72_of_construction hε0 hε1 hγ0 hγ W0 h

/-- DISCHARGED (Mint70 boundary): exact full-range degree is `n`. -/
theorem exact_lower73 (n : Nat) (hn : 1 ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat) (hdeg : G.DegreeBound D)
    (hexact : ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) :
    n ≤ D :=
  Mint72.exact_lower72 n hn G D hdeg hexact

/-- Verdict record for Mint73 (content-carrying): sampling +
det-1 interpolation + NEAR + degree composition + union bound +
budgets are all discharged independently of the one named
sub-field; `ComposedPointwise73` yields `OneStep72`. -/
theorem mint73_verdict :
    Mint47.AW15_BinomDetOne ∧
    Mint46.AW15_InterpEngine ∧
    (∀ (ε : ℝ), 0 ≤ ε → ∀ (k : Nat),
      (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε) ∧
    (∀ (δ ε : ℝ), (5 / 4) * δ ≤ ε →
      (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε) ∧
    (∀ (Dfun : Nat → ℝ → Nat),
      ComposedPointwise73 Dfun → Mint72.OneStep72 Dfun) ∧
    (Mint72.SharpProbabilisticConstruction72 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨Mint48.AW15_BinomDetOne_proved, Mint48.interpEngine,
   fun ε hε k => Mint72.geom_tail72 ε hε k,
   fun _ _ h => Mint72.two_layer_error72 h,
   fun _Dfun h => onestep73_of_composed73 h,
   fun h => Mint72.sharp72_of_construction h⟩

#print axioms sampleWindow73
#print axioms sampling73_dvd
#print axioms interp73
#print axioms binomDetOne73
#print axioms compDegree73
#print axioms union_bound73
#print axioms good_fraction73
#print axioms oneStep_error73
#print axioms onestep73_of_composed73
#print axioms degree_budget73_of_construction
#print axioms onestep_apply73
#print axioms onestep_apply73_twice
#print axioms recursive73_of_construction
#print axioms assembly73_of_construction
#print axioms mint73_verdict

end Mint73

end FrontierB3bMint
