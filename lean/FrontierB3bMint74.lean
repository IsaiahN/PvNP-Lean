/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_74
  (`ComposedPointwise73` attack — the product-coin composed-gate
  pointwise correctness, the last AW-side derivation step):

  Mint73 isolated `ComposedPointwise73 Dfun` (the composed-gate
  pointwise correctness on the product coin space: shared family `P`,
  balanced `σOf`, per-`(j, x)` set `B`, pointwise `P r j = thrBit j x`
  on good coins) and discharged the sampling window, the NEAR /
  interpolation engines, the degree composition, and the union-bound
  reduction `onestep73_of_composed73`.  This mint exhibits the
  composed gate itself and splits the remaining analytic content
  into two explicitly named sub-fields:

  * the composed gate `ComposedGate74 A B G = (NEAR A B) * G`
    (selector panel times interpolator) with its evaluation formula,
    its `2D + r` degree composition, and its conditional
    correctness — all DISCHARGED in this file;
  * the per-step correctness derivation — `near = 1` plus an exact
    interpolator value give the composed value (DISCHARGED in this
    file as `perStep_correct74`);
  * `ProductCoin74 Dfun` (NAMED, NOT discharged): the product-coin
    construction with the gate EXHIBITED as
    `P r j = ComposedGate74 (A r j) (B r j) (G r j)` — a balanced
    sample map `σOf` (bad fraction `≤ ε/4`), selector-band clause
    (on (not sampled-bad) `∧ B`: `A r j = 0`, `B r j = 1`), and
    interpolator-reading clause (on the same good coins:
    `G r j = thrBit j x`).  The two clauses are exactly the two
    substantial analytic sub-theorems (sampled-weight band
    inclusion; threshold reading by interpolation), named as
    conjuncts of this single field and discharged nowhere.

  DISCHARGED reductions (by application only): `ProductCoin74 →
  ComposedPointwise73` (Mint73's field, via the discharged
  composed-gate evaluation and Mint73's `near_one73`) →
  `Mint72.OneStep72` (Mint73 `onestep73_of_composed73`) → the
  Mint54 chain (assembly / Tilde / corrected CAPP via Mint72's
  re-application); three-term error additivity
  (`ε/4 + ε/4 + 0 ≤ ε/2 < ε`) and the geometric tail.

  Verdict: PARTIAL with named sub-field `ProductCoin74` (and its
  two conjuncts, the selector band and the interpolator reading).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint73
import FrontierB3bMint54
import FrontierB3bMint59

open Filter Classical

namespace FrontierB3bMint

namespace Mint74

/-- The composed gate (selector panel times interpolator):
`NEAR A B` multiplied by `G`.  This is the AW15 §3 one-step
panel: the NEAR selector gating the exact interpolator. -/
def ComposedGate74 {ι : Type*} [DecidableEq ι] (A B G : PolyF2Gate ι) :
    PolyF2Gate ι :=
  Mint27.gateMul (Mint46.nearGate A B) G

/-- DISCHARGED: evaluation of the composed gate — the NEAR
selector value times the interpolator value. -/
theorem composedGate_eval74 {ι : Type*} [DecidableEq ι]
    (A B G : PolyF2Gate ι) (v : ι → ZMod 2) :
    (ComposedGate74 A B G).eval v =
      (Mint46.nearGate A B).eval v * G.eval v := by
  unfold ComposedGate74
  rw [Mint27.eval_gateMul]

/-- DISCHARGED: composed degree `≤ 2D + r` (Mint73 `compDegree73`
by application). -/
theorem composedGate_degree74 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (ComposedGate74 A B G).DegreeBound (2 * D + r) :=
  Mint73.compDegree73 hA hB hG

/-- DISCHARGED: the selector panel fires on the in-window case
`A = 0, B = 1` (Mint73 `near_one73` by application). -/
theorem near_fires74 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 0) (hB : B.eval v = 1) :
    (Mint46.nearGate A B).eval v = 1 :=
  Mint73.near_one73 A B v hA hB

/-- DISCHARGED: the interpolator exists exactly on the window
(Mint73 `interp_apply73` by application) — degree `< r`, exact on
weights `k + i`. -/
theorem interp_value74 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i :=
  Mint73.interp_apply73 hr hk c

/-- DISCHARGED (per-step correctness derivation): when the
selector fires (`NEAR = 1`) the composed gate passes the
interpolator value through exactly — `1 * G = G`. -/
theorem perStep_correct74 {ι : Type*} [DecidableEq ι]
    (A B G : PolyF2Gate ι) (v : ι → ZMod 2) (t : ZMod 2)
    (hNear : (Mint46.nearGate A B).eval v = 1) (hG : G.eval v = t) :
    (ComposedGate74 A B G).eval v = t := by
  rw [composedGate_eval74, hNear, hG]
  exact one_mul t

/-- DISCHARGED: the sampling window, one-sided form (Mint73
`sampleWindow73` by application).  Note: Mint73's `SampleBad73`
bounds only the LOWER tail (sampled mean below the true mean);
the NEAR band's UPPER side (`sampled mean ≤ w + a/√n`) is not a
sampling-window consequence and is folded into the named
(selector-band conjunct of) `ProductCoin74` below. -/
theorem sampleWindow74 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint73.SampleBad73 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint73.sampleWindow73 n hn x ε hε0 hε4

/-- The target, restated: Mint73's composed pointwise field. -/
def ComposedPointwise74 (Dfun : Nat → ℝ → Nat) : Prop :=
  Mint73.ComposedPointwise73 Dfun

/-- NAMED SUB-FIELD `ProductCoin74 Dfun` (NOT discharged): the
product-coin composed-gate construction with the gate exhibited
as `(NEAR A j) * G`.  Two analytic conjuncts carry all the
substance: (1) the selector band — on (not sampled-bad) ∧ B
coins, `A r j = 0` and `B r j = 1` (sampled weight in the NEAR
band, both tails); (2) the interpolator reading — on the same
good coins, `G r j = thrBit j x`.  Degree budget, balancedness
(`≤ ε/4` sampled-bad), and the subfamily-good set `B` (`≤ ε/4`
bad) are stated as the named field's bookkeeping. -/
def ProductCoin74 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (A B G : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (A r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (B r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (G r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (ComposedGate74 (A r j) (B r j) (G r j)).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin Rr → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          (∀ r, ¬Mint73.SampleBad73 n x ε (σOf r) → Bset r →
            (A r j).eval (oneHotVec x) = 0 ∧ (B r j).eval (oneHotVec x) = 1) ∧
          (∀ r, ¬Mint73.SampleBad73 n x ε (σOf r) → Bset r →
            (G r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `ProductCoin74` implies Mint73's
`ComposedPointwise73` — the composed gate is verified by
`perStep_correct74` and `near_fires74`. -/
theorem composedPointwise73_of_productCoin74 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin74 Dfun) : Mint73.ComposedPointwise73 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨Rr, hRr, A, B, G, σOf, hAdeg, hBdeg, hGdeg, hPdeg, hper⟩ :=
    hP n ε hn hε0 hε4
  refine ⟨Rr, hRr, fun r j => ComposedGate74 (A r j) (B r j) (G r j), σOf,
    fun r j => hPdeg r j, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, hSfrac, hband, hread⟩ := hper j hj x
  refine ⟨Bset, hBdec, hBfrac, hSfrac, ?_⟩
  intro r hS hB
  obtain ⟨hA, hBv⟩ := hband r hS hB
  exact perStep_correct74 (A r j) (B r j) (G r j) (oneHotVec x)
    (Mint43.thrBit j x) (near_fires74 (A r j) (B r j) (oneHotVec x) hA hBv)
    (hread r hS hB)

/-- DISCHARGED (reduction, by application): `ProductCoin74` gives
Mint72's one-step field — via `composedPointwise73_of_productCoin74`
and Mint73 `onestep73_of_composed73`. -/
theorem onestep72_of_productCoin74 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin74 Dfun) : Mint72.OneStep72 Dfun :=
  Mint73.onestep73_of_composed73
    (composedPointwise73_of_productCoin74 hP)

/-- DISCHARGED (three-term error arithmetic): sampling `ε/4` +
subfamily-error `ε/4` + exact interpolation `0` — error
additivity into the Mint54 chain. -/
theorem oneStep_error74 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 4 + ε / 4 + 0 ≤ ε / 2 ∧ ε / 2 < ε := by
  constructor <;> linarith

/-- DISCHARGED (reduction, by application): union bound for
bad-coin fractions (Mint73 `union_bound73`). -/
theorem union_bound74 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.union_bound73 hRr P Q

/-- DISCHARGED (reduction, by application): good fraction
`≥ 1 − (a+b)` (Mint73 `good_fraction73`). -/
theorem good_fraction74 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.good_fraction73 hRr P Q hp hq

/-- DISCHARGED (reduction, by application): explicit two-layer
error composition `δ + δ/4 = (5/4)δ` (Mint73 `two_layer_error73`). -/
theorem two_layer_error74 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε :=
  Mint73.two_layer_error73 h

/-- DISCHARGED (reduction, by application): geometric error tail
(Mint73 `geom_tail73`). -/
theorem geom_tail74 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint73.geom_tail73 ε hε k

/-- DISCHARGED (reduction, by application): the degree budget
at sharp `200·C·√(n·(L+30))` (Mint73). -/
theorem degree_budget74_of_construction
    (h : Mint72.SharpProbabilisticConstruction72) :
    ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
          C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint73.degree_budget73_of_construction h

/-! ## The Mint54 chain (by application, error additivity) -/

/-- DISCHARGED (construction from parts): the recurrence, the
base bound, the base families, and `ProductCoin74` reassemble
the named probabilistic construction — via Mint72's
`construction72_of_parts` with `onestep72_of_productCoin74`. -/
theorem construction74_of_parts {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : ProductCoin74 Dfun) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint72.construction72_of_parts
    ⟨Dfun, C, hC, hrec, hbase, hbasefam, onestep72_of_productCoin74 hprod⟩

/-- DISCHARGED: product-coin construction plus budgets give the
recursive construction (Mint72 by application). -/
theorem recursive74_of_productCoin74 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : ProductCoin74 Dfun) :
    Mint46.AW15_RecursiveConstruction :=
  Mint72.recursive72_of_construction
    (construction74_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
sharp AW15 form (Mint72 by application). -/
theorem sharp74_of_productCoin74 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : ProductCoin74 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint72.sharp72_of_construction
    (construction74_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give
whole-cube assembly (Mint72 via Mint54 by application). -/
theorem assembly74_of_productCoin74 {γ : ℝ} (hγ : 0 < γ)
    {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : ProductCoin74 Dfun) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint72.assembly72_of_construction hγ
    (construction74_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give
Mint27's Tilde engine (Mint72 via Mint54 by application). -/
theorem tilde74_of_productCoin74 {γ : ℝ} (hγ : 0 < γ)
    {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : ProductCoin74 Dfun) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint72.tilde72_of_construction hγ
    (construction74_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED (concluding binding): product-coin construction
plus budgets give Mint32's corrected CAPP (Mint72 via Mint54 by
application). -/
theorem synthesis74_of_productCoin74 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat)
    {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : ProductCoin74 Dfun) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint72.synthesis72_of_construction hε0 hε1 hγ0 hγ W0
    (construction74_of_parts hC hrec hbase hbasefam hprod)

/-- Verdict record for Mint74 (content-carrying): the exhibited
composed gate, its degree and conditional correctness, the
sampling window, the three-term error arithmetic, and the two
discharged chain reductions (`ProductCoin74 → ComposedPointwise73
→ OneStep72`) hold independently of the named field. -/
theorem mint74_verdict :
    Mint47.AW15_BinomDetOne ∧
    Mint46.AW15_InterpEngine ∧
    (∀ (ε : ℝ), 0 ≤ ε → ∀ (k : Nat),
      (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε) ∧
    (∀ (δ ε : ℝ), (5 / 4) * δ ≤ ε →
      (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1 / 4 → ε / 4 + ε / 4 + 0 ≤ ε / 2 ∧ ε / 2 < ε) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin74 Dfun → Mint73.ComposedPointwise73 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin74 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨Mint73.binomDetOne73, Mint73.interp73,
   fun ε hε k => Mint73.geom_tail73 ε hε k,
   fun _ _ h => Mint73.two_layer_error73 h,
   fun _ε hε hε4 => oneStep_error74 hε hε4,
   fun _ h => composedPointwise73_of_productCoin74 h,
   fun _ h => onestep72_of_productCoin74 h⟩

#print axioms composedGate_eval74
#print axioms composedGate_degree74
#print axioms near_fires74
#print axioms interp_value74
#print axioms perStep_correct74
#print axioms sampleWindow74
#print axioms composedPointwise73_of_productCoin74
#print axioms onestep72_of_productCoin74
#print axioms oneStep_error74
#print axioms construction74_of_parts
#print axioms recursive74_of_productCoin74
#print axioms sharp74_of_productCoin74
#print axioms assembly74_of_productCoin74
#print axioms synthesis74_of_productCoin74
#print axioms mint74_verdict

end Mint74

end FrontierB3bMint
