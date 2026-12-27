/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_72
  (`SharpProbabilisticConstruction71` attempt — the AW15 §3 one-step
  sample+NEAR+interpolation threaded family):

  WHAT THIS MINT DOES (PARTIAL with one named sub-field):

  Mint71 reduced the corrected probabilistic sharp form to the single
  named field `SharpProbabilisticConstruction71` (= Mint57's
  `AW15_AssemblyThreading_core`).  This mint attacks that field
  directly and interfaces everything cleanly doable in one loop:

  * (a) The one-step clause, ISOLATED.  `OneStep72 Dfun` restates
    Mint57's step clause — the exact implication `core → step` of
    the core's conjunction — as a standalone named field, and
    `construction72_iff_parts` proves the core is *definitionally*
    the conjunction of its other clauses (degree recurrence, base
    bound, base families) with `OneStep72`.  The per-step
    application lemma `onestep_apply72` discharges the use of the
    step at any given `(n, ε)`, and `onestep_apply72_twice` threads
    two applications (family at `(n/10)/10 = n/100`, error
    `(ε/4)/4 = ε/16`, up to a family at `n` with error `ε`),
    discharging the two-level composition.  The step's correctness
    itself (sampling tail + NEAR window + exact interpolation
    threaded pointwise over the whole cube) remains the named
    sub-field — the genuine analytic sub-step.
  * (b) Degree and error budget threading, DISCHARGED.
    `degree_budget72` (the degree-recursion closed form,
    `200·C·√(n·(L+30))`, Mint57 with Mint46's discharged closing
    inequality) and `sharp_budget72` (the sharp
    `O(√(m ln(1/ε)))` form, constant `1200·C`, via Mint46
    `sharp_of_recursive`); `geom_tail72` / `tail_absorb72`
    (Mint46's `δ+δ/4+⋯ ≤ (4/3)δ` and its `< ε` absorption) and
    the explicit two-layer composition `two_layer_error72`
    (`δ+δ/4 = (5/4)δ` over the first two layers).
  * (c) The `10 ∣ n` removal, INTEGRATED.  `ceilDiv10_ge72`,
    `ceilDiv10_eq72` (`⌈n/10⌉ = n/10` for `10 ∣ n`), and
    `ceilDiv10_lt72` (`⌈n/10⌉ < n` for `n ≥ 10`, the termination
    side of the strong induction), with `sampling72_all_n`
    (Mint57, all `n ≥ 10`) and `sampling72_dvd` (recovery of
    Mint52's `n/10` form) stated side by side.
  * (d) The chain into Mint42's whole-cube assembly, DISCHARGED
    modulo the named field by application (Mint54's chain via
    Mint71): recursive construction, sharp form, corrected
    budget, gamma, whole-cube assembly, Tilde, corrected CAPP.
    Mint70's exact-route refutation is interfaced as the
    boundary the probabilistic family does not cross.

  Verdict: PARTIAL with named sub-field `OneStep72` (the Mint57 /
  Mint71 one-step core).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint71

open Filter

namespace FrontierB3bMint

namespace Mint72

/-! ## The named field, in Mint71's form -/

/-- NAMED FIELD `SharpProbabilisticConstruction72` (NOT discharged):
definitionally Mint71's `SharpProbabilisticConstruction71`
(= Mint57's `AW15_AssemblyThreading_core`), the AW15 §3 one-step
recursive composed family threaded pointwise over the whole cube.
Its step clause is isolated below as `OneStep72`. -/
def SharpProbabilisticConstruction72 : Prop :=
  Mint71.SharpProbabilisticConstruction71

/-- The named field is definitionally Mint71's field. -/
theorem construction72_iff :
    SharpProbabilisticConstruction72 ↔ Mint71.SharpProbabilisticConstruction71 :=
  Iff.rfl

/-! ## (a) The one-step clause, isolated as `OneStep72` -/

/-- NAMED SUB-FIELD `OneStep72 Dfun` (NOT discharged): Mint57's
step clause — from a correct shared-randomness family at `n / 10`
(error `ε / 4`, degree `≤ Dfun (n / 10) (ε / 4)`) to a correct
family at `n` (error `ε`, degree `≤ Dfun n ε`), for every
`n ≥ 10` and `0 < ε < 1 / 4`.  This is the AW15 §3 one-step
correctness calculation (sampling tail + NEAR window + exact
interpolation threaded pointwise); everything around it is
discharged below.  Verbatim (modulo indentation) the last
conjunct of `Mint57.AW15_AssemblyThreading_core`. -/
def OneStep72 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    (∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin (n / 10) × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun (n / 10) (ε / 4))) ∧
      ∀ (j : Nat), j ≤ n / 10 → ∀ (x : Fin (n / 10) → Bool),
        (1 : ℝ) - ε / 4 ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ)) →
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ)

/-- DISCHARGED (decomposition): the named field is exactly the
conjunction of the degree recurrence, the base bound, the base
families, and `OneStep72` — no hidden step content in the other
conjuncts. -/
theorem construction72_iff_parts :
    SharpProbabilisticConstruction72 ↔
      ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
        (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
          (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
            C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
        (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
          (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
        (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
          ∃ (Rr : Nat) (_hRr : 0 < Rr)
            (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
            (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
            ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
              (1 : ℝ) - ε ≤
                (((Finset.univ : Finset (Fin Rr)).filter
                  (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
                  (Rr : ℝ)) ∧
        OneStep72 Dfun :=
  Iff.rfl

/-- DISCHARGED: the named field yields its degree sequence with
`OneStep72` (the decomposition, forward direction). -/
theorem oneStep72_of_construction (h : SharpProbabilisticConstruction72) :
    ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
          C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        ∃ (Rr : Nat) (_hRr : 0 < Rr)
          (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
          (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
          ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
            (1 : ℝ) - ε ≤
              (((Finset.univ : Finset (Fin Rr)).filter
                (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
                (Rr : ℝ)) ∧
      OneStep72 Dfun :=
  construction72_iff_parts.mp h

/-- DISCHARGED: the decomposition reassembles into the named
field (the converse direction). -/
theorem construction72_of_parts
    (h : ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
          C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        ∃ (Rr : Nat) (_hRr : 0 < Rr)
          (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
          (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
          ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
            (1 : ℝ) - ε ≤
              (((Finset.univ : Finset (Fin Rr)).filter
                (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
                (Rr : ℝ)) ∧
      OneStep72 Dfun) :
    SharpProbabilisticConstruction72 :=
  construction72_iff_parts.mpr h

/-- DISCHARGED (per-step application lemma): given `OneStep72
Dfun`, the step applies at any concrete `(n, ε)` with `n ≥ 10` —
the one-step composed family threaded at that scale. -/
theorem onestep_apply72 {Dfun : Nat → ℝ → Nat} (hstep : OneStep72 Dfun)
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
  hstep n ε hn hε0 hε4 hsmall

/-- DISCHARGED (per-step application, from the named field):
the field's degree sequence `Dfun` is given together with the
one-step implication at `(n, ε)` — i.e. `onestep_apply72`
specialized to the field's own `Dfun`. -/
theorem onestep_apply72_of_construction (h : SharpProbabilisticConstruction72)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Dfun : Nat → ℝ → Nat),
      (∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin (n / 10) × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun (n / 10) (ε / 4))) ∧
        ∀ (j : Nat), j ≤ n / 10 → ∀ (x : Fin (n / 10) → Bool),
          (1 : ℝ) - ε / 4 ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ)) →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ) := by
  obtain ⟨Dfun, _C, _hC, _hrec, _hbase, _hbasefam, hstep⟩ :=
    oneStep72_of_construction h
  exact ⟨Dfun, fun hsmall => onestep_apply72 hstep n ε hn hε0 hε4 hsmall⟩

/-- DISCHARGED (two-step threading): two applications of
`onestep_apply72` compose — from a family at `(n / 10) / 10`
(error `(ε / 4) / 4`), through the intermediate family at
`n / 10` (error `ε / 4`), to a family at `n` (error `ε`), with
the degree bound tracked by `Dfun` at each level.  This is the
`n → n/10 → n/100` leg of the strong induction in Mint57's
threading, discharged as a standalone composition. -/
theorem onestep_apply72_twice {Dfun : Nat → ℝ → Nat} (hstep : OneStep72 Dfun)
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
            (Rr : ℝ) := by
  have h10 : 10 ≤ n / 10 := by omega
  have hε0' : 0 < ε / 4 := by linarith
  have hε4' : ε / 4 < 1 / 4 := by linarith
  have hmid := onestep_apply72 hstep (n / 10) (ε / 4) h10 hε0' hε4' hsmall
  exact onestep_apply72 hstep n ε (by omega) hε0 hε4 hmid

/-! ## (c) Sampling + NEAR + interpolation, integrated -/

/-- DISCHARGED (Hoeffding, Bernoulli form — Mint71/Mint52). -/
theorem hoeffding72 : Mint49.AW15_HoeffdingBound :=
  Mint71.hoeffding71

/-- DISCHARGED (Mint52 recovered for `10 ∣ n`): the `⌈n/10⌉`
form reduces to Mint52's `n/10` sampling statement. -/
theorem sampling72_dvd (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint71.sampling_dvd71 n hn hdvd x ε hε0 hε4

/-- DISCHARGED (NEAR eval: selector computes `(1+A)·B` — Mint46). -/
theorem near_eval72 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2) :
    (Mint46.nearGate A B).eval v = (1 + A.eval v) * B.eval v :=
  Mint71.near_eval71 A B v

/-- DISCHARGED (composed one-step degree `≤ 2D + r` — Mint57). -/
theorem near_comp_degree72 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint27.gateMul (Mint46.nearGate A B) G).DegreeBound (2 * D + r) :=
  Mint71.near_comp_degree71 hA hB hG

/-- DISCHARGED (window interpolation engine — Mint48 via Mint57,
unconditional). -/
theorem interp_engine72 : Mint46.AW15_InterpEngine :=
  Mint71.interp_engine71

/-! ## (b) Degree / error budget threading -/

/-- DISCHARGED (degree-recursion closed form with the closing
inequality discharged by `Mint46.closing_ineq`, `K = 200·C` —
Mint57). -/
theorem degree_budget72 (Dfun : Nat → ℝ → Nat) (C : ℝ)
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint71.degree_closed_form71 Dfun C hC hrec hbase n ε hε0 hε4

/-- DISCHARGED (degree budget from the named field): the field's
degree sequence satisfies `Dfun n ε ≤ 200·C·√(n·(L+30))` for
every `n, ε`. -/
theorem degree_budget72_of_construction (h : SharpProbabilisticConstruction72) :
    ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
          C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  obtain ⟨Dfun, C, hC, hrec, hbase, _hbasefam, _hstep⟩ := oneStep72_of_construction h
  exact ⟨Dfun, C, hC, hrec, hbase,
    fun n ε hε0 hε4 => degree_budget72 Dfun C hC hrec hbase n ε hε0 hε4⟩

/-- DISCHARGED (sharp `O(√(m ln(1/ε)))` budget from Mint46's
recursion — Mint46 `sqrt_add_thirty_le` absorbs the `+30`). -/
theorem sharp72_of_recursive (h : Mint46.AW15_RecursiveConstruction) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint71.sharp71_of_recursive h

/-- DISCHARGED (AW15 §3.1 error tail — Mint46):
`δ+δ/4+⋯+δ/4^{k-1} ≤ (4/3)·δ` for every `k`. -/
theorem geom_tail72 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint71.geom_series71 ε hε k

/-- DISCHARGED (AW15 Thm 1.2 absorption — Mint46): the tail is
`< ε` at `2·δ ≤ ε`. -/
theorem tail_absorb72 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (h2δ : 2 * δ ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ) < ε :=
  Mint46.symmetric_tail_absorb hε hδ h2δ k

/-- DISCHARGED (two-layer error composition, explicit): the
first two layers of the geometric tail sum to
`δ + δ/4 = (5/4)·δ`, hence `≤ ε` whenever `(5/4)·δ ≤ ε`.
This is `geom_tail72` at `k = 2` with the sum evaluated. -/
theorem two_layer_error72 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith [h]

/-- DISCHARGED (union bound over `k` bad events — Mint49). -/
theorem union_bound72 (k n s : Nat) (hn : 0 < n)
    (B : Fin k → Finset (Fin s → Fin n)) (δ : ℝ)
    (hB : ∀ i, ((B i).card : ℝ) / ((n : ℝ) ^ s) ≤ δ) :
    (((Finset.univ.biUnion B).card : ℝ) / ((n : ℝ) ^ s)) ≤ k * δ :=
  Mint71.union_bound71 k n s hn B δ hB

/-- DISCHARGED (per-bit error plug: `(m+1)²·(m+1)^{-3} = 1/(m+1)` — Mint49). -/
theorem per_bit72 (m : Nat) :
    ((m + 1 : Nat) : ℝ) ^ 2 * ((((m : ℝ) + 1) ^ 3))⁻¹ = 1 / ((m : ℝ) + 1) :=
  Mint71.per_bit71 m

/-! ## The `10 ∣ n` removal, integrated -/

/-- DISCHARGED: `⌈n/10⌉ ≥ n/10` as reals, for every `n`
(Mint57) — the calibration that removes `10 ∣ n`. -/
theorem ceilDiv10_ge72 (n : Nat) : (n : ℝ) / 10 ≤ ((Mint57.ceilDiv10 n : Nat) : ℝ) :=
  Mint57.ceilDiv10_ge n

/-- DISCHARGED: for `10 ∣ n`, `⌈n/10⌉ = n/10` exactly (Mint57)
— the rounded sample size agrees with the core's `n / 10`. -/
theorem ceilDiv10_eq72 {n : Nat} (hdvd : 10 ∣ n) :
    Mint57.ceilDiv10 n = n / 10 :=
  Mint57.ceilDiv10_eq_of_dvd hdvd

/-- DISCHARGED (termination side): `⌈n/10⌉ < n` for `n ≥ 10` —
the rounded-down scale strictly decreases, as the strong
induction in Mint57's threading requires. -/
theorem ceilDiv10_lt72 {n : Nat} (hn : 10 ≤ n) :
    Mint57.ceilDiv10 n < n := by
  unfold Mint57.ceilDiv10
  omega

/-- DISCHARGED (sampling for all `n ≥ 10`, Mint57's `10 ∣ n`
removal via `s = ⌈n/10⌉`). -/
theorem sampling72_all_n (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint71.sampling_all_n71 n hn x ε hε0 hε4

/-! ## Threading: the named field ⇒ the whole sharp chain -/

/-- DISCHARGED (threading induction): the named field yields
Mint46's recursive construction (Mint57 strong induction on `n`). -/
theorem recursive72_of_construction
    (h : SharpProbabilisticConstruction72) : Mint46.AW15_RecursiveConstruction :=
  Mint71.recursive71_of_construction h

/-- DISCHARGED (families for every `n`): the field yields gate
families at every `n`, not only eventually (Mint57). -/
theorem families72_of_construction (h : SharpProbabilisticConstruction72)
    (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (m : Nat) (δ : ℝ), 10 ≤ m → 0 < δ → δ < 1 / 4 →
        (Dfun m δ : ℝ) ≤ 3 * (Dfun (m / 10) (δ / 4) : ℝ) +
          C * Real.sqrt ((m : ℝ) * (Real.log (1 / δ) + 30))) ∧
      (∀ (m : Nat) (δ : ℝ), m < 10 → 0 < δ → δ < 1 / 4 →
        (Dfun m δ : ℝ) ≤ (200 * C) * Real.sqrt ((m : ℝ) * (Real.log (1 / δ) + 30))) ∧
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ) :=
  Mint57.families_of_core57 h n ε hε0 hε4

/-- DISCHARGED: named field ⇒ sharp AW15 (degree
`1200·C·√(m ln(1/ε))`, pointwise error `≤ ε`). -/
theorem sharp72_of_construction
    (h : SharpProbabilisticConstruction72) : Mint46.AW15_ThresholdPolySharp :=
  Mint71.sharp71_of_construction h

/-- DISCHARGED: named field ⇒ Mint70's `CorrectedBudget70`. -/
theorem corrected72_of_construction
    (h : SharpProbabilisticConstruction72) : Mint70.CorrectedBudget70 :=
  Mint71.corrected71_of_construction h

/-- DISCHARGED: named field ⇒ Mint43 gamma form. -/
theorem gamma72_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : SharpProbabilisticConstruction72) :
    Mint43.AW15_ThresholdProbPoly γ :=
  Mint71.gamma71_of_construction hγ h

/-- DISCHARGED (Mint42 wiring, by application of Mint54's
chain): named field ⇒ whole-cube assembly. -/
theorem assembly72_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : SharpProbabilisticConstruction72) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint71.assembly71_of_construction hγ h

/-- DISCHARGED: named field ⇒ Mint27 Tilde engine. -/
theorem tilde72_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : SharpProbabilisticConstruction72) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint71.tilde71_of_construction hγ h

/-- DISCHARGED: named field ⇒ Mint32 corrected CAPP. -/
theorem synthesis72_of_construction {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : SharpProbabilisticConstruction72) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint71.synthesis71_of_construction hε0 hε1 hγ0 hγ W0 h

/-! ## Mint70 refutation boundary (interface) -/

/-- DISCHARGED (Mint70's boundary): exact full-range degree is
`n` — the probabilistic family carries error `ε > 0` and is
not contradicted by it. -/
theorem exact_lower72 (n : Nat) (hn : 1 ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat) (hdeg : G.DegreeBound D)
    (hexact : ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) :
    n ≤ D :=
  Mint71.exact_lower_bound71 n hn G D hdeg hexact

/-- DISCHARGED (Mint70: no exact gate meets the `√` budget,
eventually) — hence the target must be probabilistic error. -/
theorem sqrt_impossible72 {C : ℝ} (hC : 0 < C) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ᶠ (n : Nat) in atTop,
      ¬ ∃ (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat),
        G.DegreeBound D ∧
        (∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) ∧
        (D : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) :=
  Mint71.sqrt_impossible71 hC hε0 hε4

/-- Verdict record for Mint72 (content-carrying): the discharged
engines (sampling + interp + error tail + exact bound + sharp
budget + two-step threading + `10 ∣ n` removal) without
assuming the named field. -/
theorem mint72_verdict :
    Mint49.AW15_HoeffdingBound ∧
    Mint46.AW15_InterpEngine ∧
    (∀ (ε : ℝ), 0 ≤ ε → ∀ (k : Nat),
      (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε) ∧
    (∀ (δ ε : ℝ), (5 / 4) * δ ≤ ε →
      (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε) ∧
    (∀ (n : Nat), 10 ≤ n → Mint57.ceilDiv10 n < n) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat),
      G.DegreeBound D →
      (∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) → n ≤ D) ∧
    (SharpProbabilisticConstruction72 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨Mint71.hoeffding71, Mint71.interp_engine71,
    fun ε hε k => Mint71.geom_series71 ε hε k,
    fun _ _ h => two_layer_error72 h,
    fun _ hn => ceilDiv10_lt72 hn,
    fun n hn G D hdeg hexact => Mint71.exact_lower_bound71 n hn G D hdeg hexact,
    fun h => Mint71.sharp71_of_construction h⟩

#print axioms construction72_iff_parts
#print axioms onestep_apply72
#print axioms onestep_apply72_twice
#print axioms degree_budget72
#print axioms degree_budget72_of_construction
#print axioms two_layer_error72
#print axioms ceilDiv10_lt72
#print axioms sampling72_all_n
#print axioms recursive72_of_construction
#print axioms assembly72_of_construction
#print axioms mint72_verdict

end Mint72

end FrontierB3bMint
