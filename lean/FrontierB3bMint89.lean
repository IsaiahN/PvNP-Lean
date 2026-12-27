/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_89
  (`AW15_RecursiveConstruction` attempt — the Mint57-threaded
  recursive/sharp whole-cube assembly, the remaining Tier B gap
  after mint_88 closed the AW-side window/selector residuals):

  Mint57's threaded induction reduces Mint46's
  `AW15_RecursiveConstruction` to the single named core
  `Mint57.AW15_AssemblyThreading_core` (equivalently Mint72's
  `SharpProbabilisticConstruction72` / `OneStep72`), whose
  ingredients were: (i) a degree sequence satisfying the AW15
  recurrence and base bounds, (ii) exact base families for
  `n < 10`, (iii) the one-step composed family from `n/10` to
  `n`.  Mint88 left the whole core open.  This mint discharges
  (i) and (ii) outright and isolates (iii) as the minimal
  remaining named field (`OneStep89`, i.e. `Mint72.OneStep72`
  at the explicit degree sequence `Dfun89`):

  * THE EXPLICIT DEGREE SEQUENCE (DISCHARGED): `Dfun89` is
    constructed by well-founded recursion on `n` —
    `3·Dfun89 (n/10) (ε/4) + ⌈√(n·(ln(1/ε)+30))⌉` for `n ≥ 10`,
    else `n`.  It satisfies the Mint46 recurrence with `C = 2`
    (`hrec89`, by its defining equation) and the base bound
    (`hbase89`: for `n < 10`, `n ≤ (200·2)·√(n·(L+30))` since
    `√(n·(L+30)) ≥ 5` there), hence the closed form
    `Dfun89 n ε ≤ (200·2)·√(n·(L+30))` (`degreeClosed89`, via
    Mint57's `degree_closed_form57`).
  * THE BASE FAMILIES (DISCHARGED, `baseFam89`): for `n < 10`,
    Mint88's unrestricted engine (`interpUnrestricted88`) over
    the full window `(0, n+1)` gives, for every threshold `j`,
    a gate of degree `< n+1` (hence `≤ n = Dfun89 n ε`) reading
    `thrBit j` on every `x`, shared across all `j` with `Rr = 1`.
  * THE ONE-STEP FIELD (NAMED, not discharged, `OneStep89`):
    `Mint72.OneStep72 Dfun89` — from a correct family at `n/10`
    (error `ε/4`) a correct family at `n` (error `ε`) of degree
    `≤ Dfun89 n ε`.  This is the AW15 §3 correctness
    calculation; everything around it is discharged below.
  * THREADING (DISCHARGED, modulo `OneStep89`): `construction89`
    packages the pieces into Mint72's
    `SharpProbabilisticConstruction72`; hence the recursive
    construction, the sharp AW15 `O(√(m ln 1/ε))` bound, the
    gamma conversion, Mint42's whole-cube assembly, Mint27's
    Tilde engine, and Mint32's corrected CAPP (via both the
    Mint57-core and the Mint54 chains).
  * PER-STEP APPLICATION (DISCHARGED, `perStepApplication89`):
    the NEAR selector (`Mint46.eval_nearGate`-via-Mint78
    `selector_window78`) composed with Mint88's unrestricted
    interpolator gate gives degree `≤ 2D + r` and reads the
    interpolator value exactly — the application lemma the
    one-step clause will use.
  * DEGREE/ERROR THREADING (DISCHARGED): the degree closed
    form (`degreeThread89`) and the geometric error tail
    (`errorThread89`, `oneStepError89`, Mint46/Mint73 by
    application).
  * THE `10 ∣ n` REMOVAL (DISCHARGED, integrated):
    `sampling89` (`sampling57_all_n`: sampling concentration at
    `s = ⌈n/10⌉` for every `n ≥ 10`) and
    `samplingConcentration_dvd89` (its recovery of Mint46's
    statement exactly at `10 ∣ n`).

  Verdict: PARTIAL with the single named sub-field `OneStep89`
  (the Mint72 one-step composition at the explicit `Dfun89`).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint88
import FrontierB3bMint57
import FrontierB3bMint72
import FrontierB3bMint73
import FrontierB3bMint54
import FrontierB3bMint46

namespace FrontierB3bMint

open Filter Classical

namespace Mint89

/-! ## The explicit degree sequence -/

/-- The degree sequence of the AW15 recursion, constructed
explicitly: `3·Dfun89 (n/10) (ε/4) + ⌈√(n·(ln(1/ε)+30))⌉` at
`n ≥ 10`, and `n` below.  (Well-founded recursion on `n`.) -/
noncomputable def Dfun89 (n : Nat) (ε : ℝ) : Nat :=
  if 10 ≤ n then
    3 * Dfun89 (n / 10) (ε / 4) +
      Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
  else n
  termination_by n
  decreasing_by omega

/-- DISCHARGED: the defining equation of `Dfun89`. -/
theorem Dfun89_eq (n : Nat) (ε : ℝ) :
    Dfun89 n ε = (if 10 ≤ n then
      3 * Dfun89 (n / 10) (ε / 4) +
        Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
      else n) := by
  rw [Dfun89]

/-- DISCHARGED: `Dfun89` at `n ≥ 10`. -/
theorem Dfun89_eq_ge (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Dfun89 n ε = 3 * Dfun89 (n / 10) (ε / 4) +
      Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) := by
  rw [Dfun89_eq n ε]
  split_ifs
  rfl

/-- DISCHARGED: `Dfun89` below `10` is `n`. -/
theorem Dfun89_eq_lt (n : Nat) (ε : ℝ) (hn : n < 10) :
    Dfun89 n ε = n := by
  rw [Dfun89_eq n ε]
  split_ifs with h
  · omega
  · rfl

/-- The AW15 recurrence for `Dfun89` (with `C = 2`): DISCHARGED
by the defining equation; the ceiling is absorbed since
`√(n·(L+30)) ≥ 1` for `n ≥ 10`. -/
theorem hrec89 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun89 n ε : ℝ) ≤ 3 * (Dfun89 (n / 10) (ε / 4) : ℝ) +
      2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  have hL : (0 : ℝ) ≤ Real.log (1 / ε) := Real.log_nonneg (by
    rw [one_le_div hε0]
    linarith)
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
    have hnu : (1 : ℝ) ≤ (n : ℝ) * (Real.log (1 / ε) + 30) := by
      nlinarith [hL, hnR]
    have h := Real.sqrt_le_sqrt hnu
    rwa [Real.sqrt_one] at h
  have hceil := Nat.ceil_lt_add_one
    (Real.sqrt_nonneg ((n : ℝ) * (Real.log (1 / ε) + 30)))
  rw [Dfun89_eq_ge n ε hn]
  push_cast
  linarith [hceil, hsqrt1]

/-- The AW15 base bound for `Dfun89` (with base constant
`200·2`): DISCHARGED; for `1 ≤ n < 10`,
`√(n·(L+30)) ≥ 5` so `400·5 ≥ n`. -/
theorem hbase89 (n : Nat) (ε : ℝ) (hn : n < 10) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  have hL : (0 : ℝ) ≤ Real.log (1 / ε) := Real.log_nonneg (by
    rw [one_le_div hε0]
    linarith)
  rw [Dfun89_eq_lt n ε hn]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
    have hsqrt5 : (5 : ℝ) ≤ Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
      have h25 : (25 : ℝ) ≤ (n : ℝ) * (Real.log (1 / ε) + 30) := by
        nlinarith [hn1, hL]
      have h := Real.sqrt_le_sqrt h25
      rwa [show Real.sqrt (25 : ℝ) = 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have hnR : (n : ℝ) ≤ 9 := by exact_mod_cast (by omega : n ≤ 9)
    nlinarith [hsqrt5, hnR]

/-- DISCHARGED: the degree closed form for `Dfun89` (Mint57
`degree_closed_form57` by application). -/
theorem degreeClosed89 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint57.degree_closed_form57 Dfun89 2 (by norm_num) hrec89 hbase89 n ε hε0 hε4

/-! ## The base families for `n < 10` (DISCHARGED) -/

/-- DISCHARGED (the base families): for `n < 10`, Mint88's
unrestricted engine over the full window `(0, n+1)` yields an
exact gate of degree `≤ n = Dfun89 n ε` for every threshold
`j`, one shared coin (`Rr = 1`) correct with error `0 ≤ ε`. -/
theorem baseFam89 (n : Nat) (ε : ℝ) (hn : n < 10) (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        (1 : ℝ) - ε ≤
          (((Finset.univ : Finset (Fin Rr)).filter
            (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
            (Rr : ℝ) := by
  have key : ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
        ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x := by
    intro j
    obtain ⟨G, hdeg, hval⟩ :=
      Mint88.interpUnrestricted88 (n := n) (r := n + 1) (k := 0)
        (by omega : 0 < n + 1)
        (fun i : Fin (n + 1) => if j ≤ i.val then 1 else 0)
    refine ⟨G, fun s hs => by have := hdeg s hs; omega, fun x => ?_⟩
    exact hval x ⟨Mint43.weight x, by
      have h := Mint78.weight_le78 x
      omega⟩ (by simp)
  choose G hG using key
  refine ⟨1, by norm_num, fun _ j => G j,
    fun r j => by rw [Dfun89_eq_lt n ε hn]; exact (hG j).1, fun j _ x => ?_⟩
  have hmem : (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)).filter
      (fun r => (G j).eval (oneHotVec x) = Mint43.thrBit j x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hG j).2 x
  have hcard : (1 : ℝ) ≤ (((Finset.univ : Finset (Fin 1)).filter
      (fun r => (G j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hmem⟩
  rw [Nat.cast_one, div_one]
  linarith [hcard, hε0]

/-! ## The one-step field (NAMED — the minimal remaining step) -/

/-- NAMED FIELD `OneStep89` (NOT discharged): Mint72's
`OneStep72` at the explicit degree sequence `Dfun89` — from a
correct shared-randomness family at `n / 10` (error `ε/4`,
degree `≤ Dfun89 (n / 10) (ε / 4)`), a correct family at `n`
(error `ε`, degree `≤ Dfun89 n ε`), for every `n ≥ 10` and
`0 < ε < 1 / 4`.  This is Mint57 core's step clause with the
degree-sequence and base conjuncts removed (both discharged
above); it is the AW15 §3 one-step correctness calculation —
sampling tail (`sampling89`, discharged) + NEAR window
(`perStepApplication89`, discharged) + exact interpolation
(`Mint88.interpUnrestricted88`, discharged) + error geometric
series (`errorThread89`, discharged) threaded pointwise over
the whole cube.  Everything else in the Mint57 core is
discharged; this single step is the whole residual. -/
def OneStep89 : Prop :=
  Mint72.OneStep72 Dfun89

/-! ## Threading: the named field ⇒ the whole chain -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72` (Mint72's decomposition is
`Iff.rfl`; the recurrence/base/base-family conjuncts are
`hrec89`/`hbase89`/`baseFam89` above). -/
theorem construction89 (hstep : OneStep89) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint72.construction72_iff_parts.mpr
    ⟨Dfun89, 2, (by norm_num), hrec89, hbase89, baseFam89, hstep⟩

/-- DISCHARGED (Mint57-core route): the named field yields
Mint46's recursive construction. -/
theorem recursive89 (hstep : OneStep89) :
    Mint46.AW15_RecursiveConstruction :=
  Mint72.recursive72_of_construction (construction89 hstep)

/-- DISCHARGED: the named field yields the sharp AW15
`O(√(m ln 1/ε))` bound (Mint57-core route). -/
theorem sharp89 (hstep : OneStep89) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint73.sharp73_of_construction (construction89 hstep)

/-- DISCHARGED: whole-cube assembly from the named field
(Mint54 chain). -/
theorem assemblyVia54_89 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep89) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint54.assemblyOfRecursive54 hγ (recursive89 hstep)

/-- DISCHARGED: Mint27 Tilde engine from the named field
(Mint54 chain). -/
theorem tildeVia54_89 {γ : ℝ} (hγ : 0 < γ) (hstep : OneStep89) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint54.tildeOfRecursive54 hγ (recursive89 hstep)

/-- DISCHARGED (concluding binding): Mint32 corrected CAPP
from the named field (Mint54 chain). -/
theorem synthesisVia54_89 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (hstep : OneStep89) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfRecursive54 hε0 hε1 hγ0 hγ W0 (recursive89 hstep)

/-- DISCHARGED (Mint57-core route): the named field yields
Mint57's threading core, then the sharp bound. -/
theorem sharpVia57_89 (hstep : OneStep89) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint57.sharp_of_core57 (construction89 hstep)

/-! ## The per-step application lemma (DISCHARGED) -/

/-- DISCHARGED (per-step application): the NEAR selector
composed with an exact interpolator gate has degree
`≤ 2D + r` and, on the selector-band inputs `A = 0`, `B = 1`,
reads the interpolator value exactly (Mint57
`nearCompDegree57` + Mint78 `selector_window78`).  Fed with
Mint88's unrestricted interpolator (`interpUnrestricted88`),
this is the panel the one-step construction uses. -/
theorem perStepApplication89 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r)
    (v : ι → ZMod 2) {t : ZMod 2}
    (hAeval : A.eval v = 0) (hBeval : B.eval v = 1) (hGeval : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval v = t :=
  ⟨Mint57.nearCompDegree57 hA hB hG,
   Mint78.selector_window78 hAeval hBeval hGeval⟩

/-- DISCHARGED (per-step application, interpolated form): with
`(A, B)` as selector band and Mint88's window interpolator,
the composed gate reads `thrBit` on the window with degree
`≤ 2D + r`. -/
theorem perStepInterpolated89 {n r k j D : Nat}
    (_hr : 0 < r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.DegreeBound D) (hB : B.DegreeBound D)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k r)
    (hAeval : A.eval (oneHotVec x) = 0) (hBeval : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hGeval⟩ :=
    Mint88.interpUnrestricted88 (n := n) (r := r) (k := k) _hr (fun _ => Mint43.thrBit j x)
  obtain ⟨i, hi⟩ := hpos
  have hGdeg : G.DegreeBound r := fun s hs => by have := hdeg s hs; omega
  refine ⟨G, Mint57.nearCompDegree57 hA hB hGdeg, ?_⟩
  exact Mint78.selector_window78 hAeval hBeval (hGeval x i hi)

/-! ## Degree/error budget threading (DISCHARGED) -/

/-- DISCHARGED (degree threading): `Dfun89`'s closed-form
degree budget (Mint57 `degree_closed_form57` by application,
via `degreeClosed89`). -/
theorem degreeThread89 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  degreeClosed89 n ε hε0 hε4

/-- DISCHARGED (error threading): the AW15 geometric error
tail at `δ = ε/2` over any number of layers is `< ε`
(Mint46 `symmetric_tail_absorb` by application). -/
theorem errorThread89 (ε : ℝ) (hε0 : 0 < ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * (ε / 2)) < ε :=
  Mint46.symmetric_tail_absorb hε0 (le_of_lt (by linarith : (0:ℝ) < ε / 2))
    (le_of_eq (by ring : 2 * (ε / 2) = ε)) k

/-- DISCHARGED (one-step error arithmetic): `ε/4 + ε/4 ≤ ε`
and `ε/2 < ε` (Mint73 `oneStep_error73` by application). -/
theorem oneStepError89 (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 4 + ε / 4 ≤ ε ∧ ε / 2 < ε :=
  Mint73.oneStep_error73 hε0 hε4

/-! ## The `10 ∣ n` removal (DISCHARGED, integrated) -/

/-- DISCHARGED (the `10 ∣ n` removal, Mint57 by application):
sampling concentration at `s = ⌈n/10⌉` for every `n ≥ 10`,
with no divisibility hypothesis. -/
theorem sampling89 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint57.sampling57_all_n n hn x ε hε0 hε4

/-- DISCHARGED (integration): at `10 ∣ n`, the rounded
sampling is exactly Mint46's sampling statement — Mint46's
`AW15_SamplingConcentration` pointwise at divisible `n`, recovered
from `sampling57_all_n` (Mint57 `sampling57_recovers_dvd` by
application). -/
theorem samplingConcentration_dvd89 (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint57.sampling57_recovers_dvd n hn hdvd x ε hε0 hε4

/-- Verdict record for Mint89 (content-carrying): the explicit
degree sequence (`Dfun89` with recurrence, base bound and
closed form), the exact base families, and the `10 ∣ n`
removal hold unconditionally; the whole chain (recursive →
sharp → whole-cube assembly / Tilde / corrected CAPP) follows
from the single named one-step field `OneStep89`. -/
theorem mint89_verdict {γ : ℝ} (hγ : 0 < γ) :
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun89 n ε : ℝ) ≤ 3 * (Dfun89 (n / 10) (ε / 4) : ℝ) +
        2 * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun89 n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ)) ∧
    (OneStep89 → Mint46.AW15_RecursiveConstruction) ∧
    (OneStep89 → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) :=
  ⟨hrec89, hbase89, degreeClosed89, baseFam89,
   recursive89, fun h => assemblyVia54_89 hγ h,
   fun n hn x ε h0 h4 => sampling89 n hn x ε h0 h4⟩

#print axioms hrec89
#print axioms hbase89
#print axioms degreeClosed89
#print axioms baseFam89
#print axioms construction89
#print axioms recursive89
#print axioms assemblyVia54_89
#print axioms perStepApplication89
#print axioms perStepInterpolated89
#print axioms errorThread89
#print axioms sampling89
#print axioms samplingConcentration_dvd89
#print axioms mint89_verdict

end Mint89

end FrontierB3bMint
