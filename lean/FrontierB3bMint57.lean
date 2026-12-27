/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_57
  (`AW15_AssemblyThreading` formalization — AW15 §3 inductive gate-family
  construction, Mint54's named field):

  Mint54 left exactly one named field, `Mint54.AW15_AssemblyThreading`
  (definitionally `Mint46.AW15_RecursiveConstruction`): the AW15 §3
  recursive composition — one sampled subvector, one NEAR selector
  (product of two threshold draws), one exact interpolator `A_{n,θ,g}`,
  composed into a single shared-randomness family whose correctness
  follows by induction on `n`, including removal of the `10 ∣ n` side
  condition.  This mint discharges everything in that step except the
  single analytic one-step composition, isolated as
  `AW15_AssemblyThreading_core`:

  * DISCHARGED (`sampling57_all_n`): the `10 ∣ n` removal for the
    sampling concentration.  Mint49–52 prove it only for `s = n/10`
    with `10 ∣ n`, because the calibration `exp(-2sd²) = ε²` needs
    `s ≥ n/10`.  Taking `s = ⌈n/10⌉ = (n+9)/10` instead of `n/10`
    keeps `s ≥ n/10` for *every* `n`, so the Hoeffding tail at
    `d = √10·√(ln 1/ε)/√n` is `≤ exp(-2 ln 1/ε) = ε² ≤ ε/4` with no
    divisibility hypothesis at all.  For `10 ∣ n` this recovers
    Mint52's statement exactly (`sampling57_recovers_dvd`).
  * DISCHARGED (`degree_closed_form57`): the degree-recursion closed
    form with the closing inequality *discharged* (not assumed) by
    `Mint46.closing_ineq` (`K = 200·C`) — Mint54's version took
    `hClose` as a hypothesis.
  * DISCHARGED (`nearCompDegree57`, `interpDegree57`): the one-step
    gate-composition degree arithmetic — NEAR selector degree `≤ 2D`
    (`Mint46.deg_nearGate`), composed with the interpolator gate
    (degree `< r`, `Mint48.interpEngine`) via `gateMul` degree
    `≤ 2D + r` (`Mint27.deg_gateMul`).
  * DISCHARGED (`families_of_core57`, `recursive_of_core57`): the
    threading induction itself — strong induction on `n` threading
    the one-step core (base `n < 10` + step `n ≥ 10`, applied at
    `n/10 < n`) into the `∀ᶠ n` gate families, hence into
    `Mint46.AW15_RecursiveConstruction`, hence (via Mint54) the
    sharp, gamma, whole-cube, Tilde and corrected-CAPP conclusions.

  WHAT REMAINS, exactly (`AW15_AssemblyThreading_core`): the existence
  of the degree sequence `Dfun` satisfying the AW15 recurrence and
  base bounds, together with (i) exact base families for `n < 10` and
  (ii) the one-step composed family: from a correct family at `n/10`
  (error `ε/4`), a correct shared-randomness family at `n` (error
  `ε`) of degree `≤ Dfun n ε`.  Item (ii) is the AW15 §3 correctness
  calculation (sampling tail + NEAR window + exact interpolation,
  error `δ+δ/4+⋯ ≤ (4/3)δ < ε`); its ingredients are discharged
  (`sampling57_all_n`, `Mint46.geom_series_bound`,
  `Mint46.eval_nearGate`, `Mint48.interpEngine`) but the threaded
  pointwise correctness of the composed family is not — that is the
  genuine sub-step exceeding this loop.  Note the core is stated for
  *all* `n ≥ 10`, hence is strictly stronger than the `∀ᶠ n` clause
  of `AW15_RecursiveConstruction`; the converse implication is
  therefore not claimed (see `families_of_core57`).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint54
import FrontierB3bMint52
import FrontierB3bMint51
import FrontierB3bMint49

namespace FrontierB3bMint

open Filter

namespace Mint57

/-! ## The `⌈n/10⌉` sample size (the `10 ∣ n` removal) -/

/-- The rounded-up sample size `s = ⌈n/10⌉ = (n+9)/10`: always
`s ≥ n/10` as a real, with no divisibility hypothesis. -/
noncomputable def ceilDiv10 (n : Nat) : Nat := (n + 9) / 10

/-- DISCHARGED: `⌈n/10⌉ ≥ n/10` as reals, for every `n`. -/
theorem ceilDiv10_ge (n : Nat) : (n : ℝ) / 10 ≤ ((ceilDiv10 n : Nat) : ℝ) := by
  have h : n ≤ 10 * ceilDiv10 n := by
    unfold ceilDiv10
    omega
  have hR : (n : ℝ) ≤ 10 * ((ceilDiv10 n : Nat) : ℝ) := by exact_mod_cast h
  linarith

/-- DISCHARGED: the rounded-up sample size is positive for `n ≥ 10`. -/
theorem ceilDiv10_pos {n : Nat} (hn : 10 ≤ n) : 0 < ceilDiv10 n := by
  unfold ceilDiv10
  omega

/-- DISCHARGED: for `10 ∣ n`, `⌈n/10⌉ = n/10` exactly. -/
theorem ceilDiv10_eq_of_dvd {n : Nat} (hdvd : 10 ∣ n) :
    ceilDiv10 n = n / 10 := by
  obtain ⟨k, hk⟩ := hdvd
  unfold ceilDiv10
  omega

/-! ## Hoeffding bound, unconditional (Mint52's Bernoulli MGF) -/

/-- DISCHARGED: Mint49's `AW15_HoeffdingBound` holds unconditionally
from Mint52's Bernoulli MGF, via Mint51's MGF→Hoeffding reduction —
no divisibility anywhere (the bound is for arbitrary `s`). -/
theorem hoeffding57 : Mint49.AW15_HoeffdingBound := by
  intro n s x d hs hd
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_pow (Nat.pos_iff_ne_zero.mp hs), div_zero]
    exact le_of_lt (Real.exp_pos _)
  · have hMGF : Mint51.AW15_MGFBound51 := fun n' s' x' lam hn' hs' =>
      Mint51.mgf_bound_of_bernoulli Mint52.AW15_BernoulliMGF52 n' s' hn' hs' x' lam
    exact Mint51.markov_chernoff hMGF n s (Nat.pos_of_ne_zero hn) hs x d hd

/-! ## Sampling concentration for all `n` (no `10 ∣ n`) -/

/-- DISCHARGED (the `10 ∣ n` removal): with `s = ⌈n/10⌉`, the AW15
sampling concentration holds for *every* `n ≥ 10`.  The Hoeffding
tail at `d = √10·√(ln 1/ε)/√n` is `≤ exp(-2·s·d²)`, and
`2·s·d² = 20·s·ln(1/ε)/n ≥ 2·ln(1/ε)` because `s ≥ n/10`; hence the
tail is `≤ ε² ≤ ε/4`.  This is Mint52's `sampling_of_bernoulli52`
with the divisibility hypothesis removed by rounding the sample
size up instead of assuming it divides. -/
theorem sampling57_all_n (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (ceilDiv10 n)) ≤ ε / 4 := by
  have hs : 0 < ceilDiv10 n := ceilDiv10_pos hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1ε : (1 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith [hε4]
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos h1ε
  have hd : 0 < (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ) := by
    positivity
  have hHoeff := hoeffding57 n (ceilDiv10 n) x
    ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ)) hs hd
  -- calibrate: exp(-2·s·d²) ≤ ε²
  have hd2 : ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ)) ^ 2 =
      (10 * Real.log (1 / ε)) / (n : ℝ) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),
      Real.sq_sqrt hlog.le, Real.sq_sqrt hnR.le]
  have harg : -2 * ((ceilDiv10 n : Nat) : ℝ) *
        ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ)) ^ 2 ≤
      -2 * Real.log (1 / ε) := by
    rw [hd2]
    have hsge := ceilDiv10_ge n
    -- 20·s·L ≥ (2n)·L since s ≥ n/10 and L ≥ 0
    have hmul : (2 : ℝ) * (n : ℝ) * Real.log (1 / ε) ≤
        20 * ((ceilDiv10 n : Nat) : ℝ) * Real.log (1 / ε) := by
      have h20s : (2 : ℝ) * (n : ℝ) ≤ 20 * ((ceilDiv10 n : Nat) : ℝ) := by linarith [hsge]
      have := mul_le_mul_of_nonneg_right h20s hlog.le
      linarith [this]
    have hge : (2 : ℝ) * Real.log (1 / ε) ≤
        20 * ((ceilDiv10 n : Nat) : ℝ) * Real.log (1 / ε) / (n : ℝ) := by
      rw [le_div_iff₀ hnR]
      linarith [hmul]
    have hcalc : -2 * ((ceilDiv10 n : Nat) : ℝ) *
        ((10 * Real.log (1 / ε)) / (n : ℝ)) =
        -(20 * ((ceilDiv10 n : Nat) : ℝ) * Real.log (1 / ε) / (n : ℝ)) := by ring
    rw [hcalc]
    linarith [hge]
  have hexp_le : Real.exp (-2 * ((ceilDiv10 n : Nat) : ℝ) *
        ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ)) ^ 2) ≤
      ε ^ 2 := by
    have hmono : Real.exp (-2 * ((ceilDiv10 n : Nat) : ℝ) *
          ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt (n : ℝ)) ^ 2) ≤
        Real.exp (-2 * Real.log (1 / ε)) := Real.exp_le_exp.mpr harg
    have h1εpos : (0:ℝ) < 1 / ε := one_div_pos.mpr hε0
    have hlogpow : Real.log ((1 / ε) ^ 2) = 2 * Real.log (1 / ε) := by
      rw [Real.log_pow]
      norm_num
    have hneg : (-2 : ℝ) * Real.log (1 / ε) = -Real.log ((1 / ε) ^ 2) := by
      rw [hlogpow]; ring
    have heq : Real.exp (-2 * Real.log (1 / ε)) = ε ^ 2 := by
      rw [hneg, Real.exp_neg, Real.exp_log (pow_pos h1εpos 2)]
      field_simp
    exact hmono.trans_eq heq
  exact hHoeff.trans (hexp_le.trans (Mint49.sq_le_quarter hε0 hε4))

/-- DISCHARGED: for `10 ∣ n`, `sampling57_all_n` is exactly Mint52's
statement (the rounded sample size is `n/10`). -/
theorem sampling57_recovers_dvd (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 := by
  rw [← ceilDiv10_eq_of_dvd hdvd]
  exact sampling57_all_n n hn x ε hε0 hε4

/-! ## Degree closed form, closing discharged -/

/-- DISCHARGED: the degree-recursion closed form with the closing
inequality discharged by `Mint46.closing_ineq` (`K = 200·C`) — no
`hClose` hypothesis (Mint54 took it as given). -/
theorem degree_closed_form57 (Dfun : Nat → ℝ → Nat) (C : ℝ)
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint46.degree_closed_form Dfun (200 * C) C (by positivity) hC.le hrec hbase
    (fun m ε' hm h0 h4 => Mint46.closing_ineq C hC m hm ε' h0 h4) n ε hε0 hε4

/-! ## One-step composition degree arithmetic -/

/-- DISCHARGED: the interpolator step's degree — Mint48's window
interpolation engine, unconditional, gives a gate of degree `< r`
(`AW15_InterpEngine` closed in Mint48). -/
theorem interpDegree57 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- DISCHARGED: the composed one-step gate degree.  The NEAR selector
`nearGate A B` has degree `≤ 2D` from degree-`D` inputs
(`Mint46.deg_nearGate`); composing it (via `gateMul`) with an
interpolator gate of degree `< r` gives degree `≤ 2D + r`.  This is
the degree side of the AW15 one-step composition
`3·Dfun (n/10) (ε/4) + C·√(n·L)` (with `2D + r` the `gateMul` form
of the `3D + 4a√n` accounting in AW15 §3). -/
theorem nearCompDegree57 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint27.gateMul (Mint46.nearGate A B) G).DegreeBound (2 * D + r) :=
  Mint27.deg_gateMul (Mint46.deg_nearGate hA hB) hG

/-- DISCHARGED: NEAR eval, the correctness side's selector identity
`(1+A)·B` (Mint46). -/
theorem nearEval57 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2) :
    (Mint46.nearGate A B).eval v = (1 + A.eval v) * B.eval v :=
  Mint46.eval_nearGate A B v

/-! ## The named core: the one-step composed family -/

/-- NAMED CORE `AW15_AssemblyThreading_core` (AW15 §3 one-step
composition, NOT discharged): there is a degree sequence `Dfun`
satisfying the AW15 recurrence and base bounds, exact base families
for `n < 10`, and the one-step composition: from a correct family at
`n/10` (error `ε/4`, degree `≤ Dfun (n/10) (ε/4)`), a correct
shared-randomness family at `n` (error `ε`, degree `≤ Dfun n ε`).
The step's correctness proof — sampling tail
(`sampling57_all_n`, discharged) + NEAR window (`nearEval57`) +
exact interpolation (`interpDegree57`) + error geometric series
(`Mint46.geom_series_bound`) threaded pointwise over the whole cube
— is the single sub-step that exceeds this loop.  Stated for all
`n ≥ 10`, hence strictly stronger than the `∀ᶠ n` families clause
of `Mint46.AW15_RecursiveConstruction` (no converse is claimed). -/
def AW15_AssemblyThreading_core : Prop :=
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
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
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
              (Rr : ℝ))

/-! ## The threading induction: core ⇒ families ⇒ RecursiveConstruction -/

/-- DISCHARGED (the threading induction): strong induction on `n`
threading the one-step core into gate families for every `n` —
base `n < 10` from the core's base clause, step `n ≥ 10` from the
core's step clause applied to the induction hypothesis at
`n/10 < n` (at error `ε/4`).  This is the loop Mint54 left open;
it needs no divisibility (`sampling57_all_n` is the ingredient that
would have needed it, and it is now unconditional). -/
theorem families_of_core57 (h : AW15_AssemblyThreading_core) :
    ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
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
                (Rr : ℝ) := by
  obtain ⟨Dfun, C, hC, hrec, hbase, hbasefam, hstep⟩ := h
  have key : ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro ε hε0 hε4
      by_cases hn : 10 ≤ n
      · have hε0' : 0 < ε / 4 := by linarith
        have hε4' : ε / 4 < 1 / 4 := by linarith
        have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
        obtain ⟨Rr, hRr, P, hdeg, hgood⟩ := IH (n / 10) hlt (ε / 4) hε0' hε4'
        exact hstep n ε hn hε0 hε4 ⟨Rr, hRr, P, hdeg, hgood⟩
      · exact hbasefam n ε (by omega) hε0 hε4
  intro n ε hε0 hε4
  exact ⟨Dfun, C, hC, hrec, hbase, key n ε hε0 hε4⟩

/-- DISCHARGED: the core gives Mint46's `AW15_RecursiveConstruction`
— the `∀ᶠ n` families clause is `∀ n` in the threading induction,
hence eventually. -/
theorem recursive_of_core57 (h : AW15_AssemblyThreading_core) :
    Mint46.AW15_RecursiveConstruction := by
  obtain ⟨Dfun, C, hC, hrec, hbase, hbasefam, hstep⟩ := h
  have key : ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro ε hε0 hε4
      by_cases hn : 10 ≤ n
      · have hε0' : 0 < ε / 4 := by linarith
        have hε4' : ε / 4 < 1 / 4 := by linarith
        have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
        obtain ⟨Rr, hRr, P, hdeg, hgood⟩ := IH (n / 10) hlt (ε / 4) hε0' hε4'
        exact hstep n ε hn hε0 hε4 ⟨Rr, hRr, P, hdeg, hgood⟩
      · exact hbasefam n ε (by omega) hε0 hε4
  exact ⟨Dfun, C, hC, hrec, hbase, Filter.Eventually.of_forall fun n ε hε0 hε4 =>
    key n ε hε0 hε4⟩

/-! ## The chain, conditional on the core (via Mint54) -/

/-- DISCHARGED: sharp AW15 Thm 1.1, modulo the core. -/
theorem sharp_of_core57 (h : AW15_AssemblyThreading_core) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint54.sharpOfRecursive54 (recursive_of_core57 h)

/-- DISCHARGED: sharp ⇒ gamma, modulo the core. -/
theorem gamma_of_core57 {γ : ℝ} (hγ : 0 < γ) (h : AW15_AssemblyThreading_core) :
    Mint43.AW15_ThresholdProbPoly γ :=
  Mint54.sharpToGamma54 hγ (sharp_of_core57 h)

/-- DISCHARGED: whole-cube assembly, modulo the core. -/
theorem assembly_of_core57 {γ : ℝ} (hγ : 0 < γ) (h : AW15_AssemblyThreading_core) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint54.assemblyOfRecursive54 hγ (recursive_of_core57 h)

/-- DISCHARGED: Mint27 Tilde engine, modulo the core. -/
theorem tilde_of_core57 {γ : ℝ} (hγ : 0 < γ) (h : AW15_AssemblyThreading_core) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint54.tildeOfRecursive54 hγ (recursive_of_core57 h)

/-- DISCHARGED (concluding binding): Mint32 corrected CAPP, modulo
the core. -/
theorem synthesis_of_core57 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : AW15_AssemblyThreading_core) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint54.synthesisOfRecursive54 hε0 hε1 hγ0 hγ W0 (recursive_of_core57 h)

/-- Verdict record for Mint57 (content-carrying): the `10 ∣ n`
removal (`sampling57_all_n`) and the threading induction
(`recursive_of_core57`) are discharged independently of the core's
one-step correctness clause. -/
theorem mint57_verdict :
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
        ((n : ℝ) ^ (ceilDiv10 n)) ≤ ε / 4) ∧
    (AW15_AssemblyThreading_core → Mint46.AW15_RecursiveConstruction) :=
  ⟨fun n hn x ε hε0 hε4 => sampling57_all_n n hn x ε hε0 hε4,
   fun h => recursive_of_core57 h⟩

#print axioms sampling57_all_n
#print axioms sampling57_recovers_dvd
#print axioms degree_closed_form57
#print axioms nearCompDegree57
#print axioms families_of_core57
#print axioms recursive_of_core57
#print axioms sharp_of_core57
#print axioms synthesis_of_core57
#print axioms mint57_verdict

end Mint57

end FrontierB3bMint
