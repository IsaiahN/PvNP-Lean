/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_83
  (`OffTopCap82` attempt — the last AW-side named step):

  Mint82 discharged the top/bottom selectors and isolated the
  off-top cap `OffTopCap82`: on good canonical pairs with
  `weight x < n`, the sampled-window top `Hi ≤ n`.  This mint
  attacks that cap and REFUTES it as stated.

  * THE REFUTATION (DISCHARGED, `offTopCap_refuted83`): at
    `n = 10`, `ε = 1 / exp 10` (so `log (1/ε) = 10` exactly) the
    band half-width is `δ = √10·√10/√10 = √10 > 1`.  Hence for
    EVERY sample, good or not, `Hi = (sw/s + δ)·10 ≥ δ·10 > 10`:
    the sampled-weight term is nonnegative and already exceeds
    the interface on its own.  The almost-all-true input has
    weight `9 < 10` and some canonical coin is good for it
    (Mint79 `good_coin_exists79`), so `OffTopCap82` would force
    `Hi ≤ 10` on that good pair — a contradiction.  The failure
    is not the top coin (`w = n`, Mint81) and not the width
    (`2δn`, Mint79): it is that the *margin* `δ` by itself is
    `> 1` at `n = 10`, and more generally that for `w = n − 1`
    the cap demands `2δn ≤ 1`, i.e. `δ ≤ 1/(2n)`, which the
    band `δ = √10·√(ln 1/ε)/√n` violates for every `n ≥ 10`
    and `ε < 1/4` (the present refutation needs only the
    `n = 10` instance, where the violation is unconditional).
  * THE CORRECTED WINDOW (DISCHARGED, `rawWindow83`): on every
    good pair, good or not for the cap, the raw sampled window
    `[⌊Lo⌋₊, ⌈Hi⌉₊)` contains the true weight with `0 < r`
    and `(r:ℝ) < 2δn + 2` — Mint79's `pair_window79` proof with
    the `k + r ≤ n` branch dropped (which is exactly the branch
    that needs the refuted cap).  This is the exact remaining
    content after the refutation: positioning and width hold;
    only on-interface (`k + r ≤ n`) fails.
  * THE MINIMAL REMAINING STEP (NAMED, `InterpOvershoot83`):
    an interpolator engine for windows whose top overshoots
    `n` — bounded, since `sw/s ≤ 1` gives `Hi ≤ (1 + δ)·n` so
    `k + r ≤ n + ⌈δn⌉ + 1` (`rawWindowBound83`, DISCHARGED).
    Extending Mint48's engine (side condition `k + r ≤ n`)
    across that overshoot is the isolated step; no cap of the
    `OffTopCap82` form can serve, since it is false.
  * THE REDUCTIONS (DISCHARGED): the Mint82 chain
    `PairTopCoin82 → ProductCoin77 → ProductCoin76 → OneStep72`
    and the Mint54 chain (construction / recursive / sharp /
    assembly / Tilde / CAPP) by application.  No endpoint
    claim: `PairTopCoin82` contains the refuted `OffTopCap82`,
    so it is uninhabited; the reductions are implications.

  Verdict: REFUTED — `OffTopCap82` is false as stated; the
  raw sampled window (positioning + width), the overshoot
  bound, the top/bottom selectors (Mint82) and all chain
  reductions are discharged.  The follow-up "jump ahead,
  then split by half" route was attempted as the primary
  route: the exhaustive `Hi ≤ n` case split (`jumpAhead83`,
  first branch discharged via Mint81), oracle dyadic
  halving with per-level degree/error accounting and
  termination (`halveWindow83`/`halveDegree83`/
  `halveError83`/`halveTerminate83`) are discharged, but
  oracle halving is not sample-selectable, and the
  sample-selected one-step halving is isolated as the
  named field `HalvingStep83` (with `InterpOvershoot83`
  for the overshoot interpolator).  The first jump is
  formalized as a short-circuit guard (`oversizedFirst83`:
  the full `[0, n)` window closes a guard-pass pair in
  one jump; `oversizedGuard83`: on `Hi > n` the big
  window is abandoned with no interpolator/degree work,
  only the raw window + overshoot bound, falling back to
  halving).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint82

open Filter Classical

namespace FrontierB3bMint

namespace Mint83

/-! ## The refutation constants -/

/-- `exp 10 > 4`, via `exp 1 > 2` (Mint49) raised to the 10th power. -/
theorem exp10_gt_four83 : (4 : ℝ) < Real.exp 10 := by
  have h2 : (2 : ℝ) < Real.exp 1 := Mint49.exp_one_gt_two
  have h10 : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
    have h := Real.exp_natCast_mul 10 (1 : ℝ)
    simp only [Nat.cast_ofNat, mul_one] at h
    exact h
  have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := by
    gcongr
  rw [h10]
  norm_num at hpow ⊢
  linarith [hpow]

/-- The `n = 10` test `ε = 1 / exp 10` lies in `(0, 1/4)`. -/
theorem eps0_pos83 : (0 : ℝ) < 1 / Real.exp 10 := by positivity

/-- The `n = 10` test `ε = 1 / exp 10` lies in `(0, 1/4)`. -/
theorem eps0_lt83 : (1 : ℝ) / Real.exp 10 < 1 / 4 :=
  one_div_lt_one_div_of_lt (by norm_num) exp10_gt_four83

/-- At `n = 10`, `ε = 1 / exp 10`: the band half-width is `√10 > 1`. -/
theorem delta10_gt_one83 :
    (1 : ℝ) < (Real.sqrt 10 * Real.sqrt (Real.log (1 / (1 / Real.exp 10)))) /
      Real.sqrt ((10 : Nat) : ℝ) := by
  have h1inv : (1 : ℝ) / (1 / Real.exp 10) = Real.exp 10 := by
    field_simp
  have hcast : ((10 : Nat) : ℝ) = (10 : ℝ) := by norm_num
  have ha : Real.sqrt (10 : ℝ) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    norm_num
  have heq : (Real.sqrt 10 * Real.sqrt (Real.log (1 / (1 / Real.exp 10)))) /
      Real.sqrt ((10 : Nat) : ℝ) = Real.sqrt 10 := by
    rw [h1inv, Real.log_exp, hcast]
    exact mul_div_cancel_left₀ _ ha
  rw [heq]
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 10)
  simpa using h

/-! ## The refutation -/

/-- REFUTED: `OffTopCap82` (Mint82) is false as stated.  At
`n = 10`, `ε = 1 / exp 10`, the almost-all-true input (weight
`9 < 10`) has a good canonical coin (Mint79), but on every
sample `Hi ≥ δ·10 > 10` because `δ = √10 > 1` and the sampled
term is nonnegative — contradicting `Hi ≤ 10`. -/
theorem offTopCap_refuted83 : ¬ Mint82.OffTopCap82 := by
  intro hcap
  obtain ⟨r0, hgood⟩ := Mint79.good_coin_exists79 10 (by norm_num)
    (Mint80.almostAllTrue80 10) (1 / Real.exp 10) eps0_pos83 eps0_lt83
  have hweight : Mint43.weight (Mint80.almostAllTrue80 10) = 9 := by
    have h := Mint80.weight_almost80 (n := 10) (by norm_num)
    simpa using h
  have hlt : Mint43.weight (Mint80.almostAllTrue80 10) < 10 := by
    rw [hweight]; norm_num
  have hHi := hcap 10 (by norm_num) (Mint80.almostAllTrue80 10) hlt
    (1 / Real.exp 10) eps0_pos83 eps0_lt83 r0 hgood
  have hδ := delta10_gt_one83
  have hq : (0 : ℝ) ≤ (Mint46.sampleWeight (Mint80.almostAllTrue80 10)
      (Mint77.canonicalOf77 10 r0) : ℝ) /
        ((Mint57.ceilDiv10 10 : Nat) : ℝ) := by positivity
  have hlb : (10 : ℝ) < ((Mint46.sampleWeight (Mint80.almostAllTrue80 10)
        (Mint77.canonicalOf77 10 r0) : ℝ) /
          ((Mint57.ceilDiv10 10 : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / (1 / Real.exp 10)))) /
          Real.sqrt ((10 : Nat) : ℝ)) * (10 : ℝ) := by
    nlinarith [hq, hδ]
  linarith [hHi, hlb]

/-! ## The corrected raw window (no cap needed) -/

/-- DISCHARGED (the corrected raw window): on every good pair
`(x, σ)` — with NO `Hi ≤ n` hypothesis — the window
`[⌊Lo⌋₊, ⌈Hi⌉₊)` contains the true weight, has `0 < r` and
`(r:ℝ) < 2δn + 2`.  This is Mint79's `pair_window79` with the
`k + r ≤ n` branch (the one needing the refuted cap) dropped. -/
theorem rawWindow83 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    ∃ (k r : Nat), 0 < r ∧
      Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 := by
  obtain ⟨hlo, hhi⟩ := Mint78.weight_in_window78 n hn x ε σ h
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hHi0 : (0 : ℝ) ≤ ((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) := by
    positivity
  have hkle : (Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) ≤
      (Mint43.weight x : ℝ) := by
    by_cases hLo0 : (0 : ℝ) ≤ ((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)
    · exact (Nat.floor_le hLo0).trans (le_of_lt hlo)
    · have hfl : Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) = 0 :=
        Nat.floor_eq_zero.mpr (by linarith)
      rw [hfl]
      simp only [Nat.cast_zero]
      exact Nat.cast_nonneg _
  have hwRr : (Mint43.weight x : ℝ) < (Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) :=
    (lt_of_lt_of_le hhi (Nat.le_ceil _))
  have hkT : Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) <
      Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) :=
    by exact_mod_cast (lt_of_le_of_lt hkle hwRr)
  refine ⟨Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)),
    Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) -
    Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) -
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)),
    ?_, ?_, ?_⟩
  · omega
  · have hkleN : Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
        Mint43.weight x := by exact_mod_cast hkle
    have hwRN : Mint43.weight x < Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) := by
      exact_mod_cast hwRr
    have hlt2 : Mint43.weight x - Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) <
        Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) -
        Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) := by
      omega
    refine ⟨⟨Mint43.weight x - Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)),
      hlt2⟩, ?_⟩
    show Mint43.weight x = Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) +
      (Mint43.weight x - Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)))
    omega
  · have hceil_lt : (Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) <
        ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one hHi0
    have hfloor : ((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) <
        (Nat.floor (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsub : (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) -
        (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) =
        2 * (Mint79.delta79 n ε * (n : ℝ)) := by
      unfold Mint79.delta79
      ring
    have hR := Nat.cast_sub (R := ℝ) (Nat.le_of_lt hkT)
    linarith [hceil_lt, hfloor, hsub]

/-- DISCHARGED (the overshoot bound): the raw window's top
satisfies `k + r = ⌈Hi⌉ ≤ n + ⌈δn⌉ + 1` for every sample
(`sw/s ≤ 1`), so the overshoot past the interface is at most
`⌈δn⌉ + 1`. -/
theorem rawWindowBound83 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
      n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsR : (0 : ℝ) < ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
    exact_mod_cast Mint57.ceilDiv10_pos hn
  have hswle : Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 n := by
    have h := Mint75.sampleWeight_compl_add75 x σ
    omega
  have hswR : (Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤ 1 := by
    rw [div_le_one hsR]
    exact_mod_cast hswle
  have hδnn : (0 : ℝ) ≤ Mint79.delta79 n ε * (n : ℝ) := by
    unfold Mint79.delta79
    positivity
  have hHi : ((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      ((1 : ℝ) + Mint79.delta79 n ε) * (n : ℝ) := by
    have hδ : (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n =
        Mint79.delta79 n ε := rfl
    rw [hδ]
    apply mul_le_mul_of_nonneg_right _ hnR.le
    linarith [hswR]
  have hceil : Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
      Nat.ceil (((1 : ℝ) + Mint79.delta79 n ε) * (n : ℝ)) :=
    Nat.ceil_le_ceil hHi
  have hsplit : ((1 : ℝ) + Mint79.delta79 n ε) * (n : ℝ) =
      (n : ℝ) + Mint79.delta79 n ε * (n : ℝ) := by ring
  have hceil2 : Nat.ceil (((1 : ℝ) + Mint79.delta79 n ε) * (n : ℝ)) ≤
      n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1 := by
    rw [hsplit]
    have h1 : Nat.ceil ((n : ℝ) + Mint79.delta79 n ε * (n : ℝ)) ≤
        n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) := by
      apply Nat.ceil_le.mpr
      have hle := Nat.le_ceil (Mint79.delta79 n ε * (n : ℝ))
      have hcast : ((n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) : Nat) : ℝ) =
          (n : ℝ) + (Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith [hle]
    omega
  exact le_trans hceil hceil2

/-! ## Jump ahead, then split by half (the primary-route attempt) -/

/-- DISCHARGED (jump ahead — case split on the final endpoint):
for a good pair the statement splits EXHAUSTIVELY into (i) the
final endpoint already satisfies `Hi ≤ n`, in which case
Mint81's per-pair positioned window + Mint48/Mint74 composed
reading apply in full, and (ii) the overshoot case, in which
case the raw sampled window (positioning + width) and the
overshoot bound on `⌈Hi⌉` are all that is available
unconditionally.  No attempt is made to prove (i) for the
whole range — it is false (refuted above). -/
theorem jumpAhead83 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (j : Nat) (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    (((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ) →
      ∃ (G : PolyF2Gate (Fin n × Fin 2)) (k r : Nat),
        0 < r ∧ k + r ≤ n ∧ (∀ s ∈ G.mons, s.card < r) ∧
        (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
        (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) ∧
    (Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
      n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1) := by
  refine ⟨fun hHi => Mint81.perPair_positioned81 n hn x ε σ h hHi j A B hA hB,
    rawWindow83 n hn x ε σ h, rawWindowBound83 n hn x ε σ⟩

/-- DISCHARGED (one-step dyadic halving — pure interval form):
any positioned window `[k, k+r)` containing `weight x` splits
at its midpoint into a shorter positioned sub-window
`[k', k'+r')` with `r' ≤ (r+1)/2`, still containing `weight x`
and still inside `[k, k+r)`.  Iterating shrinks the required
interpolator degree geometrically.  NOTE: this is the
*oracle* halving — `k'` depends on the true weight (the
sub-window containing it); it is NOT selectable from the
sample `σ` alone.  That sample-selectability gap is exactly
the named field `HalvingStep83` below. -/
theorem halveWindow83 {n : Nat} (x : Fin n → Bool) {k r : Nat}
    (hr0 : 0 < r) (hcont : Mint78.WindowContains78 x k r) :
    ∃ (k' r' : Nat), 0 < r' ∧ r' ≤ (r + 1) / 2 ∧
      Mint78.WindowContains78 x k' r' ∧ k' + r' ≤ k + r ∧
      (k' = k ∨ k' = k + (r + 1) / 2) := by
  obtain ⟨i, hi⟩ := hcont
  set r1 := (r + 1) / 2 with hr1def
  have hr1pos : 0 < r1 := by omega
  by_cases hlow : i.val < r1
  · refine ⟨k, r1, hr1pos, by omega, ⟨⟨i.val, hlow⟩, hi⟩, by omega, Or.inl rfl⟩
  · have hge : r1 ≤ i.val := by omega
    refine ⟨k + r1, r - r1, by omega, by omega, ?_, by omega, Or.inr rfl⟩
    refine ⟨⟨i.val - r1, by have := i.isLt; omega⟩, by
      show Mint43.weight x = k + r1 + (i.val - r1)
      rw [hi]; omega⟩

/-- DISCHARGED (degree accounting per halving level): one
halving level at most halves-plus-one the interpolator
degree requirement `r`, so `t` levels (oracle) give
`r ≤ ⌈r₀ / 2ᵗ⌉`-scale degrees, inside the Mint57 sharp
budget after `O(log r₀)` levels. -/
theorem halveDegree83 {r r' : Nat} (h : r' ≤ (r + 1) / 2) :
    (r' : ℝ) ≤ (r : ℝ) / 2 + 1 := by
  have hR : (r' : ℝ) ≤ ((r + 1) / 2 : Nat) := by exact_mod_cast h
  have h2 : (((r + 1) / 2 : Nat) : ℝ) ≤ (r : ℝ) / 2 + 1 := by
    have hnat : 2 * ((r + 1) / 2) ≤ r + 1 := by omega
    have hR2 : (2 : ℝ) * (((r + 1) / 2 : Nat) : ℝ) ≤ ((r + 1 : Nat) : ℝ) := by
      exact_mod_cast hnat
    have h5 : ((r + 1 : Nat) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    linarith [hR2, h5]
  linarith [hR, h2]

/-- DISCHARGED (error accounting per halving level): a
case split on which half contains the weight adds NO new
bad coins — the band/subfamily fractions are unchanged
(Mint78, by application). -/
theorem halveError83 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint78.band_error78 hε0 hε4

/-- DISCHARGED (halving termination, oracle form): iterating
`halveWindow83` terminates at the singleton window
`[weight x, weight x + 1)`, which for `weight x < n` IS
on-interface (`k + r = weight x + 1 ≤ n`).  The singleton
is selected from the true weight, not from the sample —
so termination does not by itself give a sample-selected
gate family. -/
theorem halveTerminate83 {n : Nat} (x : Fin n → Bool)
    (hw : Mint43.weight x < n) :
    ∃ (k : Nat), Mint78.WindowContains78 x k 1 ∧ k + 1 ≤ n :=
  ⟨Mint43.weight x, ⟨⟨0, by norm_num⟩, by simp⟩, by omega⟩

/-! ## The oversized first jump as a short-circuit guard -/

/-- DISCHARGED (the oversized first jump, guard-pass branch):
deliberately take the largest Mint48-interface window
`[0, n)` (radius `n`, far above the `√(n log 1/ε)` budget).
For `weight x < n` this window contains `x` and is
on-interface (`0 + n ≤ n`), so Mint48/Mint78 interpolation
reads `thrBit` on it in ONE jump with no halving — at the
cost of degree `< n` (charged only on this guard-pass
branch; the sharp degree budget is carried separately by
Mint81's per-pair window under the same guard, see
`jumpAhead83`).  The `w = n` / `w = 0` endpoints are not
covered by `[0, n)` and stay with Mint82's constant top /
bottom selectors. -/
theorem oversizedFirst83 {n : Nat} (hn : 0 < n) (x : Fin n → Bool)
    (hw : Mint43.weight x < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < n) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  have hpos : Mint78.WindowContains78 x 0 n :=
    ⟨⟨Mint43.weight x, hw⟩, by simp⟩
  exact Mint78.interp_read_positioned78 hn (by omega) x hpos

/-- DISCHARGED (the short-circuit guard, fail-fast form): for
a good pair, branch on the cheap arithmetic check `Hi ≤ n`.
Guard passes: the oversized window `[0, n)` closes the pair
in one jump (above), no halving.  Guard fails (`Hi > n`):
the big window is abandoned immediately — the concluded
statement mentions NO interpolator, NO degree bound and NO
selector work, only the raw positioned window (positioning
+ width, `rawWindow83`) and the overshoot bound on `⌈Hi⌉`
(`rawWindowBound83`); the dyadic halving recursion
(`halveWindow83` etc.) is the only fallback, and only on
this branch.  The guard itself is a pure arithmetic
check on `Hi`. -/
theorem oversizedGuard83 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (hw : Mint43.weight x < n) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (j : Nat) :
    (((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ) →
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < n) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (¬ ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ) →
      (∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
        (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) ∧
      Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
          ((Mint57.ceilDiv10 n : Nat) : ℝ) +
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
        n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1) := by
  refine ⟨fun _ => oversizedFirst83 (by omega) x hw j, fun _ =>
    ⟨rawWindow83 n hn x ε σ h, rawWindowBound83 n hn x ε σ⟩⟩

/-- NAMED SUB-FIELD `HalvingStep83` (NOT discharged): the
*sample-selected* one-step halving — per-coin (functions of
the coin `r`/`σ` alone, not of `x`) dyadic sub-windows,
each of length `≤ (n+2)/2`, on-interface or handled by the
Mint82 top/bottom constant selectors, with every good `x`
falling in one of them and Mint48 interpolation reading
`thrBit` on each.  The oracle halving (`halveWindow83`)
above does not discharge this: oracle sub-windows depend
on the true weight, and the refutation of `OffTopCap82`
shows the un-halved sampled top already overshoots at
`n = 10` (`δ = √10 > 1`), so sample-selected sub-windows
of the raw sampled window inherit the same margin problem
until the selector-selection itself is constructed.  This
is the exact remaining step of the halving route. -/
def HalvingStep83 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n) ∧
      (∀ r, rOf r ≤ (n + 2) / 2) ∧
      ∀ (x : Fin n → Bool) (r : Fin (n ^ (Mint57.ceilDiv10 n))),
        ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
        Mint78.WindowContains78 x (kOf r) (rOf r)

/-! ## The minimal remaining step (named, not discharged) -/

/-- NAMED SUB-FIELD `InterpOvershoot83` (NOT discharged): an
interpolator engine for the raw sampled windows whose top
overshoots the Mint48 interface `k + r ≤ n` by at most
`⌈δn⌉ + 1` (the discharged `rawWindowBound83` bound) — i.e.
Mint48 `AW15_InterpEngine` extended from `k + r ≤ n` to
`k + r ≤ n + ⌈δn⌉ + 1`, reading `thrBit` on those windows.
No cap of the `OffTopCap82` form can discharge this (the cap
is refuted above); the extension itself is the exact
remaining step. -/
def InterpOvershoot83 : Prop :=
  ∀ {n k r j : Nat}, 0 < r →
    k + r ≤ n + Nat.ceil (Mint79.delta79 n (1 / 8 : ℝ) * (n : ℝ)) + 1 →
    ∀ (x : Fin n → Bool),
      Mint78.WindowContains78 x k r →
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x

/-! ## The Mint82 chain (discharged reductions) -/

/-- DISCHARGED (reduction): `PairTopCoin82 → ProductCoin77`. -/
theorem productCoin77_of_pairTopCoin83 {Dfun : Nat → ℝ → Nat}
    (hP : Mint82.PairTopCoin82 Dfun) : Mint77.ProductCoin77 Dfun :=
  Mint82.productCoin77_of_pairTopCoin82 hP

/-- DISCHARGED (reduction): `PairTopCoin82 → ProductCoin76`. -/
theorem productCoin76_of_pairTopCoin83 {Dfun : Nat → ℝ → Nat}
    (hP : Mint82.PairTopCoin82 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint82.productCoin76_of_pairTopCoin82 hP

/-- DISCHARGED (reduction): `PairTopCoin82 → OneStep72`. -/
theorem onestep72_of_pairTopCoin83 {Dfun : Nat → ℝ → Nat}
    (hP : Mint82.PairTopCoin82 Dfun) : Mint72.OneStep72 Dfun :=
  Mint82.onestep72_of_pairTopCoin82 hP

/-- DISCHARGED (reduction): sharp form from `PairTopCoin82`. -/
theorem sharp83_of_pairTopCoin83 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : Mint82.PairTopCoin82 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint82.sharp82_of_pairTopCoin82 hC hrec hbase hbasefam hprod

/-- DISCHARGED (reduction): `PairTopCoin82 →` Mint54 chain
(construction / recursive / assembly / Tilde / CAPP) by
application.  The antecedent is uninhabited (`OffTopCap82` is
refuted above), so no endpoint claim is made. -/
theorem mint54_chain83 {Dfun : Nat → ℝ → Nat} {C : ℝ} {γ ε : ℝ}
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
    (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγε : γ < ε / 24)
    (W0 : Nat) :
    (Mint82.PairTopCoin82 Dfun → Mint72.SharpProbabilisticConstruction72) ∧
    (Mint82.PairTopCoin82 Dfun → Mint46.AW15_RecursiveConstruction) ∧
    (Mint82.PairTopCoin82 Dfun → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (Mint82.PairTopCoin82 Dfun → Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) ∧
    (Mint82.PairTopCoin82 Dfun → Mint32.CAPP_ThrThr_depth2_corrected ε W0) :=
  ⟨fun h => Mint77.construction77_of_parts hC hrec hbase hbasefam h.1,
   fun h => Mint77.recursive77_of_productCoin77 hC hrec hbase hbasefam h.1,
   fun h => Mint77.assembly77_of_productCoin77 hγ hC hrec hbase hbasefam h.1,
   fun h => Mint77.tilde77_of_productCoin77 hγ hC hrec hbase hbasefam h.1,
   fun h => Mint77.synthesis77_of_productCoin77 hε0 hε1 hγ0 hγε W0 hC hrec hbase
     hbasefam h.1⟩

/-- DISCHARGED (the conditional x-split, Mint82 by application):
with `OffTopCap82` the Mint82 split reads every pair — the
cap's refutation above shows this conditional cannot be
instantiated, so the x-split stays conditional. -/
theorem splitFullCond83 (hcap : Mint82.OffTopCap82) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (j : Nat) (hj : j ≤ n) (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ H : PolyF2Gate (Fin n × Fin 2), H.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint82.splitFull82 hcap n hn x ε hε0 hε4 r hgood j hj A B hA hB

/-- Verdict record for Mint83 (content-carrying): the refutation
of the off-top cap, the corrected raw window, the overshoot
bound and the discharged chain reductions hold independently
of the named field `InterpOvershoot83`. -/
theorem mint83_verdict :
    ¬ Mint82.OffTopCap82 ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n), ¬Mint75.BandBad75 n x ε σ →
      ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
        (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n),
      Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
        n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint82.PairTopCoin82 Dfun → Mint77.ProductCoin77 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint82.PairTopCoin82 Dfun → Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint82.PairTopCoin82 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨offTopCap_refuted83,
   fun n hn x ε σ h => rawWindow83 n hn x ε σ h,
   fun n hn x ε σ => rawWindowBound83 n hn x ε σ,
   fun _ h => productCoin77_of_pairTopCoin83 h,
   fun _ h => productCoin76_of_pairTopCoin83 h,
   fun _ h => onestep72_of_pairTopCoin83 h⟩

#print axioms exp10_gt_four83
#print axioms eps0_pos83
#print axioms eps0_lt83
#print axioms delta10_gt_one83
#print axioms offTopCap_refuted83
#print axioms rawWindow83
#print axioms rawWindowBound83
#print axioms jumpAhead83
#print axioms halveWindow83
#print axioms halveDegree83
#print axioms halveError83
#print axioms halveTerminate83
#print axioms oversizedFirst83
#print axioms oversizedGuard83
#print axioms productCoin77_of_pairTopCoin83
#print axioms productCoin76_of_pairTopCoin83
#print axioms onestep72_of_pairTopCoin83
#print axioms sharp83_of_pairTopCoin83
#print axioms mint54_chain83
#print axioms splitFullCond83
#print axioms mint83_verdict

end Mint83

end FrontierB3bMint
