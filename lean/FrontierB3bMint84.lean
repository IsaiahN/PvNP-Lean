/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_84
  (`HalvingStep83` attempt — the sample-selected one-step halving):

  Mint83 REFUTED `OffTopCap82` and isolated the oracle halving
  (`halveWindow83`: `r' ≤ (r+1)/2` per level, degree/error
  accounting, termination at the singleton) plus the named field
  `HalvingStep83` (per-coin dyadic sub-windows, coin alone,
  covering every good `x`), and `InterpOvershoot83`.

  This mint attacks `HalvingStep83` and REFUTES it as stated:

  * THE REFUTATION (DISCHARGED, `halvingStep_refuted84`): at
    `n = 10`, `ε = 1 / exp 10` the band half-width is
    `δ = √10 > 1` (Mint83 `delta10_gt_one83`).  Both sampled
    means lie in `[0, 1]`, so neither tail
    (`sampleMean ≤ trueMean − δ` nor `trueMean + δ ≤ sampleMean`)
    can hold: the band is VACUOUS, every pair is good
    (`band_vacuous84`).  `HalvingStep83` would then force ONE
    per-coin window of length `≤ (10+2)/2 = 6` to contain both
    the all-false input (weight `0`) and the all-true input
    (weight `10`) — impossible.  The flaw is structural, not
    the margin alone: `HalvingStep83` has NO subfamily
    exception, so vacuity of the band on any instance kills
    every single-window-per-coin statement.
  * THE REPAIRED STEP (NAMED, `SampleHalfSelect84`): the
    minimal remaining step is the Mint78-shaped version —
    per-coin halved windows plus a decidable subfamily `Bset`
    (bad fraction `≤ ε/8`, depending on `x`) on whose good
    coins the window contains `x`.  Without the `Bset`
    escape hatch the step is refuted (above); with it, it is
    exactly the residual of the halving route.
  * DISCHARGED SAMPLE-SIDE ACCOUNTING: the raw sampled window
    selected from the sampled weight alone (Mint83
    `rawWindow83`, by application), the two-half cover
    (`twoHalf84`: every positioned window's weight lies in
    the low or the high half, each of length `≤ (r+1)/2`),
    per-level degree (`r' ≤ r/2 + 1`) and error accounting
    (Mint83/Mint78, by application), termination at the
    singleton (Mint83, by application), the composed-gate
    reading on either half (`sampleHalveRead84`, Mint78), and
    the oversized-first-jump short-circuit interface
    (Mint83, by application).  Conditional on
    `SampleHalfSelect84`, a degree-`< (n+2)/2` interpolator
    reading `thrBit` exists on good `∧ Bset` coins
    (`sampleHalfSelectRead84`).

  Verdict: REFUTED for `HalvingStep83` as stated; PARTIAL
  with named sub-field `SampleHalfSelect84` for the repaired
  step.  `InterpOvershoot83` is carried over as a named
  residual.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint83

open Filter Classical

namespace FrontierB3bMint

namespace Mint84

/-! ## The vacuous band at `n = 10`, `ε = 1 / exp 10` -/

/-- DISCHARGED (vacuous band): at `n = 10`, `ε = 1 / exp 10`,
every pair `(x, σ)` is good — both sampled means lie in
`[0, 1]` and `δ = √10 > 1`, so neither tail can hold. -/
theorem band_vacuous84 (x : Fin 10 → Bool)
    (σ : Fin (Mint57.ceilDiv10 10) → Fin 10) :
    ¬ Mint75.BandBad75 10 x (1 / Real.exp 10) σ := by
  have hδ := Mint83.delta10_gt_one83
  have hswle : Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 10 := by
    have h := Mint75.sampleWeight_compl_add75 x σ
    omega
  have hsR : (0 : ℝ) < ((Mint57.ceilDiv10 10 : Nat) : ℝ) := by
    exact_mod_cast Mint57.ceilDiv10_pos (by norm_num)
  have hmean_ge : (0 : ℝ) ≤ (Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 10 : Nat) : ℝ) := by positivity
  have hmean_le : (Mint46.sampleWeight x σ : ℝ) /
      ((Mint57.ceilDiv10 10 : Nat) : ℝ) ≤ 1 := by
    rw [div_le_one hsR]
    exact_mod_cast hswle
  have hwle : Mint43.weight x ≤ 10 := Mint78.weight_le78 x
  have hw_ge : (0 : ℝ) ≤ (Mint43.weight x : ℝ) / 10 := by positivity
  have hw_le : (Mint43.weight x : ℝ) / 10 ≤ 1 := by
    rw [div_le_one (by norm_num : (0 : ℝ) < 10)]
    exact_mod_cast hwle
  intro hbad
  have hbad' : Mint73.SampleBad73 10 x (1 / Real.exp 10) σ ∨
      Mint75.UpperBad75 10 x (1 / Real.exp 10) σ := hbad
  rcases hbad' with hlo | hhi
  · unfold Mint73.SampleBad73 at hlo
    linarith [hlo, hδ, hmean_ge, hw_le]
  · unfold Mint75.UpperBad75 at hhi
    linarith [hhi, hδ, hmean_le, hw_ge]

/-! ## The refutation of `HalvingStep83` -/

/-- REFUTED: `HalvingStep83` (Mint83) is false as stated.
At `n = 10`, `ε = 1 / exp 10` every pair is good
(`band_vacuous84`), so the single per-coin window of length
`≤ 6` would have to contain both weight `0` (all-false) and
weight `10` (all-true) — impossible. -/
theorem halvingStep_refuted84 : ¬ Mint83.HalvingStep83 := by
  intro h
  obtain ⟨kOf, rOf, _hpos, _hon, hhalf, hcover⟩ :=
    h 10 (1 / Real.exp 10) (by norm_num)
      Mint83.eps0_pos83 Mint83.eps0_lt83
  have hpos : 0 < 10 ^ Mint57.ceilDiv10 10 := pow_pos (by norm_num) _
  set r0 : Fin (10 ^ Mint57.ceilDiv10 10) := ⟨0, hpos⟩ with hr0
  have hF := hcover (fun _ => false) r0 (band_vacuous84 _ _)
  have hT := hcover (fun _ => true) r0 (band_vacuous84 _ _)
  obtain ⟨i, hi⟩ := hF
  obtain ⟨j, hj⟩ := hT
  rw [Mint80.weight_all_false80] at hi
  rw [Mint79.weight_all_true79] at hj
  have hle := hhalf r0
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  omega

/-! ## Sample-selected window selection (discharged) -/

/-- DISCHARGED (sample-selected raw window, Mint83 by
application): on every good pair the window `[⌊Lo⌋, ⌈Hi⌉)`
is selected from the sampled weight alone, contains the
true weight, and has `(r:ℝ) < 2δn + 2`. -/
theorem sampleRawWindow84 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) :
    ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 :=
  Mint83.rawWindow83 n hn x ε σ h

/-- DISCHARGED (two-half cover): every positioned window
`[k, k+r)` splits into the low half `[k, k+(r+1)/2)` and the
high half `[k+(r+1)/2, k+r)`; the weight lies in one of
them, and each half has length `≤ (r+1)/2`.  This is the
sample-side content of one halving level: the two halves
are selected from the window (hence from the sample), the
choice between them is not. -/
theorem twoHalf84 {n : Nat} (x : Fin n → Bool) {k r : Nat}
    (_hr0 : 0 < r) (hcont : Mint78.WindowContains78 x k r) :
    Mint78.WindowContains78 x k ((r + 1) / 2) ∨
    Mint78.WindowContains78 x (k + (r + 1) / 2) (r - (r + 1) / 2) := by
  obtain ⟨i, hi⟩ := hcont
  by_cases hlow : i.val < (r + 1) / 2
  · exact Or.inl ⟨⟨i.val, hlow⟩, hi⟩
  · have hge : (r + 1) / 2 ≤ i.val := by omega
    refine Or.inr ⟨⟨i.val - (r + 1) / 2, by have := i.isLt; omega⟩, ?_⟩
    show Mint43.weight x = k + (r + 1) / 2 + (i.val - (r + 1) / 2)
    rw [hi]
    omega

/-- DISCHARGED (half lengths): both halves of `twoHalf84`
have length `≤ (r+1)/2`. -/
theorem twoHalf_len84 {r : Nat} (hr0 : 0 < r) :
    (r + 1) / 2 ≤ (r + 1) / 2 ∧ r - (r + 1) / 2 ≤ (r + 1) / 2 := by
  constructor <;> omega

/-- DISCHARGED (per-level degree accounting, Mint83 by
application): one halving level gives degree
`r' ≤ r/2 + 1`. -/
theorem sampleHalveDegree84 {r r' : Nat} (h : r' ≤ (r + 1) / 2) :
    (r' : ℝ) ≤ (r : ℝ) / 2 + 1 :=
  Mint83.halveDegree83 h

/-- DISCHARGED (per-level error accounting, Mint83/Mint78 by
application): a case split on which half contains the
weight adds no new bad coins. -/
theorem sampleHalveError84 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint83.halveError83 hε0 hε4

/-- DISCHARGED (termination, Mint83 by application):
iterating the halving terminates at the singleton
`[weight x, weight x + 1)`, on-interface iff
`weight x < n`. -/
theorem sampleHalveTerminate84 {n : Nat} (x : Fin n → Bool)
    (hw : Mint43.weight x < n) :
    ∃ (k : Nat), Mint78.WindowContains78 x k 1 ∧ k + 1 ≤ n :=
  Mint83.halveTerminate83 x hw

/-- DISCHARGED (composed reading on either half, Mint78 by
application): if a halved sub-window is on-interface and
contains `x`, and the selector-band inputs are `A = 0`,
`B = 1`, a degree-`< r'` interpolator reads `thrBit`
through the composed gate. -/
theorem sampleHalveRead84 {n k r j : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) =
        Mint43.thrBit j x :=
  Mint78.positioned_correct78 hr hk x hpos A B hA hB

/-! ## The oversized first jump as short-circuit (Mint83, by application) -/

/-- DISCHARGED (oversized first jump, Mint83 by application). -/
theorem oversizedFirst84 {n : Nat} (hn : 0 < n) (x : Fin n → Bool)
    (hw : Mint43.weight x < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < n) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint83.oversizedFirst83 hn x hw j

/-- DISCHARGED (short-circuit guard, Mint83 by application). -/
theorem oversizedGuard84 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (hw : Mint43.weight x < n) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (j : Nat) :
    (((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) *
        (n : ℝ) ≤ (n : ℝ) →
        ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < n) ∧
          G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (¬ (((Mint46.sampleWeight x σ : ℝ) /
            ((Mint57.ceilDiv10 n : Nat) : ℝ) +
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) /
              Real.sqrt n) * (n : ℝ) ≤ (n : ℝ)) →
        (∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
          (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) ∧
        Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
            ((Mint57.ceilDiv10 n : Nat) : ℝ) +
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) /
              Real.sqrt n) * (n : ℝ)) ≤
          n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1) :=
  Mint83.oversizedGuard83 n hn x hw ε σ h j

/-! ## The repaired minimal step (named, not discharged) -/

/-- NAMED SUB-FIELD `SampleHalfSelect84` (NOT discharged):
the repaired sample-selected one-step halving — Mint78-shaped
per-coin halved windows (length `≤ (n+2)/2`, on-interface)
plus a decidable subfamily `Bset` (bad fraction `≤ ε/8`,
depending on `x`) on whose good coins the window contains
`x`.  The `Bset` escape hatch is essential: without it the
statement is refuted above (vacuous band).  With it, this
is the exact remaining step of the halving route. -/
def SampleHalfSelect84 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n) ∧
      (∀ r, rOf r ≤ (n + 2) / 2) ∧
      ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
          (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
            ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
          ∀ (r : Fin (n ^ (Mint57.ceilDiv10 n))),
            ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
            Bset r → Mint78.WindowContains78 x (kOf r) (rOf r)

/-- DISCHARGED (conditional reading, Mint78 by application):
conditional on `SampleHalfSelect84`, on good `∧ Bset` coins
a degree-`< (n+2)/2` interpolator reads `thrBit` — the
halved windows are on-interface, so Mint78's positioned
reading applies unchanged. -/
theorem sampleHalfSelectRead84 (hS : SampleHalfSelect84)
    (n : Nat) (hn : 10 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (j : Nat)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r)) :
    ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
      (_ : DecidablePred Bset),
      ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
        ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
      (Bset r →
        ∃ G : PolyF2Gate (Fin n × Fin 2),
          (∀ s ∈ G.mons, s.card < (n + 2) / 2) ∧
          G.eval (oneHotVec x) = Mint43.thrBit j x) := by
  obtain ⟨kOf, rOf, hrpos, hron, hrhalf, hper⟩ := hS n ε hn hε0 hε4
  obtain ⟨Bset, hBdec, hBfrac, hwin⟩ := hper x
  refine ⟨Bset, hBdec, hBfrac, fun hB => ?_⟩
  have hcont := hwin r hgood hB
  obtain ⟨G, hdeg, hval⟩ :=
    Mint78.interp_read_positioned78 (hrpos r) (hron r) x hcont
  exact ⟨G, fun s hs => lt_of_lt_of_le (hdeg s hs) (hrhalf r), hval⟩

/-- Verdict record for Mint84 (content-carrying): the
refutation of `HalvingStep83`, the vacuous band, the
sample-selected raw window, the two-half cover, and the
oversized short-circuit hold independently of the named
field `SampleHalfSelect84`. -/
theorem mint84_verdict :
    ¬ Mint83.HalvingStep83 ∧
    (∀ (x : Fin 10 → Bool), ∀ (σ : Fin (Mint57.ceilDiv10 10) → Fin 10),
      ¬ Mint75.BandBad75 10 x (1 / Real.exp 10) σ) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n),
        ¬Mint75.BandBad75 n x ε σ →
        ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
          (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) ∧
    (∀ {n : Nat} (x : Fin n → Bool) {k r : Nat}, 0 < r →
      Mint78.WindowContains78 x k r →
      Mint78.WindowContains78 x k ((r + 1) / 2) ∨
      Mint78.WindowContains78 x (k + (r + 1) / 2) (r - (r + 1) / 2)) ∧
    (∀ {n : Nat}, 0 < n → ∀ (x : Fin n → Bool),
      Mint43.weight x < n → ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < n) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) :=
  ⟨halvingStep_refuted84,
   fun x σ => band_vacuous84 x σ,
   fun n hn x ε σ h => sampleRawWindow84 n hn x ε σ h,
   fun {n} x {k r} hr0 hcont => twoHalf84 (n := n) (k := k) (r := r) x hr0 hcont,
   fun hn x hw j => oversizedFirst84 hn x hw j⟩

#print axioms band_vacuous84
#print axioms halvingStep_refuted84
#print axioms sampleRawWindow84
#print axioms twoHalf84
#print axioms twoHalf_len84
#print axioms sampleHalveDegree84
#print axioms sampleHalveError84
#print axioms sampleHalveTerminate84
#print axioms sampleHalveRead84
#print axioms oversizedFirst84
#print axioms oversizedGuard84
#print axioms sampleHalfSelectRead84
#print axioms mint84_verdict

end Mint84

end FrontierB3bMint
