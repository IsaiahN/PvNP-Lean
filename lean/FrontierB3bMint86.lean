/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_86
  (`SampleHalfSelect85` attempt — the sample-side halved-window
  selector construction, the last AW-side selector step):

  Mint85 closed the Bset-quotiented halving as a conditional: on
  every good pair the raw sampled window is sample-selected,
  `twoHalf85` splits it into two sample-selected halves one of
  which contains `x`, and conditional on the repaired field
  `SampleHalfSelect85` a degree-`< (n+2)/2` interpolator reads
  `thrBit` on good `∧ Bset` coins.  What that leaves open is the
  selector construction itself: a rule from the sampled weight
  (sample mean + Mint77/78 band) to the halved sub-window.
  This mint gives the explicit rule and exhibits it as a gate
  panel, isolating the one coincidence that no rule can remove.

  * THE EXPLICIT RULE, DISCHARGED (`halfChoice86`): for a
    positioned window `[k, k+r)` containing `weight x`, let
    `mid = k + (r+1)/2` and `bit = [mid ≤ weight x]`
    (`halfBit86`).  If `bit = 0` the low half `[k, mid)`
    contains `x`; if `bit = 1` the high half `[mid, k+r)`
    contains `x`.  Both halves are sample-selected
    (`twoHalfQuotient85`); only the bit consults `x`.
  * THE SELECTOR GATE, DISCHARGED (`halfSelectorGate86`): the
    bit is `thrBit mid x`, computed exactly on the whole cube
    by a `PolyF2Gate` of degree `≤ n` (Mint70
    `fullrange_interp70`).  A per-coin family `SelOf`
    computing `thrBit (kOf r + (rOf r + 1)/2)` for every coin
    is therefore always available (`selectorFamily86`):
    the gate half of the selector construction is closed.
  * THE PANEL, BOTH ORIENTATIONS, DISCHARGED: orientation 1
    (`A = 0`, `B = t`, `G = 1`: the composed gate selects
    `B`, Mint78 `selector_mul_thr78`) and orientation 2
    (`A = 0`, `B = 1`, `G = t`: Mint74 `perStep_correct74`
    via Mint78 `selector_window78`), with the `2D + r`
    degree composition (Mint74/Mint78).  On the chosen half
    the composed gate reads `thrBit` with interpolator
    degree `< (r+1)/2 ≤ (r/2 + 1)` in real terms
    (`halfPanelChosen86`, Mint83/Mint85 `oracleDegree85`):
    degree and error accounting (`ε/2 + ε/8 = 5ε/8 ≤ ε`,
    Mint85 `bsetError85`) are preserved through Mint85's
    conditional reading (`halfSelectRead86`).
  * THE MINIMAL REMAINING STEP (NAMED, `HalfSelect86`):
    a per-coin list of preset halved windows `(kOf, rOf)`
    (length `≤ (n+2)/2`, on-interface) together with the
    selector family above, such that for every `x` the bad
    fraction of coins on whose good face the preset window
    does NOT contain `x` is `≤ ε/8`.  The explicit rule
    above shows the choice bit is `x`-dependent, so no
    coin-alone rule can align the preset half with every
    good `x`: aligning it on `≥ 1 − ε/8` of the coins per
    `x` is the irreducible coincidence, and it is exactly
    `SampleHalfSelect85` (`halfSelect_iff85`).  Everything
    else — the rule, the gate, the panel, the accounting,
    the conditional reading — is discharged.

  Verdict: PARTIAL with named sub-field `HalfSelect86`
  (= `SampleHalfSelect85` + explicit selector family): the
  halved-window selector RULE (midpoint threshold bit, low
  vs high containment, full-cube selector gate of degree
  `≤ n`, both panel orientations, per-level degree/error
  accounting) is discharged; the preset-window alignment
  per coin remains as `HalfSelect86`, together with
  `InterpOvershoot83`.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint85

open Filter Classical

namespace FrontierB3bMint

namespace Mint86

/-! ## The explicit half-choice rule (from the sampled weight) -/

/-- The midpoint of a positioned window `[k, k+r)`. -/
def halfMid86 (k r : Nat) : Nat := k + (r + 1) / 2

/-- The explicit choice bit: `1` iff the weight lies in the
high half.  This is the ONLY `x`-dependent input to the
rule; the halves themselves are sample-selected. -/
def halfBit86 {n : Nat} (x : Fin n → Bool) (k r : Nat) : Bool :=
  decide (halfMid86 k r ≤ Mint43.weight x)

/-- DISCHARGED: the choice bit is the midpoint threshold
`thrBit (halfMid86 k r) x` — so the selector gate below
computes exactly this bit. -/
theorem thrBit_halfBit86 {n : Nat} (x : Fin n → Bool) (k r : Nat) :
    Mint43.thrBit (halfMid86 k r) x =
      (if halfBit86 x k r then (1 : ZMod 2) else 0) := by
  unfold Mint43.thrBit halfBit86
  by_cases h : halfMid86 k r ≤ Mint43.weight x <;> simp [h]

/-- DISCHARGED, THE EXPLICIT RULE: for a positioned window
containing `x`, the half selected by the midpoint bit
contains `x` — low half when the bit is `0`, high half
when it is `1`.  Both candidate halves are sample-selected
(Mint85 `twoHalfQuotient85`); the rule is the threshold
comparison at the midpoint. -/
theorem halfChoice86 {n : Nat} (x : Fin n → Bool) {k r : Nat}
    (hr0 : 0 < r) (hcont : Mint78.WindowContains78 x k r) :
    (halfBit86 x k r = false →
      Mint78.WindowContains78 x k ((r + 1) / 2)) ∧
    (halfBit86 x k r = true →
      Mint78.WindowContains78 x (halfMid86 k r) (r - (r + 1) / 2)) := by
  obtain ⟨i, hi⟩ := hcont
  have hr1le : (r + 1) / 2 ≤ r := by omega
  by_cases hle : halfMid86 k r ≤ Mint43.weight x
  · have hbit : halfBit86 x k r = true := by simp [halfBit86, hle]
    have hge : (r + 1) / 2 ≤ i.val := by
      have h := hi; unfold halfMid86 at hle; omega
    refine ⟨fun hf => by rw [hbit] at hf; simp at hf, fun _ => ?_⟩
    refine ⟨⟨i.val - (r + 1) / 2, by have := i.isLt; omega⟩, ?_⟩
    show Mint43.weight x = halfMid86 k r + (i.val - (r + 1) / 2)
    unfold halfMid86
    rw [hi]; omega
  · have hbit : halfBit86 x k r = false := by simp [halfBit86, hle]
    have hlt : i.val < (r + 1) / 2 := by
      have h := hi; unfold halfMid86 at hle; omega
    refine ⟨fun _ => ⟨⟨i.val, hlt⟩, hi⟩, fun ht => by rw [hbit] at ht; simp at ht⟩

/-- DISCHARGED (half lengths): the chosen half has length
`≤ (r+1)/2`, so its interpolator degree satisfies the Mint83
per-level bound `r' ≤ r/2 + 1` (Mint85 `oracleDegree85`). -/
theorem chosenHalf_len86 {r r' : Nat} (h : r' ≤ (r + 1) / 2) :
    r' ≤ (r + 1) / 2 ∧ (r' : ℝ) ≤ (r : ℝ) / 2 + 1 :=
  ⟨h, Mint85.oracleDegree85 h⟩

/-! ## The selector gate (full-cube, degree ≤ n) -/

/-- DISCHARGED: the midpoint choice bit is computed by a
`PolyF2Gate` on the whole cube with degree `≤ n` (Mint70
`fullrange_interp70`) — the gate form of the explicit rule. -/
theorem halfSelectorGate86 {n k r : Nat} :
    ∃ S : PolyF2Gate (Fin n × Fin 2), S.DegreeBound n ∧
      ∀ (x : Fin n → Bool),
        S.eval (oneHotVec x) = Mint43.thrBit (halfMid86 k r) x :=
  Mint70.fullrange_interp70 n (halfMid86 k r)

/-- DISCHARGED: the constant-`1` gate for panel orientation 1
(`G = 1`), Mint27 by application. -/
theorem gateOne_eval86 (v : (Fin 2 × Fin 2) → ZMod 2) :
    (Mint27.gateOne : PolyF2Gate (Fin 2 × Fin 2)).eval v = 1 :=
  Mint27.eval_gateOne v

/-! ## The panel, both orientations (Mint78 / Mint74) -/

/-- DISCHARGED (panel orientation 1, Mint78): `A = 0`,
`B = t`, `G = 1` — the composed gate selects `B`.  Here
`B` may be the half-selector gate `SelOf` (`t = thrBit mid x`). -/
theorem halfPanelOrient1_86 {ι : Type*} [DecidableEq ι]
    {A B : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = t) :
    (Mint74.ComposedGate74 A B Mint27.gateOne).eval v = t :=
  Mint78.selector_mul_thr78 hA hB (Mint27.eval_gateOne v)

/-- DISCHARGED (panel orientation 2, Mint78/Mint74): `A = 0`,
`B = 1`, `G = t` — the NEAR selector fires and the
interpolator passes through. -/
theorem halfPanelOrient2_86 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = 1) (hG : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint78.selector_window78 hA hB hG

/-- DISCHARGED (composed degree `≤ 2D + r`, Mint74/Mint78):
the panel degree composition for the selected half. -/
theorem composedDegree86 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) :=
  Mint78.composed_degree78 hA hB hG

/-- DISCHARGED (composed reading on the chosen half, Mint78
positioned reading via `halfChoice86`): on a positioned
on-interface window, with the selector band `A = 0`, `B = 1`,
the composed gate reads `thrBit` through an interpolator
of degree `< (r+1)/2` — the halved budget. -/
theorem halfPanelChosen86 {n r k j : Nat} (hr0 : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hcont : Mint78.WindowContains78 x k r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < (r + 1) / 2) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) =
        Mint43.thrBit j x := by
  obtain ⟨hlow, hhigh⟩ := halfChoice86 x hr0 hcont
  by_cases hbit : halfBit86 x k r = false
  · have hpos := hlow hbit
    obtain ⟨G, hdeg, hval⟩ :=
      Mint78.positioned_correct78 (by omega : 0 < (r + 1) / 2)
        (by omega : k + (r + 1) / 2 ≤ n) x hpos A B hA hB
    exact ⟨G, hdeg, hval⟩
  · have hbit' : halfBit86 x k r = true := by
      cases h : halfBit86 x k r with
      | false => exact absurd h hbit
      | true => rfl
    have hpos := hhigh hbit'
    obtain ⟨G, hdeg, hval⟩ :=
      Mint78.positioned_correct78
        (by obtain ⟨i, hi⟩ := hcont
            have hle : halfMid86 k r ≤ Mint43.weight x := by
              simpa [halfBit86] using hbit'
            unfold halfMid86 at hle
            have hge : (r + 1) / 2 ≤ i.val := by rw [hi] at hle; omega
            have := i.isLt; omega : 0 < r - (r + 1) / 2)
        (by unfold halfMid86; have hr1le : (r + 1) / 2 ≤ r := by omega
            omega : halfMid86 k r + (r - (r + 1) / 2) ≤ n)
        x hpos A B hA hB
    exact ⟨G, fun s hs => lt_of_lt_of_le (hdeg s hs) (by
      have := (Mint84.twoHalf_len84 hr0).2; omega), hval⟩

/-! ## The minimal remaining step -/

/-- NAMED SUB-FIELD `HalfSelect86` (NOT discharged): the
preset halved windows `(kOf, rOf)` (length `≤ (n+2)/2`,
on-interface), the explicit selector family `SelOf`
(degree `≤ n`, computing the midpoint threshold bit per
coin), and the per-`x` decidable `Bset` subfamily
(bad fraction `≤ ε/8`) on whose good coins the preset
window contains `x`.  The rule (`halfChoice86`), the gate
(`halfSelectorGate86` / `selectorFamily86`), the panel
(both orientations) and the accounting are discharged
above; the preset-window alignment — that the coin-alone
preset half agrees with the `x`-dependent choice bit on
`≥ 1 − ε/8` of the coins per `x` — is the irreducible
remaining coincidence.  `HalfSelect86` is exactly
`SampleHalfSelect85` with the selector family exhibited
(`halfSelect_iff85`). -/
def HalfSelect86 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧ (∀ r, kOf r + rOf r ≤ n) ∧
      (∀ r, rOf r ≤ (n + 2) / 2) ∧
      ∃ (SelOf : Fin (n ^ (Mint57.ceilDiv10 n)) → PolyF2Gate (Fin n × Fin 2)),
        (∀ r, (SelOf r).DegreeBound n) ∧
        (∀ r (x : Fin n → Bool),
          (SelOf r).eval (oneHotVec x) =
            Mint43.thrBit (kOf r + (rOf r + 1) / 2) x) ∧
        ∀ (x : Fin n → Bool),
          ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
            (_ : DecidablePred Bset),
            ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
              ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
            ∀ (r : Fin (n ^ (Mint57.ceilDiv10 n))),
              ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
              Bset r → Mint78.WindowContains78 x (kOf r) (rOf r)

/-- DISCHARGED (projection): `HalfSelect86` implies Mint85's
repaired field — the selector family is extra. -/
theorem sampleHalfSelect_of_halfSelect86 (h : HalfSelect86) :
    Mint85.SampleHalfSelect85 := by
  intro n ε hn hε0 hε4
  obtain ⟨kOf, rOf, h1, h2, h3, SelOf, _h4, _h5, hper⟩ := h n ε hn hε0 hε4
  exact ⟨kOf, rOf, h1, h2, h3, hper⟩

/-- DISCHARGED (selector family always exists): for any
preset windows `(kOf, rOf)` the per-coin midpoint-threshold
gates exist (Mint70 full-range interpolation), so
`SampleHalfSelect85` implies `HalfSelect86`. -/
theorem halfSelect86_of_sampleHalfSelect85 (h : Mint85.SampleHalfSelect85) :
    HalfSelect86 := by
  intro n ε hn hε0 hε4
  obtain ⟨kOf, rOf, h1, h2, h3, hper⟩ := h n ε hn hε0 hε4
  choose SelOf hdeg hval using
    (fun r => Mint70.fullrange_interp70 n (kOf r + (rOf r + 1) / 2))
  exact ⟨kOf, rOf, h1, h2, h3, SelOf, hdeg, hval, hper⟩

/-- DISCHARGED: the selector family of `HalfSelect86` is
exactly the per-coin midpoint gate (`halfSelectorGate86`)
— the gate half of the construction is closed. -/
theorem selectorFamily86 (h : HalfSelect86)
    (n : Nat) (hn : 10 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (SelOf : Fin (n ^ (Mint57.ceilDiv10 n)) → PolyF2Gate (Fin n × Fin 2)),
      (∀ r, (SelOf r).DegreeBound n) ∧
      ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
        ∀ r (x : Fin n → Bool),
          (SelOf r).eval (oneHotVec x) =
            Mint43.thrBit (kOf r + (rOf r + 1) / 2) x := by
  obtain ⟨kOf, rOf, _h1, _h2, _h3, SelOf, h4, h5, _hper⟩ := h n ε hn hε0 hε4
  exact ⟨SelOf, h4, kOf, rOf, h5⟩

/-! ## Degree/error accounting and the conditional reading -/

/-- DISCHARGED (error accounting, Mint85 by application):
band `ε/2` + subfamily `ε/8` fold to `5ε/8 ≤ ε`; the
half-choice adds no new bad coins. -/
theorem halfError86 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint85.bsetError85 hε0 hε4

/-- DISCHARGED (union bound over band-bad ∪ Bset-bad,
Mint85 by application). -/
theorem halfUnion86 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint85.bsetUnion85 hRr P Q

/-- DISCHARGED (good fraction `≥ 1 − 5ε/8`, Mint85 by application). -/
theorem halfGood86 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 2)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) :
    (1 : ℝ) - (ε / 2 + ε / 8) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint85.bsetGood85 hRr P Q hp hq

/-- DISCHARGED CONDITIONAL (CLOSED, Mint85 by application):
conditional on `HalfSelect86`, on good `∧ Bset` coins a
degree-`< (n+2)/2` interpolator reads `thrBit` — the
degree/error accounting is preserved through Mint85's
reading. -/
theorem halfSelectRead86 (hS : HalfSelect86)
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
          G.eval (oneHotVec x) = Mint43.thrBit j x) :=
  Mint85.sampleHalfSelectRead85 (sampleHalfSelect_of_halfSelect86 hS)
    n hn ε hε0 hε4 x j r hgood

/-- DISCHARGED CONDITIONAL (CLOSED, Mint85 by application):
with the selector band (`A = 0`, `B = 1`), the composed
gate reads `thrBit` on the preset halved window. -/
theorem halfSelectComposed86 (hS : HalfSelect86)
    (n : Nat) (hn : 10 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (j : Nat)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
      (_ : DecidablePred Bset),
      ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
        ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
      ∀ (r : Fin (n ^ (Mint57.ceilDiv10 n))),
        ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
        ∃ G : PolyF2Gate (Fin n × Fin 2),
          (∀ s ∈ G.mons, s.card < (n + 2) / 2) ∧
          (Mint74.ComposedGate74 A B G).eval (oneHotVec x) =
            Mint43.thrBit j x := by
  obtain ⟨kOf, rOf, h1, h2, h3, _SelOf, _h4, _h5, hper⟩ :=
    hS n ε hn hε0 hε4
  obtain ⟨Bset, hBdec, hBfrac, hwin⟩ := hper x
  refine ⟨Bset, hBdec, hBfrac, fun r hgood hBr => ?_⟩
  obtain ⟨G, hdeg, hval⟩ := Mint78.positioned_correct78 (h1 r) (h2 r) x
    (hwin r hgood hBr) A B hA hB
  exact ⟨G, fun s hs => lt_of_lt_of_le (hdeg s hs) (h3 r), hval⟩

/-! ## Discharged reductions -/

/-- DISCHARGED (identity reduction): `HalfSelect86 ↔
SampleHalfSelect85` — the minimal step is exactly the
preset-window alignment; the selector family adds nothing. -/
theorem halfSelect_iff85 :
    HalfSelect86 ↔ Mint85.SampleHalfSelect85 :=
  ⟨sampleHalfSelect_of_halfSelect86, halfSelect86_of_sampleHalfSelect85⟩

/-- DISCHARGED (reduction): `HalfSelect86` implies Mint84's
field (via `SampleHalfSelect85`). -/
theorem sampleHalfSelect84_of_halfSelect86 (h : HalfSelect86) :
    Mint84.SampleHalfSelect84 :=
  Mint85.sampleHalfSelect84_of_85 (sampleHalfSelect_of_halfSelect86 h)

/-- DISCHARGED (reduction): `ProductCoin78 → ProductCoin77`. -/
theorem productCoin77_of_productCoin78_86 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint77.ProductCoin77 Dfun :=
  Mint85.productCoin77_of_productCoin78_85 hP

/-- Verdict record for Mint86 (content-carrying): the
explicit half-choice rule, the full-cube selector gate,
both panel orientations, the per-level degree/error
accounting, the conditional reading, and the identity of
the minimal step hold independently of the preset-window
alignment residue. -/
theorem mint86_verdict :
    (HalfSelect86 ↔ Mint85.SampleHalfSelect85) ∧
    (∀ {n : Nat} (x : Fin n → Bool) {k r : Nat}, 0 < r →
      Mint78.WindowContains78 x k r →
      (halfBit86 x k r = false →
        Mint78.WindowContains78 x k ((r + 1) / 2)) ∧
      (halfBit86 x k r = true →
        Mint78.WindowContains78 x (halfMid86 k r) (r - (r + 1) / 2))) ∧
    (∀ {n k r : Nat}, ∃ S : PolyF2Gate (Fin n × Fin 2),
      S.DegreeBound n ∧ ∀ (x : Fin n → Bool),
        S.eval (oneHotVec x) = Mint43.thrBit (halfMid86 k r) x) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint78.ProductCoin78 Dfun → Mint77.ProductCoin77 Dfun) ∧
    ¬ Mint83.HalvingStep83 :=
  ⟨halfSelect_iff85,
   fun {_n} x {_k _r} hr0 hcont => halfChoice86 x hr0 hcont,
   fun {_n _k _r} => halfSelectorGate86,
   fun {_ε} h0 h4 => halfError86 h0 h4,
   fun _ h => productCoin77_of_productCoin78_86 h,
   Mint84.halvingStep_refuted84⟩

#print axioms halfChoice86
#print axioms chosenHalf_len86
#print axioms thrBit_halfBit86
#print axioms halfSelectorGate86
#print axioms halfPanelOrient1_86
#print axioms halfPanelOrient2_86
#print axioms halfPanelChosen86
#print axioms selectorFamily86
#print axioms sampleHalfSelect_of_halfSelect86
#print axioms halfSelect86_of_sampleHalfSelect85
#print axioms halfError86
#print axioms halfUnion86
#print axioms halfGood86
#print axioms halfSelectRead86
#print axioms halfSelectComposed86
#print axioms halfSelect_iff85
#print axioms sampleHalfSelect84_of_halfSelect86
#print axioms productCoin77_of_productCoin78_86
#print axioms mint86_verdict

end Mint86

end FrontierB3bMint
