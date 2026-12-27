/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_75
  (`ProductCoin74` attempt — the product-coin composed-gate
  correctness, the last AW-side derivation step):

  Mint74 named `ProductCoin74 Dfun` with two analytic conjuncts —
  the selector band (on (not sampled-bad) ∧ B coins, `A r j = 0`,
  `B r j = 1`) and the interpolator reading (on the same good
  coins, `G r j = thrBit j x`) — and observed that Mint73's
  `SampleBad73` is ONE-SIDED (the lower tail only), so the NEAR
  band's UPPER side is not a sampling-window consequence.  This
  mint folds the upper tail in and discharges three more steps:

  * THE UPPER TAIL (DISCHARGED): define `UpperBad75` (sampled
    mean at least `a/√n` ABOVE the true mean) and prove it is
    exactly Mint73's `SampleBad73` on the COMPLEMENTED input
    (`upper_iff75`): `sampleWeight` and `weight` of `¬x` are
    `s − sampleWeight x` and `n − weight x`, so the upper tail
    of `x` is the lower tail of `¬x`.  Hence the canonical
    upper-tail window `upperWindow75` (bad fraction `≤ ε/4`)
    by Mint57's lower bound applied to `¬x`, and the two-sided
    band window `bandWindow75` (bad fraction `≤ ε/2`) by union.
    The remaining band bookkeeping over the queried coin map
    `σOf` (balancedness of BOTH tails over `Fin Rr`) is folded
    into the named field below.
  * THE INTERPOLATOR READING (DISCHARGED, conditional on window
    coverage): `interp_read75` — Mint48's interpolation applied
    with the weight-threshold profile `c i = [j ≤ k+i]` gives a
    gate `G` of monomial degree `< r` with `G = thrBit j x`
    whenever `weight x = k + i`, using that `thrBit j x`
    depends only on `weight x`.  What remains of the reading
    is the window POSITIONING (the per-`r` window must contain
    the true weight), named in the field below.
  * `ProductCoin75 Dfun` (NAMED, NOT discharged): the product
    coin with BOTH tails balanced over `Fin Rr` — sampled-bad
    (lower) fraction `≤ ε/4`, upper-bad fraction `≤ ε/8`,
    subfamily-bad `≤ ε/8` — selector-band clause on
    two-sided-good ∧ B coins (`A = 0`, `B = 1`), and
    interpolator-reading clause on the same coins (window
    positioning included).  The `ε/8 + ε/8` split is exactly
    what makes the upper tail fold into the subfamily-good
    set `B' = B ∧ ¬UpperBad` at `≤ ε/4` in the reduction.

  DISCHARGED reductions (by application only): `ProductCoin75 →
  Mint73.ComposedPointwise73` (Mint74's `perStep_correct74` and
  `near_fires74` on the two-sided-good coins; upper tail folded
  into `B'` by Mint73's `union_bound73`) → `Mint72.OneStep72`
  (Mint73 `onestep73_of_composed73`) → the Mint54 chain
  (assembly / Tilde / corrected CAPP via Mint72's
  re-application); error arithmetic `ε/8 + ε/8 + ε/4`
  (band + upper + sampled, subsumed in the two `ε/4` bounds of
  `ComposedPointwise73`).

  Verdict: PARTIAL with named sub-field `ProductCoin75`
  (balanced two-sided coin map + selector band + window
  positioning; the analytic tails themselves are discharged).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint74
import FrontierB3bMint48

open Filter Classical

namespace FrontierB3bMint

namespace Mint75

/-- The complemented input: `¬x` coordinate-wise. -/
def complOf75 {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

/-- DISCHARGED: complemented weight plus weight is `n`. -/
theorem weight_compl_add75 {n : Nat} (x : Fin n → Bool) :
    Mint43.weight (complOf75 x) + Mint43.weight x = n := by
  unfold Mint43.weight complOf75
  rw [← Finset.sum_add_distrib]
  trans ∑ _i : Fin n, 1
  · apply Finset.sum_congr rfl
    intro i _
    cases hb : x i <;> simp
  · simp

/-- DISCHARGED: complemented weight is `n − weight x`. -/
theorem weight_compl75 {n : Nat} (x : Fin n → Bool) :
    Mint43.weight (complOf75 x) = n - Mint43.weight x := by
  have h := weight_compl_add75 x
  omega

/-- DISCHARGED: complemented sample weight plus sample weight is `s`. -/
theorem sampleWeight_compl_add75 {n s : Nat} (x : Fin n → Bool)
    (σ : Fin s → Fin n) :
    Mint46.sampleWeight (complOf75 x) σ + Mint46.sampleWeight x σ = s := by
  unfold Mint46.sampleWeight complOf75
  rw [← Finset.sum_add_distrib]
  trans ∑ _i : Fin s, 1
  · apply Finset.sum_congr rfl
    intro i _
    cases hb : x (σ i) <;> simp
  · simp

/-- DISCHARGED: complemented sample weight is `s − sampleWeight x`. -/
theorem sampleWeight_compl75 {n s : Nat} (x : Fin n → Bool)
    (σ : Fin s → Fin n) :
    Mint46.sampleWeight (complOf75 x) σ = s - Mint46.sampleWeight x σ := by
  have h := sampleWeight_compl_add75 x σ
  omega

/-- The UPPER sampled-bad predicate: the sampled mean is at least
`a = √10·√(ln 1/ε)` above the true mean.  Mint57's window
(`SampleBad73`) is the mirror (lower) tail; this is the NEAR
band's upper side, folded in by complementation below. -/
noncomputable def UpperBad75 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  (Mint43.weight x : ℝ) / n +
      (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n ≤
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ)

/-- The two-sided band-bad predicate: lower tail or upper tail. -/
def BandBad75 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  Mint73.SampleBad73 n x ε σ ∨ UpperBad75 n x ε σ

/-- DISCHARGED (the fold-in): the upper tail of `x` is exactly the
lower tail of the complemented input `¬x` — `sampleWeight` and
`weight` complement to `s −` / `n −`, so the two inequalities
coincide by linear arithmetic. -/
theorem upper_iff75 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    UpperBad75 n x ε σ ↔ Mint73.SampleBad73 n (complOf75 x) ε σ := by
  unfold UpperBad75 Mint73.SampleBad73
  have hs : (0 : ℝ) < ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
    exact_mod_cast Mint57.ceilDiv10_pos hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsw := sampleWeight_compl75 (s := Mint57.ceilDiv10 n) x σ
  have hswle : Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 n := by
    have h := sampleWeight_compl_add75 x σ
    omega
  have hw := weight_compl75 x
  have hwle : Mint43.weight x ≤ n := by
    have h := weight_compl_add75 x
    omega
  rw [hsw, hw, Nat.cast_sub hswle, Nat.cast_sub hwle]
  have h1 : ((Mint57.ceilDiv10 n : ℝ) - (Mint46.sampleWeight x σ : ℝ)) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) =
      1 - (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
    rw [sub_div, div_self hs.ne']
  have h2 : ((n : ℝ) - (Mint43.weight x : ℝ)) / (n : ℝ) =
      1 - (Mint43.weight x : ℝ) / (n : ℝ) := by
    rw [sub_div, div_self hnR.ne']
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- DISCHARGED (the upper tail, canonical sample space): Mint57's
lower bound applied to `¬x` — the upper-bad fraction is also
`≤ ε/4`.  This is the fold-in of the NEAR band's upper side. -/
theorem upperWindow75 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => UpperBad75 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 := by
  have hfil : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => UpperBad75 n x ε σ) =
      (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint73.SampleBad73 n (complOf75 x) ε σ) :=
    Finset.filter_congr (fun σ _ => upper_iff75 n hn x ε σ)
  rw [hfil]
  exact Mint73.sampleWindow73 n hn (complOf75 x) ε hε0 hε4

/-- DISCHARGED (the two-sided band window, canonical sample space):
lower `ε/4` plus upper `ε/4` — band-bad fraction `≤ ε/2`. -/
theorem bandWindow75 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => BandBad75 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 2 := by
  have hD : (0 : ℝ) < ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
    pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hsub : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => BandBad75 n x ε σ) ⊆
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint73.SampleBad73 n x ε σ)) ∪
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => UpperBad75 n x ε σ)) := by
    intro σ hσ
    unfold BandBad75 at hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    exact hσ
  have hcard : ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => BandBad75 n x ε σ)).card ≤
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint73.SampleBad73 n x ε σ)).card +
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => UpperBad75 n x ε σ)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hlow := Mint73.sampleWindow73 n hn x ε hε0 hε4
  have hup := upperWindow75 n hn x ε hε0 hε4
  have hcardR : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => BandBad75 n x ε σ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint73.SampleBad73 n x ε σ)).card : ℝ) +
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => UpperBad75 n x ε σ)).card : ℝ) := by
    exact_mod_cast hcard
  have hreal : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => BandBad75 n x ε σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤
      ((((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => Mint73.SampleBad73 n x ε σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n))) +
      ((((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => UpperBad75 n x ε σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n))) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcardR hD.le
  linarith [hlow, hup, hreal]

/-- DISCHARGED: two-sided-good means the sampled mean lies in the
open band around the true mean — pure negation arithmetic. -/
theorem bandGood75_imp75 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬BandBad75 n x ε σ) :
    (Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n <
      (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n := by
  obtain ⟨h1, h2⟩ := not_or.mp h
  unfold Mint73.SampleBad73 at h1
  unfold UpperBad75 at h2
  exact ⟨not_le.mp h1, not_le.mp h2⟩

/-- DISCHARGED (the interpolator reading, conditional on window
coverage): Mint48's exact interpolation with the weight-threshold
profile `c i = [j ≤ k+i]` reads `thrBit j x` on every input of
weight `k+i` in the window (monomial degree `< r`) — `thrBit`
depends only on the weight.  The window POSITIONING itself
(per-`r` window containing the true weight) is named in
`ProductCoin75` below. -/
theorem interp_read75 {n r k j : Nat} (hr : 0 < r) (hk : k + r ≤ n) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ := Mint48.interpEngine n r k hr hk
    (fun i => if j ≤ k + i.val then (1 : ZMod 2) else 0)
  refine ⟨G, hdeg, ?_⟩
  intro x i h
  rw [hval x i h]
  simp only [Mint43.thrBit, h]

/-- DISCHARGED (one-sided sampling window, Mint73 by application):
the lower tail only — the upper tail is `upperWindow75` above. -/
theorem sampleWindow75 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint73.SampleBad73 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint73.sampleWindow73 n hn x ε hε0 hε4

/-- NAMED SUB-FIELD `ProductCoin75 Dfun` (NOT discharged): the
product-coin composed-gate construction with BOTH tails balanced
over the queried coin map — sampled-bad (lower) fraction `≤ ε/4`,
upper-bad fraction `≤ ε/8`, subfamily-bad `≤ ε/8` — selector-band
clause on two-sided-good ∧ B coins (`A r j = 0`, `B r j = 1`),
and interpolator-reading clause on the same coins (window
positioning included: the per-`r` window contains the true
weight, so `G r j = thrBit j x` by `interp_read75`'s profile).
The `ε/8 + ε/8` split is what folds the upper tail into the
subfamily-good set at `≤ ε/4` in the reduction below. -/
def ProductCoin75 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (A B G : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (A r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (B r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (G r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin Rr → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => UpperBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬BandBad75 n x ε (σOf r) → Bset r →
            (A r j).eval (oneHotVec x) = 0 ∧ (B r j).eval (oneHotVec x) = 1) ∧
          (∀ r, ¬BandBad75 n x ε (σOf r) → Bset r →
            (G r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `ProductCoin75` implies Mint73's
`ComposedPointwise73` — the upper tail is folded into the
subfamily-good set `B' = Bset ∧ ¬UpperBad` (bad fraction
`≤ ε/8 + ε/8 = ε/4` by Mint73's `union_bound73`), and on
`¬SampleBad ∧ B'` coins the two-sided band and reading clauses
feed Mint74's `perStep_correct74` / `near_fires74`. -/
theorem composedPointwise73_of_productCoin75 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin75 Dfun) : Mint73.ComposedPointwise73 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨Rr, hRr, A, B, G, σOf, hAdeg, hBdeg, hGdeg, hPdeg, hper⟩ :=
    hP n ε hn hε0 hε4
  refine ⟨Rr, hRr, fun r j => Mint74.ComposedGate74 (A r j) (B r j) (G r j), σOf,
    fun r j => hPdeg r j, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, hSfrac, hUfrac, hband, hread⟩ := hper j hj x
  refine ⟨fun r => Bset r ∧ ¬UpperBad75 n x ε (σOf r),
    by infer_instance, ?_, hSfrac, ?_⟩
  · have hsub : (Finset.univ.filter
        (fun r => ¬(fun r => Bset r ∧ ¬UpperBad75 n x ε (σOf r)) r)) ⊆
      (Finset.univ.filter (fun r => ¬Bset r)) ∪
      (Finset.univ.filter (fun r => UpperBad75 n x ε (σOf r))) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hr ⊢
      have h1 := not_and_or.mp hr
      simpa using h1
    have hcard : (Finset.univ.filter
          (fun r => ¬(fun r => Bset r ∧ ¬UpperBad75 n x ε (σOf r)) r)).card ≤
        (Finset.univ.filter (fun r => ¬Bset r)).card +
          (Finset.univ.filter (fun r => UpperBad75 n x ε (σOf r))).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcardR : (((Finset.univ.filter
          (fun r => ¬(fun r => Bset r ∧ ¬UpperBad75 n x ε (σOf r)) r)).card : ℝ) /
          (Rr : ℝ)) ≤
        (((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) +
          (((Finset.univ.filter (fun r => UpperBad75 n x ε (σOf r))).card : ℝ) /
            (Rr : ℝ)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
        (by exact_mod_cast hRr.le)
    have hsum : (((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => UpperBad75 n x ε (σOf r))).card : ℝ) /
          (Rr : ℝ)) ≤ ε / 4 :=
      le_trans (add_le_add hBfrac hUfrac) (le_of_eq (by ring))
    exact hcardR.trans hsum
  · intro r hS hB'
    have hBand : ¬BandBad75 n x ε (σOf r) := not_or.mpr ⟨hS, hB'.2⟩
    obtain ⟨hA, hBv⟩ := hband r hBand hB'.1
    exact Mint74.perStep_correct74 (A r j) (B r j) (G r j) (oneHotVec x)
      (Mint43.thrBit j x) (Mint74.near_fires74 (A r j) (B r j) (oneHotVec x) hA hBv)
      (hread r hBand hB'.1)

/-- DISCHARGED (reduction, by application): `ProductCoin75` gives
Mint72's one-step field — via `composedPointwise73_of_productCoin75`
and Mint73 `onestep73_of_composed73`. -/
theorem onestep72_of_productCoin75 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin75 Dfun) : Mint72.OneStep72 Dfun :=
  Mint73.onestep73_of_composed73
    (composedPointwise73_of_productCoin75 hP)

/-- DISCHARGED (three-term band error arithmetic): subfamily
`ε/8` + upper tail `ε/8` fold to `ε/4`, plus sampled lower
`ε/4` — the two `ε/4` bounds of `ComposedPointwise73`. -/
theorem band_error75 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 ∧ ε / 2 < ε := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- DISCHARGED (reduction, by application): union bound for
bad-coin fractions (Mint73 `union_bound73`). -/
theorem union_bound75 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.union_bound73 hRr P Q

/-- DISCHARGED (reduction, by application): good fraction
`≥ 1 − (a+b)` (Mint73 `good_fraction73`). -/
theorem good_fraction75 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.good_fraction73 hRr P Q hp hq

/-- DISCHARGED (reduction, by application): geometric error tail
(Mint73 `geom_tail73`). -/
theorem geom_tail75 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint73.geom_tail73 ε hε k

/-- DISCHARGED (reduction, by application): explicit two-layer
error composition `δ + δ/4 = (5/4)δ` (Mint73 `two_layer_error73`). -/
theorem two_layer_error75 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε :=
  Mint73.two_layer_error73 h

/-- DISCHARGED (reduction, by application): the degree budget
at sharp `200·C·√(n·(L+30))` (Mint73). -/
theorem degree_budget75_of_construction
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
base bound, the base families, and `ProductCoin75` reassemble
the named probabilistic construction — via Mint72's
`construction72_of_parts` with `onestep72_of_productCoin75`. -/
theorem construction75_of_parts {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin75 Dfun) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint72.construction72_of_parts
    ⟨Dfun, C, hC, hrec, hbase, hbasefam, onestep72_of_productCoin75 hprod⟩

/-- DISCHARGED: product-coin construction plus budgets give the
recursive construction (Mint72 by application). -/
theorem recursive75_of_productCoin75 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin75 Dfun) :
    Mint46.AW15_RecursiveConstruction :=
  Mint72.recursive72_of_construction
    (construction75_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
sharp AW15 form (Mint72 by application). -/
theorem sharp75_of_productCoin75 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin75 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint72.sharp72_of_construction
    (construction75_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give
whole-cube assembly (Mint72 via Mint54 by application). -/
theorem assembly75_of_productCoin75 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin75 Dfun) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint72.assembly72_of_construction hγ
    (construction75_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give
Mint27's Tilde engine (Mint72 via Mint54 by application). -/
theorem tilde75_of_productCoin75 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin75 Dfun) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint72.tilde72_of_construction hγ
    (construction75_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED (concluding binding): product-coin construction
plus budgets give Mint32's corrected CAPP (Mint72 via Mint54 by
application). -/
theorem synthesis75_of_productCoin75 {γ ε : ℝ}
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
    (hprod : ProductCoin75 Dfun) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint72.synthesis72_of_construction hε0 hε1 hγ0 hγ W0
    (construction75_of_parts hC hrec hbase hbasefam hprod)

/-- Verdict record for Mint75 (content-carrying): the upper tail
(folded in by complementation), the two-sided band window, the
window-conditioned interpolator reading, the band arithmetic,
and the two discharged chain reductions (`ProductCoin75 →
ComposedPointwise73 → OneStep72`) hold independently of the
named field. -/
theorem mint75_verdict :
    Mint46.AW15_InterpEngine ∧
    Mint47.AW15_BinomDetOne ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool), ∀ (ε : ℝ),
      0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => UpperBad75 n x ε σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool), ∀ (ε : ℝ),
      0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => BandBad75 n x ε σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 2) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 ∧ ε / 2 < ε) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin75 Dfun → Mint73.ComposedPointwise73 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin75 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨Mint48.interpEngine, Mint73.binomDetOne73,
   fun n hn x ε h0 h4 => upperWindow75 n hn x ε h0 h4,
   fun n hn x ε h0 h4 => bandWindow75 n hn x ε h0 h4,
   fun _ε hε hε4 => band_error75 hε hε4,
   fun _ h => composedPointwise73_of_productCoin75 h,
   fun _ h => onestep72_of_productCoin75 h⟩

#print axioms weight_compl75
#print axioms sampleWeight_compl75
#print axioms upper_iff75
#print axioms upperWindow75
#print axioms bandWindow75
#print axioms bandGood75_imp75
#print axioms interp_read75
#print axioms sampleWindow75
#print axioms composedPointwise73_of_productCoin75
#print axioms onestep72_of_productCoin75
#print axioms band_error75
#print axioms construction75_of_parts
#print axioms recursive75_of_productCoin75
#print axioms sharp75_of_productCoin75
#print axioms assembly75_of_productCoin75
#print axioms synthesis75_of_productCoin75
#print axioms mint75_verdict

end Mint75

end FrontierB3bMint
