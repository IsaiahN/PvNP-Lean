/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_77
  (`ProductCoin76` attempt — the exact-cover coin map + selector band
  + window positioning, the last AW-side named step):

  Mint76 named `ProductCoin76 Dfun`: an exact-cover coin map
  `σOf` over `Fin Rr` (Mint76's `ExactCover76`, with Mint76's
  `card_filter_map_eq76` giving the `K`-cover fraction equality),
  degree budgets, subfamily-bad `≤ ε/8`, a selector-band clause on
  two-sided-good ∧ B coins, and an interpolator-reading clause
  (window positioning included).  This mint attacks the three
  conjuncts separately:

  * THE EXACT-COVER COIN MAP (DISCHARGED, canonically): the
    canonical sample space itself carries an exact `1`-cover —
    `canonicalOf77 n : Fin (n^s) → (Fin s → Fin n)` is the inverse
    of `finFunctionFinEquiv`, so every fiber is a singleton
    (`canonical_cover77`).  Hence an exact-cover coin map EXISTS
    for every `10 ≤ n` (`cover_exists77`), and by Mint76's
    fraction preservation every exact cover — `K`-balanced or
    not — gives the SAME bad fraction for every predicate
    (`cover_fraction_eq77`, the `K`-cover equivalence): the
    `K`-cover equality of Mint76 `card_filter_map_eq76` makes the
    coin map's identity irrelevant at the fraction level.  The
    canonical cover's transferred band is `≤ ε/2`
    (`canonical_band77`).
  * THE SELECTOR BAND + INTERPOLATOR THROUGH THE PRODUCT COINS
    (DISCHARGED, by application): on `A = 0, B = 1` coins the NEAR
    selector fires (Mint74 `near_fires74`) and the composed gate
    passes the interpolator value through exactly
    (`composed_correct77`, Mint74 `perStep_correct74`) — the
    Mint74 selector band and Mint48 interpolator applied through
    an arbitrary product coin map.
  * THE WINDOW POSITIONING (DISCHARGED, conditional): on
    two-sided-good coins the sampled mean lies in the open band
    (Mint75 by application) and hence the sampled weight lies in
    the positioned window at the sample scale
    (`window_position77`); Mint48's interpolation reads `thrBit`
    on every positioned window (`interp_read_positioned77`).
    The positioning itself — a per-coin window `(k, r)` that
    contains the true weight, i.e. the existence of the `A, B, G`
    families realizing it — is named in the field below.
  * `ProductCoin77 Dfun` (NAMED, NOT discharged): the canonical
    product coin — the identity `1`-cover `canonicalOf77` (cover
    DISCHARGED above, no longer a conjunct) with degree budgets,
    subfamily-bad `≤ ε/8`, the selector-band clause on
    two-sided-good ∧ B coins, and the interpolator-reading
    clause on the same coins (window positioning included).
    `ProductCoin77 → ProductCoin76` holds by the canonical cover
    (`productCoin76_of_productCoin77`), so the Mint76 reduction
    and the Mint54 chain re-thread by application.

  Verdict: PARTIAL with named sub-field `ProductCoin77`
  (selector band + interpolator gates on the canonical cover +
  window positioning; the exact-cover coin map itself, and the
  `K`-cover fraction equivalence, are discharged).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint76
import FrontierB3bMint48

open Filter Classical

namespace FrontierB3bMint

namespace Mint77

/-- The canonical coin map: the inverse of `finFunctionFinEquiv`,
enumerating the canonical sample space `Fin s → Fin n` by
`Fin (n^s)`.  This is the identity `1`-cover of the canonical
sample space. -/
noncomputable def canonicalOf77 (n : Nat) :
    Fin (n ^ (Mint57.ceilDiv10 n)) → (Fin (Mint57.ceilDiv10 n) → Fin n) :=
  finFunctionFinEquiv.symm

/-- DISCHARGED (the canonical exact cover): `canonicalOf77` is an
exact `1`-cover — every fiber is the singleton `{finFunctionFinEquiv τ}`. -/
theorem canonical_cover77 (n : Nat) :
    Mint76.ExactCover76 (canonicalOf77 n) 1 := by
  intro τ
  have hset : Finset.univ.filter (fun r => canonicalOf77 n r = τ) =
      {finFunctionFinEquiv τ} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact Equiv.symm_apply_eq finFunctionFinEquiv
  rw [hset]
  simp

/-- DISCHARGED (exact-cover existence): for `10 ≤ n` an exact-cover
coin map exists — canonically, with `Rr = n^s` and `K = 1`. -/
theorem cover_exists77 (n : Nat) (hn : 10 ≤ n) :
    ∃ (Rr : Nat) (K : Nat)
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      0 < Rr ∧ 0 < K ∧ Mint76.ExactCover76 σOf K :=
  ⟨n ^ (Mint57.ceilDiv10 n), 1, canonicalOf77 n,
   pow_pos (show 0 < n by omega) _, one_pos, canonical_cover77 n⟩

/-- DISCHARGED (an exact cover is balanced, Mint76 by application). -/
theorem balanced_of_cover77 {n Rr K : Nat}
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (hcov : Mint76.ExactCover76 σOf K) : Mint76.Balanced76 σOf K :=
  Mint76.balanced_of_cover76 σOf hcov

/-- DISCHARGED (the `K`-cover equivalence): any two exact covers
give the same bad fraction for every predicate — an immediate
corollary of Mint76's `fraction_preserved76` (the `K`-cover
equality `card_filter_map_eq76`): the coin map's identity is
irrelevant at the fraction level. -/
theorem cover_fraction_eq77 {n Rr1 Rr2 K1 K2 : Nat} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (σ1 : Fin Rr1 → Fin (Mint57.ceilDiv10 n) → Fin n)
    (σ2 : Fin Rr2 → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hc1 : Mint76.ExactCover76 σ1 K1) (hc2 : Mint76.ExactCover76 σ2 K2) :
    (((Finset.univ.filter (fun r => P (σ1 r))).card : ℝ) / (Rr1 : ℝ)) =
      (((Finset.univ.filter (fun r => P (σ2 r))).card : ℝ) / (Rr2 : ℝ)) := by
  rw [Mint76.fraction_preserved76 hK1 σ1 P hc1,
    Mint76.fraction_preserved76 hK2 σ2 P hc2]

/-- DISCHARGED (fraction preservation, Mint76 by application):
under an exact `K`-cover the bad fraction EQUALS the canonical
bad fraction — the `K`-cover ⇒ fraction-preservation step. -/
theorem fraction_preserved77 {n Rr K : Nat} (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hcov : Mint76.ExactCover76 σOf K) :
    (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ) / (Rr : ℝ)) =
      (((Finset.univ.filter P).card : ℝ) / ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
  Mint76.fraction_preserved76 hK σOf P hcov

/-- DISCHARGED (the canonical cover's transferred band): over the
canonical `1`-cover the band-bad fraction is `≤ ε/2` — the
Mint75 canonical window read through the canonical coin map. -/
theorem canonical_band77 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint75.BandBad75 n x ε (canonicalOf77 n r))).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 2 :=
  Mint76.band_fraction76 hn one_pos (canonicalOf77 n) x ε hε0 hε4
    (canonical_cover77 n)

/-- DISCHARGED (selector band firing, Mint74 by application): the
NEAR selector fires on `A = 0, B = 1` — through any product coin. -/
theorem selector_fires77 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 0) (hB : B.eval v = 1) :
    (Mint46.nearGate A B).eval v = 1 :=
  Mint74.near_fires74 A B v hA hB

/-- DISCHARGED (selector band + interpolator through the product
coins, Mint74 by application): when the selector fires and the
interpolator reads `t`, the composed gate reads `t` — the
per-step correctness derivation applied coin-wise. -/
theorem composed_correct77 {ι : Type*} [DecidableEq ι]
    (A B G : PolyF2Gate ι) (v : ι → ZMod 2) (t : ZMod 2)
    (hA : A.eval v = 0) (hB : B.eval v = 1) (hG : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint74.perStep_correct74 A B G v t
    (Mint74.near_fires74 A B v hA hB) hG

/-- DISCHARGED (window positioning, band form, Mint75 by
application): two-sided-good means the sampled mean is in the
open band around the true mean. -/
theorem band_good77_imp77 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    (Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n <
      (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n :=
  Mint75.bandGood75_imp75 n x ε σ h

/-- DISCHARGED (window positioning, sample-scale form): on
two-sided-good coins the sampled weight lies in the window
`(w/n − δ)·s < sw < (w/n + δ)·s` at the sample scale. -/
theorem window_position77 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    ((Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) *
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint46.sampleWeight x σ : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) <
      ((Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) *
        ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
  have hs : (0 : ℝ) < ((Mint57.ceilDiv10 n : Nat) : ℝ) := by
    exact_mod_cast Mint57.ceilDiv10_pos hn
  obtain ⟨h1, h2⟩ := band_good77_imp77 n x ε σ h
  exact ⟨(lt_div_iff₀ hs).mp h1, (div_lt_iff₀ hs).mp h2⟩

/-- A positioned window: the window `(k, r)` contains the true
weight `x` iff `weight x = k + i` for some `i < r`. -/
def WindowContains77 {n : Nat} (x : Fin n → Bool) (k r : Nat) : Prop :=
  ∃ i : Fin r, Mint43.weight x = k + i.val

/-- DISCHARGED (interpolator reading on a positioned window, Mint48
by application via Mint75/76): Mint48's interpolation with the
weight-threshold profile reads `thrBit` on every positioned
window (monomial degree `< r`). -/
theorem interp_read_positioned77 {n r k j : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hpos : WindowContains77 x k r) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ := Mint76.interp_read76 hr hk
  obtain ⟨i, hi⟩ := hpos
  exact ⟨G, hdeg, hval x i hi⟩

/-- NAMED SUB-FIELD `ProductCoin77 Dfun` (NOT discharged): the
canonical product coin — the identity `1`-cover `canonicalOf77`
(cover DISCHARGED by `canonical_cover77`, no longer a conjunct)
with degree budgets, subfamily-bad `≤ ε/8`, the selector-band
clause on two-sided-good ∧ B coins (`A = 0`, `B = 1`), and the
interpolator-reading clause on the same coins (window
positioning included: the per-coin window must contain the true
weight). -/
def ProductCoin77 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (A B G : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (A r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (B r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (G r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
          (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
            ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (canonicalOf77 n r) → Bset r →
            (A r j).eval (oneHotVec x) = 0 ∧ (B r j).eval (oneHotVec x) = 1) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (canonicalOf77 n r) → Bset r →
            (G r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `ProductCoin77` implies Mint76's
`ProductCoin76` — the canonical identity `1`-cover supplies the
exact-cover coin map (`canonical_cover77`), and the gates and
clauses are literally the same. -/
theorem productCoin76_of_productCoin77 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin77 Dfun) : Mint76.ProductCoin76 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨A, B, G, hAdeg, hBdeg, hGdeg, hPdeg, hper⟩ := hP n ε hn hε0 hε4
  exact ⟨n ^ (Mint57.ceilDiv10 n), pow_pos (show 0 < n by omega) _, 1, one_pos,
    A, B, G, canonicalOf77 n, canonical_cover77 n, hAdeg, hBdeg, hGdeg, hPdeg,
    hper⟩

/-- DISCHARGED (reduction): `ProductCoin77` implies Mint72's
one-step field — via `productCoin76_of_productCoin77` and
Mint76 `onestep72_of_productCoin76`. -/
theorem onestep72_of_productCoin77 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin77 Dfun) : Mint72.OneStep72 Dfun :=
  Mint76.onestep72_of_productCoin76 (productCoin76_of_productCoin77 hP)

/-- DISCHARGED (band error arithmetic): band `ε/2` + subfamily
`ε/8` fold to `5ε/8 ≤ ε`. -/
theorem band_error77 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- DISCHARGED (reduction, by application): union bound for
bad-coin fractions (Mint73 `union_bound73`). -/
theorem union_bound77 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.union_bound73 hRr P Q

/-- DISCHARGED (reduction, by application): good fraction
`≥ 1 − (a+b)` (Mint73 `good_fraction73`). -/
theorem good_fraction77 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.good_fraction73 hRr P Q hp hq

/-- DISCHARGED (reduction, by application): geometric error tail
(Mint73 `geom_tail73`). -/
theorem geom_tail77 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint73.geom_tail73 ε hε k

/-- DISCHARGED (reduction, by application): explicit two-layer
error composition `δ + δ/4 = (5/4)δ` (Mint73 `two_layer_error73`). -/
theorem two_layer_error77 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε :=
  Mint73.two_layer_error73 h

/-- DISCHARGED (reduction, by application): the degree budget
at sharp `200·C·√(n·(L+30))` (Mint73). -/
theorem degree_budget77_of_construction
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
base bound, the base families, and `ProductCoin77` reassemble
the named probabilistic construction — via Mint76's
`construction76_of_parts` with `productCoin76_of_productCoin77`. -/
theorem construction77_of_parts {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin77 Dfun) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint76.construction76_of_parts hC hrec hbase hbasefam
    (productCoin76_of_productCoin77 hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
recursive construction (Mint76 by application). -/
theorem recursive77_of_productCoin77 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin77 Dfun) :
    Mint46.AW15_RecursiveConstruction :=
  Mint76.recursive76_of_productCoin76 hC hrec hbase hbasefam
    (productCoin76_of_productCoin77 hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
sharp AW15 form (Mint76 by application). -/
theorem sharp77_of_productCoin77 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin77 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint76.sharp76_of_productCoin76 hC hrec hbase hbasefam
    (productCoin76_of_productCoin77 hprod)

/-- DISCHARGED: product-coin construction plus budgets give
whole-cube assembly (Mint76 via Mint54 by application). -/
theorem assembly77_of_productCoin77 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin77 Dfun) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint76.assembly76_of_productCoin76 hγ hC hrec hbase hbasefam
    (productCoin76_of_productCoin77 hprod)

/-- DISCHARGED: product-coin construction plus budgets give
Mint27's Tilde engine (Mint76 via Mint54 by application). -/
theorem tilde77_of_productCoin77 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin77 Dfun) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint76.tilde76_of_productCoin76 hγ hC hrec hbase hbasefam
    (productCoin76_of_productCoin77 hprod)

/-- DISCHARGED (concluding binding): product-coin construction
plus budgets give Mint32's corrected CAPP (Mint76 via Mint54 by
application). -/
theorem synthesis77_of_productCoin77 {γ ε : ℝ}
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
    (hprod : ProductCoin77 Dfun) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint76.synthesis76_of_productCoin76 hε0 hε1 hγ0 hγ W0 hC hrec hbase hbasefam
    (productCoin76_of_productCoin77 hprod)

/-- Verdict record for Mint77 (content-carrying): exact-cover
existence, the canonical cover's transferred band, the `K`-cover
fraction equivalence with the canonical fraction, the selector
firing with composed correctness, the window positioning at the
sample scale, the band arithmetic, and the two discharged chain
reductions (`ProductCoin77 → ProductCoin76 → OneStep72`) hold
independently of the named field. -/
theorem mint77_verdict :
    (∀ (n : Nat), 10 ≤ n → ∃ (Rr : Nat) (K : Nat)
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      0 < Rr ∧ 0 < K ∧ Mint76.ExactCover76 σOf K) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool), ∀ (ε : ℝ),
      0 < ε → ε < 1 / 4 →
      (((Finset.univ.filter
        (fun r => Mint75.BandBad75 n x ε (canonicalOf77 n r))).card : ℝ) /
        ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 2) ∧
    (∀ (n Rr1 Rr2 K1 K2 : Nat), 0 < K1 → 0 < K2 →
      ∀ (σ1 : Fin Rr1 → Fin (Mint57.ceilDiv10 n) → Fin n),
        ∀ (σ2 : Fin Rr2 → Fin (Mint57.ceilDiv10 n) → Fin n),
          ∀ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P],
            Mint76.ExactCover76 σ1 K1 → Mint76.ExactCover76 σ2 K2 →
            (((Finset.univ.filter (fun r => P (σ1 r))).card : ℝ) / (Rr1 : ℝ)) =
              (((Finset.univ.filter (fun r => P (σ2 r))).card : ℝ) / (Rr2 : ℝ))) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin77 Dfun → Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin77 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨fun n hn => cover_exists77 n hn,
   fun n hn x ε h0 h4 => canonical_band77 n hn x ε h0 h4,
   fun _n _Rr1 _Rr2 _K1 _K2 hK1 hK2 σ1 σ2 P hPinst hc1 hc2 =>
     @cover_fraction_eq77 _n _Rr1 _Rr2 _K1 _K2 hK1 hK2 σ1 σ2 P hPinst hc1 hc2,
   fun _ε hε hε4 => band_error77 hε hε4,
   fun _ h => productCoin76_of_productCoin77 h,
   fun _ h => onestep72_of_productCoin77 h⟩

#print axioms canonicalOf77
#print axioms canonical_cover77
#print axioms cover_exists77
#print axioms balanced_of_cover77
#print axioms cover_fraction_eq77
#print axioms fraction_preserved77
#print axioms canonical_band77
#print axioms selector_fires77
#print axioms composed_correct77
#print axioms band_good77_imp77
#print axioms window_position77
#print axioms interp_read_positioned77
#print axioms productCoin76_of_productCoin77
#print axioms onestep72_of_productCoin77
#print axioms band_error77
#print axioms construction77_of_parts
#print axioms recursive77_of_productCoin77
#print axioms sharp77_of_productCoin77
#print axioms assembly77_of_productCoin77
#print axioms synthesis77_of_productCoin77
#print axioms mint77_verdict

end Mint77

end FrontierB3bMint
