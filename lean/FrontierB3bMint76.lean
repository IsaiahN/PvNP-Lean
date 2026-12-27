/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_76
  (`ProductCoin75` attempt — the balanced two-sided coin-map
  transfer, the last AW-side step):

  Mint75 named `ProductCoin75 Dfun` with the two-sided band
  (`BandBad75 = SampleBad73 ∨ UpperBad75`), the selector-band
  clause, and the interpolator-reading clause (window positioning
  included), and discharged the analytic tails on the CANONICAL
  sample space (`upperWindow75` by complementation, `bandWindow75`
  at `≤ ε/2`) plus the window-conditioned reading
  (`interp_read75`).  What Mint75 left was the balancedness
  bookkeeping: transferring the canonical two-sided tails onto
  an arbitrary queried coin map `σOf : Fin Rr → (Fin s → Fin n)`.
  This mint discharges that change-of-measure step under the
  natural balance hypotheses:

  * FIBER MULTIPLICATION (DISCHARGED): for a `K`-balanced coin map
    (`Balanced76`: every fiber has card `≤ K`), the bad-filter
    card over `Fin Rr` is `≤ K` times the canonical bad-filter
    card (`card_filter_map_le76`), by summing the fiber
    decomposition `∑_τ ∑_{r : σOf r = τ} 1 = ∑_r 1` (Mint73's
    product-coin encoding pattern: filter-card multiplication).
    For an exact `K`-cover (`ExactCover76`: every fiber has card
    exactly `K`) this is an equality (`card_filter_map_eq76`).
  * FRACTION PRESERVATION (DISCHARGED): under an exact `K`-cover
    the bad fraction over `Fin Rr` EQUALS the canonical bad
    fraction (`fraction_preserved76`, using `Rr = K · n^s` from
    the cover); under `K`-balance with `K · n^s ≤ Rr` the bad
    fraction is `≤` the canonical bound (`balanced_fraction76`).
    Applied to Mint75's two tails: upper `≤ ε/4`, lower `≤ ε/4`,
    band `≤ ε/2` over an arbitrary balanced `σOf`
    (`upper_fraction76`, `lower_fraction76`, `band_fraction76`).
  * SELECTOR BAND (DISCHARGED, Mint74 by application): the
    composed gate `ComposedGate74` fires on `A = 0, B = 1`
    (`selector_fires76`) and passes the interpolator value
    through exactly (`perStep76`).
  * WINDOW POSITIONING (DISCHARGED, conditional): two-sided-good
    means the sampled mean is in the open band (`band_good76_imp76`,
    Mint75 by application) and Mint48's interpolation reads
    `thrBit` on every positioned window (`interp_read76`, Mint75
    `interp_read75` by application).  The positioning itself
    (per-`r` window containing the true weight) is named in the
    field below.
  * `ProductCoin76 Dfun` (NAMED, NOT discharged): the two-sided
    product coin with the balance hypotheses DISCHARGED via the
    cover (`ExactCover76 σOf K` replaces the balanced-fraction
    conjuncts of `ProductCoin75`), degree budgets, subfamily-bad
    `≤ ε/8`, selector-band clause on two-sided-good ∧ B coins,
    and interpolator-reading clause (window positioning
    included).

  DISCHARGED reductions (by application only): `ProductCoin76 →
  Mint72.OneStep72` directly (band `≤ ε/2` + subfamily `≤ ε/8`
  give good fraction `≥ 1 − 5ε/8 ≥ 1 − ε`, pointwise correctness
  by Mint74's `perStep_correct74` / `near_fires74`, Mint73's
  `good_fraction73` pattern) → the Mint54 chain (assembly /
  Tilde / corrected CAPP via Mint72's re-application).

  Verdict: PARTIAL with named sub-field `ProductCoin76`
  (exact-cover coin map + selector band + window positioning;
  the change-of-measure transfer itself is discharged).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint75
import FrontierB3bMint48

open Filter Classical

namespace FrontierB3bMint

namespace Mint76

/-- A `K`-balanced coin map: every canonical sample `τ` has at
most `K` preimages under `σOf`.  This is the arbitrary-`σOf`
hypothesis under which the canonical tails transfer. -/
def Balanced76 {n Rr : Nat} (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (K : Nat) : Prop :=
  ∀ τ : Fin (Mint57.ceilDiv10 n) → Fin n,
    (Finset.univ.filter (fun r => σOf r = τ)).card ≤ K

/-- An exact `K`-cover coin map: every canonical sample has
exactly `K` preimages.  Implies `Rr = K · n^s` and exact
fraction preservation. -/
def ExactCover76 {n Rr : Nat} (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (K : Nat) : Prop :=
  ∀ τ : Fin (Mint57.ceilDiv10 n) → Fin n,
    (Finset.univ.filter (fun r => σOf r = τ)).card = K

/-- DISCHARGED: an exact cover is balanced. -/
theorem balanced_of_cover76 {n Rr K : Nat}
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (hcov : ExactCover76 σOf K) : Balanced76 σOf K :=
  fun τ => (hcov τ).le

/-- DISCHARGED (fiber sum): the indicator sum over a fiber is
the fiber card times the indicator at the fiber value. -/
theorem fiber_sum76 {n Rr : Nat} (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (τ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    ∑ r ∈ Finset.univ.filter (fun r => σOf r = τ),
        (if P (σOf r) then (1 : Nat) else 0) =
      (Finset.univ.filter (fun r => σOf r = τ)).card *
        (if P τ then (1 : Nat) else 0) := by
  have hterm : ∀ r ∈ Finset.univ.filter (fun r => σOf r = τ),
      (if P (σOf r) then (1 : Nat) else 0) = (if P τ then (1 : Nat) else 0) :=
    fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- DISCHARGED (filter-card multiplication, exact cover):
the bad-filter card over `Fin Rr` equals `K` times the canonical
bad-filter card — Mint73's product-coin encoding pattern. -/
theorem card_filter_map_eq76 {n Rr K : Nat}
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hcov : ExactCover76 σOf K) :
    (Finset.univ.filter (fun r => P (σOf r))).card =
      K * (Finset.univ.filter P).card := by
  calc (Finset.univ.filter (fun r => P (σOf r))).card
      = ∑ r ∈ Finset.univ, (if P (σOf r) then (1 : Nat) else 0) := by
        rw [Finset.card_filter]
    _ = ∑ τ ∈ Finset.univ, ∑ r ∈ Finset.univ.filter (fun r => σOf r = τ),
          (if P (σOf r) then (1 : Nat) else 0) :=
        (Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_univ (σOf r))
          (fun r => if P (σOf r) then (1 : Nat) else 0)).symm
    _ = ∑ τ ∈ Finset.univ, (Finset.univ.filter (fun r => σOf r = τ)).card *
          (if P τ then (1 : Nat) else 0) :=
        Finset.sum_congr rfl (fun τ _ => fiber_sum76 σOf P τ)
    _ = ∑ τ ∈ Finset.univ, K * (if P τ then (1 : Nat) else 0) :=
        Finset.sum_congr rfl (fun τ _ => by rw [hcov τ])
    _ = K * ∑ τ ∈ Finset.univ, (if P τ then (1 : Nat) else 0) := by
        rw [Finset.mul_sum]
    _ = K * (Finset.univ.filter P).card := by rw [Finset.card_filter]

/-- DISCHARGED (filter-card multiplication, arbitrary balanced
`σOf`): the bad-filter card is at most `K` times the canonical
bad-filter card. -/
theorem card_filter_map_le76 {n Rr K : Nat}
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hbal : Balanced76 σOf K) :
    (Finset.univ.filter (fun r => P (σOf r))).card ≤
      K * (Finset.univ.filter P).card := by
  calc (Finset.univ.filter (fun r => P (σOf r))).card
      = ∑ r ∈ Finset.univ, (if P (σOf r) then (1 : Nat) else 0) := by
        rw [Finset.card_filter]
    _ = ∑ τ ∈ Finset.univ, ∑ r ∈ Finset.univ.filter (fun r => σOf r = τ),
          (if P (σOf r) then (1 : Nat) else 0) :=
        (Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_univ (σOf r))
          (fun r => if P (σOf r) then (1 : Nat) else 0)).symm
    _ = ∑ τ ∈ Finset.univ, (Finset.univ.filter (fun r => σOf r = τ)).card *
          (if P τ then (1 : Nat) else 0) :=
        Finset.sum_congr rfl (fun τ _ => fiber_sum76 σOf P τ)
    _ ≤ ∑ τ ∈ Finset.univ, K * (if P τ then (1 : Nat) else 0) :=
        Finset.sum_le_sum (fun τ _ => Nat.mul_le_mul (hbal τ) le_rfl)
    _ = K * ∑ τ ∈ Finset.univ, (if P τ then (1 : Nat) else 0) := by
        rw [Finset.mul_sum]
    _ = K * (Finset.univ.filter P).card := by rw [Finset.card_filter]

/-- DISCHARGED: the canonical sample space has card `n^s`. -/
theorem card_univ76 (n : Nat) :
    (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).card =
      n ^ (Mint57.ceilDiv10 n) := by
  simp

/-- DISCHARGED: an exact `K`-cover has `Rr = K · n^s` (sum of
the fibers over the canonical sample space). -/
theorem Rr_eq_cover76 {n Rr K : Nat}
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (hcov : ExactCover76 σOf K) :
    Rr = K * (n ^ (Mint57.ceilDiv10 n)) := by
  have h := card_filter_map_eq76 σOf (fun _ => True) hcov
  simp at h
  exact h

/-- DISCHARGED (fraction preservation, exact cover): the bad
fraction over `Fin Rr` EQUALS the canonical bad fraction — the
change-of-measure identity for the two-sided coin map. -/
theorem fraction_preserved76 {n Rr K : Nat} (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hcov : ExactCover76 σOf K) :
    (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ) / (Rr : ℝ)) =
      (((Finset.univ.filter P).card : ℝ) / ((n : ℝ) ^ (Mint57.ceilDiv10 n))) := by
  have hcard := card_filter_map_eq76 σOf P hcov
  have htot := Rr_eq_cover76 σOf hcov
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hnum : (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ)) =
      (K : ℝ) * (((Finset.univ.filter P).card : ℝ)) := by
    rw [hcard]; push_cast; ring
  have hden : (Rr : ℝ) = (K : ℝ) * ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
    rw [htot]; push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ hK']

/-- DISCHARGED (fraction transfer, arbitrary balanced `σOf`):
if `K · n^s ≤ Rr` the bad fraction over `Fin Rr` is at most the
canonical bound. -/
theorem balanced_fraction76 {n Rr K : Nat} (hn : 10 ≤ n) (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hbal : Balanced76 σOf K) (hbig : K * (n ^ (Mint57.ceilDiv10 n)) ≤ Rr)
    {bound : ℝ} (hb : 0 ≤ bound)
    (hcanon : (((Finset.univ.filter P).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n))) ≤ bound) :
    (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ bound := by
  have hnum := card_filter_map_le76 σOf P hbal
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hRpos : (0 : ℝ) < (Rr : ℝ) := by
    have h1 : 0 < K * (n ^ (Mint57.ceilDiv10 n)) :=
      Nat.mul_pos hK (pow_pos (show 0 < n by omega) _)
    exact_mod_cast (h1.trans_le hbig)
  have h1 : (((Finset.univ.filter P).card : ℝ)) ≤ bound * ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
    (div_le_iff₀ hNpos).mp hcanon
  have hKnn : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK.le
  have h2 : (K : ℝ) * (((Finset.univ.filter P).card : ℝ)) ≤
      bound * ((K : ℝ) * ((n : ℝ) ^ (Mint57.ceilDiv10 n))) := by
    have h := mul_le_mul_of_nonneg_left h1 hKnn
    ring_nf at h ⊢
    exact h
  have hnumR : (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ)) ≤
      (K : ℝ) * (((Finset.univ.filter P).card : ℝ)) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hRpos]
  calc (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ))
      ≤ (K : ℝ) * (((Finset.univ.filter P).card : ℝ)) := hnumR
    _ ≤ bound * ((K : ℝ) * ((n : ℝ) ^ (Mint57.ceilDiv10 n))) := h2
    _ ≤ bound * (Rr : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hbig) hb

/-- DISCHARGED (canonical windows, Mint75 by application). -/
theorem upperWindow76 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint75.UpperBad75 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint75.upperWindow75 n hn x ε hε0 hε4

/-- DISCHARGED (canonical windows, Mint75 by application). -/
theorem lowerWindow76 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint73.SampleBad73 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint75.sampleWindow75 n hn x ε hε0 hε4

/-- DISCHARGED (canonical two-sided window, Mint75 by
application): band-bad fraction `≤ ε/2` on the canonical space. -/
theorem bandWindow76 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => Mint75.BandBad75 n x ε σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 2 :=
  Mint75.bandWindow75 n hn x ε hε0 hε4

/-- DISCHARGED (transfer of the upper tail to an exact-cover
`σOf`): upper-bad fraction `≤ ε/4` over `Fin Rr`. -/
theorem upper_fraction76 {n Rr K : Nat} (hn : 10 ≤ n) (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hcov : ExactCover76 σOf K) :
    (((Finset.univ.filter
      (fun r => Mint75.UpperBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4 :=
  calc (((Finset.univ.filter
        (fun r => Mint75.UpperBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ))
      = (((Finset.univ.filter
          (fun σ => Mint75.UpperBad75 n x ε σ)).card : ℝ) /
          ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
        fraction_preserved76 hK σOf (fun σ => Mint75.UpperBad75 n x ε σ) hcov
    _ ≤ ε / 4 := upperWindow76 n hn x ε hε0 hε4

/-- DISCHARGED (transfer of the lower tail to an exact-cover
`σOf`): sampled-bad fraction `≤ ε/4` over `Fin Rr`. -/
theorem lower_fraction76 {n Rr K : Nat} (hn : 10 ≤ n) (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hcov : ExactCover76 σOf K) :
    (((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4 :=
  calc (((Finset.univ.filter
        (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ))
      = (((Finset.univ.filter
          (fun σ => Mint73.SampleBad73 n x ε σ)).card : ℝ) /
          ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
        fraction_preserved76 hK σOf (fun σ => Mint73.SampleBad73 n x ε σ) hcov
    _ ≤ ε / 4 := lowerWindow76 n hn x ε hε0 hε4

/-- DISCHARGED (transfer of the two-sided band to an exact-cover
`σOf`): band-bad fraction `≤ ε/2` over `Fin Rr`. -/
theorem band_fraction76 {n Rr K : Nat} (hn : 10 ≤ n) (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hcov : ExactCover76 σOf K) :
    (((Finset.univ.filter
      (fun r => Mint75.BandBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 2 :=
  calc (((Finset.univ.filter
        (fun r => Mint75.BandBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ))
      = (((Finset.univ.filter
          (fun σ => Mint75.BandBad75 n x ε σ)).card : ℝ) /
          ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
        fraction_preserved76 hK σOf (fun σ => Mint75.BandBad75 n x ε σ) hcov
    _ ≤ ε / 2 := bandWindow76 n hn x ε hε0 hε4

/-- DISCHARGED (selector band, Mint74 by application): the NEAR
selector fires on `A = 0, B = 1`. -/
theorem selector_fires76 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 0) (hB : B.eval v = 1) :
    (Mint46.nearGate A B).eval v = 1 :=
  Mint74.near_fires74 A B v hA hB

/-- DISCHARGED (per-step correctness, Mint74 by application):
when the selector fires the composed gate passes the
interpolator value through exactly. -/
theorem perStep76 {ι : Type*} [DecidableEq ι]
    (A B G : PolyF2Gate ι) (v : ι → ZMod 2) (t : ZMod 2)
    (hNear : (Mint46.nearGate A B).eval v = 1) (hG : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint74.perStep_correct74 A B G v t hNear hG

/-- DISCHARGED (window positioning, band form, Mint75 by
application): two-sided-good means the sampled mean is in the
open band. -/
theorem band_good76_imp76 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    (Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n <
      (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n :=
  Mint75.bandGood75_imp75 n x ε σ h

/-- DISCHARGED (interpolator reading on a positioned window,
Mint75 by application): Mint48's interpolation with the
weight-threshold profile reads `thrBit` on weights `k + i`. -/
theorem interp_read76 {n r k j : Nat} (hr : 0 < r) (hk : k + r ≤ n) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint75.interp_read75 hr hk

/-- NAMED SUB-FIELD `ProductCoin76 Dfun` (NOT discharged): the
two-sided product coin with the coin-map balance carried by an
exact cover (`ExactCover76 σOf K`, replacing Mint75's
balanced-fraction conjuncts — the transferred tails are
discharged above), degree budgets, subfamily-bad `≤ ε/8`,
selector-band clause on two-sided-good ∧ B coins (`A = 0`,
`B = 1`), and interpolator-reading clause on the same coins
(window positioning included). -/
def ProductCoin76 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Rr : Nat) (_hRr : 0 < Rr) (K : Nat) (_hK : 0 < K)
      (A B G : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      ExactCover76 σOf K ∧
      (∀ r j, (A r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (B r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (G r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin Rr → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (σOf r) → Bset r →
            (A r j).eval (oneHotVec x) = 0 ∧ (B r j).eval (oneHotVec x) = 1) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (σOf r) → Bset r →
            (G r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `ProductCoin76` implies Mint72's
one-step field — the transferred band fraction `≤ ε/2`
(`band_fraction76`) plus subfamily `≤ ε/8` give good fraction
`≥ 1 − 5ε/8 ≥ 1 − ε` (Mint73 `good_fraction73` pattern), and
on two-sided-good ∧ B coins Mint74's `perStep_correct74` /
`near_fires74` verify the composed gate. -/
theorem onestep72_of_productCoin76 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin76 Dfun) : Mint72.OneStep72 Dfun := by
  intro n ε hn hε0 hε4 _hsmall
  obtain ⟨Rr, hRr, K, hK, A, B, G, σOf, hcov, hAdeg, hBdeg, hGdeg, hPdeg, hper⟩ :=
    hP n ε hn hε0 hε4
  refine ⟨Rr, hRr, fun r j => Mint74.ComposedGate74 (A r j) (B r j) (G r j),
    fun r j => hPdeg r j, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, hband, hread⟩ := hper j hj x
  have hbandfrac : (((Finset.univ.filter
      (fun r => Mint75.BandBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 2 :=
    band_fraction76 hn hK σOf x ε hε0 hε4 hcov
  have hSdec : DecidablePred (fun r => ¬Mint75.BandBad75 n x ε (σOf r)) := fun r =>
    Classical.propDecidable _
  have hfrac' : (((Finset.univ.filter
      (fun r => ¬¬Mint75.BandBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 2 := by
    have hset : (Finset.univ.filter
          (fun r => ¬¬Mint75.BandBad75 n x ε (σOf r))) =
        Finset.univ.filter (fun r => Mint75.BandBad75 n x ε (σOf r)) := by
      ext r
      simp
    rw [hset]
    exact hbandfrac
  have hgood := @Mint73.good_fraction73 Rr hRr
    (fun r => ¬Mint75.BandBad75 n x ε (σOf r)) Bset hSdec hBdec _ _ hfrac' hBfrac
  have hsub : (Finset.univ.filter
      (fun r => (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).eval (oneHotVec x) =
        Mint43.thrBit j x)) ⊇
      (Finset.univ.filter (fun r => ¬Mint75.BandBad75 n x ε (σOf r) ∧ Bset r)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨hA, hBv⟩ := hband r hr.1 hr.2
    exact Mint74.perStep_correct74 (A r j) (B r j) (G r j) (oneHotVec x)
      (Mint43.thrBit j x) (Mint74.near_fires74 (A r j) (B r j) (oneHotVec x) hA hBv)
      (hread r hr.1 hr.2)
  have hcard : ((Finset.univ.filter
      (fun r => ¬Mint75.BandBad75 n x ε (σOf r) ∧ Bset r)).card : ℝ) ≤
      ((Finset.univ.filter
        (fun r => (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).eval (oneHotVec x) =
          Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hfrac2 : (((Finset.univ.filter
      (fun r => ¬Mint75.BandBad75 n x ε (σOf r) ∧ Bset r)).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter
        (fun r => (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).eval (oneHotVec x) =
          Mint43.thrBit j x)).card : ℝ) / (Rr : ℝ)) :=
    div_le_div_of_nonneg_right hcard hR.le
  have herr : (5 / 8 : ℝ) * ε ≤ ε := by linarith
  linarith [hgood, hfrac2, herr]

/-- DISCHARGED (band error arithmetic): band `ε/2` + subfamily
`ε/8` fold to `5ε/8 ≤ ε`. -/
theorem band_error76 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- DISCHARGED (reduction, by application): union bound for
bad-coin fractions (Mint73 `union_bound73`). -/
theorem union_bound76 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.union_bound73 hRr P Q

/-- DISCHARGED (reduction, by application): good fraction
`≥ 1 − (a+b)` (Mint73 `good_fraction73`). -/
theorem good_fraction76 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint73.good_fraction73 hRr P Q hp hq

/-- DISCHARGED (reduction, by application): geometric error tail
(Mint73 `geom_tail73`). -/
theorem geom_tail76 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint73.geom_tail73 ε hε k

/-- DISCHARGED (reduction, by application): explicit two-layer
error composition `δ + δ/4 = (5/4)δ` (Mint73 `two_layer_error73`). -/
theorem two_layer_error76 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε :=
  Mint73.two_layer_error73 h

/-- DISCHARGED (reduction, by application): the degree budget
at sharp `200·C·√(n·(L+30))` (Mint73). -/
theorem degree_budget76_of_construction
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
base bound, the base families, and `ProductCoin76` reassemble
the named probabilistic construction — via Mint72's
`construction72_of_parts` with `onestep72_of_productCoin76`. -/
theorem construction76_of_parts {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin76 Dfun) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint72.construction72_of_parts
    ⟨Dfun, C, hC, hrec, hbase, hbasefam, onestep72_of_productCoin76 hprod⟩

/-- DISCHARGED: product-coin construction plus budgets give the
recursive construction (Mint72 by application). -/
theorem recursive76_of_productCoin76 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin76 Dfun) :
    Mint46.AW15_RecursiveConstruction :=
  Mint72.recursive72_of_construction
    (construction76_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
sharp AW15 form (Mint72 by application). -/
theorem sharp76_of_productCoin76 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin76 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint72.sharp72_of_construction
    (construction76_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give
whole-cube assembly (Mint72 via Mint54 by application). -/
theorem assembly76_of_productCoin76 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin76 Dfun) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint72.assembly72_of_construction hγ
    (construction76_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED: product-coin construction plus budgets give
Mint27's Tilde engine (Mint72 via Mint54 by application). -/
theorem tilde76_of_productCoin76 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin76 Dfun) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint72.tilde72_of_construction hγ
    (construction76_of_parts hC hrec hbase hbasefam hprod)

/-- DISCHARGED (concluding binding): product-coin construction
plus budgets give Mint32's corrected CAPP (Mint72 via Mint54 by
application). -/
theorem synthesis76_of_productCoin76 {γ ε : ℝ}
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
    (hprod : ProductCoin76 Dfun) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint72.synthesis72_of_construction hε0 hε1 hγ0 hγ W0
    (construction76_of_parts hC hrec hbase hbasefam hprod)

/-- Verdict record for Mint76 (content-carrying): the fiber
multiplication and fraction preservation under change-of-measure,
the transferred upper/lower/band windows, the selector firing,
the band-good implication, the window-conditioned interpolator
reading, the band arithmetic, and the discharged chain reduction
(`ProductCoin76 → OneStep72`) hold independently of the named
field. -/
theorem mint76_verdict :
    Mint46.AW15_InterpEngine ∧
    Mint47.AW15_BinomDetOne ∧
    (∀ (n Rr K : Nat), 0 < K →
      ∀ (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
        ∀ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P],
          ExactCover76 σOf K →
          (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ) / (Rr : ℝ)) =
            (((Finset.univ.filter P).card : ℝ) /
              ((n : ℝ) ^ (Mint57.ceilDiv10 n)))) ∧
    (∀ (n Rr K : Nat), 10 ≤ n → 0 < K →
      ∀ (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
        ∀ (x : Fin n → Bool), ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
          ExactCover76 σOf K →
          (((Finset.univ.filter
            (fun r => Mint75.BandBad75 n x ε (σOf r))).card : ℝ) /
            (Rr : ℝ)) ≤ ε / 2) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin76 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨Mint48.interpEngine, Mint73.binomDetOne73,
   fun _n _Rr _K hK σOf P hPinst hcov =>
     @fraction_preserved76 _n _Rr _K hK σOf P hPinst hcov,
   fun _n _Rr _K hn hK σOf x ε h0 h4 hcov =>
     band_fraction76 hn hK σOf x ε h0 h4 hcov,
   fun _ε hε hε4 => band_error76 hε hε4,
   fun _ h => onestep72_of_productCoin76 h⟩

#print axioms balanced_of_cover76
#print axioms fiber_sum76
#print axioms card_filter_map_eq76
#print axioms card_filter_map_le76
#print axioms card_univ76
#print axioms Rr_eq_cover76
#print axioms fraction_preserved76
#print axioms balanced_fraction76
#print axioms upperWindow76
#print axioms bandWindow76
#print axioms upper_fraction76
#print axioms lower_fraction76
#print axioms band_fraction76
#print axioms selector_fires76
#print axioms perStep76
#print axioms band_good76_imp76
#print axioms interp_read76
#print axioms onestep72_of_productCoin76
#print axioms band_error76
#print axioms construction76_of_parts
#print axioms recursive76_of_productCoin76
#print axioms sharp76_of_productCoin76
#print axioms assembly76_of_productCoin76
#print axioms synthesis76_of_productCoin76
#print axioms mint76_verdict

end Mint76

end FrontierB3bMint
