/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_78
  (`ProductCoin77` attempt — selector gates `A, B` + interpolators
  `G` + window positioning on the (discharged) canonical cover,
  composed pointwise at the sharp budget, transported to the
  sampled-weight window step, the last AW-side named step):

  Mint77 named `ProductCoin77 Dfun`: the canonical product coin —
  the identity `1`-cover `canonicalOf77`, degree budgets,
  subfamily-bad `≤ ε/8`, the selector-band clause on
  two-sided-good ∧ B coins (`A = 0`, `B = 1`), and the
  interpolator-reading clause on the same coins (window
  positioning included).  Mint76's fraction preservation and
  Mint77's canonical cover are both discharged.  This mint
  attacks the remaining selector/interpolator wiring and the
  window positioning:

  * THE SELECTOR PANEL, BOTH ORIENTATIONS (DISCHARGED): the
    composed gate `ComposedGate74 A B G = NEAR(A,B)·G` is
    verified in both AW15 panel orientations — orientation 1
    (`A = 0`, `B = t`, `G = 1`: NEAR selects `B`, by Mint59
    `near_selects_B59`; Mint63 `selector_mul_thr63`) and
    orientation 2 (`A = 0`, `B = 1`, `G = t`: Mint74's
    `perStep_correct74`; Mint63 `selector_mul_window63`) —
    with the evaluation formula `eval = NEAR(eval)·G(eval)`
    (Mint74 `composedGate_eval74`), the `2D + r` degree
    composition, and the combined panel discharged (Mint63
    `composed_correct63` by application).
  * THE INTERPOLATOR ENGINE (DISCHARGED, Mint48 by application):
    the binomial det-1 field `AW15_BinomDetOne` and the
    interpolation engine `interpEngine`, with Mint63's
    `interp_thr63`.
  * THE WINDOW POSITIONING, TRANSPORTED TO THE SAMPLED-WEIGHT
    WINDOW STEP (DISCHARGED, conditional): two-sided-good means
    the sampled mean is in the open band (Mint75 via Mint77) and
    hence the sampled weight lies in the positioned window at
    the sample scale (`window_position78`); transported back to
    the sampled-weight window, the true weight satisfies
    `((sw/s) − δ)·n < w < ((sw/s) + δ)·n`
    (`weight_in_window78`).  On such a positioned window Mint48's
    interpolation reads `thrBit` with degree `< r`
    (`interp_read_positioned78`), and with the selector band the
    composed gate reads `thrBit` (`positioned_correct78`).  A
    positioned window exists trivially (`window_all78`, radius
    `n+1`); the SHARP sizing — radius `≤ Dfun n ε` with
    `k + r ≤ n`, so the interpolator degree is within the sharp
    budget — exceeds this loop and is named in the field below.
  * `ProductCoin78 Dfun` (NAMED, NOT discharged): the canonical
    product coin with EXPLICIT per-coin positioned windows
    `(kOf, rOf)` (sizing `0 < rOf ≤ Dfun n ε`, `kOf + rOf ≤ n`),
    degree budgets, subfamily-bad `≤ ε/8`, the selector-band
    clause, the interpolator-reading clause, and per-coin window
    containment on two-sided-good ∧ B coins.  `ProductCoin78 →
    ProductCoin77` (forget the windows) → `ProductCoin76 →
    OneStep72`, and the Mint54 chain (assembly / Tilde /
    corrected CAPP) threads by application.

  Verdict: PARTIAL with named sub-field `ProductCoin78`
  (canonical cover + selector band jointly, with sharp window
  sizing isolated; the composed-gate panel in both orientations,
  the sampling-window transport, and the `K`-cover fraction
  equivalence are discharged).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint77
import FrontierB3bMint63
import FrontierB3bMint48

open Filter Classical

namespace FrontierB3bMint

namespace Mint78

/-! ## The canonical cover + fraction preservation (Mint77 / Mint76 by application) -/

/-- DISCHARGED (the canonical exact cover, Mint77 by application):
`canonicalOf77` is an exact `1`-cover. -/
theorem canonical_cover78 (n : Nat) :
    Mint76.ExactCover76 (Mint77.canonicalOf77 n) 1 :=
  Mint77.canonical_cover77 n

/-- DISCHARGED (exact-cover existence, Mint77 by application). -/
theorem cover_exists78 (n : Nat) (hn : 10 ≤ n) :
    ∃ (Rr : Nat) (K : Nat)
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      0 < Rr ∧ 0 < K ∧ Mint76.ExactCover76 σOf K :=
  Mint77.cover_exists77 n hn

/-- DISCHARGED (an exact cover is balanced, Mint77 by application). -/
theorem balanced_of_cover78 {n Rr K : Nat}
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (hcov : Mint76.ExactCover76 σOf K) : Mint76.Balanced76 σOf K :=
  Mint77.balanced_of_cover77 σOf hcov

/-- DISCHARGED (the `K`-cover equivalence, Mint77 by application):
any two exact covers give the same bad fraction for every
predicate. -/
theorem cover_fraction_eq78 {n Rr1 Rr2 K1 K2 : Nat} (hK1 : 0 < K1) (hK2 : 0 < K2)
    (σ1 : Fin Rr1 → Fin (Mint57.ceilDiv10 n) → Fin n)
    (σ2 : Fin Rr2 → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hc1 : Mint76.ExactCover76 σ1 K1) (hc2 : Mint76.ExactCover76 σ2 K2) :
    (((Finset.univ.filter (fun r => P (σ1 r))).card : ℝ) / (Rr1 : ℝ)) =
      (((Finset.univ.filter (fun r => P (σ2 r))).card : ℝ) / (Rr2 : ℝ)) :=
  Mint77.cover_fraction_eq77 hK1 hK2 σ1 σ2 P hc1 hc2

/-- DISCHARGED (fraction preservation, Mint77 by application):
under an exact `K`-cover the bad fraction EQUALS the canonical
bad fraction. -/
theorem fraction_preserved78 {n Rr K : Nat} (hK : 0 < K)
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n)
    (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [DecidablePred P]
    (hcov : Mint76.ExactCover76 σOf K) :
    (((Finset.univ.filter (fun r => P (σOf r))).card : ℝ) / (Rr : ℝ)) =
      (((Finset.univ.filter P).card : ℝ) / ((n : ℝ) ^ (Mint57.ceilDiv10 n))) :=
  Mint77.fraction_preserved77 hK σOf P hcov

/-- DISCHARGED (the canonical cover's transferred band, Mint77 by
application): band-bad fraction `≤ ε/2` over the canonical
`1`-cover. -/
theorem canonical_band78 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 2 :=
  Mint77.canonical_band77 n hn x ε hε0 hε4

/-! ## The interpolator engine (Mint48 by application) -/

/-- DISCHARGED (Mint48 by application): `AW15_BinomDetOne`, the
`det = 1` unimodularity of the binomial matrix over `ZMod 2`. -/
theorem binomDetOne78 : Mint47.AW15_BinomDetOne :=
  Mint48.AW15_BinomDetOne_proved

/-- DISCHARGED (Mint48 by application): `AW15_InterpEngine`, the
AW15 Lemma 3.1 window interpolation. -/
theorem interpEngine78 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- DISCHARGED (Mint63 by application): the interpolator carries
a prescribed value `c i` on the weight window. -/
theorem interp_thr63_78 {n r k : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (c : Fin r → ZMod 2) (i : Fin r) (x : Fin n → Bool)
    (hwx : Mint43.weight x = k + i.val) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = c i :=
  Mint63.interp_thr63 hr hk c i x hwx

/-! ## Selector panel, both orientations (Mint63 / Mint59 / Mint74 by application) -/

/-- DISCHARGED: evaluation of the composed gate — the NEAR
selector value times the interpolator value (Mint74 by
application). -/
theorem composed_eval78 {ι : Type*} [DecidableEq ι]
    (A B G : PolyF2Gate ι) (v : ι → ZMod 2) :
    (Mint74.ComposedGate74 A B G).eval v =
      (Mint46.nearGate A B).eval v * G.eval v :=
  Mint74.composedGate_eval74 A B G v

/-- DISCHARGED: composed degree `≤ 2D + r` (Mint74 by application). -/
theorem composed_degree78 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) :=
  Mint74.composedGate_degree74 hA hB hG

/-- DISCHARGED (selector band firing, Mint74 by application): on
`A = 0, B = 1` the NEAR selector fires. -/
theorem selector_fires78 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) (hA : A.eval v = 0) (hB : B.eval v = 1) :
    (Mint46.nearGate A B).eval v = 1 :=
  Mint74.near_fires74 A B v hA hB

/-- DISCHARGED (panel orientation 1): in the window (`A = 0`)
NEAR selects `B` (Mint59 `near_selects_B59`), and with `G = 1`
the composed gate computes `t = B.eval v` — Mint63's
`selector_mul_thr63` applied to `ComposedGate74`. -/
theorem selector_mul_thr78 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = t) (hG : G.eval v = 1) :
    (Mint74.ComposedGate74 A B G).eval v = t := by
  rw [Mint74.composedGate_eval74, Mint59.near_selects_B59 A B v hA, hB, hG, mul_one]

/-- DISCHARGED (panel orientation 2, Mint77 by application):
`A = 0, B = 1, G = t` — the NEAR selector is `1` and the
interpolator carries `t`. -/
theorem selector_window78 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0) (hB : B.eval v = 1) (hG : G.eval v = t) :
    (Mint74.ComposedGate74 A B G).eval v = t :=
  Mint77.composed_correct77 A B G v t hA hB hG

/-- DISCHARGED (the full one-step panel, Mint63): sampled weight
in the NEAR window (`A = 0`) with either orientation's inputs
gives the composed value — Mint63's `composed_correct63` for
`composedGate63`, restated for `ComposedGate74`. -/
theorem compCorrect78 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {v : ι → ZMod 2} {t : ZMod 2}
    (hA : A.eval v = 0)
    (h : (B.eval v = t ∧ G.eval v = 1) ∨ (B.eval v = 1 ∧ G.eval v = t)) :
    (Mint74.ComposedGate74 A B G).eval v = t := by
  rcases h with ⟨hB, hG⟩ | ⟨hB, hG⟩
  · exact selector_mul_thr78 hA hB hG
  · exact selector_window78 hA hB hG

/-- DISCHARGED (Mint63 by application): the product-space
bad-fraction preservation for the sampling coordinate. -/
theorem prod_fraction_fst78 {Rs Rt : Nat} (hRt : 0 < Rt)
    (S : Fin Rs → Prop) [DecidablePred S] :
    (((Finset.univ.filter (fun p : Fin Rs × Fin Rt => ¬ S p.1)).card : ℝ) /
      ((Rs * Rt : Nat) : ℝ)) =
    (((Finset.univ.filter (fun i => ¬ S i)).card : ℝ) / (Rs : ℝ)) :=
  Mint63.prod_fraction_fst hRt S

/-! ## Window positioning, transported to the sampled-weight window step -/

/-- DISCHARGED (window positioning, band form, Mint77 by
application): two-sided-good means the sampled mean is in the
open band around the true mean. -/
theorem band_good78 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    (Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n <
      (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n :=
  Mint77.band_good77_imp77 n x ε σ h

/-- DISCHARGED (window positioning, sample-scale form, Mint77 by
application): on two-sided-good coins the sampled weight lies
in `((w/n) ∓ δ)·s < sw < ((w/n) ± δ)·s`. -/
theorem window_position78 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    ((Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) *
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint46.sampleWeight x σ : ℝ) ∧
    (Mint46.sampleWeight x σ : ℝ) <
      ((Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) *
        ((Mint57.ceilDiv10 n : Nat) : ℝ) :=
  Mint77.window_position77 n hn x ε σ h

/-- DISCHARGED (the sampled-weight window step, transported to
the true-weight window): on two-sided-good coins the true
weight lies in `((sw/s) − δ)·n < w < ((sw/s) + δ)·n` at the
weight scale — the sample-scale window read backwards. -/
theorem weight_in_window78 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) <
      (Mint43.weight x : ℝ) ∧
    (Mint43.weight x : ℝ) <
      ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) := by
  obtain ⟨h1, h2⟩ := band_good78 n x ε σ h
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl1 := mul_lt_mul_of_pos_right h1 hnR
  have hl2 := mul_lt_mul_of_pos_right h2 hnR
  rw [sub_mul, div_mul_cancel₀ _ hnR.ne'] at hl1
  rw [add_mul, div_mul_cancel₀ _ hnR.ne'] at hl2
  refine ⟨?_, ?_⟩
  · rw [sub_mul]
    linarith [hl2]
  · rw [add_mul]
    linarith [hl1]

/-- DISCHARGED: the true weight never exceeds `n`. -/
theorem weight_le78 {n : Nat} (x : Fin n → Bool) :
    Mint43.weight x ≤ n := by
  have h := Mint75.weight_compl_add75 x
  omega

/-- A positioned window: the window `(k, r)` contains the true
weight `x` iff `weight x = k + i` for some `i < r`. -/
def WindowContains78 {n : Nat} (x : Fin n → Bool) (k r : Nat) : Prop :=
  ∃ i : Fin r, Mint43.weight x = k + i.val

/-- DISCHARGED (a positioned window exists trivially, with
radius `n+1` — exceeding the sharp sizing, which is the named
residue below): every `x` sits in `(0, n+1)`. -/
theorem window_all78 {n : Nat} (x : Fin n → Bool) :
    WindowContains78 x 0 (n + 1) :=
  ⟨⟨Mint43.weight x, by have h := weight_le78 x; omega⟩, by simp⟩

/-- DISCHARGED (interpolator reading on a positioned window,
Mint76 via Mint48 by application): Mint48's interpolation with
the weight-threshold profile reads `thrBit` on every positioned
window (monomial degree `< r`). -/
theorem interp_read_positioned78 {n r k j : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hpos : WindowContains78 x k r) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ := Mint76.interp_read76 hr hk
  obtain ⟨i, hi⟩ := hpos
  exact ⟨G, hdeg, hval x i hi⟩

/-- DISCHARGED (positioned window + selector band ⇒ composed
reading): on a positioned window with the selector-band inputs
(`A = 0`, `B = 1`), an interpolator of degree `< r` reading
`thrBit` exists and the composed gate reads `thrBit` — the
interpolator degree is within the sharp budget whenever
`r ≤ Dfun n ε`. -/
theorem positioned_correct78 {n r k j : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hpos : WindowContains78 x k r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hG⟩ := interp_read_positioned78 hr hk x hpos
  exact ⟨G, hdeg, selector_window78 hA hB hG⟩

/-! ## The named field -/

/-- NAMED SUB-FIELD `ProductCoin78 Dfun` (NOT discharged): the
canonical product coin with EXPLICIT per-coin positioned
windows `(kOf, rOf)` — sizing `0 < rOf ≤ Dfun n ε` and
`kOf + rOf ≤ n` (so an interpolator of degree `< rOf` is within
the sharp budget, by `interp_read_positioned78`) — degree
budgets, subfamily-bad `≤ ε/8`, the selector-band clause and
the interpolator-reading clause on two-sided-good ∧ B coins,
and per-coin window containment on those coins.  The canonical
cover (`canonicalOf77`) and the selector-band panel are jointly
discharged above; the sharp window sizing is the isolated
residue. -/
def ProductCoin78 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (A B G : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∃ (kOf rOf : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat),
      (∀ r, 0 < rOf r) ∧
      (∀ r, kOf r + rOf r ≤ n) ∧
      (∀ r, rOf r ≤ Dfun n ε) ∧
      (∀ r j, (A r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (B r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (G r j).DegreeBound (Dfun n ε)) ∧
      (∀ r j, (Mint74.ComposedGate74 (A r j) (B r j) (G r j)).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
          (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
            ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
            WindowContains78 x (kOf r) (rOf r)) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
            (A r j).eval (oneHotVec x) = 0 ∧ (B r j).eval (oneHotVec x) = 1) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) → Bset r →
            (G r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `ProductCoin78` implies Mint77's
`ProductCoin77` — forget the explicit windows; the gates and
clauses are literally the same. -/
theorem productCoin77_of_productCoin78 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin78 Dfun) : Mint77.ProductCoin77 Dfun := by
  intro n ε hn hε0 hε4
  obtain ⟨A, B, G, kOf, rOf, _hsr, _hsk, _hsD, hAdeg, hBdeg, hGdeg, hPdeg, hper⟩ :=
    hP n ε hn hε0 hε4
  refine ⟨A, B, G, hAdeg, hBdeg, hGdeg, hPdeg, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hBfrac, _hwin, hband, hread⟩ := hper j hj x
  exact ⟨Bset, hBdec, hBfrac, hband, hread⟩

/-- DISCHARGED (reduction): `ProductCoin78` implies Mint76's
`ProductCoin76` — via `productCoin77_of_productCoin78` and
`productCoin76_of_productCoin77`. -/
theorem productCoin76_of_productCoin78 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin78 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint77.productCoin76_of_productCoin77 (productCoin77_of_productCoin78 hP)

/-- DISCHARGED (reduction): `ProductCoin78` implies Mint72's
one-step field — via Mint77 `onestep72_of_productCoin77`. -/
theorem onestep72_of_productCoin78 {Dfun : Nat → ℝ → Nat}
    (hP : ProductCoin78 Dfun) : Mint72.OneStep72 Dfun :=
  Mint77.onestep72_of_productCoin77 (productCoin77_of_productCoin78 hP)

/-- DISCHARGED (band error arithmetic, Mint77 by application):
band `ε/2` + subfamily `ε/8` fold to `5ε/8 ≤ ε`. -/
theorem band_error78 {ε : ℝ} (hε0 : 0 < ε) (_hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint77.band_error77 hε0 _hε4

/-- DISCHARGED (reduction, by application): union bound for
bad-coin fractions (Mint77 `union_bound77`). -/
theorem union_bound78 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint77.union_bound77 hRr P Q

/-- DISCHARGED (reduction, by application): good fraction
`≥ 1 − (a+b)` (Mint77 `good_fraction77`). -/
theorem good_fraction78 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint77.good_fraction77 hRr P Q hp hq

/-- DISCHARGED (reduction, by application): geometric error tail
(Mint77 `geom_tail77`). -/
theorem geom_tail78 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint77.geom_tail77 ε hε k

/-- DISCHARGED (reduction, by application): explicit two-layer
error composition `δ + δ/4 = (5/4)δ` (Mint77
`two_layer_error77`). -/
theorem two_layer_error78 {δ ε : ℝ} (h : (5 / 4) * δ ≤ ε) :
    (∑ i ∈ Finset.range 2, (1 / 4 : ℝ) ^ i * δ) ≤ ε :=
  Mint77.two_layer_error77 h

/-- DISCHARGED (reduction, by application): the degree budget
at sharp `200·C·√(n·(L+30))` (Mint77 by application). -/
theorem degree_budget78_of_construction
    (h : Mint72.SharpProbabilisticConstruction72) :
    ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
      (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
          C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
      ∀ (n : Nat) (ε : ℝ), 0 < ε → ε < 1 / 4 →
        (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint77.degree_budget77_of_construction h

/-! ## The Mint54 chain (by application, error additivity) -/

/-- DISCHARGED (construction from parts): the recurrence, the
base bound, the base families, and `ProductCoin78` reassemble
the named probabilistic construction — via Mint77's
`construction77_of_parts` with `productCoin77_of_productCoin78`. -/
theorem construction78_of_parts {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin78 Dfun) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint77.construction77_of_parts hC hrec hbase hbasefam
    (productCoin77_of_productCoin78 hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
recursive construction (Mint77 by application). -/
theorem recursive78_of_productCoin78 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin78 Dfun) :
    Mint46.AW15_RecursiveConstruction :=
  Mint77.recursive77_of_productCoin77 hC hrec hbase hbasefam
    (productCoin77_of_productCoin78 hprod)

/-- DISCHARGED: product-coin construction plus budgets give the
sharp AW15 form (Mint77 by application). -/
theorem sharp78_of_productCoin78 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : ProductCoin78 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint77.sharp77_of_productCoin77 hC hrec hbase hbasefam
    (productCoin77_of_productCoin78 hprod)

/-- DISCHARGED: product-coin construction plus budgets give
whole-cube assembly (Mint77 via Mint54 by application). -/
theorem assembly78_of_productCoin78 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin78 Dfun) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint77.assembly77_of_productCoin77 hγ hC hrec hbase hbasefam
    (productCoin77_of_productCoin78 hprod)

/-- DISCHARGED: product-coin construction plus budgets give
Mint27's Tilde engine (Mint77 via Mint54 by application). -/
theorem tilde78_of_productCoin78 {γ : ℝ} (hγ : 0 < γ)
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
    (hprod : ProductCoin78 Dfun) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint77.tilde77_of_productCoin77 hγ hC hrec hbase hbasefam
    (productCoin77_of_productCoin78 hprod)

/-- DISCHARGED (concluding binding): product-coin construction
plus budgets give Mint32's corrected CAPP (Mint77 via Mint54
by application). -/
theorem synthesis78_of_productCoin78 {γ ε : ℝ}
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
    (hprod : ProductCoin78 Dfun) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint77.synthesis77_of_productCoin77 hε0 hε1 hγ0 hγ W0 hC hrec hbase hbasefam
    (productCoin77_of_productCoin78 hprod)

/-- Verdict record for Mint78 (content-carrying): exact-cover
existence, the canonical cover's transferred band, the `K`-cover
fraction equivalence with the canonical fraction, the band
arithmetic, and the three discharged chain reductions
(`ProductCoin78 → ProductCoin77 → ProductCoin76 → OneStep72`)
hold independently of the named field. -/
theorem mint78_verdict :
    (∀ (n : Nat), 10 ≤ n → ∃ (Rr : Nat) (K : Nat)
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      0 < Rr ∧ 0 < K ∧ Mint76.ExactCover76 σOf K) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool), ∀ (ε : ℝ),
      0 < ε → ε < 1 / 4 →
      (((Finset.univ.filter
        (fun r => Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))).card : ℝ) /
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
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin78 Dfun → Mint77.ProductCoin77 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin78 Dfun → Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), ProductCoin78 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨fun n hn => Mint77.cover_exists77 n hn,
   fun n hn x ε h0 h4 => Mint77.canonical_band77 n hn x ε h0 h4,
   fun _n _Rr1 _Rr2 _K1 _K2 hK1 hK2 σ1 σ2 P hPinst hc1 hc2 =>
     @Mint77.cover_fraction_eq77 _n _Rr1 _Rr2 _K1 _K2 hK1 hK2 σ1 σ2 P hPinst hc1 hc2,
   fun _ε hε hε4 => band_error78 hε hε4,
   fun _ h => productCoin77_of_productCoin78 h,
   fun _ h => productCoin76_of_productCoin78 h,
   fun _ h => onestep72_of_productCoin78 h⟩

#print axioms canonical_cover78
#print axioms cover_exists78
#print axioms balanced_of_cover78
#print axioms cover_fraction_eq78
#print axioms fraction_preserved78
#print axioms canonical_band78
#print axioms binomDetOne78
#print axioms interpEngine78
#print axioms composed_eval78
#print axioms composed_degree78
#print axioms selector_fires78
#print axioms selector_mul_thr78
#print axioms selector_window78
#print axioms compCorrect78
#print axioms prod_fraction_fst78
#print axioms band_good78
#print axioms window_position78
#print axioms weight_in_window78
#print axioms weight_le78
#print axioms window_all78
#print axioms interp_read_positioned78
#print axioms positioned_correct78
#print axioms productCoin77_of_productCoin78
#print axioms productCoin76_of_productCoin78
#print axioms onestep72_of_productCoin78
#print axioms band_error78
#print axioms construction78_of_parts
#print axioms recursive78_of_productCoin78
#print axioms sharp78_of_productCoin78
#print axioms assembly78_of_productCoin78
#print axioms tilde78_of_productCoin78
#print axioms synthesis78_of_productCoin78
#print axioms mint78_verdict

end Mint78

end FrontierB3bMint
