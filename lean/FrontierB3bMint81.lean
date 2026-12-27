/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_81
  (`ProductCoin77` closeout attempt via the per-pair positioning
  theorem — the Mint80 corrected window threaded through Mint78's
  selector/interpolator pair):

  Mint80 discharged the corrected per-pair statement
  (`corrected_window80`): for a good pair `(x, σ)` with the
  sampled-window top `Hi ≤ n`, the window `[⌊Lo⌋₊, ⌈Hi⌉₊)`
  contains the true weight with `k + r ≤ n` and
  `(r:ℝ) < 2δn + 2`.  This mint threads that window through
  Mint78's `positioned_correct78` (Mint48 interpolator +
  Mint74 composed gate, selector band `A = 0, B = 1`) to get
  the composed pointwise correctness per pair, with the degree
  budget (`r ≤ D` under `2δn + 2 ≤ D`, composed degree `≤ 2D + r`)
  and the error accounting (`ε/2 + ε/8 ≤ ε`) carried along.

  * THE PER-PAIR APPLICATION (DISCHARGED, conditional):
    `perPair_positioned81` — on a good pair with `Hi ≤ n` and the
    selector-band inputs, an interpolator of degree `< r` exists
    and the composed gate reads `thrBit`, with `(r:ℝ) < 2δn + 2`.
    `perPair_positioned_degree81` adds the budget comparison
    (`r ≤ D`, `DegreeBound D`, composed `DegreeBound (2D + r)`).
    `perPair_canonical81` is the same at the canonical coin
    `canonicalOf77`.
  * THE `10 ∣ n` REMOVAL (DISCHARGED, integrated):
    `ceilDiv10_all_n81` — for every `n ≥ 10` (no divisibility
    hypothesis) the canonical sample size `s = ⌈n/10⌉` is positive,
    `n ≤ 10s`, and `s = n / 10` when `10 ∣ n`; every theorem in
    this file runs at `s = ceilDiv10 n`, so `10 ∣ n` is never
    assumed (Mint57 by application).
  * THE NAMED SUB-FIELD `HiCap81` (REFUTED as stated): the
    `Hi ≤ n` premise Mint79/Mint80 carry per pair cannot hold on
    every good canonical pair: at the all-true input (`weight = n`)
    every good pair has `Hi > n` (Mint78 `weight_in_window78`
    gives `n = weight < Hi`), so `HiCap81` is contradictory
    (`hiCap_refuted81`).  This is Mint79's `w = n` obstruction
    (no window with `k + r ≤ n` contains weight `n`) in per-pair
    form: the per-pair `k + r ≤ n` closeout cannot cover the top
    pairs.  The residual for the top pairs is Mint80's named
    `InterpTop80` / `TopSelector80`, not discharged here.
  * THE REDUCTIONS (DISCHARGED): with the selector-band coin in
    hand (`ProductCoin77`), the per-pair positioned window stands
    alongside the uniform `G` family, and `ProductCoin77 →
    ProductCoin76 → OneStep72` plus the Mint54 chain
    (construction / recursive / sharp / assembly / Tilde / CAPP)
    thread by application.  No endpoint claim: the antecedents
    are not discharged, and `HiCap81` is refuted.

  Verdict: PARTIAL with named sub-field `HiCap81` (refuted — the
  top pairs need the Mint80 `k + r ≤ n + 1` / top-selector step);
  the conditional per-pair application, degree/error threading,
  `10 ∣ n` removal and all chain reductions are discharged.
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint80
import FrontierB3bMint78
import FrontierB3bMint57

open Filter Classical

namespace FrontierB3bMint

namespace Mint81

/-! ## The per-pair positioning premise (named, refuted) -/

/-- NAMED SUB-FIELD `HiCap81` (NOT discharged — refuted below):
the sampled-window top satisfies `Hi ≤ n` on every good canonical
pair.  Mint79/Mint80 carry this as a per-pair hypothesis; it is
exactly the step the `k + r ≤ n` closeout needs. -/
def HiCap81 : Prop :=
  ∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
    0 < ε → ε < 1 / 4 →
    ∀ r : Fin (n ^ (Mint57.ceilDiv10 n)),
      ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
      ((Mint46.sampleWeight x (Mint77.canonicalOf77 n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
        (n : ℝ)

/-- REFUTED: `HiCap81` fails at the all-true input (`weight = n`):
some canonical coin is good (Mint79), and on every good pair the
true weight lies below `Hi` (Mint78 `weight_in_window78`), so
`n = weight < Hi ≤ n` — a contradiction.  The `k + r ≤ n` per-pair
closeout therefore cannot cover the top pairs. -/
theorem hiCap_refuted81 : ¬ HiCap81 := by
  intro hcap
  obtain ⟨r0, hgood⟩ := Mint79.good_coin_exists79 10 (by norm_num)
    ((fun _ => true) : Fin 10 → Bool) (1 / 8 : ℝ) (by norm_num) (by norm_num)
  have hHi := hcap 10 (by norm_num) ((fun _ => true) : Fin 10 → Bool)
    (1 / 8 : ℝ) (by norm_num) (by norm_num) r0 hgood
  obtain ⟨_, hlt⟩ := Mint78.weight_in_window78 10 (by norm_num)
    ((fun _ => true) : Fin 10 → Bool) (1 / 8 : ℝ) (Mint77.canonicalOf77 10 r0) hgood
  rw [Mint79.weight_all_true79] at hlt
  linarith [hlt, hHi]

/-! ## (a) The per-pair positioned-window application -/

/-- DISCHARGED (the per-pair positioned-window application lemma):
on a good pair `(x, σ)` with `Hi ≤ n` positioned by Mint80's
corrected window, and with the selector-band inputs `A = 0, B = 1`,
an interpolator of degree `< r` exists and the composed gate
(`ComposedGate74`) reads `thrBit` — Mint80 `corrected_window80`
+ Mint78 `positioned_correct78` (Mint48 interpolator, Mint74
composed gate) by application, with `(r:ℝ) < 2δn + 2`. -/
theorem perPair_positioned81 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (hHi : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ))
    (j : Nat) (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ (G : PolyF2Gate (Fin n × Fin 2)) (k r : Nat),
      0 < r ∧ k + r ≤ n ∧
      (∀ s ∈ G.mons, s.card < r) ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, r, hr0, hkr, hcont, hrw⟩ := Mint80.corrected_window80 n hn x ε σ h hHi
  obtain ⟨G, hdeg, heval⟩ := Mint78.positioned_correct78 hr0 hkr x hcont A B hA hB
  exact ⟨G, k, r, hr0, hkr, hdeg, hrw, heval⟩

/-- DISCHARGED (the degree-budget form): under
`2δn + 2 ≤ D` the per-pair interpolator has `DegreeBound D` and
the composed gate `DegreeBound (2D + r)` (Mint78 `composed_degree78`). -/
theorem perPair_positioned_degree81 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ)
    (hHi : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ))
    (j : Nat) (A B : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hD : 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ≤ (D : ℝ))
    (hAdeg : A.DegreeBound D) (hBdeg : B.DegreeBound D)
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ (G : PolyF2Gate (Fin n × Fin 2)) (k r : Nat),
      0 < r ∧ k + r ≤ n ∧ r ≤ D ∧
      G.DegreeBound D ∧
      (Mint74.ComposedGate74 A B G).DegreeBound (2 * D + r) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, r, hr0, hkr, hcont, hrw⟩ := Mint80.corrected_window80 n hn x ε σ h hHi
  have hrD : (r : ℝ) ≤ (D : ℝ) := le_trans (le_of_lt hrw) hD
  have hrDn : r ≤ D := by exact_mod_cast hrD
  obtain ⟨G, hdeg, heval⟩ := Mint78.positioned_correct78 hr0 hkr x hcont A B hA hB
  have hGdegD : G.DegreeBound D := by
    intro s hs
    have hsr : s.card < r := hdeg s hs
    omega
  have hGdegr : G.DegreeBound r := by
    intro s hs
    have hsr : s.card < r := hdeg s hs
    omega
  exact ⟨G, k, r, hr0, hkr, hrDn, hGdegD,
    Mint78.composed_degree78 hAdeg hBdeg hGdegr, heval⟩

/-- DISCHARGED (the canonical-coin form): `perPair_positioned81`
at `σ = canonicalOf77 n r` — the coin of `ProductCoin77`. -/
theorem perPair_canonical81 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (h : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (hHi : ((Mint46.sampleWeight x (Mint77.canonicalOf77 n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ))
    (j : Nat) (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ (G : PolyF2Gate (Fin n × Fin 2)) (k r' : Nat),
      0 < r' ∧ k + r' ≤ n ∧
      (∀ s ∈ G.mons, s.card < r') ∧
      (r' : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x :=
  perPair_positioned81 n hn x ε (Mint77.canonicalOf77 n r) h hHi j A B hA hB

/-! ## (b) The `10 ∣ n` removal (integrated) -/

/-- DISCHARGED (the `10 ∣ n` removal, integrated): for every
`n ≥ 10` with no divisibility hypothesis, the canonical sample
size `s = ⌈n/10⌉` is positive and `n ≤ 10s`, and `s = n / 10`
exactly when `10 ∣ n` — so the per-pair theorems above run at
`s = ceilDiv10 n` for all `n`, with `10 ∣ n` never assumed. -/
theorem ceilDiv10_all_n81 (n : Nat) (hn : 10 ≤ n) :
    0 < Mint57.ceilDiv10 n ∧ n ≤ 10 * Mint57.ceilDiv10 n ∧
      (10 ∣ n → Mint57.ceilDiv10 n = n / 10) := by
  refine ⟨Mint57.ceilDiv10_pos hn, ?_, fun hdvd => Mint57.ceilDiv10_eq_of_dvd hdvd⟩
  have hge := Mint57.ceilDiv10_ge n
  have hR : (n : ℝ) ≤ 10 * ((Mint57.ceilDiv10 n : Nat) : ℝ) := by linarith [hge]
  have hN : n ≤ 10 * Mint57.ceilDiv10 n := by exact_mod_cast hR
  exact hN

/-! ## (c) Error accounting -/

/-- DISCHARGED (error accounting): band `ε/2` + subfamily `ε/8`
fold to `5ε/8 ≤ ε` (Mint78 `band_error78`, by application) —
the per-pair positioning adds no new bad coins. -/
theorem error_accounting81 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint78.band_error78 hε0 hε4

/-! ## (d) The coin with per-pair positioning, and the chain -/

/-- The coin with per-pair positioning `PairCoin81 Dfun`: the
same gates/data as `ProductCoin77` plus the per-pair premise
`HiCap81` that positions Mint80's corrected window on every good
canonical coin.  (Note: `HiCap81` is refuted above, so this
conjunction is uninhabited — the reductions below are
implications, not an endpoint claim.) -/
def PairCoin81 (Dfun : Nat → ℝ → Nat) : Prop :=
  Mint77.ProductCoin77 Dfun ∧ HiCap81

/-- DISCHARGED (reduction): `PairCoin81 → ProductCoin77`. -/
theorem productCoin77_of_pairCoin81 {Dfun : Nat → ℝ → Nat}
    (hP : PairCoin81 Dfun) : Mint77.ProductCoin77 Dfun := hP.1

/-- DISCHARGED (reduction): `PairCoin81 → ProductCoin76`
(Mint77 by application). -/
theorem productCoin76_of_pairCoin81 {Dfun : Nat → ℝ → Nat}
    (hP : PairCoin81 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint77.productCoin76_of_productCoin77 hP.1

/-- DISCHARGED (reduction): `PairCoin81 → OneStep72`
(Mint77 by application). -/
theorem onestep72_of_pairCoin81 {Dfun : Nat → ℝ → Nat}
    (hP : PairCoin81 Dfun) : Mint72.OneStep72 Dfun :=
  Mint77.onestep72_of_productCoin77 hP.1

/-- DISCHARGED: `PairCoin77` + per-pair positioning assemble the
composed pointwise reading at the canonical coin — the window
from Mint80 (`corrected_window80`) stands alongside the uniform
`G` family, and Mint74 (`composed_correct77`) passes the
interpolator value through the selector band. -/
theorem perPair_of_productCoin77 {Dfun : Nat → ℝ → Nat}
    (hP : Mint77.ProductCoin77 Dfun) (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (j : Nat) (hj : j ≤ n) (x : Fin n → Bool)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (hHi : ((Mint46.sampleWeight x (Mint77.canonicalOf77 n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ)) :
    ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop) (_ : DecidablePred Bset),
      ∃ (k r' : Nat), 0 < r' ∧ k + r' ≤ n ∧
        Mint78.WindowContains78 x k r' ∧
        (r' : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
        (Bset r →
          ∃ (H : PolyF2Gate (Fin n × Fin 2)),
            H.eval (oneHotVec x) = Mint43.thrBit j x) := by
  classical
  obtain ⟨A, B, G, _hAd, _hBd, _hGd, _hPd, hper⟩ := hP n ε hn hε0 hε4
  obtain ⟨Bset, hBdec, _hBfrac, hband, hread⟩ := hper j hj x
  obtain ⟨k, r', hr0, hkr, hcont, hrw⟩ :=
    Mint80.corrected_window80 n hn x ε (Mint77.canonicalOf77 n r) hgood hHi
  refine ⟨Bset, hBdec, k, r', hr0, hkr, hcont, hrw, fun hb => ?_⟩
  obtain ⟨hA, hB⟩ := hband r hgood hb
  exact ⟨Mint74.ComposedGate74 (A r j) (B r j) (G r j),
    Mint77.composed_correct77 _ _ _ _ _ hA hB (hread r hgood hb)⟩

/-- DISCHARGED (reduction): `PairCoin81 →` sharp form (Mint77 by
application). -/
theorem sharp81_of_pairCoin81 {Dfun : Nat → ℝ → Nat} {C : ℝ}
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
    (hprod : PairCoin81 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint77.sharp77_of_productCoin77 hC hrec hbase hbasefam hprod.1

/-- DISCHARGED (reduction): `PairCoin81 →` Mint54 chain
(construction / recursive / assembly / Tilde / CAPP) by
application.  Recorded as a conjunction of implications — the
antecedent is uninhabited (`HiCap81` is refuted), so no
endpoint claim is made. -/
theorem mint54_chain81 {Dfun : Nat → ℝ → Nat} {C : ℝ} {γ ε : ℝ}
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
    (PairCoin81 Dfun → Mint72.SharpProbabilisticConstruction72) ∧
    (PairCoin81 Dfun → Mint46.AW15_RecursiveConstruction) ∧
    (PairCoin81 Dfun → Mint42.RemainingField_WholeCubeAssembly γ) ∧
    (PairCoin81 Dfun → Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) ∧
    (PairCoin81 Dfun → Mint32.CAPP_ThrThr_depth2_corrected ε W0) :=
  ⟨fun h => Mint77.construction77_of_parts hC hrec hbase hbasefam h.1,
   fun h => Mint77.recursive77_of_productCoin77 hC hrec hbase hbasefam h.1,
   fun h => Mint77.assembly77_of_productCoin77 hγ hC hrec hbase hbasefam h.1,
   fun h => Mint77.tilde77_of_productCoin77 hγ hC hrec hbase hbasefam h.1,
   fun h => Mint77.synthesis77_of_productCoin77 hε0 hε1 hγ0 hγε W0 hC hrec hbase
     hbasefam h.1⟩

/-- Verdict record for Mint81 (content-carrying): the refutation
of the per-pair cap, the `10 ∣ n` removal, the error accounting,
and the discharged chain reductions hold independently of the
named field. -/
theorem mint81_verdict :
    ¬ HiCap81 ∧
    (∀ (n : Nat), 10 ≤ n → 0 < Mint57.ceilDiv10 n ∧
      n ≤ 10 * Mint57.ceilDiv10 n ∧ (10 ∣ n → Mint57.ceilDiv10 n = n / 10)) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2) ∧
    (∀ (Dfun : Nat → ℝ → Nat), PairCoin81 Dfun → Mint77.ProductCoin77 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), PairCoin81 Dfun → Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), PairCoin81 Dfun → Mint72.OneStep72 Dfun) :=
  ⟨hiCap_refuted81,
   fun n hn => ceilDiv10_all_n81 n hn,
   fun _ε h0 h4 => error_accounting81 h0 h4,
   fun _ h => productCoin77_of_pairCoin81 h,
   fun _ h => productCoin76_of_pairCoin81 h,
   fun _ h => onestep72_of_pairCoin81 h⟩

#print axioms hiCap_refuted81
#print axioms perPair_positioned81
#print axioms perPair_positioned_degree81
#print axioms perPair_canonical81
#print axioms ceilDiv10_all_n81
#print axioms error_accounting81
#print axioms productCoin77_of_pairCoin81
#print axioms productCoin76_of_pairCoin81
#print axioms onestep72_of_pairCoin81
#print axioms perPair_of_productCoin77
#print axioms sharp81_of_pairCoin81
#print axioms mint54_chain81
#print axioms mint81_verdict

end Mint81

end FrontierB3bMint
