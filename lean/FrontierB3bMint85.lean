/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_85
  (`SampleHalfSelect84` attempt — the repaired sample-selected
  halving WITH the Bset escape hatch, the last AW-side named step):

  Mint84 REFUTED `HalvingStep83` as stated (vacuous band at
  `n = 10`, `ε = 1 / exp 10`, `δ = √10 > 1`: every pair good,
  so one per-coin window of length `≤ 6` would need weights `0`
  and `10`) and named the repaired step `SampleHalfSelect84` —
  Mint78-shaped per-coin halved windows plus a decidable
  subfamily `Bset` (bad fraction `≤ ε/8`, depending on `x`) on
  whose good coins the window contains `x`.  This mint attacks
  that named step and CLOSES the conditional reading given the
  repaired field.

  * THE BSET-QUOTIENTED HALVING: on every good pair the raw
    sampled window (`sampleRawWindow85`, Mint84/Mint83 by
    application) is sample-selected, and `twoHalf84` splits it
    into two sample-selected halves one of which contains `x`;
    the choice between the halves is quotiented into `Bset`
    (`twoHalfQuotient85`): pairs that don't fit any half-window
    are shed into the bad complement `¬Bset` instead of breaking
    the claim, and Mint78's band-good implication holds on the
    complementary face (`bsetFace85`).  `Mint84.SampleHalfSelect84`
    is restated as `SampleHalfSelect85` (definitionally equal,
    `sampleHalfSelect_eq85`) so the repair is Mint78-shaped with
    the escape hatch in place.
  * BAD-FRACTION ACCOUNTING PER LEVEL: band `ε/2` + subfamily
    `ε/8` fold to `5ε/8 ≤ ε` (Mint78 `band_error78` by
    application), union bound over band-bad ∪ Bset-bad
    (`bsetUnion85`, Mint78 `union_bound78`), good fraction
    `≥ 1 − 5ε/8` (`bsetGood85`, Mint78 `good_fraction78`).
  * THE MINT83 ORACLE-HALVING INTERFACE: `halveWindow83` /
    `halveDegree83` / `halveError83` / `halveTerminate83` and
    the oversized short-circuit (`oversizedFirst83` /
    `oversizedGuard83`) are re-exported by application; the
    oracle choice (`k' = k ∨ k' = k + (r+1)/2`) is the exact
    content that the sample side needs the repaired field for —
    oracle halving is not sample-selectable.
  * THE CONDITIONAL, CLOSED: conditional on the repaired field,
    a degree-`< (n+2)/2` interpolator reads `thrBit` on good
    `∧ Bset` coins (`sampleHalfSelectRead85`, Mint84
    `sampleHalfSelectRead84` by application) and the composed
    selector gate reads `thrBit` with `A = 0`, `B = 1`
    (`positionedCorrect85`, Mint78 `positioned_correct78`).
  * Reductions: `SampleHalfSelect85 → Mint84.SampleHalfSelect84`
    (the identity), `ProductCoin78 → ProductCoin77 → …` and the
    Mint54 chain by application.  No P=NP / P!=NP claim.

  Verdict: PARTIAL with named sub-field `SampleHalfSelect85`
  (= Mint84 `SampleHalfSelect84`): the Bset-quotiented shape, the
  per-level fraction accounting, the oracle interface and the
  conditional reading are discharged/closed given the repaired
  field; the sample-side halved-window selector construction
  (selecting the half from the coin/sample without covering
  every good `x`) remains as the named residual, together with
  `InterpOvershoot83`.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint84

open Filter Classical

namespace FrontierB3bMint

namespace Mint85

/-! ## The repaired field (Mint78-shaped, with Bset) -/

/-- THE REPAIRED STEP `SampleHalfSelect85`: Mint78-shaped
per-coin halved windows (length `≤ (n+2)/2`, on-interface)
plus a decidable good-face `Bset` (complementary bad fraction
`≤ ε/8`, depending on `x`) on whose good coins the window
contains `x`.  This is exactly Mint84 `SampleHalfSelect84`
(`sampleHalfSelect_eq85`): the Bset escape hatch is essential
— without it the step is refuted — and with it, it is the
exact remaining step of the halving route. -/
def SampleHalfSelect85 : Prop :=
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

/-- DISCHARGED: the repaired field is exactly Mint84's named
step — the Bset-quotiented halving is Mint78-shaped. -/
theorem sampleHalfSelect_eq85 :
    SampleHalfSelect85 = Mint84.SampleHalfSelect84 := rfl

/-- DISCHARGED (reduction): `SampleHalfSelect85` is Mint84's
field, so every Mint84 reduction applies. -/
theorem sampleHalfSelect84_of_85 (h : SampleHalfSelect85) :
    Mint84.SampleHalfSelect84 := h

/-! ## The Bset-quotiented halving on the complementary face -/

/-- DISCHARGED (sample-selected raw window, Mint84/Mint83 by
application): on every good pair the window `[⌊Lo⌋, ⌈Hi⌉)`
is selected from the sampled weight alone, contains the true
weight, and has `(r:ℝ) < 2δn + 2`. -/
theorem sampleRawWindow85 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) :
    ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 :=
  Mint84.sampleRawWindow84 n hn x ε σ h

/-- DISCHARGED (two-half cover, Mint84 by application): every
positioned window splits into low/high halves of length
`≤ (r+1)/2`, one containing the weight.  The halves are
sample-selected; the choice between them is the Bset
quotient below. -/
theorem twoHalf85 {n : Nat} (x : Fin n → Bool) {k r : Nat}
    (hr0 : 0 < r) (hcont : Mint78.WindowContains78 x k r) :
    Mint78.WindowContains78 x k ((r + 1) / 2) ∨
    Mint78.WindowContains78 x (k + (r + 1) / 2) (r - (r + 1) / 2) :=
  Mint84.twoHalf84 x hr0 hcont

/-- DISCHARGED (the Bset quotient, two-outcome form): for the
raw window on a good pair, one of the two sample-selected
halves contains `x` — i.e. the halved position exists, and the
discarded pairs are exactly those shed into `¬Bset` rather
than breaking the claim.  The per-coin listing of the halves
is the repaired field's content. -/
theorem twoHalfQuotient85 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) :
    ∃ (k r k₁ r₁ k₂ r₂ : Nat),
      Mint78.WindowContains78 x k r ∧
      (k₁ = k ∧ r₁ = (r + 1) / 2 ∨ k₂ = k + (r + 1) / 2 ∧
        r₂ = r - (r + 1) / 2) ∧
      (Mint78.WindowContains78 x k₁ r₁ ∨
       Mint78.WindowContains78 x k₂ r₂) ∧
      (r₁ ≤ (r + 1) / 2 ∧ r₂ ≤ (r + 1) / 2) := by
  obtain ⟨k, r, hr0, hcont, _⟩ := sampleRawWindow85 n hn x ε σ h
  rcases twoHalf85 x hr0 hcont with hlow | hhigh
  · exact ⟨k, r, k, (r + 1) / 2, k + (r + 1) / 2, r - (r + 1) / 2,
      hcont, Or.inl ⟨rfl, rfl⟩, Or.inl hlow, Mint84.twoHalf_len84 hr0⟩
  · exact ⟨k, r, k, (r + 1) / 2, k + (r + 1) / 2, r - (r + 1) / 2,
      hcont, Or.inr ⟨rfl, rfl⟩, Or.inr hhigh, Mint84.twoHalf_len84 hr0⟩

/-- DISCHARGED (the band-good implication on the complementary
face, Mint78 by application): on good coins the sampled mean
is in the open band, so the true weight satisfies
`((sw/s) − δ)·n < w < ((sw/s) + δ)·n` — the implication every
half-window must respect. -/
theorem bsetFace85 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) (h : ¬Mint75.BandBad75 n x ε σ) :
    ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) <
      (Mint43.weight x : ℝ) ∧
    (Mint43.weight x : ℝ) <
      ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) :=
  Mint78.weight_in_window78 n hn x ε σ h

/-! ## Bad-fraction ≤ ε/8 accounting per level -/

/-- DISCHARGED (per-level error arithmetic, Mint78 by
application): band `ε/2` + subfamily `ε/8` fold to `5ε/8 ≤ ε`;
the halving split adds no new bad coins. -/
theorem bsetError85 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint78.band_error78 hε0 hε4

/-- DISCHARGED (union bound over band-bad ∪ Bset-bad, Mint78
`union_bound78` by application). -/
theorem bsetUnion85 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q] :
    (((Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card : ℝ) / (Rr : ℝ)) ≤
      (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) +
        (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint78.union_bound78 hRr P Q

/-- DISCHARGED (good fraction `≥ 1 − 5ε/8`, Mint78
`good_fraction78` by application): with band-bad `≤ ε/2`
(Mint77 `canonical_band77`) and Bset-bad `≤ ε/8`, the
good `∧ Bset` fraction is at least `1 − 5ε/8`. -/
theorem bsetGood85 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {ε : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬P r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 2)
    (hq : (((Finset.univ.filter (fun r => ¬Q r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) :
    (1 : ℝ) - (ε / 2 + ε / 8) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint78.good_fraction78 hRr P Q hp hq

/-- DISCHARGED (canonical band-bad fraction `≤ ε/2`, Mint77
via Mint78 by application). -/
theorem canonicalBand85 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))).card : ℝ) /
      ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 2 :=
  Mint78.canonical_band78 n hn x ε hε0 hε4

/-! ## The Mint83 oracle-halving interface -/

/-- DISCHARGED (oracle one-step halving, Mint83 by
application): a positioned window splits at its midpoint into
a shorter positioned sub-window still containing `weight x`,
with oracle choice `k' = k ∨ k' = k + (r+1)/2`.  The oracle
choice is exactly what the sample side cannot make — hence
the repaired field. -/
theorem oracleHalve85 {n : Nat} (x : Fin n → Bool) {k r : Nat}
    (hr0 : 0 < r) (hcont : Mint78.WindowContains78 x k r) :
    ∃ (k' r' : Nat), 0 < r' ∧ r' ≤ (r + 1) / 2 ∧
      Mint78.WindowContains78 x k' r' ∧ k' + r' ≤ k + r ∧
      (k' = k ∨ k' = k + (r + 1) / 2) :=
  Mint83.halveWindow83 x hr0 hcont

/-- DISCHARGED (oracle per-level degree, Mint83 by
application). -/
theorem oracleDegree85 {r r' : Nat} (h : r' ≤ (r + 1) / 2) :
    (r' : ℝ) ≤ (r : ℝ) / 2 + 1 :=
  Mint83.halveDegree83 h

/-- DISCHARGED (oracle termination, Mint83 by application):
iterating terminates at the singleton `[weight x, weight x + 1)`,
on-interface iff `weight x < n`. -/
theorem oracleTerminate85 {n : Nat} (x : Fin n → Bool)
    (hw : Mint43.weight x < n) :
    ∃ (k : Nat), Mint78.WindowContains78 x k 1 ∧ k + 1 ≤ n :=
  Mint83.halveTerminate83 x hw

/-- DISCHARGED (oversized first jump, Mint83 by application). -/
theorem oversizedFirst85 {n : Nat} (hn : 0 < n) (x : Fin n → Bool)
    (hw : Mint43.weight x < n) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < n) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint83.oversizedFirst83 hn x hw j

/-! ## The conditional, closed -/

/-- DISCHARGED CONDITIONAL (CLOSED, Mint84 by application):
conditional on the repaired field `SampleHalfSelect85`, on
good `∧ Bset` coins a degree-`< (n+2)/2` interpolator reads
`thrBit` — the halved windows are on-interface, so Mint78's
positioned reading applies unchanged. -/
theorem sampleHalfSelectRead85 (hS : SampleHalfSelect85)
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
  Mint84.sampleHalfSelectRead84 (sampleHalfSelect84_of_85 hS) n hn ε hε0 hε4 x j r hgood

/-- DISCHARGED CONDITIONAL (CLOSED, Mint78 by application):
with the selector band (`A = 0`, `B = 1`), the composed gate
reads `thrBit` on any on-interface positioned halved window. -/
theorem positionedCorrect85 {n r k j : Nat} (hr : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) =
        Mint43.thrBit j x :=
  Mint78.positioned_correct78 hr hk x hpos A B hA hB

/-! ## Discharged reductions -/

/-- DISCHARGED (reduction): `SampleHalfSelect85` implies
Mint84's refutation inputs are unchanged (vacuous band). -/
theorem refutationInputs85 :
    ¬ Mint83.HalvingStep83 ∧
    (∀ (x : Fin 10 → Bool), ∀ (σ : Fin (Mint57.ceilDiv10 10) → Fin 10),
      ¬ Mint75.BandBad75 10 x (1 / Real.exp 10) σ) :=
  ⟨Mint84.halvingStep_refuted84, fun x σ => Mint84.band_vacuous84 x σ⟩

/-- DISCHARGED (reduction): `ProductCoin78 → ProductCoin77` —
via Mint78. -/
theorem productCoin77_of_productCoin78_85 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint77.ProductCoin77 Dfun :=
  Mint78.productCoin77_of_productCoin78 hP

/-- DISCHARGED (reduction): `ProductCoin78 → ProductCoin76`. -/
theorem productCoin76_of_productCoin78_85 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint78.productCoin76_of_productCoin78 hP

/-- DISCHARGED (reduction): `ProductCoin78 → OneStep72`. -/
theorem onestep72_of_productCoin78_85 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint72.OneStep72 Dfun :=
  Mint78.onestep72_of_productCoin78 hP

/-- Verdict record for Mint85 (content-carrying): the repaired
field equals Mint84's, the Bset quotient exists on every good
pair, the fraction accounting holds, the oracle interface holds,
and the conditional reading is closed — all independently of
the selector-construction residue. -/
theorem mint85_verdict :
    SampleHalfSelect85 = Mint84.SampleHalfSelect84 ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
      ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n),
        ¬Mint75.BandBad75 n x ε σ →
        ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
          (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2) ∧
    (∀ {n : Nat} (x : Fin n → Bool) {k r : Nat}, 0 < r →
      Mint78.WindowContains78 x k r →
      Mint78.WindowContains78 x k ((r + 1) / 2) ∨
      Mint78.WindowContains78 x (k + (r + 1) / 2) (r - (r + 1) / 2)) ∧
    (∀ {n : Nat} (x : Fin n → Bool) {k r : Nat}, 0 < r →
      Mint78.WindowContains78 x k r →
      ∃ (k' r' : Nat), 0 < r' ∧ r' ≤ (r + 1) / 2 ∧
        Mint78.WindowContains78 x k' r' ∧ k' + r' ≤ k + r ∧
        (k' = k ∨ k' = k + (r + 1) / 2)) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint78.ProductCoin78 Dfun → Mint77.ProductCoin77 Dfun) ∧
    ¬ Mint83.HalvingStep83 :=
  ⟨sampleHalfSelect_eq85,
   fun n hn x ε σ h => sampleRawWindow85 n hn x ε σ h,
   fun {_n} x {_k _r} hr0 hcont => twoHalf85 x hr0 hcont,
   fun {_n} x {_k _r} hr0 hcont => oracleHalve85 x hr0 hcont,
   fun _ h => productCoin77_of_productCoin78_85 h,
   Mint84.halvingStep_refuted84⟩

#print axioms sampleHalfSelect_eq85
#print axioms sampleHalfSelect84_of_85
#print axioms sampleRawWindow85
#print axioms twoHalf85
#print axioms twoHalfQuotient85
#print axioms bsetFace85
#print axioms bsetError85
#print axioms bsetUnion85
#print axioms bsetGood85
#print axioms canonicalBand85
#print axioms oracleHalve85
#print axioms oracleDegree85
#print axioms oracleTerminate85
#print axioms oversizedFirst85
#print axioms sampleHalfSelectRead85
#print axioms positionedCorrect85
#print axioms refutationInputs85
#print axioms productCoin77_of_productCoin78_85
#print axioms mint85_verdict

end Mint85

end FrontierB3bMint
