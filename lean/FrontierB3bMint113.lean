/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_113
  (`PointwiseOnWindow112` attack: the per-pair window reading at
  eps/2, the x-dependence obstruction, and the minimal uniform
  remainder):

  Mint112 isolated `PointwiseOnWindow112`: existence of the
  degree-`≤ Dfun89 n eps` family `P` reading `thrBit j x`
  pointwise on every window-good canonical coin (window at
  `eps/2`), and showed it implies `CanonicalComposed111`
  (Mint111) and hence the Mint54 chain.  This mint attacks that
  field and discharges a new piece around it: the per-pair
  sampled window AT `eps/2` and the Mint88 unrestricted reading
  on it, and isolates what genuinely resists uniformity.

  * THE WINDOW-GOOD / BAND-GOOD EQUIVALENCE (DISCHARGED, new in
    this mint): `WindowGood112 n x eps r` is exactly
    `¬ Mint75.BandBad75 n x eps (σOfCanon n r)`, because
    `UpperBad112` (Mint65 `windowDev` form) and
    `Mint75.UpperBad75` (explicit `sqrt10 * sqrt log / sqrt n`
    form) are the same predicate after unfolding
    `Mint65.windowDev`.  The canonical window-good event at
    `eps/2` is therefore the Mint75/Mint83 two-sided band event
    at `eps/2`, so every Mint83/Mint78 window-positioning
    lemma applies at `eps/2` directly.

  * THE PER-PAIR WINDOW AT `eps/2` (DISCHARGED, new in this
    mint): on every window-good canonical coin there is a
    positioned window `[k, k+width)` (`0 < width`) containing
    the true weight, with `(width : ℝ) < 2 * delta79 * n + 2`
    at `eps/2` (`perPairWindowHalf113`, Mint83 `rawWindow83` at
    `eps/2` via the equivalence above).

  * THE PER-PAIR READING (DISCHARGED, new in this mint):
    Mint88's unrestricted engine (`interpUnrestricted88`, the
    Mint48/88 engine via Mint75's `interp_read75` mechanism)
    gives a gate `G` of monomial degree `< width` with
    `G.eval (oneHotVec x) = thrBit j x` on every window-good
    pair (`perPairReadingHalf113`), and `G.DegreeBound width`
    (`perPairDegreeBound113`).  The Mint75 profile mechanism is
    recovered here in the unrestricted (no `k + width ≤ n`)
    form, so the refuted off-top cap never blocks this step.

  * THE X-DEPENDENCE OBSTRUCTION (FORMALIZED, not discharged):
    the per-pair window `[k, k+width)` is positioned from the
    sampled mean `sw/s`, which itself depends on `x`.  Hence
    the per-pair gate `G` above genuinely depends on `x`,
    whereas `PointwiseOnWindow112` requires a single family
    `P` fixed BEFORE `x` and `j` (`∃ P, ∀ j x r`).  Closing
    that gap needs either (a) a uniform window covering all
    weights of window-good `x` for a fixed coin (whose width
    is a priori the full `[0, n]` range, i.e. degree `n+1`
    ≫ `Dfun89`), or (b) a selector/composition that selects
    the `x`-positioned subwindow from the coin.  The numeric
    width-vs-`Dfun89` comparison needed for (b)'s degree
    budget is isolated as the named field `WindowWidth113`;
    the uniform-reading existence itself is the named field
    `UniformPointwise113` (definitionally
    `Mint112.PointwiseOnWindow112`).  Section below shows
    `UniformPointwise113` already implies the whole chain.

  * DEGREE ABSORPTION (CONDITIONAL, discharged): if the
    window width satisfies `width ≤ Dfun89 n eps`, the
    per-pair gate is `Dfun89`-bounded
    (`perPairAbsorbed113`); under `WindowWidth113` every
    window-good pair admits such a gate
    (`perPairDegreeOfWidth113`).  Mint111/112's
    `degreeAbsorption112` (composed `2*D + width ≤ Dfun89`)
    is discharged by application.

  * THE COMPOSITION (DISCHARGED): `UniformPointwise113`
    implies `Mint112.PointwiseOnWindow112` and via
    `Mint112.canonical112_of_pointwise112` the Mint111
    canonical form and the Mint54 chain (recursive, sharp,
    whole-cube assembly).  The alias
    `ComposedPointwise113` (= `ComposedPointwise112`) is
    retained with its reduction.

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise113` (and the numeric `WindowWidth113`
  for the degree budget), with `ComposedPointwise113`
  retained as the original alias field.  No P=NP / P!=NP
  claim.
-/
import FrontierB3bMint112

namespace FrontierB3bMint

open Filter Classical

namespace Mint113

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint112's `OneStep112`,
i.e. Mint111's `OneStep111` (= `Mint72.OneStep72 Dfun89`). -/
def OneStep113 : Prop :=
  Mint112.OneStep112

/-- DISCHARGED: `OneStep113` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep113_iff :
    OneStep113 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Iff.rfl

/-- NAMED SUB-FIELD `ComposedPointwise113` (NOT discharged): Mint112's
`ComposedPointwise112` (= `Mint111.ComposedPointwise111` =
`Mint73.ComposedPointwise73 Dfun89`) — the pointwise
composed-gate correctness on the product coin space.
Retained as the original alias field; the strictly smaller
minimal remainder is `UniformPointwise113` below. -/
def ComposedPointwise113 : Prop :=
  Mint112.ComposedPointwise112

/-- DISCHARGED: `ComposedPointwise113` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise113_iff :
    ComposedPointwise113 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Iff.rfl

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep113`. -/
theorem onestep113_of_composed113 (h : ComposedPointwise113) :
    OneStep113 :=
  Mint112.onestep112_of_composed112 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise113` (NOT discharged):
Mint112's `PointwiseOnWindow112` — existence of the
degree-`≤ Dfun89 n eps` family `P` reading `thrBit j x`
pointwise on every window-good canonical coin (window at
`eps/2`), with `P` fixed before `x` and `j`.  What this mint
discharges around it is the per-pair (x-dependent) reading
below; the uniformity (x-independence) is the irreducible
core. -/
def UniformPointwise113 : Prop :=
  Mint112.PointwiseOnWindow112

/-- DISCHARGED: `UniformPointwise113` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise113_iff :
    UniformPointwise113 ↔ Mint112.PointwiseOnWindow112 :=
  Iff.rfl

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise113`. -/
theorem composed113_of_uniform113 (h : UniformPointwise113) :
    ComposedPointwise113 :=
  Mint112.composed112_of_pointwise112 h

/-- DISCHARGED (reduction): the minimal remainder implies `OneStep113`. -/
theorem onestep113_of_uniform113 (h : UniformPointwise113) :
    OneStep113 :=
  Mint112.onestep112_of_pointwise112 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth113` (NOT discharged):
the raw half-width window size `2 * delta79(n, eps/2) * n + 2`
fits in `Dfun89 n eps`.  This is the degree-budget
comparison the per-pair reading needs in order to be
`Dfun89`-bounded; no library lemma gives a lower bound on
`Dfun89` of the `≈ 6.3 * sqrt(n * log(1/eps))` scale the raw
width demands (Mint57/89 discharge only the upper
`≤ 400 * sqrt(n * (L+30))` closed form). -/
def WindowWidth113 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ≤
      (Mint89.Dfun89 n ε : ℝ)

/-! ## The window-good / band-good equivalence (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint: the canonical window-good
event is exactly the Mint75 band-good event — `UpperBad112`
(Mint65 `windowDev` form) unfolds to `Mint75.UpperBad75`
(the explicit `sqrt10 * sqrt(log(1/eps)) / sqrt n` form). -/
theorem windowGood112_iff_band113 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) :
    Mint112.WindowGood112 n x ε r ↔
      ¬ Mint75.BandBad75 n x ε (Mint111.σOfCanon n r) := by
  constructor
  · intro h
    exact not_or.mpr ⟨h.1, h.2⟩
  · intro h
    exact not_or.mp h

/-- DISCHARGED: window-good implies not band-bad, by the
equivalence above. -/
theorem windowGood_imp_notBand113 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x ε r) :
    ¬ Mint75.BandBad75 n x ε (Mint111.σOfCanon n r) :=
  (windowGood112_iff_band113 n x ε r).mp h

/-- DISCHARGED: not band-bad implies window-good, by the
equivalence above. -/
theorem notBand_imp_windowGood113 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : ¬ Mint75.BandBad75 n x ε (Mint111.σOfCanon n r)) :
    Mint112.WindowGood112 n x ε r :=
  (windowGood112_iff_band113 n x ε r).mpr h

/-- DISCHARGED: the two-sided band inequalities on a
window-good coin — the sampled mean lies strictly inside the
band at `eps/2`.  This is Mint75's `bandGood75_imp75`
transported by the equivalence above. -/
theorem bandGoodHalf113 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (Mint43.weight x : ℝ) / n -
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2)))) / Real.sqrt n <
      (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
    (Mint46.sampleWeight x (Mint111.σOfCanon n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) <
      (Mint43.weight x : ℝ) / n +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2)))) / Real.sqrt n :=
  Mint75.bandGood75_imp75 n x (ε / 2) (Mint111.σOfCanon n r)
    (windowGood_imp_notBand113 n x (ε / 2) r h)

/-! ## The per-pair window at `eps/2` (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (per-pair window at `eps/2`):
on every window-good canonical coin there is a positioned
window containing the true weight, with the raw width bound
at `eps/2`.  Proof: Mint83 `rawWindow83` at `eps/2` via the
equivalence above.  Note the window is per-pair: its
position is computed from the sampled mean of this `x`, so
the resulting gate depends on `x` — see the uniformity
discussion in the header. -/
theorem perPairWindowHalf113 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    ∃ (k width : Nat), 0 < width ∧
      Mint78.WindowContains78 x k width ∧
      (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 := by
  have hε0' : 0 < ε / 2 := by linarith
  obtain ⟨k, kwidth, hr0, hcont, hrw⟩ :=
    Mint83.rawWindow83 n hn x (ε / 2) (Mint111.σOfCanon n r)
      (windowGood_imp_notBand113 n x (ε / 2) r h)
  exact ⟨k, kwidth, hr0, hcont, hrw⟩

/-! ## The per-pair reading (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (the per-pair reading at
`eps/2`): on a window-good pair, Mint88's unrestricted
engine (the Mint48/88 engine via Mint75's `interp_read75`
mechanism) reads `thrBit j x` with monomial degree
`< width`.  There is no `k + width ≤ n` hypothesis, so the
refuted off-top cap never enters. -/
theorem perPairReadingHalf113
    (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (k width : Nat) (G : PolyF2Gate (Fin n × Fin 2)),
      0 < width ∧ (∀ s ∈ G.mons, s.card < width) ∧
      Mint78.WindowContains78 x k width ∧
      (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, kwidth, hr0, hcont, hrw⟩ :=
    perPairWindowHalf113 n hn x ε hε0 hε4 r h
  obtain ⟨G, hdeg, hval⟩ :=
    Mint88.interpUnrestricted88 (n := n) (r := kwidth) (k := k) hr0
      (fun _ => Mint43.thrBit j x)
  have hcont' := hcont
  obtain ⟨i, hi⟩ := hcont'
  exact ⟨k, kwidth, G, hr0, hdeg, hcont, hrw, hval x i hi⟩

/-- DISCHARGED (per-pair degree bound): the per-pair gate
has `DegreeBound width`. -/
theorem perPairDegreeBound113
    (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (k width : Nat) (G : PolyF2Gate (Fin n × Fin 2)),
      0 < width ∧ G.DegreeBound width ∧
      Mint78.WindowContains78 x k width ∧
      (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, kwidth, G, hr0, hdeg, hcont, hrw, hval⟩ :=
    perPairReadingHalf113 n hn x ε hε0 hε4 r h j
  exact ⟨k, kwidth, G, hr0,
    fun s hs => by have := hdeg s hs; omega, hcont, hrw, hval⟩

/-! ## Degree absorption into `Dfun89` (DISCHARGED, conditional) -/

/-- DISCHARGED (conditional absorption): a per-pair gate of
width `width ≤ Dfun89 n eps` is `Dfun89`-bounded. -/
theorem perPairAbsorbed113
    {n : Nat} {ε : ℝ} {width : Nat} {G : PolyF2Gate (Fin n × Fin 2)}
    (hG : G.DegreeBound width) (hw : width ≤ Mint89.Dfun89 n ε) :
    G.DegreeBound (Mint89.Dfun89 n ε) :=
  fun s hs => le_trans (hG s hs) hw

/-- DISCHARGED (per-pair degree under the width field):
every window-good pair admits a `Dfun89`-bounded gate
reading `thrBit j x`, under `WindowWidth113`. -/
theorem perPairDegreeOfWidth113
    (hw : WindowWidth113) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, kwidth, G, hr0, hG, hcont, hrw, hval⟩ :=
    perPairDegreeBound113 n hn x ε hε0 hε4 r h j
  refine ⟨G, perPairAbsorbed113 hG ?_, hval⟩
  have hwidth := hw n ε hn hε0 hε4
  have hlt : (kwidth : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 := hrw
  have : (kwidth : ℝ) ≤ (Mint89.Dfun89 n ε : ℝ) := le_of_lt (lt_of_lt_of_le hlt hwidth)
  exact_mod_cast this

/-- DISCHARGED (degree absorption into `Dfun89`, Mint112 by
application): composed `2*D + width ≤ Dfun89`. -/
theorem degreeAbsorption113 {D width n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : width ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + width ≤ Mint89.Dfun89 n ε :=
  Mint112.degreeAbsorption112 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint112 by
application). -/
theorem degreeBudget113 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤
      (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint112.degreeBudget112 n ε hε0 hε4

/-! ## Discharged reductions by application (Mint112) -/

/-- DISCHARGED (unpack, Mint112 by application). -/
theorem composedUnpack113 (h : ComposedPointwise113)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (IOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (B : Fin Rr → Prop) (_ : DecidablePred B),
          (((Finset.univ.filter (fun r => ¬ B r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 4 ∧
          (((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (IOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4 ∧
          ∀ r, ¬ Mint73.SampleBad73 n x ε (IOf r) → B r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint112.composedUnpack112 h n ε hn hε0 hε4

/-- DISCHARGED (good-fraction bound, Mint112 by application). -/
theorem goodFractionBound113 {Rr : Nat} (hRr : 0 < Rr)
    (P Q : Fin Rr → Prop) [DecidablePred P] [DecidablePred Q]
    {a b : ℝ}
    (hp : (((Finset.univ.filter (fun r => ¬ P r)).card : ℝ) / (Rr : ℝ)) ≤ a)
    (hq : (((Finset.univ.filter (fun r => ¬ Q r)).card : ℝ) / (Rr : ℝ)) ≤ b) :
    (1 : ℝ) - (a + b) ≤
      (((Finset.univ.filter (fun r => P r ∧ Q r)).card : ℝ) / (Rr : ℝ)) :=
  Mint112.goodFractionBound112 hRr P Q hp hq

/-- DISCHARGED (sampling tail, Mint112 by application). -/
theorem samplingTail113 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun I : Fin (Mint57.ceilDiv10 n) → Fin n =>
        (Mint46.sampleWeight x I : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint112.samplingTail112 n hn x ε hε0 hε4

/-- DISCHARGED (canonical balanced, Mint112 context, Mint111 by
application). -/
theorem canonicalBalanced113 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x ε (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 :=
  Mint111.canonicalBalanced111 n hn x ε hε0 hε4

/-- DISCHARGED (explicit window-good set, Mint112 by
application). -/
theorem windowBadQuarter113 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter (fun r => ¬ Mint112.WindowGood112 n x (ε / 2) r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 :=
  Mint112.windowBadQuarter112 n hn x ε hε0 hε4

/-- DISCHARGED (upper tail on canonical coins, Mint112 by
application). -/
theorem canonicalUpperBalanced113 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint112.UpperBad112 n x ε (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 :=
  Mint112.canonicalUpperBalanced112 n hn x ε hε0 hε4

/-- DISCHARGED (window-good fraction, Mint112 by
application). -/
theorem canonicalWindowGood113 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
  Mint112.canonicalWindowGood112 n hn x ε hε0 hε4

/-! ## The minimal named remainder drives the whole chain (DISCHARGED) -/

/-- DISCHARGED (sufficiency): the minimal remainder implies Mint111's
canonical form `CanonicalComposed111`. -/
theorem canonical113_of_uniform113 (h : UniformPointwise113) :
    Mint111.CanonicalComposed111 :=
  Mint112.canonical112_of_pointwise112 h

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise113`. -/
theorem composed113_of_canonical113 (h : Mint111.CanonicalComposed111) :
    ComposedPointwise113 :=
  Mint111.composed111_of_canonical111 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction113 (hstep : OneStep113) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint112.construction112 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive113 (hstep : OneStep113) :
    Mint46.AW15_RecursiveConstruction :=
  Mint112.recursive112 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_113 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep113) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint112.assemblyVia54_112 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive113_of_uniform113 (h : UniformPointwise113) :
    Mint46.AW15_RecursiveConstruction :=
  recursive113 (onestep113_of_uniform113 h)

/-- DISCHARGED (reduction): the minimal remainder implies the sharp
probabilistic construction. -/
theorem construction113_of_uniform113 (h : UniformPointwise113) :
    Mint72.SharpProbabilisticConstruction72 :=
  construction113 (onestep113_of_uniform113 h)

/-- DISCHARGED (reduction): the minimal remainder implies Mint42
whole-cube assembly. -/
theorem assembly113_of_uniform113 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise113) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assemblyVia54_113 hI3 (onestep113_of_uniform113 h)

/-- Verdict record for Mint113 (content-carrying): the per-pair
window and reading at `eps/2` hold unconditionally on every
window-good canonical coin, and the whole chain (recursive +
sharp + whole-cube assembly) follows from the single minimal
named sub-field `UniformPointwise113` (and, via the alias,
from `ComposedPointwise113`); under `WindowWidth113` every
window-good pair admits a `Dfun89`-bounded reading gate
(per pair, not yet uniform). -/
theorem mint113_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r →
      ∃ (k width : Nat), 0 < width ∧
        Mint78.WindowContains78 x k width ∧
        (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2) ∧
    (ComposedPointwise113 → OneStep113) ∧
    (UniformPointwise113 → OneStep113) ∧
    (UniformPointwise113 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise113 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (WindowWidth113 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r → ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2),
        G.DegreeBound (Mint89.Dfun89 n ε) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) := by
  refine ⟨?_, fun h => onestep113_of_composed113 h,
    fun h => onestep113_of_uniform113 h,
    fun h => recursive113_of_uniform113 h,
    fun h => assembly113_of_uniform113 hI3 h, ?_⟩
  · intro n _hn x ε hε0 hε4 r h
    obtain ⟨k, kwidth, hr0, hcont, hrw⟩ :=
      perPairWindowHalf113 n _hn x ε hε0 hε4 r h
    refine ⟨k, kwidth, hr0, hcont, hrw⟩
  · intro hw n _hn x ε hε0 hε4 r h j
    exact perPairDegreeOfWidth113 hw n _hn x ε hε0 hε4 r h j

#print axioms oneStep113_iff
#print axioms composedPointwise113_iff
#print axioms onestep113_of_composed113
#print axioms uniformPointwise113_iff
#print axioms composed113_of_uniform113
#print axioms onestep113_of_uniform113
#print axioms windowGood112_iff_band113
#print axioms windowGood_imp_notBand113
#print axioms notBand_imp_windowGood113
#print axioms bandGoodHalf113
#print axioms perPairWindowHalf113
#print axioms perPairReadingHalf113
#print axioms perPairDegreeBound113
#print axioms perPairAbsorbed113
#print axioms perPairDegreeOfWidth113
#print axioms degreeAbsorption113
#print axioms degreeBudget113
#print axioms composedUnpack113
#print axioms goodFractionBound113
#print axioms samplingTail113
#print axioms canonicalBalanced113
#print axioms windowBadQuarter113
#print axioms canonicalUpperBalanced113
#print axioms canonicalWindowGood113
#print axioms canonical113_of_uniform113
#print axioms construction113
#print axioms recursive113
#print axioms assemblyVia54_113
#print axioms recursive113_of_uniform113
#print axioms construction113_of_uniform113
#print axioms assembly113_of_uniform113
#print axioms mint113_verdict

end Mint113

end FrontierB3bMint
