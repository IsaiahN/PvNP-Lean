/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_126
  (`CoinCanon125` + `BsetCover125` attack — the canonical panel
  + Bset-cover ⇒ pointwise reading, the last direct-AW15
  analytic residue):

  Mint125 decomposed the exactness upgrade into two named
  steps — coin-canonization (`CoinCanon125`) and Bset-cover
  (`BsetCover125`) — discharged the conditional reduction
  `BsetCover125 ⇒ UniformPointwise125` (via the band–window
  identities), and left both fields undischarged.  This mint
  attacks both fields directly and discharges the cover
  *construction* while isolating the exact residue:
  the pointwise reading itself.

  * THE CANONICAL COIN FAMILY (DISCHARGED, by application):
    the canonical coins are `Fin (RrCanon n)` with sample map
    `σOfCanon n` (Mint111); both sampling tails over them are
    balanced — `canonicalLower126` (`Mint111.canonicalBalanced111`,
    lower tail `≤ ε/4`) and `canonicalUpper126`
    (`Mint112.canonicalUpperBalanced112`, upper tail `≤ ε/4`) —
    so the window-good fraction over the canonical coins is
    `≥ 1 − ε/2` unconditionally (`canonicalWindowGood126`,
    Mint112).

  * THE BSET-COVER SUBFAMILY (DISCHARGED in this mint): the
    explicit canonical cover set `canonCoverSet126 n x ε :=
    WindowGood112 n x (ε/2)` covers every window-good
    canonical coin (cover is definitional) and its bad
    fraction is `≤ ε/4` unconditionally (`canonCover126`, via
    `Mint112.windowBadQuarter112`).  So the Bset-cover *set*
    is exhibited, not hypothesized — the cover half of both
    `CoinCanon125` and `BsetCover125` is discharged; all
    three fraction bounds of `CoinCanon125` (Bset `≤ ε/4`,
    the two tails at `ε/2` `≤ (ε/2)/4`) hold for this
    canonical data.

  * THE NAMED MINIMAL REMAINDER (`Pointwise126`, NOT
    discharged): with the canonical coins, the Bset cover, and
    the band–window identities all discharged, the residue is
    exactly the existence of the degree-`≤ Dfun89 n ε` family
    `P` over the canonical coins reading `thrBit j x`
    pointwise on every window-good coin — i.e.
    `Mint112.PointwiseOnWindow112` (≡ `Mint124.UniformPointwise124`,
    ≡ `UniformPointwise125`).  This mint proves the exact
    equivalence `BsetCover126 ↔ Pointwise126` (the cover
    field *is* the pointwise field, no more and no less),
    so whichever name is used, the remaining step is the
    pointwise gate existence.  The selector route is refuted
    (Mint116/122), the full-range route is refuted
    (Mint123), and every x-independent mixture is certified
    `≤ 1/2` (Mint119/123/124) — the residue survives only
    via a selector-free direct uniform family over the
    canonical coins or the canonicalized panel; neither is
    exhibited in this loop.

  * DEGREE ABSORPTION + MINT54 COMPOSITION (DISCHARGED, by
    application): the panel family is `Dfun89`-bounded;
    `2·D + r ≤ Dfun89` absorption + budget; the full chain
    `Pointwise126 → OneStep126 →` Mint72 construction,
    Mint46 recursive, Mint42 assembly (and the same chain
    from `BsetCover126`, `CoinCanon126`-provenance noted).

  Verdict: PARTIAL with the single minimal named sub-field
  `Pointwise126` (≡ `BsetCover126` ≡ `Mint112.PointwiseOnWindow112`);
  `CoinCanon125`/`BsetCover125` remain undischarged *as
  pointwise fields* but their cover/fraction content is
  discharged.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint125
import FrontierB3bMint112
import FrontierB3bMint88

namespace FrontierB3bMint

open Filter Classical

namespace Mint126

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint125's `OneStep125`. -/
def OneStep126 : Prop :=
  Mint125.OneStep125

/-- DISCHARGED: `OneStep126` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep126_iff :
    OneStep126 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint125.oneStep125_iff

/-- NAMED MINIMAL SUB-FIELD `Pointwise126` (NOT discharged):
the pointwise reading over the canonical coins —
`Mint112.PointwiseOnWindow112` (≡ `Mint125.UniformPointwise125`):
a degree-`≤ Dfun89 n ε` family `P` over `Fin (RrCanon n)`
reading `thrBit j x` on every window-good canonical coin
(window at `ε/2`).  Shown below to be exactly `BsetCover126`. -/
def Pointwise126 : Prop :=
  Mint112.PointwiseOnWindow112

/-- DISCHARGED: `Pointwise126` is definitionally
`Mint125.UniformPointwise125`. -/
theorem pointwise126_iff :
    Pointwise126 ↔ Mint125.UniformPointwise125 :=
  Mint125.uniformPointwise125_iff.symm

/-- NAMED SUB-FIELD `BsetCover126` (NOT discharged as a
pointwise field): Mint125's `BsetCover125` — the canonical
panel + Bset-cover.  Shown below to be definitionally
equivalent (via `windowGood_iff`) to `Pointwise126`. -/
def BsetCover126 : Prop :=
  Mint125.BsetCover125

/-- NAMED SUB-FIELD `CoinCanon126` (NOT discharged as a
pointwise field): Mint125's `CoinCanon125`. -/
def CoinCanon126 : Prop :=
  Mint125.CoinCanon125

/-- DISCHARGED (projection): the cover field implies the
coin-canon field (drop the cover clause) — Mint125 by
application. -/
theorem coinCanon126_of_bsetCover126 (h : BsetCover126) :
    CoinCanon126 :=
  Mint125.coinCanon125_of_bsetCover125 h

/-- The selector-free panel alias (Mint125's `ProductCoin125`). -/
def ProductCoin126 : Prop :=
  Mint125.ProductCoin125

/-- THE ATTEMPTED FIELD `PerCoinSelector126` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector126 : Prop :=
  Mint125.PerCoinSelector125

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector126 : ¬ PerCoinSelector126 :=
  Mint125.not_perCoinSelector125

/-! ## Pagination identities (DISCHARGED, by application) -/

/-- DISCHARGED, carried from Mint125: Mint112's upper-bad
predicate is definitionally Mint75's. -/
theorem upperBad_eq126 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint112.UpperBad112 n x ε σ ↔ Mint75.UpperBad75 n x ε σ :=
  Mint125.upperBad_eq125 n x ε σ

/-- DISCHARGED, carried from Mint125: the band–window
identity — Mint75's band is Mint112's window at the same
parameter. -/
theorem band_window_identity126 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    ¬Mint75.BandBad75 n x ε σ ↔
      (¬Mint73.SampleBad73 n x ε σ ∧ ¬Mint112.UpperBad112 n x ε σ) :=
  Mint125.band_window_identity125 n x ε σ

/-- DISCHARGED, carried from Mint125: `WindowGood112` is
exactly band-good on the canonical sample. -/
theorem windowGood_iff126 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) :
    Mint112.WindowGood112 n x ε r ↔
      ¬Mint75.BandBad75 n x ε (Mint111.σOfCanon n r) :=
  Mint125.windowGood_iff125 n x ε r

/-! ## The canonical coin family (DISCHARGED, by application) -/

/-- DISCHARGED (lower tail over the canonical coins):
Mint111 by application — SampleBad fraction `≤ ε/4`. -/
theorem canonicalLower126 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x ε (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 :=
  Mint111.canonicalBalanced111 n hn x ε hε0 hε4

/-- DISCHARGED (upper tail over the canonical coins):
Mint112 by application — UpperBad fraction `≤ ε/4`. -/
theorem canonicalUpper126 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => Mint75.UpperBad75 n x ε (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 := by
  have h := Mint112.canonicalUpperBalanced112 n hn x ε hε0 hε4
  have hfil : (Finset.univ.filter
        (fun r => Mint75.UpperBad75 n x ε (Mint111.σOfCanon n r))) =
      (Finset.univ.filter
        (fun r => Mint112.UpperBad112 n x ε (Mint111.σOfCanon n r))) :=
    Finset.filter_congr (fun r _ => (upperBad_eq126 n x ε (Mint111.σOfCanon n r)).symm)
  rwa [hfil]

/-- DISCHARGED (two-sided window-good fraction over the
canonical coins): Mint112 by application — window-good
fraction `≥ 1 − ε/2`. -/
theorem canonicalWindowGood126 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
  Mint112.canonicalWindowGood112 n hn x ε hε0 hε4

/-- DISCHARGED (the explicit canonical cover set's bad
fraction): Mint112 `windowBadQuarter112` by application —
bad fraction `≤ ε/4` at the `ε/2` window. -/
theorem windowBadQuarter126 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter
      (fun r => ¬Mint112.WindowGood112 n x (ε / 2) r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 :=
  Mint112.windowBadQuarter112 n hn x ε hε0 hε4

/-! ## The Bset-cover subfamily (DISCHARGED in this mint) -/

/-- The explicit canonical Bset-cover subfamily: the
window-good set at `ε/2` over the canonical coins.  This is
the subfamily-good set exhibited in this mint — the cover
clause is definitional (`r` window-good implies it is in the
set). -/
def canonCoverSet126 (n : Nat) (x : Fin n → Bool) (ε : ℝ) :
    Fin (Mint111.RrCanon n) → Prop :=
  fun r => Mint112.WindowGood112 n x (ε / 2) r

/-- DISCHARGED, NEW in this mint (the exhibited canonical
Bset-cover): `canonCoverSet126` covers every window-good
canonical coin and its bad fraction is `≤ ε/4` — both
unconditionally.  Proof: cover by definition; bad fraction
by `windowBadQuarter112`.  This discharges the cover half
of `CoinCanon125`/`BsetCover125`; the undischarged residue
is the pointwise gate existence (`Pointwise126`). -/
theorem canonCover126 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  ⟨fun _ hwg => hwg, windowBadQuarter126 n hn x ε hε0 hε4⟩

/-- DISCHARGED (the exhibited cover as an existential, the
form BsetCover's Bset field takes): for every `(n, ε, x)`
there is a decidable `Bset` covering all window-good
canonical coins with bad fraction `≤ ε/4`. -/
theorem canonCoverExists126 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Bset : Fin (Mint111.RrCanon n) → Prop) (_ : DecidablePred Bset),
      (∀ r, Mint112.WindowGood112 n x (ε / 2) r → Bset r) ∧
      ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  ⟨canonCoverSet126 n x ε, fun _r => Classical.propDecidable _,
    (canonCover126 n hn x ε hε0 hε4).1, (canonCover126 n hn x ε hε0 hε4).2⟩

/-- DISCHARGED (the three fraction bounds of
`CoinCanon125` on the canonical data): for the exhibited
cover set, Bset-bad `≤ ε/4` and both tails at `ε/2`
`≤ (ε/2)/4`.  Proof: `windowBadQuarter112` for Bset,
`Mint111.canonicalBalanced111` /
`Mint112.canonicalUpperBalanced112` at `ε/2` for the
tails. -/
theorem coinCanonFractions126 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ((((Finset.univ.filter
      (fun r => ¬canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
    ((((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) ∧
    ((((Finset.univ.filter
      (fun r => Mint75.UpperBad75 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) :=
  ⟨windowBadQuarter126 n hn x ε hε0 hε4,
    Mint111.canonicalBalanced111 n hn x (ε / 2) (by linarith) (by linarith),
    by have h := Mint112.canonicalUpperBalanced112 n hn x (ε / 2)
        (by linarith) (by linarith)
       have hfil : (Finset.univ.filter
             (fun r => Mint75.UpperBad75 n x (ε / 2) (Mint111.σOfCanon n r))) =
           (Finset.univ.filter
             (fun r => Mint112.UpperBad112 n x (ε / 2) (Mint111.σOfCanon n r))) :=
         Finset.filter_congr
           (fun r _ => (upperBad_eq126 n x (ε / 2) (Mint111.σOfCanon n r)).symm)
       rwa [hfil]⟩

/-! ## The exact equivalence (DISCHARGED in this mint) -/

/-- DISCHARGED (pointwise reading from the cover field,
conditional): given the canonical band-reading and cover,
window-good reading follows by `windowGood_iff126` —
Mint125 `pointwise_of_cover125` by application. -/
theorem pointwise126_of_bsetCover126 (h : BsetCover126) :
    Pointwise126 :=
  Mint125.uniformPointwise125_iff.mp (Mint125.uniform125_of_bsetCover125 h)

/-- DISCHARGED, NEW in this mint (the cover field from the
pointwise field): given the pointwise reading, take
`Bset := canonCoverSet126` (cover definitional) and read
via the band–window identity `windowGood_iff126`.  Hence
`BsetCover126 ↔ Pointwise126` — the cover field is the
pointwise field, exactly. -/
theorem bsetCover126_of_pointwise126 (h : Pointwise126) :
    BsetCover126 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  refine ⟨P, hdeg, ?_⟩
  intro j hj x
  refine ⟨canonCoverSet126 n x ε, fun r => Classical.propDecidable _,
    fun r hwg => hwg, ?_⟩
  intro r hband _hbs
  exact hper j hj x r ((windowGood_iff126 n x (ε / 2) r).mpr hband)

/-- DISCHARGED, NEW in this mint (the exact equivalence):
the Bset-cover field and the pointwise field are the same
claim — the canonical cover set is exhibited
(`canonCover126`), so the only content of `BsetCover125`
beyond the discharged cover is the pointwise reading. -/
theorem bsetCover126_iff_pointwise126 :
    BsetCover126 ↔ Pointwise126 := by
  constructor
  · exact pointwise126_of_bsetCover126
  · exact bsetCover126_of_pointwise126

/-- DISCHARGED (reduction): the pointwise field implies
the one-step field (via the cover field and Mint125). -/
theorem onestep126_of_pointwise126 (h : Pointwise126) :
    OneStep126 :=
  Mint125.onestep125_of_uniform125
    (Mint125.uniform125_of_bsetCover125 (bsetCover126_of_pointwise126 h))

/-! ## The selector-free uniform panel family (DISCHARGED, by application) -/

/-- DISCHARGED, carried from Mint125 (the selector-free
uniform panel family, conditional on `ProductCoin126`):
single family of degree `≤ Dfun89`, reading on
`(¬BandBad75) ∩ Bset` over its existential `σOf`. -/
theorem panelFamily126 (hP : ProductCoin126)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin Rr → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint75.UpperBad75 n x ε (σOf r))).card : ℝ) / (Rr : ℝ)) ≤ ε / 8) ∧
          (∀ r, ¬Mint75.BandBad75 n x ε (σOf r) → Bset r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x) :=
  Mint125.panelFamily125 hP n ε hn hε0 hε4

/-- DISCHARGED (the panel family is `Dfun89`-bounded):
Mint125 by application. -/
theorem panelFamily_degree126 (hP : ProductCoin126)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint125.panelFamily_degree125 hP n ε hn hε0 hε4

/-! ## Degree absorption into `Dfun89` (DISCHARGED, by application) -/

/-- DISCHARGED (degree absorption into `Dfun89`). -/
theorem degreeAbsorption126 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint125.degreeAbsorption125 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`). -/
theorem degreeBudget126 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint125.degreeBudget125 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget). -/
theorem degreeAbsorptionChain126 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint125.degreeAbsorptionChain125 hn hε0 hε4 hD hr

/-! ## The interpolation engine (DISCHARGED, by application) -/

/-- DISCHARGED (Mint88 by application): the unrestricted
AW15 interpolation engine. -/
theorem interpEngine126 : Mint46.AW15_InterpEngine :=
  Mint88.interpEngine88

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical126_of_pointwise126 (h : Pointwise126) :
    Mint111.CanonicalComposed111 :=
  Mint125.canonical125_of_uniform125
    (Mint125.uniform125_of_bsetCover125 (bsetCover126_of_pointwise126 h))

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction126 (hstep : OneStep126) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint125.construction125 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive126 (hstep : OneStep126) :
    Mint46.AW15_RecursiveConstruction :=
  Mint125.recursive125 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_126 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep126) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint125.assemblyVia54_125 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive126_of_pointwise126 (h : Pointwise126) :
    Mint46.AW15_RecursiveConstruction :=
  Mint125.recursive125_of_uniform125
    (Mint125.uniform125_of_bsetCover125 (bsetCover126_of_pointwise126 h))

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly126_of_pointwise126 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise126) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint125.assembly125_of_uniform125 hI3
    (Mint125.uniform125_of_bsetCover125 (bsetCover126_of_pointwise126 h))

/-- DISCHARGED (reduction): the cover field implies the
recursive construction (via `Pointwise126`). -/
theorem recursive126_of_bsetCover126 (h : BsetCover126) :
    Mint46.AW15_RecursiveConstruction :=
  recursive126_of_pointwise126 (pointwise126_of_bsetCover126 h)

/-- DISCHARGED (reduction): the cover field implies Mint42
whole-cube assembly (via `Pointwise126`). -/
theorem assembly126_of_bsetCover126 {I3 : ℝ} (hI3 : 0 < I3)
    (h : BsetCover126) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly126_of_pointwise126 hI3 (pointwise126_of_bsetCover126 h)

/-- DISCHARGED (reduction): the panel alias implies
`OneStep126` — the selector-free sufficient condition. -/
theorem onestep126_of_productCoin126 (h : ProductCoin126) :
    OneStep126 :=
  Mint125.onestep125_of_productCoin125 h

/-- DISCHARGED (reduction): the panel alias implies the
recursive construction. -/
theorem recursive126_of_productCoin126 (h : ProductCoin126) :
    Mint46.AW15_RecursiveConstruction :=
  Mint125.recursive125_of_productCoin125 h

/-- DISCHARGED (reduction): the panel alias implies Mint42
whole-cube assembly. -/
theorem assembly126_of_productCoin126 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin126) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint125.assembly125_of_productCoin125 hI3 h

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint122/124 by application): the full-range
sufficient condition stays FALSE. -/
theorem not_fullRange126 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint125.not_fullRange125

/-- DISCHARGED (Mint119/Mint124 by application): every
x-independent mixture over the t-quotient is `≤ 1/2`. -/
theorem mixture_noGo126 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint125.mixture_noGo125 n hn ε hε0 hε4 μ hμ

/-- Verdict record for Mint126 (content-carrying): the
canonical coin family, both tails, the window-good
fraction, the explicit Bset-cover subfamily (bad fraction
`≤ ε/4`, cover definitional) and the three `CoinCanon125`
fraction bounds hold unconditionally; `BsetCover126` is
exactly the pointwise field `Pointwise126`, which implies
the one-step field, Mint46 recursive construction, and
Mint42 whole-cube assembly; the selector and full-range
routes stay refuted.  The pointwise gate existence itself
is NOT discharged. -/
theorem mint126_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4),
      (∀ r : Fin (Mint111.RrCanon n),
        Mint112.WindowGood112 n x (ε / 2) r → canonCoverSet126 n x ε r) ∧
      ((((Finset.univ.filter (fun r => ¬canonCoverSet126 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4)) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4),
      (1 : ℝ) - ε / 2 ≤
        (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
          ((Mint111.RrCanon n : Nat) : ℝ))) ∧
    (¬ PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (BsetCover126 ↔ Pointwise126) ∧
    (BsetCover126 → CoinCanon126) ∧
    (Pointwise126 → OneStep126) ∧
    (Pointwise126 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise126 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (ProductCoin126 → OneStep126) :=
  ⟨fun n hn x ε h0 h4 => canonCover126 n hn x ε h0 h4,
   fun n hn x ε h0 h4 => canonicalWindowGood126 n hn x ε h0 h4,
   not_perCoinSelector126, not_fullRange126,
   bsetCover126_iff_pointwise126,
   fun h => coinCanon126_of_bsetCover126 h,
   fun h => onestep126_of_pointwise126 h,
   fun h => recursive126_of_pointwise126 h,
   fun h => assembly126_of_pointwise126 hI3 h,
   fun h => onestep126_of_productCoin126 h⟩

#print axioms oneStep126_iff
#print axioms pointwise126_iff
#print axioms coinCanon126_of_bsetCover126
#print axioms not_perCoinSelector126
#print axioms upperBad_eq126
#print axioms band_window_identity126
#print axioms windowGood_iff126
#print axioms canonicalLower126
#print axioms canonicalUpper126
#print axioms canonicalWindowGood126
#print axioms windowBadQuarter126
#print axioms canonCover126
#print axioms canonCoverExists126
#print axioms coinCanonFractions126
#print axioms pointwise126_of_bsetCover126
#print axioms bsetCover126_of_pointwise126
#print axioms bsetCover126_iff_pointwise126
#print axioms onestep126_of_pointwise126
#print axioms panelFamily126
#print axioms panelFamily_degree126
#print axioms degreeAbsorption126
#print axioms degreeBudget126
#print axioms degreeAbsorptionChain126
#print axioms interpEngine126
#print axioms canonical126_of_pointwise126
#print axioms construction126
#print axioms recursive126
#print axioms assemblyVia54_126
#print axioms recursive126_of_pointwise126
#print axioms assembly126_of_pointwise126
#print axioms recursive126_of_bsetCover126
#print axioms assembly126_of_bsetCover126
#print axioms onestep126_of_productCoin126
#print axioms recursive126_of_productCoin126
#print axioms assembly126_of_productCoin126
#print axioms not_fullRange126
#print axioms mixture_noGo126
#print axioms mint126_verdict

end Mint126

end FrontierB3bMint
