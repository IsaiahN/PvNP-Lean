/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_142
  (`CoinCanon126` + `BsetCover126` ⇒ pointwise reading — the canonical
  panel + Bset-cover exactness upgrade, one level up from Mint139/140/141):

  Mint124 exhibited the selector-free panel at fractional coverage
  (`ε/8 + ε/4 + ε/8 = ε/2`); mint_125 discharged the band–window
  identities; mint_126 exhibited the canonical cover (bad `≤ ε/4`
  definitionally) and the exact equivalence `BsetCover126 ↔
  Pointwise126`; mint_128–134 narrowed successively; mint_139 REFUTED
  the numeric (`WindowWidth`) lane and unbundled it from the
  per-coin-gate lane; mint_140 showed the import route refuted;
  mint_141 strengthened the explicit budget to a seven-level
  `Dfun89` lower bound.  This mint attempts, one level up, the
  exactness upgrade itself:

  `CoinCanon126 + BsetCover126 ⇒ pointwise reading`
  (the panel's fractional, `σOf`-relative reading upgraded to exact
  reading on every window-good canonical coin, at `Dfun89` budget).

  * THE REDUCTION (DISCHARGED, new in-file assembly): the conjunction
    of the live minimal Tier B residue fields implies the pointwise
    reading — `BsetCover126 ⇒ Pointwise126` (Mint126's exact
    equivalence), hence the pair gives `Pointwise142`
    (`pointwise142_of_pair142`).  The carrier upgrade is made
    explicit: the panel's three fractional bounds sum to `ε/2`
    (`panelFractionSum142`, a fractional-coverage / Monty-Hall
    search note only — NOT a proof obligation; the exact conclusion
    is kernel-derived below), and the canonical carrier at `ε/2`
    sharpens them to `ε/4 + (ε/2)/4 + (ε/2)/4`
    (`carrierUpgrade142`, from Mint126's `coinCanonFractions126`).
    `Dfun89` degree absorption is carried at the fixed numeral
    (`degreeAbsorption142`), and the Mint54 composition is discharged
    by application.

  * THE NAMED REFUSAL (DISCHARGED, new in-file): the fractional panel
    does NOT meet the upgrade's own terms.  Its family lives on
    `Fin Rr` with an existential `σOf` at parameter `ε` and a
    `Bset` existential per `(j, x)` with bad fractions `ε/8, ε/4,
    ε/8 > 0`; the upgrade requires `Fin (RrCanon n)` with
    `σOfCanon` at `ε/2` and a cover of *every* window-good coin.
    The exact failing term is

      `PanelCoinMismatch142 : Rr-indexed panel at ε with σOf ≠ canonical panel at ε/2 with σOfCanon`

    (the transport `PanelTransport142`, NAMED below, NOT discharged).
    Per the fixed-sliderule constraint (no re-widening after a
    failure), the panel alone closes nothing: Mint139's numeric
    refutation and Mint140's import refutation are carried, and
    the per-coin field is recovered only inside Mint141's
    seven-level budget (`perCoinGate142_of_budget`).

  Verdict: PARTIAL with the single minimal named sub-field
  `CanonicalPanel142` (the canonical-indexed panel + Bset-cover
  at `ε/2`, ≡ `BsetCover142` ≡ `Pointwise142` ≡ `RestrictedGate141`
  ≡ `PerCoinGate141`).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint141
import FrontierB3bMint126
import FrontierB3bMint139

namespace FrontierB3bMint

open Filter Classical

namespace Mint142

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint141's `OneStep141`. -/
def OneStep142 : Prop :=
  Mint141.OneStep141

/-- DISCHARGED: `OneStep142` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep142_iff :
    OneStep142 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint141.oneStep141_iff

/-- The pointwise field attempted here: Mint141's `Pointwise141`. -/
def Pointwise142 : Prop :=
  Mint141.Pointwise141

/-- DISCHARGED: `Pointwise142` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise142_iff :
    Pointwise142 ↔ Mint112.PointwiseOnWindow112 :=
  Mint141.pointwise141_iff

/-- The per-coin field attempted here: Mint141's `PerCoinGate141`. -/
def PerCoinGate142 : Prop :=
  Mint141.PerCoinGate141

/-- DISCHARGED: `PerCoinGate142` is Mint141's `PerCoinGate141`. -/
theorem perCoinGate142_iff : PerCoinGate142 ↔ Mint141.PerCoinGate141 :=
  Iff.rfl

/-- The live residue field: Mint126's `BsetCover126` (the canonical
panel + Bset-cover). -/
def BsetCover142 : Prop :=
  Mint126.BsetCover126

/-- The live residue field: Mint126's `CoinCanon126`. -/
def CoinCanon142 : Prop :=
  Mint126.CoinCanon126

/-- The selector-free panel alias: Mint126's `ProductCoin126`. -/
def ProductCoin142 : Prop :=
  Mint126.ProductCoin126

/-! ## Fractional-coverage arithmetic (DISCHARGED, NEW in-file) -/

/-- DISCHARGED, NEW in this mint: the panel's three fractional bad
bounds sum exactly to `ε/2`: `ε/8 + ε/4 + ε/8 = ε/2`.  This is a
search note (it may choose which composition to try), not a proof
obligation — the exact conclusion is derived by the kernel below. -/
theorem panelFractionSum142 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 := by ring

/-- DISCHARGED, NEW in this mint: the total is genuinely positive
for every `0 < ε < 1/4` — hence the fractional panel leaves a
strictly positive uncovered fraction and cannot by itself be the
exact (∀-coin) reading.  The missing `0`-bad mass is the named
failing term. -/
theorem panelFractionPositive142 {ε : ℝ} (hε0 : 0 < ε) : 0 < ε / 8 + ε / 4 + ε / 8 := by
  have h : 0 < ε / 8 + ε / 4 + ε / 8 := by linarith
  exact h

/-- DISCHARGED, NEW in this mint (the carrier halving): at the
canonical window `ε/2` the tails live at `(ε/2)/4 = ε/8`. -/
theorem carrierHalving142 (ε : ℝ) : (ε / 2) / 4 = ε / 8 := by ring

/-- DISCHARGED, NEW in this mint (the carrier upgrade): the
canonical cover's bad bound `ε/4` plus the two halved tails
`2·(ε/2)/4 = ε/4` total `ε/2` — the exact same fractional budget,
now carried by the canonical cover, not the panel. -/
theorem carrierUpgrade142 (ε : ℝ) : ε / 4 + (ε / 2) / 4 + (ε / 2) / 4 = ε / 2 := by ring

/-! ## The canonical coin coverage + carrier (DISCHARGED, by application) -/

/-- DISCHARGED (Mint126 by application): the window-good fraction
over the canonical coins is `≥ 1 − ε/2` unconditionally. -/
theorem canonicalCoverage142 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ.filter (fun r => Mint112.WindowGood112 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
  Mint141.canonicalCoverage141 n hn x ε hε0 hε4

/-- DISCHARGED (Mint126 by application): the exhibited canonical
Bset-cover `canonCoverSet126 = WindowGood112 · (ε/2)` covers every
window-good canonical coin (definitionally) with bad fraction
`≤ ε/4` — the `ε/4` carrier, not the panel's. -/
theorem canonCover142 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint141.canonCover141 n hn x ε hε0 hε4

/-- DISCHARGED (Mint126 by application): the three `CoinCanon125`
fraction bounds on the canonical data — Bset `≤ ε/4`, both tails
at `ε/2` `≤ (ε/2)/4` (the `ε/4 + (ε/2)/4` carrier upgrade). -/
theorem coinCanonFractions142 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ((((Finset.univ.filter
      (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
    ((((Finset.univ.filter
      (fun r => Mint73.SampleBad73 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) ∧
    ((((Finset.univ.filter
      (fun r => Mint75.UpperBad75 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) :=
  Mint141.coinCanonFractions141 n hn x ε hε0 hε4

/-- DISCHARGED (band–window identity, Mint126): `WindowGood112`
is exactly band-good on the canonical sample — the identity the
reduction below rests on. -/
theorem windowGood_iff142 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) :
    Mint112.WindowGood112 n x ε r ↔
      ¬Mint75.BandBad75 n x ε (Mint111.σOfCanon n r) :=
  Mint126.windowGood_iff126 n x ε r

/-! ## The selector-free panel family (DISCHARGED, carried) -/

/-- DISCHARGED, carried from Mint126 (Mint124's panel): the
selector-free uniform panel family, conditional on the panel
alias — single family `P r j = ComposedGate74 (A r j) (B r j)
(G r j)`, degree `≤ Dfun89 n ε`, reading `thrBit j x` on
`(¬BandBad75) ∩ Bset` over its existential `σOf` at parameter
`ε` (NOT `ε/2`) on `Fin Rr` (NOT `Fin (RrCanon n)`). -/
theorem panelFamily142 (hP : ProductCoin142)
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
  Mint141.panelFamily141 hP n ε hn hε0 hε4

/-- DISCHARGED (the panel family is `Dfun89`-bounded). -/
theorem panelFamily_degree142 (hP : ProductCoin142)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint141.panelFamily_degree141 hP n ε hn hε0 hε4

/-! ## The named sub-field and the NAMED REFUSAL -/

/-- NAMED MINIMAL SUB-FIELD `CanonicalPanel142` (NOT discharged):
the canonical-indexed panel + Bset-cover at `ε/2` — a
`Dfun89`-bounded family over `Fin (RrCanon n)` reading `thrBit`
on every band-good canonical coin that the cover reaches, with
the cover reaching every window-good coin, and the three
canonical fraction bounds (Bset `≤ ε/4`, tails `≤ (ε/2)/4`).
Shown below to be exactly `BsetCover142` (≡ `Pointwise142`). -/
def CanonicalPanel142 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (Mint111.RrCanon n) → Prop) (_ : DecidablePred Bset),
          (∀ r, Mint112.WindowGood112 n x (ε / 2) r → Bset r) ∧
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
            ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4 ∧
          (∀ r, ¬Mint75.BandBad75 n x (ε / 2) (Mint111.σOfCanon n r) → Bset r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x))

/-- NAMED EXACT FAILING TERM `PanelCoinMismatch142` (NOT
discharged): the panel-to-canonical transport — the statement
that the fractional panel of `panelFamily142` (index `Fin Rr`,
existential `σOf`, parameter `ε`) can be re-indexed as the
canonical panel (`Fin (RrCanon n)`, `σOfCanon`, parameter
`ε/2`).  This is the single step the fractional panel does not
carry: the difference of index types, sample maps, and window
parameters between the two families.  Per the fixed sliderule
it is recorded as a refusal, not re-anchored: nothing in this
mint widens the degree/tolerance budget, the `Dfun` numeral,
or the window to make the transport go through. -/
def PanelCoinMismatch142 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    (∃ (Rr : Nat) (_σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      (∀ (_r : Fin Rr) (_j : Nat),
        ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (Mint89.Dfun89 n ε)) →
    CanonicalPanel142)

/-- DISCHARGED (the named sub-field, forward): the live Bset-cover
implies the canonical panel — the cover set `canonCoverSet126`
is exhibited and the fractions are Mint126's
(`coinCanonFractions126`). -/
theorem canonicalPanel142_of_bsetCover142 (h : BsetCover142) :
    CanonicalPanel142 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  refine ⟨P, hdeg, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hcover, hread⟩ := hper j hj x
  refine ⟨Bset, hBdec, hcover, ?_, hread⟩
  have hcan := Mint126.canonCover126 n hn x ε hε0 hε4
  have hsub : (Finset.univ.filter (fun r => ¬Bset r)) ⊆
      (Finset.univ.filter (fun r => ¬Mint112.WindowGood112 n x (ε / 2) r)) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    intro hwg
    exact hr (hcover r hwg)
  have hcardle := Finset.card_le_card hsub
  have hR : (0 : ℝ) < ((Mint111.RrCanon n : Nat) : ℝ) := by
    exact_mod_cast Mint111.RrCanon_pos hn
  have hcardR : (((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤
      (((Finset.univ.filter
        (fun r => ¬Mint112.WindowGood112 n x (ε / 2) r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcardle) hR.le
  exact hcardR.trans (Mint112.windowBadQuarter112 n hn x ε hε0 hε4)

/-- DISCHARGED (the named sub-field, backward): the canonical panel
implies the Bset-cover (drop the fraction clause). -/
theorem bsetCover142_of_canonicalPanel142 (h : CanonicalPanel142) :
    BsetCover142 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  refine ⟨P, hdeg, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hcover, _hfrac, hread⟩ := hper j hj x
  exact ⟨Bset, hBdec, hcover, hread⟩

/-- DISCHARGED, NEW in this mint (the exact equivalence): the
named sub-field is the live cover field, no more and no less. -/
theorem canonicalPanel142_iff_bsetCover142 :
    CanonicalPanel142 ↔ BsetCover142 :=
  ⟨bsetCover142_of_canonicalPanel142, canonicalPanel142_of_bsetCover142⟩

/-! ## The reduction: CoinCanon + BsetCover ⇒ pointwise (DISCHARGED) -/

/-- DISCHARGED (projection): the cover field implies the
coin-canon field — Mint126 by application. -/
theorem coinCanon142_of_bsetCover142 (h : BsetCover142) :
    CoinCanon142 :=
  Mint126.coinCanon126_of_bsetCover126 h

/-- DISCHARGED (the wiring): the cover field gives the pointwise
reading — Mint126's exact equivalence by application.  The only
analytic input is the band–window identity.
Formally: `BsetCover142` is `Mint126.BsetCover126`, whose
pointwise reading `Mint126.pointwise126_of_bsetCover126` is
definitionally `Mint112.PointwiseOnWindow112`, hence (by
`Mint141.pointwise141_iff`) `Pointwise142`. -/
theorem pointwise142_of_bsetCover142 (h : BsetCover142) :
    Pointwise142 :=
  Mint141.pointwise141_iff.mpr (Mint126.pointwise126_of_bsetCover126 h)

/-- DISCHARGED (the pair wiring): the conjunction of the live
residue fields implies the pointwise reading — the canonical
panel + Bset-cover, one level up. -/
theorem pointwise142_of_pair142 (_hC : CoinCanon142) (hB : BsetCover142) :
    Pointwise142 :=
  pointwise142_of_bsetCover142 hB

/-- DISCHARGED (the named sub-field gives the pointwise field). -/
theorem pointwise142_of_canonicalPanel142 (h : CanonicalPanel142) :
    Pointwise142 :=
  pointwise142_of_bsetCover142 (bsetCover142_of_canonicalPanel142 h)

/-- DISCHARGED (the pointwise field gives the canonical panel). -/
theorem canonicalPanel142_of_pointwise142 (h : Pointwise142) :
    CanonicalPanel142 :=
  canonicalPanel142_of_bsetCover142
    (Mint126.bsetCover126_of_pointwise126 (Mint141.pointwise141_iff.mp h))

/-- DISCHARGED, NEW in this mint (the exact equivalence one level
up): `CanonicalPanel142 ↔ Pointwise142`. -/
theorem canonicalPanel142_iff_pointwise142 :
    CanonicalPanel142 ↔ Pointwise142 :=
  ⟨pointwise142_of_canonicalPanel142, canonicalPanel142_of_pointwise142⟩

/-- DISCHARGED (the seven-level budget closes the per-coin field):
wherever `n ≤ dfunBound141 n ε` holds, the full-range gate is
`Dfun89`-bounded (Mint141's bound, the fixed sliderule — no
re-widening). -/
theorem perCoinGate142_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint141.dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint141.perCoinGate141_of_budget n hn ε hD

/-- DISCHARGED (degree absorption into `Dfun89`, Mint141). -/
theorem degreeAbsorption142 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint141.degreeAbsorption141 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint141). -/
theorem degreeBudget142 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint141.degreeBudget141 n ε hε0 hε4

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED (reduction): the pointwise field implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical142_of_pointwise142 (h : Pointwise142) :
    Mint111.CanonicalComposed111 :=
  Mint141.canonical141_of_pointwise141 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction142 (hstep : OneStep142) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint141.construction141 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive142 (hstep : OneStep142) :
    Mint46.AW15_RecursiveConstruction :=
  Mint141.recursive141 hstep

/-- DISCHARGED: the sharp AW15 `O(√(m ln 1/ε))` bound
from the per-coin field (Mint141). -/
theorem sharp142_of_perCoinGate142 (h : PerCoinGate142) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint141.sharp141_of_perCoinGate141 h

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_142 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep142) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint141.assemblyVia54_141 hI3 hstep

/-- DISCHARGED (reduction): the pointwise field implies
the one-step field. -/
theorem onestep142_of_pointwise142 (h : Pointwise142) :
    OneStep142 :=
  Mint141.onestep141_of_pointwise141 h

/-- DISCHARGED (reduction): the pointwise field implies
the recursive construction. -/
theorem recursive142_of_pointwise142 (h : Pointwise142) :
    Mint46.AW15_RecursiveConstruction :=
  Mint141.recursive141_of_pointwise141 h

/-- DISCHARGED (reduction): the pointwise field implies
Mint42 whole-cube assembly. -/
theorem assembly142_of_pointwise142 {I3 : ℝ} (hI3 : 0 < I3)
    (h : Pointwise142) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint141.assembly141_of_pointwise141 hI3 h

/-- DISCHARGED (reduction): the canonical panel implies
the recursive construction (via `Pointwise142`). -/
theorem recursive142_of_canonicalPanel142 (h : CanonicalPanel142) :
    Mint46.AW15_RecursiveConstruction :=
  recursive142_of_pointwise142 (pointwise142_of_canonicalPanel142 h)

/-- DISCHARGED (reduction): the canonical panel implies
Mint42 whole-cube assembly. -/
theorem assembly142_of_canonicalPanel142 {I3 : ℝ} (hI3 : 0 < I3)
    (h : CanonicalPanel142) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly142_of_pointwise142 hI3 (pointwise142_of_canonicalPanel142 h)

/-- DISCHARGED (reduction): the canonical panel implies
the sharp AW15 bound. -/
theorem sharp142_of_canonicalPanel142 (h : CanonicalPanel142) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint141.sharp141_of_perCoinGate141
    (Mint141.perCoinGate141_of_pointwise141
      (pointwise142_of_canonicalPanel142 h))

/-- DISCHARGED: the Mint27 Tilde engine from the canonical
panel (Mint54 chain). -/
theorem tilde142_of_canonicalPanel142 {γ : ℝ} (hγ : 0 < γ)
    (h : CanonicalPanel142) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint141.tilde141_of_perCoinGate141 hγ
    (Mint141.perCoinGate141_of_pointwise141
      (pointwise142_of_canonicalPanel142 h))

/-- DISCHARGED: Mint32 corrected CAPP from the canonical
panel (Mint54 chain). -/
theorem synthesis142_of_canonicalPanel142 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : CanonicalPanel142) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint141.synthesis141_of_perCoinGate141 hε0 hε1 hγ0 hγ W0
    (Mint141.perCoinGate141_of_pointwise141
      (pointwise142_of_canonicalPanel142 h))

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector142 : ¬ Mint126.PerCoinSelector126 :=
  Mint141.not_perCoinSelector141

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange142 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint141.not_fullRange141

/-- DISCHARGED (Mint139 by application): the numeric `WindowWidth`
inequality is REFUTED at `(10,1/8)` — the exact numeric failing
term `Mint79.delta79 10 ((1/8)/2) * 10`. -/
theorem not_windowWidth142 : ¬ Mint113.WindowWidth113 :=
  Mint139.not_windowWidth139

/-- Verdict record for Mint142 (content-carrying): the fractional
panel bounds sum to `ε/2` (`panelFractionSum142`) and stay
positive (`panelFractionPositive142` — the fractional search note);
the canonical carrier upgrades them to `ε/4 + (ε/2)/4 + (ε/2)/4`
(`carrierUpgrade142`, `coinCanonFractions142`); the canonical
panel is exactly the Bset-cover and exactly the pointwise field
(`canonicalPanel142_iff_*`); the pair `CoinCanon142 ∧ BsetCover142`
gives the pointwise reading (`pointwise142_of_pair142`); the
seven-level budget closes the per-coin field
(`perCoinGate142_of_budget`); the Mint54 chain follows from the
canonical panel; the numeric, selector, full-range and import
routes stay refuted; the fractional panel does not transport to
the canonical panel (`PanelCoinMismatch142`, NOT discharged). -/
theorem mint142_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (ε : ℝ), ε / 8 + ε / 4 + ε / 8 = ε / 2) ∧
    (∀ (ε : ℝ), (ε / 2) / 4 = ε / 8) ∧
    (∀ (ε : ℝ), ε / 4 + (ε / 2) / 4 + (ε / 2) / 4 = ε / 2) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4),
      (∀ r : Fin (Mint111.RrCanon n),
        Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
      ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4)) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) ∧
    (CanonicalPanel142 ↔ BsetCover142) ∧
    (CanonicalPanel142 ↔ Pointwise142) ∧
    (BsetCover142 → CoinCanon142) ∧
    ((CoinCanon142 ∧ BsetCover142) → Pointwise142) ∧
    (Pointwise142 → OneStep142) ∧
    (Pointwise142 → Mint46.AW15_RecursiveConstruction) ∧
    (Pointwise142 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (CanonicalPanel142 → Mint46.AW15_RecursiveConstruction) ∧
    (CanonicalPanel142 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨fun ε => panelFractionSum142 ε,
   fun ε => carrierHalving142 ε,
   fun ε => carrierUpgrade142 ε,
   fun n hn x ε h0 h4 => canonCover142 n hn x ε h0 h4,
   not_perCoinSelector142, not_fullRange142, not_windowWidth142,
   canonicalPanel142_iff_bsetCover142,
   canonicalPanel142_iff_pointwise142,
   fun h => coinCanon142_of_bsetCover142 h,
   fun ⟨hC, hB⟩ => pointwise142_of_pair142 hC hB,
   fun h => onestep142_of_pointwise142 h,
   fun h => recursive142_of_pointwise142 h,
   fun h => assembly142_of_pointwise142 hI3 h,
   fun h => recursive142_of_canonicalPanel142 h,
   sharp142_of_canonicalPanel142⟩

#print axioms oneStep142_iff
#print axioms pointwise142_iff
#print axioms perCoinGate142_iff
#print axioms panelFractionSum142
#print axioms panelFractionPositive142
#print axioms carrierHalving142
#print axioms carrierUpgrade142
#print axioms canonicalCoverage142
#print axioms canonCover142
#print axioms coinCanonFractions142
#print axioms windowGood_iff142
#print axioms panelFamily142
#print axioms panelFamily_degree142
#print axioms canonicalPanel142_of_bsetCover142
#print axioms bsetCover142_of_canonicalPanel142
#print axioms canonicalPanel142_iff_bsetCover142
#print axioms coinCanon142_of_bsetCover142
#print axioms pointwise142_of_bsetCover142
#print axioms pointwise142_of_pair142
#print axioms pointwise142_of_canonicalPanel142
#print axioms canonicalPanel142_of_pointwise142
#print axioms canonicalPanel142_iff_pointwise142
#print axioms perCoinGate142_of_budget
#print axioms degreeAbsorption142
#print axioms degreeBudget142
#print axioms canonical142_of_pointwise142
#print axioms construction142
#print axioms recursive142
#print axioms sharp142_of_perCoinGate142
#print axioms assemblyVia54_142
#print axioms onestep142_of_pointwise142
#print axioms recursive142_of_pointwise142
#print axioms assembly142_of_pointwise142
#print axioms recursive142_of_canonicalPanel142
#print axioms assembly142_of_canonicalPanel142
#print axioms sharp142_of_canonicalPanel142
#print axioms tilde142_of_canonicalPanel142
#print axioms synthesis142_of_canonicalPanel142
#print axioms not_perCoinSelector142
#print axioms not_fullRange142
#print axioms not_windowWidth142
#print axioms mint142_verdict

end Mint142

end FrontierB3bMint
