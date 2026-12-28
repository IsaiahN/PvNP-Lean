/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_143
  (`CanonicalPanel142` attempt — the panel coin-family mismatch
  (Fin Rr σOf existential ε vs Fin (RrCanon n) σOfCanon ε/2);
  the last direct-AW15 analytic residue):

  Mint142 named the panel coin-family mismatch (`PanelCoinMismatch142`)
  and isolated the canonical-indexed panel (`CanonicalPanel142` ≡
  `BsetCover142` ≡ `CoinCanon142` ≡ `Pointwise142` ≡
  `RestrictedGate141`) as the single minimal named sub-field, with
  the fractional panel coverage recorded as a Monty-Hall search
  note only (`ε/8 + ε/4 + ε/8 = ε/2`).  This mint attempts
  `CanonicalPanel142` one level up: reconcile the two coin
  families — the fractional panel on `Fin Rr` with existential
  `σOf` at tolerance-`ε` versus the canonical panel on
  `Fin (RrCanon n)` with `σOfCanon` at tolerance-`ε/2`.

  * THE COIN-FAMILY MORPHISM (DISCHARGED in-file, as a conditional
    transfer): `CoinMorphism143` is the exact data a coin-family
    morphism would have to supply — an index map
    `φ : Fin Rr → Fin (RrCanon n)` carrying the panel gates
    (`P r j = Q (φ r) j`) and the sample maps
    (`σOf r = σOfCanon n (φ r)`).  `morphism_read_transfer143`
    discharges everything such a morphism *would* give: degree
    bounds and the band-good reading transfer verbatim from
    the panel to the canonical family — at the SAME tolerance
    `ε`, because a morphism of index and sample data does not
    touch the window parameter.  It does not produce tolerance
    `ε/2`, and it does not make the bad fractions `0`.

  * THE TOLERANCE BOOKKEEPING (DISCHARGED, new in-file): the
    two tolerances are `ε` (panel) and `ε/2` (canonical), with
    the exact gap `ε − ε/2 = ε/2 > 0` (`tolGap143`,
    `tolHalf_add143`, `tolHalf_lt143`).  Since `ε/2 < ε` for
    `0 < ε`, and since no monotonicity of the bad predicates
    in the window parameter is banked in this loop, the
    mismatch is a NAMED REFUSAL (`CoinTransport143`,
    aliasing Mint142's `PanelCoinMismatch142`), not a
    re-anchoring: nothing here widens the degree/tolerance
    budget, the `Dfun` numeral, or the window to make the
    transport go through.  The panel's fractional total
    stays `> 0` (`panelFractionPositive143`, carried), so the
    fractional reading cannot become the exact `∀`-coin
    reading by re-indexing alone.

  * THE MINIMAL RESIDUE (NAMED, NOT discharged):
    `CanonicalPanel143` — proved below to be exactly
    `BsetCover143`, exactly `Pointwise143`, exactly
    `PerCoinGate143`, and exactly `RestrictedGate143`, so the
    coin-family reconciliation, if it existed, would be
    exactly that field.  The existence of the morphism data
    itself (`CoinFamilyMorphism143`, the undischarged
    existential form) is the isolated remaining step.

  * THE MINT54 COMPOSITION (DISCHARGED, by application):
    `CanonicalPanel143 → Pointwise143 → OneStep143 →`
    Mint72 construction, Mint46 recursive construction,
    sharp AW15, Mint42 assembly, Mint27 Tilde, Mint32
    corrected CAPP; the seven-level budget regime still
    closes the per-coin field at the fixed sliderule.

  Verdict: PARTIAL with the single minimal named sub-field
  `CanonicalPanel143` (≡ `BsetCover143` ≡ `Pointwise143` ≡
  `PerCoinGate143` ≡ `RestrictedGate143` ≡
  `CanonicalPanel142`).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint142
import FrontierB3bMint141
import FrontierB3bMint126

namespace FrontierB3bMint

open Filter Classical

namespace Mint143

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint142's `OneStep142`. -/
def OneStep143 : Prop :=
  Mint142.OneStep142

/-- DISCHARGED: `OneStep143` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep143_iff :
    OneStep143 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint142.oneStep142_iff

/-- The pointwise field attempted here: Mint142's `Pointwise142`. -/
def Pointwise143 : Prop :=
  Mint142.Pointwise142

/-- DISCHARGED: `Pointwise143` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem pointwise143_iff :
    Pointwise143 ↔ Mint112.PointwiseOnWindow112 :=
  Mint142.pointwise142_iff

/-- The per-coin field attempted here: Mint142's `PerCoinGate142`. -/
def PerCoinGate143 : Prop :=
  Mint142.PerCoinGate142

/-- DISCHARGED: `PerCoinGate143` is Mint141's `PerCoinGate141`. -/
theorem perCoinGate143_iff :
    PerCoinGate143 ↔ Mint141.PerCoinGate141 :=
  Mint142.perCoinGate142_iff

/-- The live cover field: Mint142's `BsetCover142`. -/
def BsetCover143 : Prop :=
  Mint142.BsetCover142

/-- The live coin-canon field: Mint142's `CoinCanon142`. -/
def CoinCanon143 : Prop :=
  Mint142.CoinCanon142

/-- The selector-free panel alias: Mint142's `ProductCoin142`. -/
def ProductCoin143 : Prop :=
  Mint142.ProductCoin142

/-! ## Tolerance bookkeeping (DISCHARGED, NEW in-file) -/

/-- DISCHARGED, NEW in this mint: the tolerance decomposition —
the canonical tolerance `ε/2` plus the gap `ε/2` is the panel
tolerance `ε`.  The gap is exactly the amount by which the
two families' window parameters differ. -/
theorem tolHalf_add143 (ε : ℝ) : ε / 2 + ε / 2 = ε := by ring

/-- DISCHARGED, NEW in this mint: the exact tolerance gap —
`ε − ε/2 = ε/2`. -/
theorem tolGap143 (ε : ℝ) : ε - ε / 2 = ε / 2 := by ring

/-- DISCHARGED, NEW in this mint: the gap is genuinely
positive for `0 < ε` — the canonical window is strictly
narrower than the panel window, so the panel's `ε`-reading
says nothing at `ε/2` without a new argument (which this
mint does not supply and does not re-anchor). -/
theorem tolGap_pos143 {ε : ℝ} (hε0 : 0 < ε) : 0 < ε - ε / 2 := by
  have h : ε - ε / 2 = ε / 2 := tolGap143 ε
  linarith

/-- DISCHARGED, NEW in this mint: the canonical tolerance is
strictly below the panel tolerance for `0 < ε`. -/
theorem tolHalf_lt143 {ε : ℝ} (hε0 : 0 < ε) : ε / 2 < ε := by linarith

/-- DISCHARGED, NEW in this mint: the carrier halving, carried
from Mint142 — at the canonical window `ε/2` the tails live
at `(ε/2)/4 = ε/8`. -/
theorem carrierHalving143 (ε : ℝ) : (ε / 2) / 4 = ε / 8 :=
  Mint142.carrierHalving142 ε

/-- DISCHARGED, NEW in this mint: the panel's three fractional
bad bounds sum to `ε/2` (`panelFractionSum143`, a
Monty-Hall search note only — NOT a proof obligation). -/
theorem panelFractionSum143 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint142.panelFractionSum142 ε

/-- DISCHARGED (carried): the fractional total is genuinely
positive — the panel leaves strictly positive uncovered
mass, so re-indexing alone cannot yield exact reading. -/
theorem panelFractionPositive143 {ε : ℝ} (hε0 : 0 < ε) :
    0 < ε / 8 + ε / 4 + ε / 8 :=
  Mint142.panelFractionPositive142 hε0

/-! ## The coin-family morphism (DISCHARGED conditional transfer) -/

/-- The coin-family morphism data (NAMED, NOT discharged as an
existence claim): a `Dfun89`-bounded panel family
`P` on `Fin Rr` with sample map `σOf` factors through an
index map `φ : Fin Rr → Fin (RrCanon n)` into a family `Q`
on the canonical coins, with sample maps agreeing
(`σOf r = σOfCanon n (φ r)`).  This is exactly the data
Mint142's `PanelCoinMismatch142` says the fractional panel
does not supply.  What follows below discharges the
*conditional* transfer: IF such data existed, the reading
would transfer — at tolerance `ε`. -/
def CoinMorphism143 (n Rr : Nat)
    (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
    (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  ∃ (Q : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2))
    (φ : Fin Rr → Fin (Mint111.RrCanon n)),
    (∀ r j, P r j = Q (φ r) j) ∧
    (∀ r, σOf r = Mint111.σOfCanon n (φ r))

/-- The undischarged existence form of the morphism data:
for every admissible `(n, ε)` the panel family of
`panelFamily143` admits a coin-family morphism into the
canonical coins.  This is the isolated remaining step,
stated as a field (NOT discharged). -/
def CoinFamilyMorphism143 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2))
      (σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n),
      CoinMorphism143 n Rr P σOf

/-- DISCHARGED, NEW in this mint (the morphism transfer,
degree): if the panel is `Dfun89`-bounded and a coin-family
morphism exists, the canonical family is `Dfun89`-bounded
on the image coins `φ r` — degree is carried, not improved. -/
theorem morphism_degree_transfer143 {n Rr : Nat}
    {P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)}
    {σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n}
    (ε : ℝ) (hdeg : ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε))
    (hM : CoinMorphism143 n Rr P σOf) :
    ∃ (Q : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (φ : Fin Rr → Fin (Mint111.RrCanon n)),
      (∀ r j, (Q (φ r) j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      (∀ r, σOf r = Mint111.σOfCanon n (φ r)) := by
  obtain ⟨Q, φ, hPeq, hσeq⟩ := hM
  refine ⟨Q, φ, fun r j => ?_, hσeq⟩
  rw [← hPeq r j]
  exact hdeg r j

/-- DISCHARGED, NEW in this mint (the morphism transfer,
reading): if the panel reads `thrBit` on its band-good
`Bset`-coins at tolerance `ε`, and a coin-family morphism
exists, the canonical family `Q` reads `thrBit` on the
image canonical coins that are band-good at the SAME
tolerance `ε` (via `σOf r = σOfCanon n (φ r)`).  The
transfer provably does not move `ε` to `ε/2` and does not
clear the bad fractions — hence it does not by itself
close the canonical panel. -/
theorem morphism_read_transfer143 {n Rr : Nat}
    {P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)}
    {σOf : Fin Rr → Fin (Mint57.ceilDiv10 n) → Fin n}
    (ε : ℝ) (j : Nat) (x : Fin n → Bool)
    (Bset : Fin Rr → Prop)
    (hread : ∀ r, ¬Mint75.BandBad75 n x ε (σOf r) → Bset r →
      (P r j).eval (oneHotVec x) = Mint43.thrBit j x)
    (hM : CoinMorphism143 n Rr P σOf) :
    ∃ (Q : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (φ : Fin Rr → Fin (Mint111.RrCanon n)),
      ∀ r, ¬Mint75.BandBad75 n x ε (Mint111.σOfCanon n (φ r)) → Bset r →
        (Q (φ r) j).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨Q, φ, hPeq, hσeq⟩ := hM
  refine ⟨Q, φ, fun r hband hb => ?_⟩
  have h' : ¬Mint75.BandBad75 n x ε (σOf r) := by
    rw [hσeq r]
    exact hband
  have hread' := hread r h' hb
  rwa [hPeq r j] at hread'

/-! ## The named sub-field and the NAMED REFUSAL -/

/-- NAMED MINIMAL SUB-FIELD `CanonicalPanel143` (NOT
discharged): Mint142's `CanonicalPanel142` — the
canonical-indexed panel + Bset-cover at `ε/2`.  Shown
below to be exactly `BsetCover143`, `Pointwise143`,
`PerCoinGate143` and `RestrictedGate143`. -/
def CanonicalPanel143 : Prop :=
  Mint142.CanonicalPanel142

/-- DISCHARGED: `CanonicalPanel143` is Mint142's
`CanonicalPanel142`. -/
theorem canonicalPanel143_iff :
    CanonicalPanel143 ↔ Mint142.CanonicalPanel142 :=
  Iff.rfl

/-- NAMED REFUSAL `CoinTransport143` (NOT discharged):
Mint142's `PanelCoinMismatch142` — the panel-to-canonical
transport taking the fractional panel (`Fin Rr`,
existential `σOf`, parameter `ε`) to the canonical panel
(`Fin (RrCanon n)`, `σOfCanon`, parameter `ε/2`).  Per the
fixed sliderule this is recorded as a refusal: nothing in
this mint widens the degree/tolerance budget, the `Dfun`
numeral, or the window to make the transport go through.
The morphism-transfer theorems above show the transport,
even if it existed, would carry tolerance `ε` unchanged —
the `ε/2` step needs a genuinely new gate. -/
def CoinTransport143 : Prop :=
  Mint142.PanelCoinMismatch142

/-- DISCHARGED: the refusal is Mint142's mismatch,
transport for transport. -/
theorem coinTransport143_iff :
    CoinTransport143 ↔ Mint142.PanelCoinMismatch142 :=
  Iff.rfl

/-! ## The selector-free panel family (DISCHARGED, carried) -/

/-- DISCHARGED (Mint142 by application): the selector-free
uniform panel family on `Fin Rr` with existential `σOf`
at parameter `ε` (NOT `ε/2`), degree `≤ Dfun89 n ε`,
reading `thrBit` on `(¬BandBad75) ∩ Bset` with bad
fractions `ε/8, ε/4, ε/8`. -/
theorem panelFamily143 (hP : ProductCoin143)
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
  Mint142.panelFamily142 hP n ε hn hε0 hε4

/-- DISCHARGED (the panel family is `Dfun89`-bounded). -/
theorem panelFamily_degree143 (hP : ProductCoin143)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint142.panelFamily_degree142 hP n ε hn hε0 hε4

/-- DISCHARGED (the canonical cover, Mint142): the exhibited
`canonCoverSet126` covers every window-good canonical coin
with bad fraction `≤ ε/4` — the `ε/4` carrier, not the
panel's. -/
theorem canonCover143 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (∀ r : Fin (Mint111.RrCanon n),
      Mint112.WindowGood112 n x (ε / 2) r → Mint126.canonCoverSet126 n x ε r) ∧
    ((((Finset.univ.filter (fun r => ¬Mint126.canonCoverSet126 n x ε r)).card : ℝ) /
      ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) :=
  Mint142.canonCover142 n hn x ε hε0 hε4

/-! ## The exact equivalence chain (DISCHARGED) -/

/-- DISCHARGED (Mint142 by application): the canonical panel
is exactly the Bset-cover. -/
theorem canonicalPanel143_iff_bsetCover143 :
    CanonicalPanel143 ↔ BsetCover143 :=
  Mint142.canonicalPanel142_iff_bsetCover142

/-- DISCHARGED (Mint142 by application): the canonical panel
is exactly the pointwise field. -/
theorem canonicalPanel143_iff_pointwise143 :
    CanonicalPanel143 ↔ Pointwise143 :=
  Mint142.canonicalPanel142_iff_pointwise142

/-- DISCHARGED, NEW in this mint (the chain one link
further): the canonical panel is exactly the per-coin
field, via the pointwise field (Mint141's exact
equivalence). -/
theorem canonicalPanel143_iff_perCoinGate143 :
    CanonicalPanel143 ↔ PerCoinGate143 :=
  canonicalPanel143_iff_pointwise143.trans
    (Mint141.pointwise141_iff_perCoinGate141)

/-- DISCHARGED, NEW in this mint: the canonical panel is
exactly Mint141's narrowed restricted field. -/
theorem canonicalPanel143_iff_restrictedGate143 :
    CanonicalPanel143 ↔ Mint141.RestrictedGate141 :=
  canonicalPanel143_iff_perCoinGate143.trans
    Mint141.restrictedGate141_iff_perCoinGate141.symm

/-- DISCHARGED (projection): the cover field implies the
coin-canon field (Mint142). -/
theorem coinCanon143_of_bsetCover143 (h : BsetCover143) :
    CoinCanon143 :=
  Mint142.coinCanon142_of_bsetCover142 h

/-- DISCHARGED (the pair wiring): `CoinCanon143 ∧
BsetCover143 ⇒ Pointwise143` (Mint142). -/
theorem pointwise143_of_pair143 (_hC : CoinCanon143) (hB : BsetCover143) :
    Pointwise143 :=
  Mint142.pointwise142_of_pair142 _hC hB

/-- DISCHARGED (the canonical panel gives the pointwise field). -/
theorem pointwise143_of_canonicalPanel143 (h : CanonicalPanel143) :
    Pointwise143 :=
  Mint142.pointwise142_of_canonicalPanel142 h

/-- DISCHARGED (the pointwise field gives the canonical panel). -/
theorem canonicalPanel143_of_pointwise143 (h : Pointwise143) :
    CanonicalPanel143 :=
  Mint142.canonicalPanel142_of_pointwise142 h

/-- DISCHARGED (the seven-level budget closes the per-coin
field, Mint142 — fixed sliderule, no re-widening). -/
theorem perCoinGate143_of_budget (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hD : n ≤ Mint141.dfunBound141 n ε) :
    ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      ∃ P : PolyF2Gate (Fin n × Fin 2),
        P.DegreeBound (Mint89.Dfun89 n ε) ∧
        ∀ (x : Fin n → Bool), Mint112.WindowGood112 n x (ε / 2) r →
          P.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint142.perCoinGate142_of_budget n hn ε hD

/-- DISCHARGED (the seven-level `Dfun89` lower bound,
Mint141). -/
theorem dfunLower143 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint141.dfunLower141 n ε hn

/-- DISCHARGED (degree absorption into `Dfun89`, Mint142). -/
theorem degreeAbsorption143 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint142.degreeAbsorption142 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`, Mint142). -/
theorem degreeBudget143 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint142.degreeBudget142 n ε hε0 hε4

/-! ## The Mint54 composition (DISCHARGED, by application) -/

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction143 (hstep : OneStep143) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint142.construction142 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive143 (hstep : OneStep143) :
    Mint46.AW15_RecursiveConstruction :=
  Mint142.recursive142 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_143 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep143) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint142.assemblyVia54_142 hI3 hstep

/-- DISCHARGED (reduction): the pointwise field implies
the one-step field. -/
theorem onestep143_of_pointwise143 (h : Pointwise143) :
    OneStep143 :=
  Mint142.onestep142_of_pointwise142 h

/-- DISCHARGED (reduction): the canonical panel implies
the recursive construction. -/
theorem recursive143_of_canonicalPanel143 (h : CanonicalPanel143) :
    Mint46.AW15_RecursiveConstruction :=
  Mint142.recursive142_of_canonicalPanel142 h

/-- DISCHARGED (reduction): the canonical panel implies
Mint42 whole-cube assembly. -/
theorem assembly143_of_canonicalPanel143 {I3 : ℝ} (hI3 : 0 < I3)
    (h : CanonicalPanel143) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint142.assembly142_of_canonicalPanel142 hI3 h

/-- DISCHARGED (reduction): the canonical panel implies
the sharp AW15 bound. -/
theorem sharp143_of_canonicalPanel143 (h : CanonicalPanel143) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint142.sharp142_of_canonicalPanel142 h

/-- DISCHARGED: the Mint27 Tilde engine from the canonical
panel (Mint54 chain). -/
theorem tilde143_of_canonicalPanel143 {γ : ℝ} (hγ : 0 < γ)
    (h : CanonicalPanel143) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint142.tilde142_of_canonicalPanel142 hγ h

/-- DISCHARGED: Mint32 corrected CAPP from the canonical
panel (Mint54 chain). -/
theorem synthesis143_of_canonicalPanel143 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : CanonicalPanel143) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint142.synthesis142_of_canonicalPanel142 hε0 hε1 hγ0 hγ W0 h

/-! ## Carried refutations (DISCHARGED, by application) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector143 : ¬ Mint126.PerCoinSelector126 :=
  Mint142.not_perCoinSelector142

/-- DISCHARGED (Mint123 by application): the full-range
route overshoots the `Dfun89` budget in general. -/
theorem not_fullRange143 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint142.not_fullRange142

/-- DISCHARGED (Mint139 by application): the numeric
`WindowWidth` inequality is REFUTED at `(10,1/8)`. -/
theorem not_windowWidth143 : ¬ Mint113.WindowWidth113 :=
  Mint142.not_windowWidth142

/-- Verdict record for Mint143 (content-carrying): the
tolerance bookkeeping is exact (`ε/2 + ε/2 = ε`,
`ε − ε/2 = ε/2 > 0`, `ε/2 < ε`); a coin-family morphism,
if it existed, would transfer degree and reading at the
SAME tolerance `ε` (`morphism_*_transfer143`) and would
not clear the strictly positive fractional bad mass
(`panelFractionPositive143`); the canonical panel is
exactly the Bset-cover, the pointwise field, the per-coin
field and the restricted field; the pair
`CoinCanon143 ∧ BsetCover143` gives the pointwise reading;
the seven-level budget closes the per-coin field; the
Mint54 chain follows from the canonical panel; selector,
full-range and numeric routes stay refuted; the transport
itself (`CoinTransport143`) is NOT discharged. -/
theorem mint143_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ (ε : ℝ), ε / 2 + ε / 2 = ε) ∧
    (∀ (ε : ℝ), ε - ε / 2 = ε / 2) ∧
    (∀ {ε : ℝ}, 0 < ε → ε / 2 < ε) ∧
    (∀ (ε : ℝ), (ε / 2) / 4 = ε / 8) ∧
    (∀ (ε : ℝ), ε / 8 + ε / 4 + ε / 8 = ε / 2) ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) ∧
    (CanonicalPanel143 ↔ BsetCover143) ∧
    (CanonicalPanel143 ↔ Pointwise143) ∧
    (CanonicalPanel143 ↔ PerCoinGate143) ∧
    (CanonicalPanel143 ↔ Mint141.RestrictedGate141) ∧
    (BsetCover143 → CoinCanon143) ∧
    ((CoinCanon143 ∧ BsetCover143) → Pointwise143) ∧
    (Pointwise143 → OneStep143) ∧
    (CanonicalPanel143 → Mint46.AW15_RecursiveConstruction) ∧
    (CanonicalPanel143 → Mint46.AW15_ThresholdPolySharp) ∧
    (CanonicalPanel143 → Mint42.RemainingField_WholeCubeAssembly I3) :=
  ⟨fun ε => tolHalf_add143 ε,
   fun ε => tolGap143 ε,
   fun {_ε} hε0 => tolHalf_lt143 hε0,
   fun ε => carrierHalving143 ε,
   fun ε => panelFractionSum143 ε,
   not_perCoinSelector143, not_fullRange143, not_windowWidth143,
   canonicalPanel143_iff_bsetCover143,
   canonicalPanel143_iff_pointwise143,
   canonicalPanel143_iff_perCoinGate143,
   canonicalPanel143_iff_restrictedGate143,
   fun h => coinCanon143_of_bsetCover143 h,
   fun ⟨hC, hB⟩ => pointwise143_of_pair143 hC hB,
   fun h => onestep143_of_pointwise143 h,
   fun h => recursive143_of_canonicalPanel143 h,
   fun h => sharp143_of_canonicalPanel143 h,
   fun h => assembly143_of_canonicalPanel143 hI3 h⟩

#print axioms oneStep143_iff
#print axioms pointwise143_iff
#print axioms perCoinGate143_iff
#print axioms tolHalf_add143
#print axioms tolGap143
#print axioms tolGap_pos143
#print axioms tolHalf_lt143
#print axioms carrierHalving143
#print axioms panelFractionSum143
#print axioms panelFractionPositive143
#print axioms morphism_degree_transfer143
#print axioms morphism_read_transfer143
#print axioms canonicalPanel143_iff
#print axioms coinTransport143_iff
#print axioms panelFamily143
#print axioms panelFamily_degree143
#print axioms canonCover143
#print axioms canonicalPanel143_iff_bsetCover143
#print axioms canonicalPanel143_iff_pointwise143
#print axioms canonicalPanel143_iff_perCoinGate143
#print axioms canonicalPanel143_iff_restrictedGate143
#print axioms coinCanon143_of_bsetCover143
#print axioms pointwise143_of_pair143
#print axioms pointwise143_of_canonicalPanel143
#print axioms canonicalPanel143_of_pointwise143
#print axioms perCoinGate143_of_budget
#print axioms dfunLower143
#print axioms degreeAbsorption143
#print axioms degreeBudget143
#print axioms construction143
#print axioms recursive143
#print axioms assemblyVia54_143
#print axioms onestep143_of_pointwise143
#print axioms recursive143_of_canonicalPanel143
#print axioms assembly143_of_canonicalPanel143
#print axioms sharp143_of_canonicalPanel143
#print axioms tilde143_of_canonicalPanel143
#print axioms synthesis143_of_canonicalPanel143
#print axioms not_perCoinSelector143
#print axioms not_fullRange143
#print axioms not_windowWidth143
#print axioms mint143_verdict

end Mint143

end FrontierB3bMint
