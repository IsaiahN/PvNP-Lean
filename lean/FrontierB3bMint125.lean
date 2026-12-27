/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_125
  (`UniformPointwise124` attack — the selector-free uniform
  pointwise reading, attempted via the panel exactness upgrade):

  Mint122 REFUTED the exact-selector route (degree `≥ s` at
  `t = 0`); Mint123 REFUTED the single full-range gate and
  certified every x-independent t-quotient mixture `≤ 1/2`.
  Mint124 exhibited the surviving selector-free uniform panel
  family (`panelFamily124`) with degree `≤ Dfun89` but only a
  fractional, `sigmaOf`-relative reading (on
  `(¬BandBad) ∩ Bset`, bad fractions positive).  This mint
  attacks the single remaining step: upgrading that reading to
  exact reading on every window-good canonical coin
  (`Mint112.PointwiseOnWindow112`).

  * THE EXACT GAP, DECOMPOSED (DISCHARGED identities):
    `¬BandBad75 ε ↔ ¬SampleBad73 ε ∧ ¬UpperBad112 ε` and
    `WindowGood112 ε r ↔ ¬BandBad75 ε (σOfCanon n r)` — both
    proved (`band_window_identity125`,
    `windowGood_iff125`).  Hence exactness on window-good
    canonical coins is EXACTLY the panel exactness upgrade
    decomposed into (i) coin-canonical (`CoinCanon125`: the
    panel coins may be taken canonical, `Rr = RrCanon n`,
    `σOf = σOfCanon n`, reading on the `ε/2`-band at degree
    `≤ Dfun89 n ε`) and (ii) Bset-cover (`BsetCover125`: the
    subfamily-good set covers every window-good canonical
    coin).  The dischargeable part is: `CoinCanon125 ∧
    BsetCover125 → UniformPointwise125`, proved by application
    of the two identities (`uniform125_of_cover125`).  The
    analytic tails and band identities are discharged; the
    two upgrade fields are NOT.

  * DEGREE ABSORPTION INTO `Dfun89` (DISCHARGED, by
    application): the panel composed gates are already
    `Dfun89`-bounded; the Mint112 `2·D + r ≤ Dfun89` budget
    chain is carried for any absorbed pieces.

  * MINT54 COMPOSITION (DISCHARGED, by application):
    `UniformPointwise125 → OneStep125 →` Mint72 construction,
    Mint46 recursive construction, Mint42 whole-cube
    assembly; the same chain from `ProductCoin125`.

  Verdict: PARTIAL with the two named sub-fields
  `CoinCanon125` and `BsetCover125` (equivalently the single
  minimal alias `UniformPointwise125`); the selector,
  full-range and certified-mixture tracks are DISCHARGED
  (refuted/countered); no P=NP / P!=NP claim.
-/
import FrontierB3bMint124
import FrontierB3bMint88

namespace FrontierB3bMint

open Filter Classical

namespace Mint125

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint124's `OneStep124`. -/
def OneStep125 : Prop :=
  Mint124.OneStep124

/-- DISCHARGED: `OneStep125` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep125_iff :
    OneStep125 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint124.oneStep124_iff

/-- NAMED SUB-FIELD `ComposedPointwise125` (NOT discharged):
Mint124's `ComposedPointwise124`. Retained as the original
alias field. -/
def ComposedPointwise125 : Prop :=
  Mint124.ComposedPointwise124

/-- DISCHARGED: `ComposedPointwise125` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise125_iff :
    ComposedPointwise125 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint124.composedPointwise124_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep125`. -/
theorem onestep125_of_composed125 (h : ComposedPointwise125) :
    OneStep125 :=
  Mint124.onestep124_of_composed124 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise125` (NOT
discharged): Mint124's `UniformPointwise124` — the uniform
pointwise reading with `P` fixed before `x` (exact reading on
every window-good canonical coin).  This is the headline alias
of the two upgrade fields below. -/
def UniformPointwise125 : Prop :=
  Mint124.UniformPointwise124

/-- DISCHARGED: `UniformPointwise125` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise125_iff :
    UniformPointwise125 ↔ Mint112.PointwiseOnWindow112 :=
  Mint124.uniformPointwise124_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise125`. -/
theorem composed125_of_uniform125 (h : UniformPointwise125) :
    ComposedPointwise125 :=
  Mint124.composed124_of_uniform124 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep125`. -/
theorem onestep125_of_uniform125 (h : UniformPointwise125) :
    OneStep125 :=
  Mint124.onestep124_of_uniform124 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth125` (NOT discharged):
Mint124's `WindowWidth124`. -/
def WindowWidth125 : Prop :=
  Mint124.WindowWidth124

/-- NAMED PANEL ALIAS `ProductCoin125` (NOT discharged): the
selector-free panel — Mint75's `ProductCoin75 Dfun89`
(= Mint124's `ProductCoin124`). -/
def ProductCoin125 : Prop :=
  Mint124.ProductCoin124

/-- DISCHARGED: `ProductCoin125` is definitionally
Mint124's `ProductCoin124`. -/
theorem productCoin125_iff :
    ProductCoin125 ↔ Mint124.ProductCoin124 :=
  Iff.rfl

/-- THE ATTEMPTED FIELD `PerCoinSelector125` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector125 : Prop :=
  Mint124.PerCoinSelector124

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector125 : ¬ PerCoinSelector125 :=
  Mint124.not_perCoinSelector124

/-- THE DISCHARGED-SELECTOR BUDGET (REFUTED, carried). -/
def BudgetDischarged125 : Prop :=
  Mint124.BudgetDischarged124

/-- DISCHARGED (Mint121 by application):
the discharged-selector budget is still FALSE. -/
theorem not_budget_discharged125 : ¬ BudgetDischarged125 :=
  Mint124.not_budget_discharged124

/-- THE ATTEMPTED FIELD `LowDegreeSelector125` (REFUTED by
Mint122, carried here). -/
def LowDegreeSelector125 : Prop :=
  Mint124.LowDegreeSelector124

/-- DISCHARGED (Mint122 by application): no low-degree
exact selector exists. -/
theorem not_lowDegree125 : ¬ LowDegreeSelector125 :=
  Mint124.not_lowDegree124

/-! ## The two upgrade sub-fields (NOT discharged) -/

/-- NAMED UPGRADE SUB-FIELD `CoinCanon125` (NOT discharged):
the panel coins may be taken canonical — `Rr = RrCanon n`,
`σOf = σOfCanon n` — with degree `≤ Dfun89 n ε` and reading
on `(¬BandBad75 n x (ε/2) (σOfCanon n r)) ∩ Bset` (bad
fractions at the strength the canonical tails give:
`≤ ε/4` for `Bset`-bad via `windowBadQuarter112`,
`≤ (ε/2)/4` for both tails via `canonicalBalanced111` /
`canonicalUpperBalanced112`; the `ε/8`-tier fractions of
the raw panel are NOT claimed here).  ProductCoin125 gives the same
shape over an arbitrary existential `σOf`; canonizing the
coin map is the first of the two minimal upgrade steps. -/
def CoinCanon125 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (Mint111.RrCanon n) → Prop) (_ : DecidablePred Bset),
          ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
              ((Mint111.RrCanon n : Nat) : ℝ)) ≤ ε / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint73.SampleBad73 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
              ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) ∧
          ((((Finset.univ.filter
            (fun r => Mint75.UpperBad75 n x (ε / 2) (Mint111.σOfCanon n r))).card : ℝ) /
              ((Mint111.RrCanon n : Nat) : ℝ)) ≤ (ε / 2) / 4) ∧
          (∀ r, ¬Mint75.BandBad75 n x (ε / 2) (Mint111.σOfCanon n r) → Bset r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-- NAMED UPGRADE SUB-FIELD `BsetCover125` (NOT discharged):
the canonical panel of `CoinCanon125` with the subfamily-good
set covering every window-good canonical coin
(`WindowGood112 n x (ε/2) r → Bset r`); equivalently (via
`windowGood_iff125` below, discharged), reading on every
band-good canonical coin at `ε/2`.  With `CoinCanon125` this
implies `UniformPointwise125` (discharged reduction). -/
def BsetCover125 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∃ (Bset : Fin (Mint111.RrCanon n) → Prop) (_ : DecidablePred Bset),
          (∀ r, Mint112.WindowGood112 n x (ε / 2) r → Bset r) ∧
          (∀ r, ¬Mint75.BandBad75 n x (ε / 2) (Mint111.σOfCanon n r) → Bset r →
            (P r j).eval (oneHotVec x) = Mint43.thrBit j x)

/-! ## Pagination identities (DISCHARGED, new in this mint) -/

/-- DISCHARGED, NEW in this mint (upper-tail identity): the
Mint112 upper-bad predicate on a sample `σ` is definitionally
the Mint75 upper-bad predicate (both are
`mean + windowDev ≤ sampledMean`; `windowDev` unfolds to the
same `√10·√(ln 1/ε)/√n`). -/
theorem upperBad_eq125 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint112.UpperBad112 n x ε σ ↔ Mint75.UpperBad75 n x ε σ := by
  unfold Mint112.UpperBad112 Mint75.UpperBad75 Mint65.windowDev
  exact Iff.rfl

/-- DISCHARGED, NEW in this mint (band–window identity):
two-sided band-good (`¬BandBad75`) is exactly the conjunction
of the two one-sided window conditions — the Mint75 band is
the Mint112 window at the same parameter. -/
theorem band_window_identity125 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    ¬Mint75.BandBad75 n x ε σ ↔
      (¬Mint73.SampleBad73 n x ε σ ∧ ¬Mint112.UpperBad112 n x ε σ) := by
  unfold Mint75.BandBad75
  rw [not_or, upperBad_eq125 n x ε σ]

/-- DISCHARGED, NEW in this mint (canonical window–band
iff): the `WindowGood112` predicate (sampled mean in the
two-sided window) is exactly band-good on the canonical
sample `σOfCanon n r`. -/
theorem windowGood_iff125 (n : Nat) (x : Fin n → Bool) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) :
    Mint112.WindowGood112 n x ε r ↔
      ¬Mint75.BandBad75 n x ε (Mint111.σOfCanon n r) := by
  unfold Mint112.WindowGood112
  exact (band_window_identity125 n x ε (Mint111.σOfCanon n r)).symm

/-! ## The explicit selector-free uniform panel family (DISCHARGED) -/

/-- DISCHARGED, carried from Mint124 (the selector-free uniform
panel family, conditional on `ProductCoin125`): single family
`P r j = ComposedGate74 (A r j) (B r j) (G r j)`, degree
`≤ Dfun89 n ε`, reading `thrBit j x` on
`(¬BandBad75) ∩ Bset` over its existential `σOf`. -/
theorem panelFamily125 (hP : ProductCoin125)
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
  Mint124.panelFamily124 hP n ε hn hε0 hε4

/-- DISCHARGED: the panel family is `Dfun89`-bounded (Mint124
`panelFamily_degree124` by application). -/
theorem panelFamily_degree125 (hP : ProductCoin125)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∃ (Rr : Nat) (_hRr : 0 < Rr)
      (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
      ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint124.panelFamily_degree124 hP n ε hn hε0 hε4

/-! ## The upgrade reduction (DISCHARGED, new in this mint) -/

/-- DISCHARGED (projection): the cover field implies the
coin-canon field (drop the cover clause). -/
theorem coinCanon125_of_bsetCover125 (h : BsetCover125) : CoinCanon125 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  refine ⟨P, hdeg, ?_⟩
  intro j hj x
  obtain ⟨Bset, hBdec, hcover, hread⟩ := hper j hj x
  refine ⟨Bset, hBdec, ?_, ?_, ?_, hread⟩
  · have hgood := Mint112.canonicalWindowGood112 n hn x (ε / 2)
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1 / 4)
    have hR : (0 : ℝ) < ((Mint111.RrCanon n : Nat) : ℝ) := by
      exact_mod_cast Mint111.RrCanon_pos hn
    have hsub : (Finset.univ.filter (fun r => ¬Bset r)) ⊆
        (Finset.univ.filter (fun r => ¬Mint112.WindowGood112 n x (ε / 2) r)) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      intro hwg
      exact hr (hcover r hwg)
    have hcardle := Finset.card_le_card hsub
    have hcardR : (((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
        ((Mint111.RrCanon n : Nat) : ℝ)) ≤
        (((Finset.univ.filter
          (fun r => ¬Mint112.WindowGood112 n x (ε / 2) r)).card : ℝ) /
          ((Mint111.RrCanon n : Nat) : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle) hR.le
    have hbad := Mint112.windowBadQuarter112 n hn x ε hε0 hε4
    exact hcardR.trans hbad
  · exact Mint111.canonicalBalanced111 n hn x (ε / 2)
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1 / 4)
  · exact Mint112.canonicalUpperBalanced112 n hn x (ε / 2)
      (by linarith : 0 < ε / 2) (by linarith : ε / 2 < 1 / 4)

/-- DISCHARGED (pointwise reading at `ε/2`, conditional):
given the canonical band-reading and cover, Mint112's
window-good reading follows — the band–window identity
`windowGood_iff125` is the only analytic input. -/
theorem pointwise_of_cover125
    (n : Nat) (ε : ℝ) (_hn : 10 ≤ n) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2))
    (hdeg : ∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε))
    (hper : ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (Bset : Fin (Mint111.RrCanon n) → Prop) (_ : DecidablePred Bset),
        (∀ r, Mint112.WindowGood112 n x (ε / 2) r → Bset r) ∧
        (∀ r, ¬Mint75.BandBad75 n x (ε / 2) (Mint111.σOfCanon n r) → Bset r →
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x)) :
    (∀ r j, (P r j).DegreeBound (Mint89.Dfun89 n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)), Mint112.WindowGood112 n x (ε / 2) r →
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x := by
  refine ⟨hdeg, ?_⟩
  intro j hj x r hwg
  obtain ⟨Bset, _hBdec, hcover, hread⟩ := hper j hj x
  exact hread r ((windowGood_iff125 n x (ε / 2) r).mp hwg) (hcover r hwg)

/-- DISCHARGED (the upgrade reduction): the Bset-cover field
implies `UniformPointwise125` — via `pointwise_of_cover125`
and the band–window identity, nothing else. -/
theorem uniform125_of_bsetCover125 (h : BsetCover125) :
    UniformPointwise125 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hper⟩ := h n ε hn hε0 hε4
  exact ⟨P, pointwise_of_cover125 n ε hn hε0 hε4 P hdeg hper⟩

/-- DISCHARGED (reduction): coin-canon plus cover gives the
minimal remainder (conjunction form). -/
theorem uniform125_of_pair125 (_hC : CoinCanon125) (hB : BsetCover125) :
    UniformPointwise125 :=
  uniform125_of_bsetCover125 hB

/-! ## The certified-mixture no-go (DISCHARGED, carried) -/

/-- DISCHARGED (Mint119/Mint124 by application): every
x-independent mixture over the t-quotient is `≤ 1/2`. -/
theorem mixture_noGo125 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε :=
  Mint124.mixture_noGo124 n hn ε hε0 hε4 μ hμ

/-! ## The full-range no-go (DISCHARGED, carried) -/

/-- DISCHARGED (Mint122/124 by application): at `(10^9, 1/5)`
the full-range degree `n` exceeds `Dfun89`. -/
theorem fullRange_overBudget125 :
    ¬ 1000000000 ≤ Mint89.Dfun89 (1000000000 : Nat) (1 / 5 : ℝ) :=
  Mint124.fullRange_overBudget124

/-- DISCHARGED (by application, Mint124): the full-range
sufficient condition is FALSE. -/
theorem not_fullRange125 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε :=
  Mint124.not_fullRange124

/-! ## Degree absorption into `Dfun89` (DISCHARGED, by application) -/

/-- DISCHARGED (degree absorption into `Dfun89`). -/
theorem degreeAbsorption125 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε :=
  Mint124.degreeAbsorption124 hn hD hr

/-- DISCHARGED (degree budget at `Dfun89`). -/
theorem degreeBudget125 (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Mint89.Dfun89 n ε : ℝ) ≤ (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint124.degreeBudget124 n ε hε0 hε4

/-- DISCHARGED (degree absorption chained with the budget). -/
theorem degreeAbsorptionChain125 {D r n : Nat} {ε : ℝ} (hn : 10 ≤ n)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hD : D ≤ Mint89.Dfun89 (n / 10) (ε / 4))
    (hr : r ≤ D + Nat.ceil (Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))) :
    2 * D + r ≤ Mint89.Dfun89 n ε ∧
      ((2 * D + r : Nat) : ℝ) ≤
        (200 * 2) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint124.degreeAbsorptionChain124 hn hε0 hε4 hD hr

/-! ## The interpolation engine (DISCHARGED, carried) -/

/-- DISCHARGED (Mint88 by application): the unrestricted
AW15 interpolation engine. -/
theorem interpEngine125 : Mint46.AW15_InterpEngine :=
  Mint88.interpEngine88

/-! ## The panel chain (DISCHARGED reductions) -/

/-- DISCHARGED (reduction): the panel alias implies
`OneStep125` — the selector-free sufficient condition. -/
theorem onestep125_of_productCoin125 (h : ProductCoin125) :
    OneStep125 :=
  Mint124.onestep124_of_productCoin124 h

/-- DISCHARGED (reduction): the panel composed-pointwise
field, via the explicit family of `panelFamily125`
reassembled by Mint75. -/
theorem composed125_of_productCoin125 (h : ProductCoin125) :
    ComposedPointwise125 :=
  Mint124.composed124_of_productCoin124 h

/-- DISCHARGED (reduction): the panel implies the recursive
construction. -/
theorem recursive125_of_productCoin125 (h : ProductCoin125) :
    Mint46.AW15_RecursiveConstruction :=
  Mint124.recursive124_of_productCoin124 h

/-- DISCHARGED (reduction): the panel implies Mint42
whole-cube assembly. -/
theorem assembly125_of_productCoin125 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin125) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint124.assembly124_of_productCoin124 hI3 h

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical125_of_uniform125 (h : UniformPointwise125) :
    Mint111.CanonicalComposed111 :=
  Mint124.canonical124_of_uniform124 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction125 (hstep : OneStep125) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint124.construction124 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive125 (hstep : OneStep125) :
    Mint46.AW15_RecursiveConstruction :=
  Mint124.recursive124 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_125 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep125) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint124.assemblyVia54_124 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies
the recursive construction. -/
theorem recursive125_of_uniform125 (h : UniformPointwise125) :
    Mint46.AW15_RecursiveConstruction :=
  Mint124.recursive124_of_uniform124 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly125_of_uniform125 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise125) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint124.assembly124_of_uniform124 hI3 h

/-- DISCHARGED (reduction): the cover field implies the
recursive construction (via `UniformPointwise125`). -/
theorem recursive125_of_bsetCover125 (h : BsetCover125) :
    Mint46.AW15_RecursiveConstruction :=
  recursive125_of_uniform125 (uniform125_of_bsetCover125 h)

/-- DISCHARGED (reduction): the cover field implies Mint42
whole-cube assembly (via `UniformPointwise125`). -/
theorem assembly125_of_bsetCover125 {I3 : ℝ} (hI3 : 0 < I3)
    (h : BsetCover125) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  assembly125_of_uniform125 hI3 (uniform125_of_bsetCover125 h)

/-- Verdict record for Mint125 (content-carrying): the exact
selector and per-coin selector routes stay dead, the
full-range gate stays over budget, every x-independent
mixture over the quotient is certified `≤ 1/2`, the two
band–window identities hold, the cover field implies the
uniform pointwise reading (and hence the one-step field,
Mint46 recursive construction, Mint42 whole-cube
assembly), and the panel alias implies the one-step field.
The two remaining steps are coin-canonization
(`CoinCanon125`) and Bset-cover (`BsetCover125`). -/
theorem mint125_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector125) ∧
    (¬ LowDegreeSelector125) ∧
    (¬ BudgetDischarged125) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
      (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ),
      Mint119.ProbMass119 (Mint57.ceilDiv10 n) μ →
      ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
        Mint112.WindowGood112 n x (ε / 2) r ∧
        ∃ t : Fin (Mint57.ceilDiv10 n + 1),
          t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
          μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε) ∧
    (BsetCover125 → CoinCanon125) ∧
    (BsetCover125 → UniformPointwise125) ∧
    (ProductCoin125 → OneStep125) ∧
    (UniformPointwise125 → OneStep125) ∧
    (UniformPointwise125 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise125 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_perCoinSelector125, not_lowDegree125,
    not_budget_discharged125, not_fullRange125,
    fun n hn ε hε0 hε4 μ hμ => mixture_noGo125 n hn ε hε0 hε4 μ hμ,
    fun h => coinCanon125_of_bsetCover125 h,
    fun h => uniform125_of_bsetCover125 h,
    fun h => onestep125_of_productCoin125 h,
    fun h => onestep125_of_uniform125 h,
    fun h => recursive125_of_uniform125 h,
    fun h => assembly125_of_uniform125 hI3 h⟩

#print axioms oneStep125_iff
#print axioms composedPointwise125_iff
#print axioms onestep125_of_composed125
#print axioms uniformPointwise125_iff
#print axioms composed125_of_uniform125
#print axioms onestep125_of_uniform125
#print axioms productCoin125_iff
#print axioms not_perCoinSelector125
#print axioms not_budget_discharged125
#print axioms not_lowDegree125
#print axioms upperBad_eq125
#print axioms band_window_identity125
#print axioms windowGood_iff125
#print axioms panelFamily125
#print axioms panelFamily_degree125
#print axioms coinCanon125_of_bsetCover125
#print axioms pointwise_of_cover125
#print axioms uniform125_of_bsetCover125
#print axioms uniform125_of_pair125
#print axioms mixture_noGo125
#print axioms fullRange_overBudget125
#print axioms not_fullRange125
#print axioms degreeAbsorption125
#print axioms degreeBudget125
#print axioms degreeAbsorptionChain125
#print axioms interpEngine125
#print axioms onestep125_of_productCoin125
#print axioms composed125_of_productCoin125
#print axioms recursive125_of_productCoin125
#print axioms assembly125_of_productCoin125
#print axioms canonical125_of_uniform125
#print axioms construction125
#print axioms recursive125
#print axioms assemblyVia54_125
#print axioms recursive125_of_uniform125
#print axioms assembly125_of_uniform125
#print axioms recursive125_of_bsetCover125
#print axioms assembly125_of_bsetCover125
#print axioms mint125_verdict

end Mint125

end FrontierB3bMint
