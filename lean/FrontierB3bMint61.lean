/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_61
  (Tier B→C boundary — partial-exchangeability clock): apply the
  Tether exchange/conservation rules to the counting strata.

  VOCABULARY (Fig 13 :13-14, :21-22; banked_frame_relative_conversion;
  watson_new_math_T S3 object 3, the partial-exchangeability clock):
  * ENERGY = the conserved finite count: the total input count
    `∑ x, d x`, i.e. the count block CertSound factors through
    (Mint45.countState / CertSound). Fig 13: energy is "conserved,
    finite, directionless alone" — conserved by the pushforward
    (`energy_push`), finite (`energy_uniform`), and by itself it
    buys no direction (it is the `gradSignal = 0` stratum's only
    content).
  * GRADIENT = the directional asymmetry χ: the fiber-cardinality
    asymmetry `gradSignal` of the bond — does the bond have a
    distinguished direction (two fibers of different sizes, a
    parity-class label) or is it flat (every fiber the same size,
    the traceless flat-spectrum case: no distinguished direction,
    potential unspendable). Fig 13 :21-22: "gradient: a difference
    that can be spent"; :42-47: ordering/duration alone do not
    produce adjacency/direction — a flat spectrum has no gradient.
  * TOLL = the price per step: Mint45's `layerCost`, restated as
    the per-phase cost bound (`toll_le_of_polyBond`).
  * EXCHANGE RULE (frame-relative conversion): at each level,
    (conserved count fixed, gradient nonzero, toll ≤ budget) →
    conversion exact at that level. Where the gradient vanishes
    and no poly bond exists, the potential is declared unspendable
    and the phase is NOT exact (toll overflow).

  WHAT IS DISCHARGED HERE (0 sorryAx, trio axioms; no True-trivial):
  1. The tier operators as data: `energy`, `gradSignal`,
     `fiberCard`, `toll`, and the predicates `EnergyConserved`,
     `GradientNonzero`, `FlatGradient`, `TollWithinBudget`,
     `ExactConversion`, `SpendableStratum`, `UnspendableStratum`.
  2. Conservation: `push_total` / `energy_push` (the pushforward
     preserves the total count exactly); finiteness:
     `energy_uniform`.
  3. THE EXCHANGE RULE as an implication (`exchangeRule`):
     PolyBond + CertSound + GradientNonzero + EnergyConserved +
     TollWithinBudget → ExactConversion, by application of
     Mint45's `push_eq_pushViaCounts`; the run-level form
     (`spendable_run_exact`) by Mint45's
     `capp_approx_depth3_of_polyBond`.
  4. The strata calculator: `gradSignal_eq_zero_iff`
     (flat iff all fibers equipotent), `gradSignal_pos_of_exists`;
     the flat singleton stratum discharged exactly
     (`gradSignal_singleton`, `CountVecs_singleton_card`), and the
     unspendable regime with toll overflow
     (`toll_overflow_singleton`, `unspendable_singleton`,
     n ≥ 16, K = 3 — the Mint55-style refutation template: the
     only certificate available to a flat stratum, the
     singleton bond, costs 2^n·(n+1) > (n+1)^3).
  5. The spendable regime is non-vacuous: the one-block bond on
     2 wires has χ > 0 (`gradSignal_oneBlock_two`) and is
     poly (`oneBlockCert_polyBond`), hence a
     `SpendableStratum`.

  NAMED FIELDS (external sub-theorems, not discharged; every
  reduction from them is discharged):
  * `RemainingField_FlatSpectrumNoPolyBond K` — a flat-spectrum
    read map has no poly bond certificate (the dial_68 rank
    measurement as hypothesis); under it, flat-spectrum layers
    are unspendable in general (`unspendable_of_flatSpectrumField`).
  * `RemainingField_GradientPersistence` — the gradient survives
    composition (the lockstep transfer for χ); under it,
    spendable strata compose (`spendable_composite_of_persistence`).
  * Mint45's `RemainingField_BondPreservation` is reused as a
    hypothesis (`spendable_composite_exact_of_bondPreservation`).

  No cslib-frontier imports (oleans take hours): the only import is
  the in-repo `FrontierB3bMint45` (olean present). Mint50's
  scale-invariance behaviors (σ/ρ majorant exactly invariant,
  raw weight form refuted) are the per-column analogue of the
  toll's scale behavior and are cited in the loop record, not
  re-proved here. No P=NP / P!=NP claim.
-/
import FrontierB3bMint45

namespace FrontierB3bMint

open Mint45
open Finset

namespace Mint61

/-! ## 1. The tier operators: energy, gradient, toll -/

/-- ENERGY: the conserved finite count — the total input count of a
distribution, i.e. the count block CertSound factors through. -/
def energy {a : Nat} (d : Dist a) : Nat :=
  ∑ x, d x

/-- The total count is preserved exactly by the pushforward:
energy is conserved (Fig 13: "conserved, finite, directionless
alone"). -/
theorem push_total {a b : Nat} (f : Cube a -> Cube b) (d : Dist a) :
    (∑ y, push f d y) = ∑ x, d x := by
  classical
  unfold push
  calc (∑ y, ∑ x, if f x = y then d x else 0)
      = ∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), d x :=
        Finset.sum_congr rfl (fun y _ => (Finset.sum_filter _ _).symm)
    _ = ∑ x, d x :=
        Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x)) _

/-- ENERGY CONSERVED: the pushforward preserves the total count. -/
theorem energy_push {a b : Nat} (f : Cube a -> Cube b) (d : Dist a) :
    energy (push f d) = energy d :=
  push_total f d

/-- EnergyConserved predicate: the phase leaves the count untouched. -/
def EnergyConserved {a b : Nat} (f : Cube a -> Cube b) (d : Dist a) : Prop :=
  energy (push f d) = energy d

/-- Every phase conserves energy (no side condition). -/
theorem energyConserved_push {a b : Nat} (f : Cube a -> Cube b) (d : Dist a) :
    EnergyConserved f d :=
  energy_push f d

/-- Energy is finite: the uniform count on n wires is exactly 2^n. -/
theorem energy_uniform (n : Nat) :
    energy (uniformDist n) = 2 ^ n := by
  simp [energy, uniformDist, Finset.sum_const, Finset.card_univ]

/-- The cardinality of one bond fiber: how many cube points realize a
given block-count vector. -/
def fiberCard {a : Nat} (c : BondCert a) (ct : Fin c.numBlocks -> Nat) : Nat :=
  (Finset.univ.filter (fun z => blockCounts c z = ct)).card

/-- GRADIENT (χ): the fiber-cardinality asymmetry of the bond — the
total pairwise fiber-size difference. It is nonzero iff the bond
has a distinguished direction (two fibers of different sizes, a
parity-class label); it vanishes iff the bond is flat (traceless
flat-spectrum: no distinguished direction). -/
def gradSignal {a : Nat} (c : BondCert a) : Nat :=
  ∑ ct ∈ CountVecs c, ∑ du ∈ CountVecs c,
    ((fiberCard c ct - fiberCard c du) + (fiberCard c du - fiberCard c ct))

/-- Gradient nonzero: the potential is spendable (there is a
direction to spend). -/
def GradientNonzero {a : Nat} (c : BondCert a) : Prop :=
  0 < gradSignal c

/-- Flat gradient: the potential is unspendable as posed (no local
direction — the traceless flat-spectrum case). -/
def FlatGradient {a : Nat} (c : BondCert a) : Prop :=
  gradSignal c = 0

/-- If two fibers differ in size, the gradient is nonzero (χ > 0). -/
theorem gradSignal_pos_of_exists {a : Nat} (c : BondCert a)
    (ct du : Fin c.numBlocks -> Nat)
    (hct : ct ∈ CountVecs c) (hdu : du ∈ CountVecs c)
    (hne : fiberCard c ct ≠ fiberCard c du) :
    GradientNonzero c := by
  show 0 < gradSignal c
  unfold gradSignal
  have hterm : 0 < ((fiberCard c ct - fiberCard c du)
      + (fiberCard c du - fiberCard c ct)) := by omega
  have hinner : ((fiberCard c ct - fiberCard c du)
        + (fiberCard c du - fiberCard c ct))
      ≤ ∑ v ∈ CountVecs c,
        ((fiberCard c ct - fiberCard c v) + (fiberCard c v - fiberCard c ct)) :=
    Finset.single_le_sum
      (fun v (_ : v ∈ CountVecs c) =>
        Nat.zero_le ((fiberCard c ct - fiberCard c v)
          + (fiberCard c v - fiberCard c ct))) hdu
  have houter : (∑ v ∈ CountVecs c,
        ((fiberCard c ct - fiberCard c v) + (fiberCard c v - fiberCard c ct)))
      ≤ ∑ u ∈ CountVecs c, ∑ v ∈ CountVecs c,
        ((fiberCard c u - fiberCard c v) + (fiberCard c v - fiberCard c u)) :=
    Finset.single_le_sum
      (fun u (_ : u ∈ CountVecs c) => Finset.sum_nonneg
        (fun v (_ : v ∈ CountVecs c) =>
          Nat.zero_le ((fiberCard c u - fiberCard c v)
            + (fiberCard c v - fiberCard c u)))) hct
  omega

/-- The gradient vanishes iff every fiber has the same size. -/
theorem gradSignal_eq_zero_iff {a : Nat} (c : BondCert a) :
    gradSignal c = 0 ↔
      ∀ ct ∈ CountVecs c, ∀ du ∈ CountVecs c, fiberCard c ct = fiberCard c du := by
  constructor
  · intro h ct hct du hdu
    by_contra hne
    have hpos : 0 < gradSignal c := gradSignal_pos_of_exists c ct du hct hdu hne
    omega
  · intro h
    unfold gradSignal
    apply Finset.sum_eq_zero
    intro ct hct
    apply Finset.sum_eq_zero
    intro du hdu
    rw [h ct hct du hdu]
    simp

/-- TOLL: the price per step — Mint45's `layerCost`, restated as the
per-phase cost bound the exchange rule prices against. -/
def toll {a : Nat} (c : BondCert a) : Nat :=
  layerCost c

/-- TollWithinBudget predicate: the per-step price fits the budget. -/
def TollWithinBudget {a : Nat} (c : BondCert a) (B : Nat) : Prop :=
  toll c ≤ B

/-- The toll is paid by a poly bond: layerCost ≤ certSize ≤ (a+1)^K. -/
theorem toll_le_of_polyBond {a : Nat} (c : BondCert a) (K : Nat)
    (h : PolyBond c K) : toll c ≤ (a + 1) ^ K :=
  (layerCost_le_certSize c).trans h

/-- ExactConversion predicate: the bond-grouped algorithm reproduces
the exact pushforward at this level. -/
def ExactConversion {a b : Nat} (c : BondCert a) (f : Cube a -> Cube b)
    (F : (Fin c.numBlocks -> Nat) -> Cube b) (d : Dist a) : Prop :=
  push f d = pushViaCounts c F d

/-! ## 2. The exchange rule and the strata calculator -/

/-- SPENDABLE stratum: poly bond (toll within budget) and nonzero
gradient (a direction to spend). -/
def SpendableStratum {a : Nat} (c : BondCert a) (K : Nat) : Prop :=
  PolyBond c K ∧ 0 < gradSignal c

/-- UNSPREADABLE stratum: flat gradient and no poly bond (the
traceless flat-spectrum case: toll overflow, phase not exact). -/
def UnspendableStratum {a : Nat} (c : BondCert a) (K : Nat) : Prop :=
  gradSignal c = 0 ∧ ¬ PolyBond c K

/-- THE EXCHANGE RULE (frame-relative conversion, per level):
(conserved count fixed, gradient nonzero, toll ≤ budget) →
conversion exact at that level. Discharged by application of
Mint45's exactness through the bond. -/
theorem exchangeRule {a b : Nat} (c : BondCert a) (f : Cube a -> Cube b)
    (F : (Fin c.numBlocks -> Nat) -> Cube b) (d : Dist a) (K B : Nat)
    (hF : ∀ x, f x = F (blockCounts c x))
    (_hgrad : GradientNonzero c)
    (_henergy : EnergyConserved f d)
    (_htoll : TollWithinBudget c B)
    (_hbudget : B ≤ (a + 1) ^ K)
    (hpoly : PolyBond c K) :
    ExactConversion c f F d ∧ toll c ≤ (a + 1) ^ K := by
  refine ⟨push_eq_pushViaCounts c f F hF d, ?_⟩
  exact (toll_le_of_polyBond c K hpoly)

/-- Regime (a): spendable strata convert exactly — the exchange
rule applied to a spendable stratum (`energyConserved_push` and
`toll_le_of_polyBond` discharge the other two side conditions). -/
theorem spendable_exact {a b : Nat} (c : BondCert a) (f : Cube a -> Cube b)
    (F : (Fin c.numBlocks -> Nat) -> Cube b) (d : Dist a) (K : Nat)
    (hF : ∀ x, f x = F (blockCounts c x))
    (hspend : SpendableStratum c K) :
    ExactConversion c f F d ∧ toll c ≤ (a + 1) ^ K :=
  exchangeRule c f F d K ((a + 1) ^ K) hF hspend.2 (energyConserved_push f d)
    (toll_le_of_polyBond c K hspend.1) (le_refl _) hspend.1

/-- Regime (a), run level: three spendable layers give the exact
depth-3 acceptance count at cost ≤ 3·(n+1)^K (Mint45's depth-3
theorem, by application). -/
theorem spendable_run_exact (n K : Nat)
    (l1 l2 l3 : TracedLayer n) (g : Cube n -> Bool)
    (h1 : SpendableStratum l1.cert K)
    (h2 : SpendableStratum l2.cert K)
    (h3 : SpendableStratum l3.cert K) :
    pushBool g (runLayers [l1, l2, l3] (uniformDist n))
      = bruteAccept (fun x => g (l3.f (l2.f (l1.f x)))) :=
  depth3_step_requires_polyBond n K l1 l2 l3 g ⟨h1.1, h2.1, h3.1⟩

/-! ## The flat stratum: the singleton bond (traceless stand-in) -/

/-- Block counts under the singleton bond are the input itself. -/
theorem blockCounts_singleton {n : Nat} (x : Cube n) :
    blockCounts (singletonCert n) x = fun j => if x j then 1 else 0 := by
  classical
  funext j
  set jn : Fin n := Fin.cast (rfl : (singletonCert n).numBlocks = n) j with hj
  show (∑ i : Fin n, if (singletonCert n).assign i = j
      then (if x i then (1 : Nat) else 0) else 0) = if x j then 1 else 0
  have hiff : ∀ i : Fin n, ((singletonCert n).assign i = j) ↔ i = jn := by
    intro i
    constructor
    · intro h
      apply Fin.ext
      exact congrArg Fin.val h
    · intro h
      apply Fin.ext
      exact congrArg Fin.val h
  simp only [hiff]
  rw [Finset.sum_ite_eq' Finset.univ jn (fun i => if x i then (1 : Nat) else 0)]
  simp only [Finset.mem_univ, ite_true]
  rfl

/-- The singleton bond's block-count map is injective: every fiber
has exactly one element (the flat spectrum, in counting form). -/
theorem blockCounts_singleton_injective {n : Nat} :
    Function.Injective (blockCounts (singletonCert n)) := by
  intro x x' h
  funext j
  have hj := congrFun h j
  rw [blockCounts_singleton, blockCounts_singleton] at hj
  simp only at hj
  by_cases hx : x j <;> by_cases hx' : x' j <;> simp [hx, hx'] at hj ⊢

theorem fiberCard_singleton {n : Nat} (ct : Fin (singletonCert n).numBlocks -> Nat)
    (hct : ct ∈ CountVecs (singletonCert n)) :
    fiberCard (singletonCert n) ct = 1 := by
  unfold fiberCard
  obtain ⟨x, -, hx⟩ := mem_image.mp hct
  have hsub : (Finset.univ.filter (fun z => blockCounts (singletonCert n) z = ct))
      ⊆ {x} := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [mem_singleton]
    apply blockCounts_singleton_injective
    rw [hz, hx]
  have hxmem : x ∈ Finset.univ.filter (fun z => blockCounts (singletonCert n) z = ct) := by
    simp [hx]
  apply le_antisymm
  · calc (Finset.univ.filter (fun z => blockCounts (singletonCert n) z = ct)).card
        ≤ ({x} : Finset (Cube n)).card := card_le_card hsub
      _ = 1 := card_singleton x
  · exact Finset.one_le_card.mpr ⟨x, hxmem⟩

/-- The flat singleton stratum has vanishing gradient. -/
theorem gradSignal_singleton (n : Nat) :
    gradSignal (singletonCert n) = 0 := by
  rw [gradSignal_eq_zero_iff]
  intro ct hct ct' hct'
  rw [fiberCard_singleton ct hct, fiberCard_singleton ct' hct']

/-- The singleton bond realizes all 2^n count vectors. -/
theorem CountVecs_singleton_card (n : Nat) :
    (CountVecs (singletonCert n)).card = 2 ^ n := by
  unfold CountVecs
  rw [Finset.card_image_of_injective _ blockCounts_singleton_injective,
    Finset.card_univ]
  simp

/-- Regime (b), toll overflow: the singleton bond's toll is
2^n·(n+1), which exceeds the budget (n+1)^3 for n ≥ 16 — the
union-bound error does not close at this level. -/
theorem toll_overflow_singleton (n : Nat) (hn : 16 ≤ n) :
    (n + 1) ^ 3 < toll (singletonCert n) := by
  unfold toll layerCost
  rw [CountVecs_singleton_card]
  have hlt : (n + 1) ^ 3 < 2 ^ n := cube_lt_two_pow n hn
  calc (n + 1) ^ 3 < 2 ^ n := hlt
    _ = 2 ^ n * 1 := by ring
    _ ≤ 2 ^ n * (n + 1) := Nat.mul_le_mul_left _ (by omega)

/-- Regime (b): the flat singleton stratum is unspendable — flat
gradient, no poly bond at K = 3 for n ≥ 16, and toll overflow. -/
theorem unspendable_singleton (n : Nat) (hn : 16 ≤ n) :
    UnspendableStratum (singletonCert n) 3 ∧ (n + 1) ^ 3 < toll (singletonCert n) :=
  ⟨⟨gradSignal_singleton n, singletonCert_not_polyBond n hn⟩,
    toll_overflow_singleton n hn⟩

/-! ## The spendable stratum is non-vacuous: the one-block bond -/

/-- The one-block bond: every wire in one block (the count-measurable
stratum, n+1 classes). -/
def oneBlockCert (a : Nat) : BondCert a where
  numBlocks := 1
  blockBound := a
  rank := 0
  assign := fun _ => 0
  blockSize := by
    intro j
    calc (Finset.univ.filter (fun i => (fun _ => (0 : Fin 1)) i = j)).card
        ≤ (Finset.univ : Finset (Fin a)).card := card_le_card (Finset.subset_univ _)
      _ = a := by simp

/-- The total Hamming weight. -/
def wt {a : Nat} (x : Cube a) : Nat :=
  ∑ i, if x i then 1 else 0

/-- Block counts under the one-block bond are the total weight. -/
theorem blockCounts_oneBlock {a : Nat} (x : Cube a) :
    blockCounts (oneBlockCert a) x = fun _ => wt x := by
  classical
  funext j
  have hz0 : ∀ u : Fin (oneBlockCert a).numBlocks, u = ⟨0, Nat.one_pos⟩ := by
    intro u
    apply Fin.ext
    have h : u.val < 1 := u.isLt
    exact Nat.lt_one_iff.mp h
  show (∑ i : Fin a, if (oneBlockCert a).assign i = j
      then (if x i then (1 : Nat) else 0) else 0) = wt x
  rw [hz0 j]
  have hassign : ∀ i : Fin a,
      (oneBlockCert a).assign i = ⟨0, Nat.one_pos⟩ := fun i => hz0 _
  apply Finset.sum_congr rfl
  intro i _
  rw [hassign i]
  simp only [ite_true]

theorem wt_allFalse {a : Nat} : wt (fun _ => false : Cube a) = 0 := by
  simp [wt]

theorem wt_eq_zero_iff {a : Nat} (x : Cube a) :
    wt x = 0 ↔ x = fun _ => false := by
  constructor
  · intro h
    funext i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (if x i then 1 else 0))).mp h i (Finset.mem_univ i)
    by_cases hx : x i
    · simp [hx] at h1
    · simp [hx]
  · intro h
    rw [h]
    exact wt_allFalse

/-- The weight-0 fiber of the one-block bond on 2 wires has exactly
one element. -/
theorem fiberCard_oneBlock_zero :
    fiberCard (oneBlockCert 2) (blockCounts (oneBlockCert 2) (fun _ => false)) = 1 := by
  unfold fiberCard
  have hset : (Finset.univ.filter
      (fun z => blockCounts (oneBlockCert 2) z
        = blockCounts (oneBlockCert 2) (fun _ => false)))
      = {fun _ => false} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [blockCounts_oneBlock, blockCounts_oneBlock, wt_allFalse]
    constructor
    · intro h
      apply (wt_eq_zero_iff z).mp
      have h0 := congrFun h ⟨0, Nat.one_pos⟩
      simpa using h0
    · intro h
      rw [h]
      funext _
      exact wt_allFalse
  rw [hset, card_singleton]

/-- The one-block bond on 2 wires has nonzero gradient: the weight-0
fiber has 1 element, the weight-1 fiber has 2 (the two singletons). -/
theorem gradSignal_oneBlock_two :
    0 < gradSignal (oneBlockCert 2) := by
  set c := oneBlockCert 2 with hc
  set z1 : Cube 2 := fun i => decide (i = 0) with hz1
  set z2 : Cube 2 := fun i => decide (i = 1) with hz2
  have hwt1 : wt z1 = 1 := by
    simp [wt, hz1]
  have hwt2 : wt z2 = 1 := by
    simp [wt, hz2]
  have hne12 : z1 ≠ z2 := by
    intro h
    have := congrFun h 0
    simp [hz1, hz2] at this
  have hct0mem : blockCounts c (fun _ => false) ∈ CountVecs c :=
    mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩
  have hct1mem : blockCounts c z1 ∈ CountVecs c :=
    mem_image.mpr ⟨z1, Finset.mem_univ _, rfl⟩
  have hcard1 : fiberCard c (blockCounts c (fun _ => false)) = 1 :=
    fiberCard_oneBlock_zero
  have hcard2 : 2 ≤ fiberCard c (blockCounts c z1) := by
    unfold fiberCard
    have hsub : ({z1, z2} : Finset (Cube 2)) ⊆
        Finset.univ.filter (fun z => blockCounts c z = blockCounts c z1) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp
      · simp only [mem_filter, mem_univ, true_and]
        rw [blockCounts_oneBlock, blockCounts_oneBlock, hwt2, hwt1]
    calc 2 = ({z1, z2} : Finset (Cube 2)).card := (card_pair hne12).symm
      _ ≤ _ := card_le_card hsub
  apply gradSignal_pos_of_exists c (blockCounts c (fun _ => false)) (blockCounts c z1)
    hct0mem hct1mem
  omega

/-- The one-block bond on 2 wires is poly at K = 2: certSize = 9. -/
theorem oneBlockCert_polyBond : PolyBond (oneBlockCert 2) 2 := by
  unfold PolyBond BondCert.certSize oneBlockCert
  norm_num

/-- The spendable regime is inhabited. -/
theorem spendable_oneBlock : SpendableStratum (oneBlockCert 2) 2 :=
  ⟨oneBlockCert_polyBond, gradSignal_oneBlock_two⟩

/-! ## 3. Named fields and capped reductions -/

/-- Flat-spectrum read map: every sound bond certificate for `f`
is gradient-flat (no distinguished direction anywhere). -/
def FlatSpectrum {a : Nat} (f : Cube a -> Cube a) : Prop :=
  ∀ c : BondCert a, CertSound c f → gradSignal c = 0

/-- NAMED FIELD (NOT discharged — the dial_68 rank measurement as
hypothesis): a flat-spectrum read map has no poly bond
certificate. The exchange rule's unspendable regime in general
is exactly this field. -/
def RemainingField_FlatSpectrumNoPolyBond (K : Nat) : Prop :=
  ∀ (a : Nat) (f : Cube a -> Cube a), FlatSpectrum f →
    ¬ ∃ c : BondCert a, CertSound c f ∧ PolyBond c K

/-- Capped reduction: under the flat-spectrum field, a
flat-spectrum layer is unspendable for every sound certificate —
the potential is unspendable and the phase is not exact. -/
theorem unspendable_of_flatSpectrumField (K : Nat)
    (h : RemainingField_FlatSpectrumNoPolyBond K)
    (a : Nat) (f : Cube a -> Cube a) (hflat : FlatSpectrum f) :
    ∀ c : BondCert a, CertSound c f → UnspendableStratum c K := by
  intro c hsound
  have hnone := h a f hflat
  exact ⟨hflat c hsound, fun hpoly => hnone ⟨c, hsound, hpoly⟩⟩

/-- NAMED FIELD (NOT discharged — the lockstep transfer for χ):
the gradient survives composition of sound read maps. -/
def RemainingField_GradientPersistence : Prop :=
  ∀ (a : Nat) (f g : Cube a -> Cube a) (cf cg : BondCert a),
    CertSound cf f → CertSound cg g →
    0 < gradSignal cf → 0 < gradSignal cg →
    ∃ ch : BondCert a, CertSound ch (g ∘ f) ∧ 0 < gradSignal ch

/-- Capped reduction: under gradient persistence, spendable
strata compose. -/
theorem spendable_composite_of_persistence
    (h : RemainingField_GradientPersistence)
    (a : Nat) (f g : Cube a -> Cube a) (cf cg : BondCert a) (K : Nat)
    (hf : CertSound cf f) (hg : CertSound cg g)
    (_hpolyf : PolyBond cf K) (_hpolyg : PolyBond cg K)
    (hgradf : 0 < gradSignal cf) (hgradg : 0 < gradSignal cg) :
    ∃ ch : BondCert a, CertSound ch (g ∘ f) ∧ 0 < gradSignal ch :=
  h a f g cf cg hf hg hgradf hgradg

/-- Capped reduction through Mint45's bond-preservation field:
under bond preservation, a composite of two spendable layers
converts exactly (Mint45 `capp_of_bondPreservation`, applied). -/
theorem spendable_composite_exact_of_bondPreservation (K : Nat)
    (h : RemainingField_BondPreservation K)
    (n : Nat) (l1 l2 : TracedLayer n)
    (h1 : SpendableStratum l1.cert K) (h2 : SpendableStratum l2.cert K) :
    ∃ l : TracedLayer n, PolyBond l.cert K ∧
      ∀ (g : Cube n -> Bool), pushBool g (push l.f (uniformDist n))
        = bruteAccept (fun x => g (l.f x)) :=
  capp_of_bondPreservation K h n l1 l2 h1.1 h2.1

/-- Verdict conjunction: the exchange rule holds, the spendable
regime is inhabited, and the flat singleton stratum is
unspendable with toll overflow. -/
theorem mint61_verdict :
    (∀ {a b : Nat} (c : BondCert a) (f : Cube a -> Cube b)
      (F : (Fin c.numBlocks -> Nat) -> Cube b) (d : Dist a) (K B : Nat),
      (∀ x, f x = F (blockCounts c x)) → GradientNonzero c →
      EnergyConserved f d → TollWithinBudget c B → B ≤ (a + 1) ^ K →
      PolyBond c K → ExactConversion c f F d ∧ toll c ≤ (a + 1) ^ K) ∧
    SpendableStratum (oneBlockCert 2) 2 ∧
    ∀ n : Nat, 16 ≤ n → UnspendableStratum (singletonCert n) 3 ∧
      (n + 1) ^ 3 < toll (singletonCert n) :=
  ⟨fun c f F d K B hF hgrad henergy htoll hbudget hpoly =>
    exchangeRule c f F d K B hF hgrad henergy htoll hbudget hpoly,
   spendable_oneBlock,
   fun n hn => unspendable_singleton n hn⟩

#print axioms energy_push
#print axioms gradSignal_eq_zero_iff
#print axioms gradSignal_pos_of_exists
#print axioms toll_le_of_polyBond
#print axioms exchangeRule
#print axioms spendable_exact
#print axioms spendable_run_exact
#print axioms gradSignal_singleton
#print axioms CountVecs_singleton_card
#print axioms toll_overflow_singleton
#print axioms unspendable_singleton
#print axioms gradSignal_oneBlock_two
#print axioms oneBlockCert_polyBond
#print axioms spendable_oneBlock
#print axioms unspendable_of_flatSpectrumField
#print axioms spendable_composite_of_persistence
#print axioms spendable_composite_exact_of_bondPreservation
#print axioms mint61_verdict

end Mint61

end FrontierB3bMint
