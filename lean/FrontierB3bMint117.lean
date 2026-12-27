/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_117
  (`UniformPointwise116` attack: the uniform pointwise reading with
  P fixed before x — the irreducible core, by the non-selector
  route):

  Mint116 REFUTED `PerCoinSelector115`: both cube extremes are
  window-good at `eps/2` on every canonical coin (Mint116
  `windowGood_false116` / `windowGood_true116`), so any single
  per-coin window covering all window-good weights has width
  `> n`, contradicting `Dfun89` at `n = 10^7`, `eps = 1/5`.
  The catalog-route selector is therefore dead, and
  `UniformPointwise116` (definitionally `Mint115`'s
  `UniformPointwise115` = `Mint112.PointwiseOnWindow112`) must
  be attacked by a different route.  This mint takes the
  non-selector route and discharges:

  * WHAT THE REFUTATION DOES NOT TOUCH (DISCHARGED, by
    application): the full-range uniform family at degree `n`
    (`uniformFamilyDegreeN117`), selector sufficiency
    (`uniform117_of_selector117`, vacuous now that the selector
    is refuted), conditional `Dfun89` absorption under
    `WindowWidth117` (`perPairAbsorbed117`), and the whole
    Mint54 chain from `UniformPointwise117` (canonical,
    construction, recursive, whole-cube assembly).  The
    conditional route "full range absorbs whenever
    `n+1 ≤ Dfun89`" is discharged as an implication
    (`uniform_of_large_Dfun117`); its hypothesis is refuted at
    `(10^7, 1/5)` (`not_largeDfun117`), so that sufficient
    condition never fires — uniformity, if it holds, is NOT the
    full-range gate.

  * THE SAMPLED-WEIGHT REFINEMENT (DISCHARGED, new in this
    mint): the Mint83 per-pair window `[⌊Lo⌋, ⌈Hi⌉)` is
    positioned from the sampled mean `(sampleWeight x σ)/s`
    alone, so for fixed coin `r` and fixed sampled weight
    `t`, the window `swinK117`/`swinW117` below is FIXED
    (independent of `x`) yet still contains the weight of
    every window-good `x` with `sampleWeight = t`
    (`sampledWindowContains117`, new).  Plugging this fixed
    window into Mint115's `catalogGate115` gives a gate
    depending only on `(n, eps, r, t, j)` — never on `x`
    beyond `t` — of `DegreeBound ≤ swinW117` reading
    `thrBit` on all such `x` (`sampledCatalog117`, new).
    The residual `x`-dependence of the per-pair gate is
    therefore EXACTLY the sampled weight `t ∈ {0, …, s}`,
    `s = ceilDiv10 n` — the exact quotient of the uniformity
    problem.  Removing `t` (a single gate per `(r, j)`)
    remains the named field `UniformPointwise117`.

  * THE PANEL ROUTE (DISCHARGED as a sufficient condition, by
    application to Mint75 — the non-selector/mixture route
    made a named field): the Mint75 panel
    `ProductCoin75 Dfun89` (fixed `A, B, G` families with the
    selector band and the interpolator reading on good
    coins, the balancedness parts discharged by Mint111/112)
    implies `OneStep117` (`onestep117_of_productCoin117`),
    hence the whole chain.  `UniformPointwise117` is the
    smaller of the two sufficient conditions (it is the
    pointwise shadow of the panel); the panel is the
    selector-free alternative this mint is missing.

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise117` (plus numeric `WindowWidth117` and
  the panel alias `ProductCoin117`).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint116

namespace FrontierB3bMint

open Filter Classical

namespace Mint117

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint116's `OneStep116`. -/
def OneStep117 : Prop :=
  Mint116.OneStep116

/-- DISCHARGED: `OneStep117` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep117_iff :
    OneStep117 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint116.oneStep116_iff

/-- NAMED SUB-FIELD `ComposedPointwise117` (NOT discharged):
Mint116's `ComposedPointwise116`. Retained as the original
alias field. -/
def ComposedPointwise117 : Prop :=
  Mint116.ComposedPointwise116

/-- DISCHARGED: `ComposedPointwise117` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise117_iff :
    ComposedPointwise117 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint116.composedPointwise116_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep117`. -/
theorem onestep117_of_composed117 (h : ComposedPointwise117) :
    OneStep117 :=
  Mint116.onestep116_of_composed116 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise117` (NOT
discharged): Mint116's `UniformPointwise116` =
`Mint115.UniformPointwise115` = `Mint112.PointwiseOnWindow112`.
Mint116's refutation kills the catalog-route selector, NOT
this field: a uniform family need not be a single-window
catalog selection. -/
def UniformPointwise117 : Prop :=
  Mint116.UniformPointwise116

/-- DISCHARGED: `UniformPointwise117` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise117_iff :
    UniformPointwise117 ↔ Mint112.PointwiseOnWindow112 :=
  Mint116.uniformPointwise116_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise117`. -/
theorem composed117_of_uniform117 (h : UniformPointwise117) :
    ComposedPointwise117 :=
  Mint116.composed116_of_uniform116 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep117`. -/
theorem onestep117_of_uniform117 (h : UniformPointwise117) :
    OneStep117 :=
  Mint116.onestep116_of_uniform116 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth117` (NOT discharged):
Mint116's `WindowWidth116`. -/
def WindowWidth117 : Prop :=
  Mint116.WindowWidth116

/-- THE ATTEMPTED FIELD `PerCoinSelector117` (REFUTED by
Mint116, carried here): Mint116's `PerCoinSelector116`. -/
def PerCoinSelector117 : Prop :=
  Mint116.PerCoinSelector116

/-- NAMED PANEL ALIAS `ProductCoin117` (NOT discharged): the
selector-free route's sufficient condition — Mint75's
`ProductCoin75 Dfun89` (fixed panel `A, B, G` families with
the selector band and the interpolator reading on good
coins; the balancedness clauses are separately discharged
by Mint111 `canonicalBalanced111` and Mint112
`windowBadQuarter112` on the canonical coins). -/
def ProductCoin117 : Prop :=
  Mint75.ProductCoin75 Mint89.Dfun89

/-! ## The refutation and the dead conditions (DISCHARGED) -/

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is FALSE. -/
theorem not_perCoinSelector117 : ¬ PerCoinSelector117 :=
  Mint116.not_perCoinSelector116

/-- DISCHARGED (sufficiency carried forward): a per-coin
selector would imply `UniformPointwise117` — vacuously now
that the selector is refuted. -/
theorem uniform117_of_selector117 (h : PerCoinSelector117) :
    UniformPointwise117 :=
  Mint116.uniform116_of_selector116 h

/-- DISCHARGED (selector sufficiency, Mint115 by application):
the selected gate reads `thrBit` on a window containing `x`. -/
theorem selectedGate_reads117 {n : Nat}
    (sel : Fin (Mint111.RrCanon n) → Nat × Nat)
    (r : Fin (Mint111.RrCanon n)) {j : Nat} (hr : 0 < (sel r).2)
    {x : Fin n → Bool}
    (hpos : Mint78.WindowContains78 x (sel r).1 (sel r).2) :
    (Mint116.selectedGate116 n sel r j).eval (oneHotVec x) =
      Mint43.thrBit j x :=
  Mint116.selectedGate_reads116 sel r hr hpos

/-- DISCHARGED (conditional absorption, Mint116 by
application): under `WindowWidth117`, every window-good
pair admits a `Dfun89`-bounded catalog gate (per pair). -/
theorem perPairAbsorbed117
    (hw : WindowWidth117) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint116.perPairAbsorbed116 hw n hn x ε hε0 hε4 r h j

/-- DISCHARGED (Mint116 by application): `Dfun89` at
`n = 10^7`, `eps = 1/5` is below `n + 1`. -/
theorem dfun_lt_succ117 :
    Mint89.Dfun89 10000000 (1 / 5) < 10000000 + 1 :=
  Mint116.dfun_lt_succ116

/-- DISCHARGED, NEW in this mint: the full-range sufficient
condition `∀ n eps, n+1 ≤ Dfun89 n eps` of the `uniform_of_large_Dfun`
route is FALSE — it fails at `(10^7, 1/5)` by Mint116's
numeric contradiction.  So uniformity, if it holds at
`Dfun89`, is NOT the full-range degree-`n` gate. -/
theorem not_largeDfun117 :
    ¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n + 1 ≤ Mint89.Dfun89 n ε := by
  intro hbig
  have hle := hbig 10000000 (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hlt := dfun_lt_succ117
  omega

/-- DISCHARGED (conditional uniformity, Mint115 by
application): if `n+1 ≤ Dfun89 n eps` throughout, the
full-range selector gives `UniformPointwise117` — the route
`not_largeDfun117` shows never fires. -/
theorem uniform_of_large_Dfun117
    (hbig : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n + 1 ≤ Mint89.Dfun89 n ε) :
    UniformPointwise117 :=
  Mint115.uniform_of_large_Dfun115 hbig

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint116 by application). -/
theorem uniformFamilyDegreeN117 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint116.uniformFamilyDegreeN116 n

/-! ## The sampled-weight window (DISCHARGED, new) -/

/-- The sampled-weight window position at `eps/2` for sampled
weight `t`: the left edge `⌊(t/s − δ)·n⌋₊`. -/
noncomputable def swinK117 (n : Nat) (ε : ℝ) (t : Nat) : Nat :=
  Nat.floor (((t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) -
    Mint79.delta79 n (ε / 2)) * (n : ℝ))

/-- The sampled-weight window width at `eps/2` for sampled
weight `t`: `⌈(t/s + δ)·n⌉ − ⌊(t/s − δ)·n⌋₊`. -/
noncomputable def swinW117 (n : Nat) (ε : ℝ) (t : Nat) : Nat :=
  Nat.ceil (((t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
    Mint79.delta79 n (ε / 2)) * (n : ℝ)) - swinK117 n ε t

/-- DISCHARGED, NEW in this mint (the sampled-weight window
contains the weight): the window `(swinK117 n eps t,
swinW117 n eps t)` is a function of the sampled weight `t`
alone, yet on a window-good canonical coin it contains the
weight of every `x` with `sampleWeight = t`; moreover the
width is positive and satisfies the raw `2δn + 2` bound.
Proof: window-good gives the strict band inequalities with
sampled mean `t/s`; the weight lies strictly between
`(t/s − δ)·n` and `(t/s + δ)·n`, hence between the floor
and the ceiling. -/
theorem sampledWindowContains117 (n : Nat) (_hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t : Nat)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    Mint78.WindowContains78 x (swinK117 n ε t) (swinW117 n ε t) ∧
    0 < swinW117 n ε t ∧
    (swinW117 n ε t : ℝ) <
      2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 := by
  have hband := Mint113.bandGoodHalf113 n x ε r h
  rw [ht] at hband
  have hdelta : Mint79.delta79 n (ε / 2) =
      Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ) := rfl
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR' : (n : ℝ) ≠ 0 := ne_of_gt hnR
  -- weight < (t/s + dev) * n
  have hltz : (Mint43.weight x : ℝ) <
      ((t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ)) *
          (n : ℝ) := by
    have h1 : (Mint43.weight x : ℝ) / (n : ℝ) <
        (t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
          Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ) := by
      linarith [hband.1]
    have h2 := mul_lt_mul_of_pos_right h1 hnR
    rwa [div_mul_cancel₀ _ hnR'] at h2
  -- (t/s - dev) * n < weight
  have hylt : ((t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ)) *
          (n : ℝ) < (Mint43.weight x : ℝ) := by
    have h3 : (t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) -
        Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ) <
        (Mint43.weight x : ℝ) / (n : ℝ) := by
      linarith [hband.2]
    have h4 := mul_lt_mul_of_pos_right h3 hnR
    rwa [div_mul_cancel₀ _ hnR'] at h4
  set y : ℝ := ((t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) -
    Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ)) * (n : ℝ) with hy
  set z : ℝ := ((t : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) +
    Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) / Real.sqrt (n : ℝ)) * (n : ℝ) with hz
  -- floor y ≤ weight
  have hkle : Nat.floor y ≤ Mint43.weight x := by
    by_cases hy0 : 0 ≤ y
    · have hle : ((Nat.floor y : Nat) : ℝ) ≤ y := Nat.floor_le hy0
      have hlt : ((Nat.floor y : Nat) : ℝ) < (Mint43.weight x : ℝ) :=
        lt_of_le_of_lt hle hylt
      exact_mod_cast le_of_lt hlt
    · have hfl : Nat.floor y = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hfl]; exact Nat.zero_le _
  -- weight < ceil z
  have hwtc : Mint43.weight x < Nat.ceil z := by
    have hle : z ≤ ((Nat.ceil z : Nat) : ℝ) := Nat.le_ceil z
    have hlt : (Mint43.weight x : ℝ) < ((Nat.ceil z : Nat) : ℝ) := lt_of_lt_of_le hltz hle
    exact_mod_cast hlt
  have hkceil : Nat.floor y ≤ Nat.ceil z := le_trans hkle hwtc.le
  -- expose the window endpoints
  have hK : swinK117 n ε t = Nat.floor y := by
    unfold swinK117
    rw [hdelta, ← hy]
  have hW : swinW117 n ε t = Nat.ceil z - Nat.floor y := by
    unfold swinW117
    rw [hK, hdelta, ← hz]
  rw [hK, hW]
  refine ⟨?_, by omega, ?_⟩
  · use ⟨Mint43.weight x - Nat.floor y, by omega⟩
    show Mint43.weight x =
      Nat.floor y + (Mint43.weight x - Nat.floor y)
    omega
  · rw [hdelta, Nat.cast_sub hkceil]
    have hzy : z - y = 2 * ((Real.sqrt 10 * Real.sqrt (Real.log (1 / (ε / 2))) /
        Real.sqrt (n : ℝ)) * (n : ℝ)) := by
      rw [hy, hz]; ring
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ z by
      rw [hz]; positivity)
    have hfloor := Nat.lt_floor_add_one y
    linarith

/-! ## The sampled-weight catalog gate (DISCHARGED, new) -/

/-- DISCHARGED, NEW in this mint (uniformity up to the
sampled weight): for every `(n, eps, r, t, j)` there is a
gate reading `thrBit j x` on every window-good `x` with
`sampleWeight x σ_r = t`, of `DegreeBound ≤ swinW117 n eps t`
— a gate depending ONLY on `(n, eps, r, t, j)`.  The
residual `x`-dependence of the per-pair gate is exactly the
sampled weight `t ∈ {0, …, s = ceilDiv10 n}`; removing it is
the named field `UniformPointwise117`. -/
theorem sampledCatalog117 (n : Nat) (_hn : 10 ≤ n)
    (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (swinW117 n ε t) ∧
      ∀ (x : Fin n → Bool),
        Mint46.sampleWeight x (Mint111.σOfCanon n r) = t →
        Mint112.WindowGood112 n x (ε / 2) r →
        G.eval (oneHotVec x) = Mint43.thrBit j x := by
  refine ⟨Mint115.catalogGate115 n (swinK117 n ε t) (swinW117 n ε t) j,
    Mint115.catalogGate_degreeBound115, ?_⟩
  intro x ht h
  obtain ⟨hcont, hwpos, _⟩ := sampledWindowContains117 n _hn x ε _hε0 _hε4 r t ht h
  exact Mint115.catalogGate_windowReads115 hwpos x hcont

/-! ## The panel route (DISCHARGED reductions) -/

/-- DISCHARGED (reduction): the panel alias implies
`OneStep117` — via Mint75's `ProductCoin75 → ComposedPointwise73
→ OneStep72`, the selector-free sufficient condition made
named in this mint. -/
theorem onestep117_of_productCoin117 (h : ProductCoin117) :
    OneStep117 :=
  (Mint116.oneStep116_iff).mpr (Mint75.onestep72_of_productCoin75 h)

/-- DISCHARGED (reduction): the panel implies the recursive
construction. -/
theorem recursive117_of_productCoin117 (h : ProductCoin117) :
    Mint46.AW15_RecursiveConstruction :=
  Mint116.recursive116 (onestep117_of_productCoin117 h)

/-- DISCHARGED (reduction): the panel implies Mint42
whole-cube assembly. -/
theorem assembly117_of_productCoin117 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin117) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint116.assemblyVia54_116 hI3 (onestep117_of_productCoin117 h)

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical117_of_uniform117 (h : UniformPointwise117) :
    Mint111.CanonicalComposed111 :=
  Mint116.canonical116_of_uniform116 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction117 (hstep : OneStep117) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint116.construction116 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive117 (hstep : OneStep117) :
    Mint46.AW15_RecursiveConstruction :=
  Mint116.recursive116 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_117 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep117) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint116.assemblyVia54_116 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive117_of_uniform117 (h : UniformPointwise117) :
    Mint46.AW15_RecursiveConstruction :=
  Mint116.recursive116_of_uniform116 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly117_of_uniform117 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise117) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint116.assembly116_of_uniform116 hI3 h

/-- Verdict record for Mint117 (content-carrying): the
selector refutation is carried (`PerCoinSelector117` is
false), the full-range sufficient condition never fires
(`not_largeDfun117`), uniformity is discharged at degree
`n` and conditionally from the selector, the sampled-weight
window + catalog are uniform up to the sampled weight `t`
(`sampledWindowContains117`, `sampledCatalog117`), the
panel alias `ProductCoin117` implies the one-step field, and
`UniformPointwise117` implies the whole Mint54 chain. -/
theorem mint117_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector117) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n + 1 ≤ Mint89.Dfun89 n ε) ∧
    (PerCoinSelector117 → UniformPointwise117) ∧
    (UniformPointwise117 → OneStep117) ∧
    (ProductCoin117 → OneStep117) ∧
    (UniformPointwise117 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise117 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (∀ (n : Nat), ∃ (P : Fin (Mint111.RrCanon n) → Nat →
        PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ) (_hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
      (r : Fin (Mint111.RrCanon n)) (t j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2),
        G.DegreeBound (swinW117 n ε t) ∧
        ∀ (x : Fin n → Bool),
          Mint46.sampleWeight x (Mint111.σOfCanon n r) = t →
          Mint112.WindowGood112 n x (ε / 2) r →
          G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (WindowWidth117 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r → ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2),
        G.DegreeBound (Mint89.Dfun89 n ε) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) := by
  refine ⟨not_perCoinSelector117, not_largeDfun117,
    fun h => uniform117_of_selector117 h,
    fun h => onestep117_of_uniform117 h,
    fun h => onestep117_of_productCoin117 h,
    fun h => recursive117_of_uniform117 h,
    fun h => assembly117_of_uniform117 hI3 h,
    fun n => uniformFamilyDegreeN117 n,
    fun n hn ε hε0 hε4 r t j =>
      sampledCatalog117 n hn ε hε0 hε4 r t j, ?_⟩
  intro hw n hn x ε hε0 hε4 r h j
  exact perPairAbsorbed117 hw n hn x ε hε0 hε4 r h j

#print axioms oneStep117_iff
#print axioms composedPointwise117_iff
#print axioms onestep117_of_composed117
#print axioms uniformPointwise117_iff
#print axioms composed117_of_uniform117
#print axioms onestep117_of_uniform117
#print axioms not_perCoinSelector117
#print axioms uniform117_of_selector117
#print axioms selectedGate_reads117
#print axioms perPairAbsorbed117
#print axioms dfun_lt_succ117
#print axioms not_largeDfun117
#print axioms uniform_of_large_Dfun117
#print axioms uniformFamilyDegreeN117
#print axioms sampledWindowContains117
#print axioms sampledCatalog117
#print axioms onestep117_of_productCoin117
#print axioms recursive117_of_productCoin117
#print axioms assembly117_of_productCoin117
#print axioms canonical117_of_uniform117
#print axioms construction117
#print axioms recursive117
#print axioms assemblyVia54_117
#print axioms recursive117_of_uniform117
#print axioms assembly117_of_uniform117
#print axioms mint117_verdict

end Mint117

end FrontierB3bMint
