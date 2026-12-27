/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_118
  (`UniformPointwise117` attack: removing the sampled-weight
  dependence — the t-quotient discharged, the naive mixture
  certified insufficient, one gate per `(r, j)` still open):

  Mint117 discharged the sampled-weight quotient: per coin, one
  fixed catalog gate per sampled weight `t ∈ {0, …, s}`, `s =
  ceilDiv10 n`, reading `thrBit` on every window-good `x` with
  `sampleWeight = t`.  This mint attacks the removal of `t`
  (a single gate per `(r, j)`, i.e. `UniformPointwise117`)
  by the two routes: (i) a family `P` fixed before `(r, t)`
  as well as `x`; (ii) a distribution over catalog gates
  whose mixture reads `thrBit` pointwise within budget.
  It discharges:

  * THE t-QUOTIENT WIRING (DISCHARGED, new in this mint):
    the quotient gate `tGate118 n eps t j` (Mint115's
    `catalogGate115` at Mint117's sampled-weight window) is
    a function of `(n, eps, t, j)` ALONE — not even of `r` —
    of `DegreeBound ≤ swinW117 n eps t` reading `thrBit`
    on every window-good `x` with `sampleWeight = t`
    (`tGate_slice118`); at `t = sampleWeight x σ_r` it
    reads on every window-good `(x, r)`
    (`quotient_correct118`).  The range of the quotient is
    finite, `t ≤ s` (`sampleWeight_le118`), so the residual
    `x`-dependence is the `s+1` element quotient `{0,…,s}`.

  * THE UNIFORM-MIXTURE NO-GO (DISCHARGED, new in this mint):
    enlarging the coin space to `RrCanon n × (s+1)`, the
    witness set certified by the slice lemma has card
    EXACTLY `RrCanon n` (`tMixture_card118` — one `t` per
    `r`), hence fraction `1/(s+1) ≤ 1/2 < 1 − eps`
    (`tMixture_insufficient118`).  The uniform mixture
    over `t` therefore does not meet the `1 − eps`
    pointwise bar via this family: the naive distribution
    route is certified insufficient, not merely doubted.

  * DEGREE ABSORPTION (DISCHARGED, conditional): under
    `WindowWidth117` the quotient degree `swinW117` fits
    `Dfun89` (`tGate_absorbed118`), since the sampled
    width bound `< 2δn + 2 ≤ Dfun89` is strict.

  * THE MINIMAL REMAINDER (NAMED, not discharged):
    `UniformPointwise118` (definitionally
    `Mint117.UniformPointwise117`) — one gate per `(r, j)`
    at degree `≤ Dfun89` reading pointwise on window-good
    coins.  Its chain into `OneStep118` and the Mint54
    assembly is discharged; the panel alias
    `ProductCoin118` remains the selector-free alternative.

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise118` (plus numeric `WindowWidth118` and
  panel alias `ProductCoin118`).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint117

namespace FrontierB3bMint

open Filter Classical

namespace Mint118

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint117's `OneStep117`. -/
def OneStep118 : Prop :=
  Mint117.OneStep117

/-- DISCHARGED: `OneStep118` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep118_iff :
    OneStep118 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint117.oneStep117_iff

/-- NAMED SUB-FIELD `ComposedPointwise118` (NOT discharged):
Mint117's `ComposedPointwise117`. Retained as the original
alias field. -/
def ComposedPointwise118 : Prop :=
  Mint117.ComposedPointwise117

/-- DISCHARGED: `ComposedPointwise118` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise118_iff :
    ComposedPointwise118 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint117.composedPointwise117_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep118`. -/
theorem onestep118_of_composed118 (h : ComposedPointwise118) :
    OneStep118 :=
  Mint117.onestep117_of_composed117 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise118` (NOT
discharged): Mint117's `UniformPointwise117` =
`Mint116.UniformPointwise116` = `Mint112.PointwiseOnWindow112`.
Removing `t` from the quotient family below is this field. -/
def UniformPointwise118 : Prop :=
  Mint117.UniformPointwise117

/-- DISCHARGED: `UniformPointwise118` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise118_iff :
    UniformPointwise118 ↔ Mint112.PointwiseOnWindow112 :=
  Mint117.uniformPointwise117_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise118`. -/
theorem composed118_of_uniform118 (h : UniformPointwise118) :
    ComposedPointwise118 :=
  Mint117.composed117_of_uniform117 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep118`. -/
theorem onestep118_of_uniform118 (h : UniformPointwise118) :
    OneStep118 :=
  Mint117.onestep117_of_uniform117 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth118` (NOT discharged):
Mint117's `WindowWidth117`. -/
def WindowWidth118 : Prop :=
  Mint117.WindowWidth117

/-- NAMED PANEL ALIAS `ProductCoin118` (NOT discharged): the
selector-free route's sufficient condition — Mint117's
`ProductCoin117` = `Mint75.ProductCoin75 Dfun89`. -/
def ProductCoin118 : Prop :=
  Mint117.ProductCoin117

/-- THE ATTEMPTED FIELD `PerCoinSelector118` (REFUTED by
Mint116, carried here): Mint117's `PerCoinSelector117`. -/
def PerCoinSelector118 : Prop :=
  Mint117.PerCoinSelector117

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector118 : ¬ PerCoinSelector118 :=
  Mint117.not_perCoinSelector117

/-! ## The t-range (DISCHARGED, new - the finite quotient) -/

/-- DISCHARGED, NEW in this mint (the sampled weight lies in
`{0,…,s}`): `sampleWeight x σ ≤ s = ceilDiv10 n`.  Proof:
each summand is `0` or `1`, so the sum is `≤ ∑ 1 = s`. -/
theorem sampleWeight_le118 {n : Nat} (x : Fin n → Bool)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 n := by
  unfold Mint46.sampleWeight
  calc (∑ i : Fin (Mint57.ceilDiv10 n), (if x (σ i) then (1 : Nat) else 0))
      ≤ ∑ _i : Fin (Mint57.ceilDiv10 n), (1 : Nat) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> simp
    _ = Mint57.ceilDiv10 n := by simp

/-! ## The t-quotient family (DISCHARGED, new in this mint) -/

/-- DISCHARGED, NEW in this mint (the t-quotient gate): the
Mint115 catalog gate at Mint117's sampled-weight window —
a function of `(n, eps, t, j)`, NOT of `r` and NOT of `x`. -/
noncomputable def tGate118 (n : Nat) (ε : ℝ) (t j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint115.catalogGate115 n (Mint117.swinK117 n ε t)
    (Mint117.swinW117 n ε t) j

/-- DISCHARGED, NEW in this mint: the quotient gate has
`DegreeBound ≤ swinW117 n eps t`. -/
theorem tGate_degree118 (n : Nat) (ε : ℝ) (t j : Nat) :
    (tGate118 n ε t j).DegreeBound (Mint117.swinW117 n ε t) :=
  Mint115.catalogGate_degreeBound115

/-- DISCHARGED, NEW in this mint (the quotient slice): the
quotient gate reads `thrBit` on every window-good `x`
with `sampleWeight = t` — via Mint117's sampled-weight
window containment and the Mint115 catalog reading. -/
theorem tGate_slice118 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (tGate118 n ε t j).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨hcont, hwpos, _⟩ :=
    Mint117.sampledWindowContains117 n hn x ε hε0 hε4 r t ht h
  exact Mint115.catalogGate_windowReads115 hwpos x hcont

/-- DISCHARGED, NEW in this mint (the quotient correctness):
for every window-good `(x, r)`, the quotient gate at
`t = sampleWeight x σ_r` reads `thrBit` — the quotient
family captures the per-pair reading with the single
coordinate `t`. -/
theorem quotient_correct118 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (j : Nat)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (tGate118 n ε (Mint46.sampleWeight x (Mint111.σOfCanon n r)) j).eval
      (oneHotVec x) = Mint43.thrBit j x :=
  tGate_slice118 n hn x ε hε0 hε4 r
    (Mint46.sampleWeight x (Mint111.σOfCanon n r)) j rfl h

/-! ## The uniform-mixture no-go (DISCHARGED, new in this mint) -/

/-- DISCHARGED, NEW in this mint (the mixture witness card):
over the enlarged coin space `RrCanon n × (s+1)`, the set
of `(r, t)` certified by the quotient slice for a given
`x` (namely `t = sampleWeight x σ_r`) has card EXACTLY
`RrCanon n` — one `t` per `r`.  Proof: the filter is the
image of the injective map `r ↦ (r, ⟨sampleWeight, _⟩)`. -/
theorem tMixture_card118 (n : Nat) (_hn : 10 ≤ n)
    (x : Fin n → Bool) :
    ((Finset.univ.filter (fun p : Fin (Mint111.RrCanon n) ×
      Fin (Mint57.ceilDiv10 n + 1) =>
        p.2.val = Mint46.sampleWeight x (Mint111.σOfCanon n p.1))).card)
      = Mint111.RrCanon n := by
  set tOf : Fin (Mint111.RrCanon n) → Fin (Mint57.ceilDiv10 n + 1) :=
    fun r => ⟨Mint46.sampleWeight x (Mint111.σOfCanon n r),
      by have h := sampleWeight_le118 x (Mint111.σOfCanon n r); omega⟩
    with htOf
  have hkey : Finset.univ.filter (fun p : Fin (Mint111.RrCanon n) ×
        Fin (Mint57.ceilDiv10 n + 1) =>
          p.2.val = Mint46.sampleWeight x (Mint111.σOfCanon n p.1))
      = Finset.univ.image (fun r => (r, tOf r)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨p.1, Prod.ext rfl (Fin.ext hp.symm)⟩
    · rintro ⟨r, rfl⟩
      rfl
  rw [hkey, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.injEq ..).mp hab |>.1)]
  simp

/-- DISCHARGED, NEW in this mint (the naive mixture is
certified insufficient): the uniform mixture over
`(r, t)` has certified fraction `1/(s+1) ≤ 1/2`, while
the pointwise bar `1 − eps` exceeds `3/4` for
`eps < 1/4` — so the certified fraction of the naive
`t`-enlarged family does not meet the `1 − eps` bar.
The witness set cardinality is `tMixture_card118`; the
total coin count is `RrCanon n · (s+1)`. -/
theorem tMixture_insufficient118 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε4 : ε < 1 / 4) :
    (((Finset.univ.filter (fun p : Fin (Mint111.RrCanon n) ×
        Fin (Mint57.ceilDiv10 n + 1) =>
          p.2.val = Mint46.sampleWeight x (Mint111.σOfCanon n p.1))).card : ℝ) /
        ((Mint111.RrCanon n * (Mint57.ceilDiv10 n + 1) : Nat) : ℝ)) ≤ 1 / 2 ∧
      (1 : ℝ) / 2 < 1 - ε := by
  have hs : 0 < Mint57.ceilDiv10 n := Mint57.ceilDiv10_pos hn
  have hR : (0 : ℝ) < ((Mint111.RrCanon n : Nat) : ℝ) := by
    exact_mod_cast Mint111.RrCanon_pos hn
  have hcard := tMixture_card118 n hn x
  refine ⟨?_, by linarith⟩
  have hRne : ((Mint111.RrCanon n : Nat) : ℝ) ≠ 0 := ne_of_gt hR
  have hsne : ((Mint57.ceilDiv10 n + 1 : Nat) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Mint57.ceilDiv10 n + 1 ≠ 0)
  have hsR : (2 : ℝ) ≤ ((Mint57.ceilDiv10 n + 1 : Nat) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Mint57.ceilDiv10 n + 1)
  have hden : (0 : ℝ) < ((Mint111.RrCanon n : Nat) : ℝ) *
      ((Mint57.ceilDiv10 n + 1 : Nat) : ℝ) := mul_pos hR (by
    exact_mod_cast (by omega : 0 < Mint57.ceilDiv10 n + 1))
  rw [hcard, Nat.cast_mul, div_le_iff₀ hden]
  nlinarith

/-! ## Degree absorption into `Dfun89` (DISCHARGED, conditional) -/

/-- DISCHARGED, NEW in this mint (conditional quotient
absorption): under `WindowWidth118`, the quotient gate is
`Dfun89`-bounded — the sampled width bound is strict,
`(swinW : ℝ) < 2δn + 2 ≤ Dfun89`, so `swinW ≤ Dfun89` in
`Nat`.  Requires a window-good witness to access the
width bound (Mint117 `sampledWindowContains117`). -/
theorem tGate_absorbed118 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat) (hw : WindowWidth118)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (tGate118 n ε t j).DegreeBound (Mint89.Dfun89 n ε) := by
  obtain ⟨_, _, hwidth⟩ :=
    Mint117.sampledWindowContains117 n hn x ε hε0 hε4 r t ht h
  have hle : (Mint117.swinW117 n ε t : ℝ) ≤ (Mint89.Dfun89 n ε : ℝ) := by
    have hww := hw n ε hn hε0 hε4
    linarith
  have hleN : Mint117.swinW117 n ε t ≤ Mint89.Dfun89 n ε := by
    exact_mod_cast hle
  intro s hs
  exact le_trans (tGate_degree118 n ε t j s hs) hleN

/-- DISCHARGED (conditional sampled absorption, Mint117 by
application): under `WindowWidth118`, every window-good
pair admits a `Dfun89`-bounded gate (per pair). -/
theorem perPairAbsorbed118 (hw : WindowWidth118) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint117.perPairAbsorbed117 hw n hn x ε hε0 hε4 r h j

/-! ## The panel route (DISCHARGED reductions) -/

/-- DISCHARGED (reduction): the panel alias implies
`OneStep118` — Mint117's `ProductCoin117 → OneStep117`. -/
theorem onestep118_of_productCoin118 (h : ProductCoin118) :
    OneStep118 :=
  Mint117.onestep117_of_productCoin117 h

/-- DISCHARGED (reduction): the panel implies the recursive
construction. -/
theorem recursive118_of_productCoin118 (h : ProductCoin118) :
    Mint46.AW15_RecursiveConstruction :=
  Mint117.recursive117_of_productCoin117 h

/-- DISCHARGED (reduction): the panel implies Mint42
whole-cube assembly. -/
theorem assembly118_of_productCoin118 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin118) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint117.assembly117_of_productCoin117 hI3 h

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical118_of_uniform118 (h : UniformPointwise118) :
    Mint111.CanonicalComposed111 :=
  Mint117.canonical117_of_uniform117 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction118 (hstep : OneStep118) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint117.construction117 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive118 (hstep : OneStep118) :
    Mint46.AW15_RecursiveConstruction :=
  Mint117.recursive117 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_118 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep118) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint117.assemblyVia54_117 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive118_of_uniform118 (h : UniformPointwise118) :
    Mint46.AW15_RecursiveConstruction :=
  Mint117.recursive117_of_uniform117 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly118_of_uniform118 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise118) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint117.assembly117_of_uniform117 hI3 h

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint117 by application). -/
theorem uniformFamilyDegreeN118 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint117.uniformFamilyDegreeN117 n

/-- Verdict record for Mint118 (content-carrying): the
select- or refuted-carried, the t-quotient gate is
`t`-exact and `r`-free (`tGate_slice118`,
`quotient_correct118`) with finite range (`sampleWeight_le118`),
the naive uniform mixture over `(r, t)` is certified
insufficient (`tMixture_card118`, `tMixture_insufficient118`),
degree absorption holds under `WindowWidth118`
(`tGate_absorbed118`), the panel alias implies the one-step
field, and `UniformPointwise118` implies the whole Mint54
chain. -/
theorem mint118_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector118) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (σ : Fin (Mint57.ceilDiv10 n) → Fin n),
      Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 n) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (t j : Nat),
      Mint46.sampleWeight x (Mint111.σOfCanon n r) = t →
      Mint112.WindowGood112 n x (ε / 2) r →
      (tGate118 n ε t j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      Mint112.WindowGood112 n x (ε / 2) r →
      (tGate118 n ε (Mint46.sampleWeight x (Mint111.σOfCanon n r)) j).eval
        (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      ε < 1 / 4 →
      (((Finset.univ.filter (fun p : Fin (Mint111.RrCanon n) ×
          Fin (Mint57.ceilDiv10 n + 1) =>
            p.2.val = Mint46.sampleWeight x (Mint111.σOfCanon n p.1))).card : ℝ) /
          ((Mint111.RrCanon n * (Mint57.ceilDiv10 n + 1) : Nat) : ℝ)) ≤ 1 / 2) ∧
    (WindowWidth118 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (t j : Nat),
      Mint46.sampleWeight x (Mint111.σOfCanon n r) = t →
      Mint112.WindowGood112 n x (ε / 2) r →
      (tGate118 n ε t j).DegreeBound (Mint89.Dfun89 n ε)) ∧
    (UniformPointwise118 → OneStep118) ∧
    (ProductCoin118 → OneStep118) ∧
    (UniformPointwise118 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise118 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_perCoinSelector118,
    fun n _hn x σ => sampleWeight_le118 x σ,
    fun n _hn x ε h0 h4 r t j ht h => tGate_slice118 n _hn x ε h0 h4 r t j ht h,
    fun n _hn x ε h0 h4 r j h => quotient_correct118 n _hn x ε h0 h4 r j h,
    fun n _hn x ε h4 => (tMixture_insufficient118 n _hn x ε h4).1,
    fun hw n _hn x ε h0 h4 r t j ht h => tGate_absorbed118 n _hn x ε h0 h4 r t j hw ht h,
    fun h => onestep118_of_uniform118 h,
    fun h => onestep118_of_productCoin118 h,
    fun h => recursive118_of_uniform118 h,
    fun h => assembly118_of_uniform118 hI3 h⟩

#print axioms oneStep118_iff
#print axioms composedPointwise118_iff
#print axioms onestep118_of_composed118
#print axioms uniformPointwise118_iff
#print axioms composed118_of_uniform118
#print axioms onestep118_of_uniform118
#print axioms not_perCoinSelector118
#print axioms sampleWeight_le118
#print axioms tGate_degree118
#print axioms tGate_slice118
#print axioms quotient_correct118
#print axioms tMixture_card118
#print axioms tMixture_insufficient118
#print axioms tGate_absorbed118
#print axioms perPairAbsorbed118
#print axioms onestep118_of_productCoin118
#print axioms recursive118_of_productCoin118
#print axioms assembly118_of_productCoin118
#print axioms canonical118_of_uniform118
#print axioms construction118
#print axioms recursive118
#print axioms assemblyVia54_118
#print axioms recursive118_of_uniform118
#print axioms assembly118_of_uniform118
#print axioms uniformFamilyDegreeN118
#print axioms mint118_verdict

end Mint118

end FrontierB3bMint
