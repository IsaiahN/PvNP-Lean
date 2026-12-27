/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_119
  (`UniformPointwise118` attack: removing the sampled-weight
  dependence — the arbitrary-distribution no-go over the t-quotient,
  the last direct-AW15 analytic residue):

  Mint118 discharged the sampled-weight quotient: the quotient gate
  `tGate118 n eps t j` (Mint115's `catalogGate115` at Mint117's
  sampled-weight window) is a function of `(n, eps, t, j)` alone,
  degree `≤ swinW117`, reading `thrBit` on every window-good `x`
  with `sampleWeight = t`; and it certified the naive UNIFORM
  mixture insufficient (enlarged `(r,t)` witness card exactly
  `RrCanon n`, fraction `1/(s+1) ≤ 1/2 < 1 − eps`).  This mint
  attacks the removal of `t` (a single gate per `(r, j)`, i.e.
  `UniformPointwise118`) on the distribution route by strengthening
  the no-go to EVERY x-independent distribution over the t-quotient:
  whatever the reweighting, one of the two cube extremes is a
  window-good witness whose certified atom mass is `≤ 1/2`, so no
  x-independent distribution over the quotient gates certifies a
  `1 − eps` pointwise reading.  It discharges:

  * THE t-QUOTIENT WIRING (DISCHARGED, by application): the
    quotient gate of `(n, eps, t, j)` alone (`tGate_slice119`),
    finite range `t ≤ s` (`sampleWeight_le119`), and quotient
    correctness at `t = sampleWeight x σ_r`
    (`quotient_correct119`).

  * THE ARBITRARY-DISTRIBUTION NO-GO (DISCHARGED, new in this
    mint): for every probability mass `μ` on `Fin (s+1)` —
    uniform or not — there is a window-good extreme witness
    `x` (all-false or all-true, both window-good on every coin)
    whose certified t-atom `μ⟨sampleWeight x σ_r, _⟩` is
    `≤ 1/2 < 1 − eps` (`tDistribution_noGo119`, built from the
    general atom bound `minProb_le119` and the two-extreme-atom
    bound `twoAtom_min119`).  Mint118's `tMixture_*118` killed
    only the symmetric (uniform) member of this class; the
    distribution route over the quotient family is certified
    insufficient in full generality, not merely for the uniform
    member.  Uniformity, if it holds, must come from gates
    outside the quotient family (the panel route).

  * THE UNRESTRICTED-ENGINE READING (DISCHARGED, new in this
    mint): the sampled window of every quotient slice is read
    by Mint88's unrestricted engine (`interpUnrestricted88`) at
    degree `< swinW117` (`sampledWindow_engine119`) — an
    alternative witness to the slice reading, with no `k + r ≤ n`
    hypothesis.

  * DEGREE ABSORPTION (DISCHARGED, conditional): under
    `WindowWidth119` the quotient degree fits `Dfun89`
    (`tGate_absorbed119`), by Mint118 application.

  * THE MINIMAL REMAINDER (NAMED, not discharged):
    `UniformPointwise119` (definitionally
    `Mint118.UniformPointwise118`) — one gate per `(r, j)` at
    degree `≤ Dfun89` reading pointwise on window-good coins.
    Its chain into `OneStep119` and the Mint54 assembly is
    discharged; the panel alias `ProductCoin119` remains the
    selector-free alternative.

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise119` (plus numeric `WindowWidth119` and
  panel alias `ProductCoin119`).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint118

namespace FrontierB3bMint

open Filter Classical

namespace Mint119

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint118's `OneStep118`. -/
def OneStep119 : Prop :=
  Mint118.OneStep118

/-- DISCHARGED: `OneStep119` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep119_iff :
    OneStep119 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint118.oneStep118_iff

/-- NAMED SUB-FIELD `ComposedPointwise119` (NOT discharged):
Mint118's `ComposedPointwise118`. Retained as the original
alias field. -/
def ComposedPointwise119 : Prop :=
  Mint118.ComposedPointwise118

/-- DISCHARGED: `ComposedPointwise119` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise119_iff :
    ComposedPointwise119 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint118.composedPointwise118_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep119`. -/
theorem onestep119_of_composed119 (h : ComposedPointwise119) :
    OneStep119 :=
  Mint118.onestep118_of_composed118 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise119` (NOT
discharged): Mint118's `UniformPointwise118` =
`Mint117.UniformPointwise117` = `Mint112.PointwiseOnWindow112`.
The no-go below kills the distribution route over the t-quotient;
this field is the single remaining uniformity step. -/
def UniformPointwise119 : Prop :=
  Mint118.UniformPointwise118

/-- DISCHARGED: `UniformPointwise119` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise119_iff :
    UniformPointwise119 ↔ Mint112.PointwiseOnWindow112 :=
  Mint118.uniformPointwise118_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise119`. -/
theorem composed119_of_uniform119 (h : UniformPointwise119) :
    ComposedPointwise119 :=
  Mint118.composed118_of_uniform118 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep119`. -/
theorem onestep119_of_uniform119 (h : UniformPointwise119) :
    OneStep119 :=
  Mint118.onestep118_of_uniform118 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth119` (NOT discharged):
Mint118's `WindowWidth118`. -/
def WindowWidth119 : Prop :=
  Mint118.WindowWidth118

/-- NAMED PANEL ALIAS `ProductCoin119` (NOT discharged): the
selector-free route's sufficient condition — Mint118's
`ProductCoin118` = `Mint75.ProductCoin75 Dfun89`. -/
def ProductCoin119 : Prop :=
  Mint118.ProductCoin118

/-- THE ATTEMPTED FIELD `PerCoinSelector119` (REFUTED by
Mint116, carried here): Mint118's `PerCoinSelector118`. -/
def PerCoinSelector119 : Prop :=
  Mint118.PerCoinSelector118

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector119 : ¬ PerCoinSelector119 :=
  Mint118.not_perCoinSelector118

/-! ## The t-quotient wiring (DISCHARGED, by application) -/

/-- DISCHARGED (the sampled weight lies in `{0,…,s}` —
Mint118 by application). -/
theorem sampleWeight_le119 {n : Nat} (x : Fin n → Bool)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) :
    Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 n :=
  Mint118.sampleWeight_le118 x σ

/-- DISCHARGED, NEW in this mint (carried): the Mint118
t-quotient gate, of `(n, eps, t, j)` alone. -/
noncomputable def tGate119 (n : Nat) (ε : ℝ) (t j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Mint118.tGate118 n ε t j

/-- DISCHARGED (carried): the quotient gate has
`DegreeBound ≤ swinW117 n eps t`. -/
theorem tGate_degree119 (n : Nat) (ε : ℝ) (t j : Nat) :
    (tGate119 n ε t j).DegreeBound (Mint117.swinW117 n ε t) :=
  Mint118.tGate_degree118 n ε t j

/-- DISCHARGED, NEW in this mint (carried): the quotient slice
reads `thrBit` on every window-good `x` with
`sampleWeight = t`. -/
theorem tGate_slice119 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (tGate119 n ε t j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint118.tGate_slice118 n hn x ε hε0 hε4 r t j ht h

/-- DISCHARGED, NEW in this mint (carried): quotient
correctness at `t = sampleWeight x σ_r`. -/
theorem quotient_correct119 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (j : Nat)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (tGate119 n ε (Mint46.sampleWeight x (Mint111.σOfCanon n r)) j).eval
      (oneHotVec x) = Mint43.thrBit j x :=
  Mint118.quotient_correct118 n hn x ε hε0 hε4 r j h

/-! ## The unrestricted-engine reading (DISCHARGED, new) -/

/-- DISCHARGED, NEW in this mint: the sampled window of a
quotient slice is read by Mint88's unrestricted engine at
degree `< swinW117` — an alternative witness to the slice
reading (`tGate_slice119`) with no `k + r ≤ n` hypothesis.
Proof: Mint117's sampled-window containment gives
`WindowContains78` at positive width, and
`Mint88.interpUnrestricted88` interpolates `thrBit` on it. -/
theorem sampledWindow_engine119 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      (∀ s ∈ G.mons, s.card < Mint117.swinW117 n ε t) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨hcont, hwpos, _⟩ :=
    Mint117.sampledWindowContains117 n hn x ε hε0 hε4 r t ht h
  obtain ⟨i, hi⟩ := hcont
  obtain ⟨G, hdeg, hval⟩ :=
    Mint88.interpUnrestricted88 (n := n) (r := Mint117.swinW117 n ε t)
      (k := Mint117.swinK117 n ε t) hwpos (fun _ => Mint43.thrBit j x)
  exact ⟨G, hdeg, hval x i hi⟩

/-! ## Probability masses on the quotient (DISCHARGED, new) -/

/-- A probability mass on the t-quotient `{0,…,s}`: atoms
nonnegative, total `1`.  (Definitionally the x-independent
distribution over the quotient gates; the uniform member is
`fun _ => 1/(s+1)`.) -/
def ProbMass119 (s : Nat) (μ : Fin (s + 1) → ℝ) : Prop :=
  (∀ t, 0 ≤ μ t) ∧ (∑ t, μ t) = 1

/-- DISCHARGED, NEW in this mint (the general atom bound):
every probability mass on the t-quotient has an atom of mass
`≤ 1/(s+1)` — so the uniform member of Mint118's no-go is the
minimax-optimal member, and no reweighting beats it in the
minimum.  Proof: if every atom exceeded `1/(s+1)`, the total
would exceed `(s+1) · 1/(s+1) = 1`. -/
theorem minProb_le119 (s : Nat) (μ : Fin (s + 1) → ℝ)
    (hμ : ProbMass119 s μ) :
    ∃ t, μ t ≤ 1 / ((s + 1 : Nat) : ℝ) := by
  by_contra h
  push Not at h
  have hpos : (0 : ℝ) < ((s + 1 : Nat) : ℝ) := by
    exact_mod_cast (by omega : 0 < s + 1)
  have hsum : (∑ _t : Fin (s + 1), (1 / ((s + 1 : Nat) : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (ne_of_gt hpos)]
  have hlt : (∑ _t : Fin (s + 1), (1 / ((s + 1 : Nat) : ℝ))) < ∑ t, μ t :=
    Finset.sum_lt_sum (fun i _ => (h i).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, h ⟨0, by omega⟩⟩
  rw [hsum, hμ.2] at hlt
  exact lt_irrefl _ hlt

/-- DISCHARGED, NEW in this mint (the two-extreme-atom bound):
every probability mass on `{0,…,s}`, `s ≥ 1`, has an atom of
mass `≤ 1/2` at one of the extreme atoms `0` or `s` — the two
atoms realizable as sampled weights of window-good cube
extremes (Mint116).  Proof: the mass of the pair `{0, s}` is
`μ 0 + μ s ≤ μ`-total `= 1`, so the two cannot both exceed
`1/2`. -/
theorem twoAtom_min119 (s : Nat) (hs : 0 < s)
    (μ : Fin (s + 1) → ℝ) (hμ : ProbMass119 s μ) :
    ∃ a : Fin (s + 1), (a.val = 0 ∨ a.val = s) ∧ μ a ≤ 1 / 2 := by
  by_contra h
  push Not at h
  set a0 : Fin (s + 1) := ⟨0, by omega⟩ with ha0
  set as : Fin (s + 1) := ⟨s, by omega⟩ with has
  have ha0v : a0.val = 0 := by rw [ha0]
  have hasv : as.val = s := by rw [has]
  have hne : a0 ≠ as := by
    intro hbad
    have := congrArg Fin.val hbad
    rw [ha0v, hasv] at this
    omega
  have hsub : μ a0 + μ as ≤ 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (s := {a0, as}) (t := Finset.univ) (Finset.subset_univ _)
      (fun i _ _ => hμ.1 i)
    rw [Finset.sum_pair hne, hμ.2] at hle
    exact hle
  have hgt0 : (1 : ℝ) / 2 < μ a0 := h a0 (Or.inl ha0v)
  have hgts : (1 : ℝ) / 2 < μ as := h as (Or.inr hasv)
  linarith

/-- DISCHARGED, NEW in this mint (the arbitrary-distribution
no-go over the t-quotient): for every `x`-independent
probability mass `μ` on the quotient `{0,…,s}`, there is a
window-good cube extreme `x` (all-false or all-true) and a
coin `r` whose certified quotient atom `μ t` — `t` the
sampled weight of `x` under `σ_r` — is `≤ 1/2 < 1 − eps`;
hence the certified pointwise fraction of ANY distribution
over the quotient gates is `≤ 1/2` at some window-good pair,
and no such distribution certifies the `1 − eps` bar at
`eps < 1/4`.  Proof: `twoAtom_min119` gives a small extreme
atom; the extreme realising it is window-good (Mint116) and
has the corresponding sampled weight (`0` or `s`) on every
coin. -/
theorem tDistribution_noGo119 (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ)
    (hμ : ProbMass119 (Mint57.ceilDiv10 n) μ) :
    ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r ∧
      ∃ t : Fin (Mint57.ceilDiv10 n + 1),
        t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
        μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε := by
  have hs : 0 < Mint57.ceilDiv10 n := Mint57.ceilDiv10_pos hn
  obtain ⟨a, hval, hale⟩ := twoAtom_min119 (Mint57.ceilDiv10 n) hs μ hμ
  set r0 : Fin (Mint111.RrCanon n) := ⟨0, Mint111.RrCanon_pos hn⟩ with hr0
  cases hval with
  | inl hval0 =>
    refine ⟨(fun _ => false), r0,
      Mint116.windowGood_false116 n hn ε hε0 hε4 r0, a, ?_, hale, by linarith⟩
    rw [hval0, Mint116.sampleWeight_false116]
  | inr hvals =>
    refine ⟨(fun _ => true), r0,
      Mint116.windowGood_true116 n hn ε hε0 hε4 r0, a, ?_, hale, by linarith⟩
    rw [hvals, Mint116.sampleWeight_true116]

/-! ## Degree absorption into `Dfun89` (DISCHARGED, conditional) -/

/-- DISCHARGED, NEW in this mint (conditional quotient
absorption, Mint118 by application): under `WindowWidth119`,
the quotient gate is `Dfun89`-bounded. -/
theorem tGate_absorbed119 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (t j : Nat) (hw : WindowWidth119)
    (ht : Mint46.sampleWeight x (Mint111.σOfCanon n r) = t)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (tGate119 n ε t j).DegreeBound (Mint89.Dfun89 n ε) :=
  Mint118.tGate_absorbed118 n hn x ε hε0 hε4 r t j hw ht h

/-- DISCHARGED (conditional sampled absorption, Mint118 by
application): under `WindowWidth119`, every window-good
pair admits a `Dfun89`-bounded gate (per pair). -/
theorem perPairAbsorbed119 (hw : WindowWidth119) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint118.perPairAbsorbed118 hw n hn x ε hε0 hε4 r h j

/-! ## The panel route (DISCHARGED reductions) -/

/-- DISCHARGED (reduction): the panel alias implies
`OneStep119` — Mint118's `ProductCoin118 → OneStep118`. -/
theorem onestep119_of_productCoin119 (h : ProductCoin119) :
    OneStep119 :=
  Mint118.onestep118_of_productCoin118 h

/-- DISCHARGED (reduction): the panel implies the recursive
construction. -/
theorem recursive119_of_productCoin119 (h : ProductCoin119) :
    Mint46.AW15_RecursiveConstruction :=
  Mint118.recursive118_of_productCoin118 h

/-- DISCHARGED (reduction): the panel implies Mint42
whole-cube assembly. -/
theorem assembly119_of_productCoin119 {I3 : ℝ} (hI3 : 0 < I3)
    (h : ProductCoin119) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint118.assembly118_of_productCoin118 hI3 h

/-! ## The composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical119_of_uniform119 (h : UniformPointwise119) :
    Mint111.CanonicalComposed111 :=
  Mint118.canonical118_of_uniform118 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction119 (hstep : OneStep119) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint118.construction118 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive119 (hstep : OneStep119) :
    Mint46.AW15_RecursiveConstruction :=
  Mint118.recursive118 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_119 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep119) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint118.assemblyVia54_118 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive119_of_uniform119 (h : UniformPointwise119) :
    Mint46.AW15_RecursiveConstruction :=
  Mint118.recursive118_of_uniform118 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly119_of_uniform119 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise119) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint118.assembly118_of_uniform118 hI3 h

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint118 by application). -/
theorem uniformFamilyDegreeN119 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint118.uniformFamilyDegreeN118 n

/-- Verdict record for Mint119 (content-carrying): the
selector refutation is carried (`PerCoinSelector119` is
false), the t-quotient gate is `t`-exact and `r`-free
(`tGate_slice119`, `quotient_correct119`) with finite range
(`sampleWeight_le119`) and an unrestricted-engine witness
(`sampledWindow_engine119`), EVERY x-independent distribution
over the quotient has a certified atom `≤ 1/2 < 1 − eps` at
some window-good extreme (`minProb_le119`,
`twoAtom_min119`, `tDistribution_noGo119`) — generalizing
Mint118's uniform-only no-go — degree absorption holds under
`WindowWidth119` (`tGate_absorbed119`), the panel alias
implies the one-step field, and `UniformPointwise119`
implies the whole Mint54 chain. -/
theorem mint119_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ PerCoinSelector119) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool)
      (σ : Fin (Mint57.ceilDiv10 n) → Fin n),
      Mint46.sampleWeight x σ ≤ Mint57.ceilDiv10 n) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (t j : Nat),
      Mint46.sampleWeight x (Mint111.σOfCanon n r) = t →
      Mint112.WindowGood112 n x (ε / 2) r →
      (tGate119 n ε t j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (j : Nat),
      Mint112.WindowGood112 n x (ε / 2) r →
      (tGate119 n ε (Mint46.sampleWeight x (Mint111.σOfCanon n r)) j).eval
        (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (s : Nat) (μ : Fin (s + 1) → ℝ),
      ProbMass119 s μ → ∃ t, μ t ≤ 1 / ((s + 1 : Nat) : ℝ)) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (μ : Fin (Mint57.ceilDiv10 n + 1) → ℝ),
      ProbMass119 (Mint57.ceilDiv10 n) μ →
      ∃ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
        Mint112.WindowGood112 n x (ε / 2) r ∧
        ∃ t : Fin (Mint57.ceilDiv10 n + 1),
          t.val = Mint46.sampleWeight x (Mint111.σOfCanon n r) ∧
          μ t ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 - ε) ∧
    (WindowWidth119 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)) (t j : Nat),
      Mint46.sampleWeight x (Mint111.σOfCanon n r) = t →
      Mint112.WindowGood112 n x (ε / 2) r →
      (tGate119 n ε t j).DegreeBound (Mint89.Dfun89 n ε)) ∧
    (UniformPointwise119 → OneStep119) ∧
    (ProductCoin119 → OneStep119) ∧
    (UniformPointwise119 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise119 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_perCoinSelector119,
    fun n _hn x σ => sampleWeight_le119 x σ,
    fun n _hn x ε h0 h4 r t j ht h => tGate_slice119 n _hn x ε h0 h4 r t j ht h,
    fun n _hn x ε h0 h4 r j h => quotient_correct119 n _hn x ε h0 h4 r j h,
    fun s μ hμ => minProb_le119 s μ hμ,
    fun n _hn ε h0 h4 μ hμ => tDistribution_noGo119 n _hn ε h0 h4 μ hμ,
    fun hw n _hn x ε h0 h4 r t j ht h => tGate_absorbed119 n _hn x ε h0 h4 r t j hw ht h,
    fun h => onestep119_of_uniform119 h,
    fun h => onestep119_of_productCoin119 h,
    fun h => recursive119_of_uniform119 h,
    fun h => assembly119_of_uniform119 hI3 h⟩

#print axioms oneStep119_iff
#print axioms composedPointwise119_iff
#print axioms onestep119_of_composed119
#print axioms uniformPointwise119_iff
#print axioms composed119_of_uniform119
#print axioms onestep119_of_uniform119
#print axioms not_perCoinSelector119
#print axioms sampleWeight_le119
#print axioms tGate_degree119
#print axioms tGate_slice119
#print axioms quotient_correct119
#print axioms sampledWindow_engine119
#print axioms minProb_le119
#print axioms twoAtom_min119
#print axioms tDistribution_noGo119
#print axioms tGate_absorbed119
#print axioms perPairAbsorbed119
#print axioms onestep119_of_productCoin119
#print axioms recursive119_of_productCoin119
#print axioms assembly119_of_productCoin119
#print axioms canonical119_of_uniform119
#print axioms construction119
#print axioms recursive119
#print axioms assemblyVia54_119
#print axioms recursive119_of_uniform119
#print axioms assembly119_of_uniform119
#print axioms uniformFamilyDegreeN119
#print axioms mint119_verdict

end Mint119

end FrontierB3bMint
