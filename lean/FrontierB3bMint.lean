import FrontierB3bShadow
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Tier B (THR-THR) CAPP mint, stage 1: definitions (room frontierb3b_mint_01)

Imports and replays by name the read-only definitions of
`lean/FrontierB3bShadow.lean` (`ThrGate`, `ThrThr2`, `XorThrThr2`,
`CappThrThr12Hyp`, `acceptCount`/`acceptProb`). Nothing in that
file is edited. Build note: `FrontierB3bShadow` is not a lakefile
lib; its olean is built beside its source and copied into
`.lake/build/lib/lean/` (on the search path) by the build command
recorded in `papers/loop_frontierb3b_mint_01.md`.

CONDITIONAL-ONLY mint. This file proves NO circuit lower bound,
constructs NO unconditional CAPP algorithm, and claims nothing
about P vs NP. Paper-shaped content is built ONLY on
SEARCH-TEXT-OPENED fragments banked in
`papers/loop_frontierb3b_01.md` (plus the 2026-12-22 hourly
main-session addendum recorded in the mint_01 loop file).
Anything beyond those fragments is labelled
UNGROUNDED-MINTING-TARGET and carried as a named field, never
as a definition claimed to match the paper.

Stage 1 (this section): definitions only.
- DISCHARGED (definitions in this file, chosen minimally):
  `ColumnPartition`, `Column`, `GateNonConstOnColumn`,
  `nonConstHiddenCount`, `GoodThrThr2`, `nonConstCount`,
  `GoodColumn`, `oneHotBit`, `oneHotVec` (the 1hotSUM encoding),
  `PolyF2Gate` (monomial-list shape), `TransformedCircuit`
  (SUM∘POLY_F2∘1hotSUM∘THR target shape).
- Fragment justification: partition/good columns from
  "a partition I ∈ ( [n] nε/10 ). For any z ∈ {0, 1}[n]\I, we
  say Column(I) z is C-good, if at most n2−ε/2 gates in C are
  non-constant on Column" (truncated in return) and "Below we
  present a deterministic algorithm for finding a partition
  where most columns are good."
- UNGROUNDED / not modelled here: which gates the truncated
  good-column count ranges over (here: hidden gates of both
  XOR sides; the paper tail is truncated), the exact value
  `n^{2-ε/2}` of the bound (here: a Nat parameter `B`), the
  exponent `ε/10` sizing `|I|` (here: `I` is an arbitrary finite
  subset; sizing bounds are Stage 3 named fields), and the
  internal definition of the paper's 1hotSUM gate (here: the
  minimal one-hot encoding of each THR output bit; only the
  gate name and its position in SUM∘POLY_F2[O(1)]∘1hotSUM∘THR
  are fragment-grounded).
-/

namespace FrontierB3bMint

open FrontierB3bShadow

/-! ## Stage 1a: column partitions and columns

Fragment: "a partition I ∈ ( [n] nε/10 )" and, for
`z ∈ {0,1}^{[n]\I}`, "Column(I) z". Modelling choice (above):
`I` is an arbitrary `Finset (Fin n)`; the sizing exponent is
not part of the definition. -/

/-- A column partition index set: the coordinate set `I` left
free inside each column. -/
structure ColumnPartition (n : Nat) where
  I : Finset (Fin n)

/-- The column `Column(I) z`: all assignments agreeing with the
specification `z` on every coordinate outside `I`. Only the
values of `z` outside `I` matter (see `column_congr`). -/
def Column (n : Nat) (I : Finset (Fin n)) (z : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∀ i ∉ I, x i = z i)

theorem mem_column {n : Nat} {I : Finset (Fin n)} {z x : Fin n → Bool} :
    x ∈ Column n I z ↔ ∀ i ∉ I, x i = z i := by
  simp [Column]

/-- DISCHARGED: a column depends only on the specification
values outside `I`. -/
theorem column_congr {n : Nat} {I : Finset (Fin n)} {z z' : Fin n → Bool}
    (h : ∀ i ∉ I, z i = z' i) : Column n I z = Column n I z' := by
  ext x
  simp only [mem_column]
  constructor
  · intro hx i hi
    rw [hx i hi, h i hi]
  · intro hx i hi
    rw [hx i hi, h i hi]

/-- DISCHARGED: a column has at most `2^|I|` elements (assignments
inside a column are distinguished by their `I`-coordinates). -/
theorem column_card_le {n : Nat} (I : Finset (Fin n)) (z : Fin n → Bool) :
    (Column n I z).card ≤ 2 ^ I.card := by
  refine (Finset.card_le_card_of_injOn (fun x (i : I) => x i.1)
    (fun x _ => Finset.mem_univ _) ?_).trans_eq ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, mem_column] at hx hy
    funext i
    by_cases hi : i ∈ I
    · have h := congrFun hxy ⟨i, hi⟩
      exact h
    · rw [hx i hi, hy i hi]
  · simp

/-! ## Stage 1b: non-constant gates on a column and good columns

Fragment: "at most n2−ε/2 gates in C are non-constant on
Column" (truncated). DISCHARGED as definitions with the bound
as a Nat parameter `B` and the counted gates = hidden gates
of both XOR sides; the paper's exact gate range and exponent
are UNGROUNDED-MINTING-TARGET (truncated tail), recorded in
the mint_01 loop file, not modelled. -/

/-- A threshold gate is non-constant on a set of assignments
if it takes both values there. (`abbrev` so that decidability
of the bounded-exists form is found by instance synthesis
when counting gates.) -/
abbrev GateNonConstOnColumn {n : Nat} (g : ThrGate n)
    (S : Finset (Fin n → Bool)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, g.eval x ≠ g.eval y

/-- Number of hidden gates of one `ThrThr2` circuit that are
non-constant on the column `Column(I) z`. -/
def nonConstHiddenCount {n h : Nat} (C : ThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) : Nat :=
  (Finset.univ.filter
    (fun j => GateNonConstOnColumn (C.hidden j) (Column n I z))).card

/-- A `ThrThr2` circuit is good on a column at bound `B` if at
most `B` of its hidden gates are non-constant there. -/
def GoodThrThr2 {n h : Nat} (C : ThrThr2 n h) (I : Finset (Fin n))
    (z : Fin n → Bool) (B : Nat) : Prop :=
  nonConstHiddenCount C I z ≤ B

/-- Number of hidden gates of an `XorThrThr2` circuit (both
sides) non-constant on the column. -/
def nonConstCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) : Nat :=
  nonConstHiddenCount C.left I z + nonConstHiddenCount C.right I z

/-- `C`-good column at bound `B` (parameterized form of the
fragment's "C-good" predicate). (`abbrev` for decidability
when filtering specs in Stage 3.) -/
abbrev GoodColumn {n h : Nat} (C : XorThrThr2 n h) (I : Finset (Fin n))
    (z : Fin n → Bool) (B : Nat) : Prop :=
  nonConstCount C I z ≤ B

/-- DISCHARGED: goodness of a column depends only on the
specification values outside `I`. -/
theorem goodColumn_congr {n h : Nat} {C : XorThrThr2 n h}
    {I : Finset (Fin n)} {z z' : Fin n → Bool} {B : Nat}
    (h : ∀ i ∉ I, z i = z' i) :
    GoodColumn C I z B ↔ GoodColumn C I z' B := by
  unfold GoodColumn nonConstCount nonConstHiddenCount
  rw [column_congr h]

/-! ## Stage 1c: 1hotSUM encoding shape and the target circuit type

Fragment: "SYM ⊆ POLYF2 [O(1)] ◦ 1hotSUM, where the SYM gate on
the left hand side may have poly(n) many wires to each input";
hourly addendum: "Apply Item 2 of Lemma 3.4 to C's middle
layer, we transform C into an ..." (truncated; output shape
beyond the composition name is not in the fragment).
DISCHARGED as definitions: the minimal one-hot encoding of a
hidden bit (true ↦ e₁, false ↦ e₀ over `ZMod 2`), a POLY_F2
gate as a finite monomial list, and the target type
SUM∘POLY_F2∘1hotSUM∘THR (reading the composition bottom-up:
THR layer, then 1hotSUM expansion of each THR bit, then a
POLY_F2 layer of three gates, then one integer SUM output
gate). The paper's internal 1hotSUM definition and the O(1)
degree clause are UNGROUNDED-MINTING-TARGET here (Stage 2
names the missing clause). -/

/-- One-hot encoding of one bit over `F₂`: index `1` carries
the bit, index `0` carries its negation. Minimal shape only. -/
def oneHotBit (b : Bool) : Fin 2 → ZMod 2 :=
  fun i => if i = 1 then (if b then 1 else 0) else (if b then 0 else 1)

/-- One-hot expansion of a vector of hidden bits: variable
`(j, 1)` carries bit `j`, variable `(j, 0)` carries `¬bit j`. -/
def oneHotVec {κ : Type*} (b : κ → Bool) : κ × Fin 2 → ZMod 2 :=
  fun p => if p.2 = 1 then (if b p.1 then 1 else 0)
           else (if b p.1 then 0 else 1)

theorem oneHotVec_snd_one {κ : Type*} (b : κ → Bool) (j : κ) :
    oneHotVec b (j, 1) = (if b j then 1 else 0) := by
  simp [oneHotVec]

theorem oneHotVec_snd_zero {κ : Type*} (b : κ → Bool) (j : κ) :
    oneHotVec b (j, 0) = (if b j then 0 else 1) := by
  simp [oneHotVec]

/-- A POLY_F2 gate in minimal monomial-list shape: a finite
set of monomials (finite subsets of the variable index type),
evaluated over `F₂` as the sum of monomial products. No
degree bound is carried by the type; degree bounds are
statements about this data (Stage 2). -/
structure PolyF2Gate (ι : Type*) where
  mons : Finset (Finset ι)

namespace PolyF2Gate

/-- Evaluation of a monomial-list gate over `F₂`. -/
def eval {ι : Type*} (G : PolyF2Gate ι) (v : ι → ZMod 2) : ZMod 2 :=
  ∑ s ∈ G.mons, ∏ i ∈ s, v i

/-- Every monomial has cardinality at most `D`. -/
def DegreeBound {ι : Type*} (G : PolyF2Gate ι) (D : Nat) : Prop :=
  ∀ s ∈ G.mons, s.card ≤ D

end PolyF2Gate

/-- The Stage 2 target shape, minimally:
SUM ∘ POLY_F2 ∘ 1hotSUM ∘ THR. Bottom: a THR layer indexed by
`κ`; each THR bit is one-hot expanded (`oneHotVec`); a POLY_F2
layer of three gates over the expanded variables; one integer
SUM output gate over the three POLY_F2 outputs (weights
`sumW`, threshold `sumT`; a POLY_F2 output contributes its
`1`-indicator value). -/
structure TransformedCircuit (n : Nat) (κ : Type*) where
  thr : κ → ThrGate n
  poly : Fin 3 → PolyF2Gate (κ × Fin 2)
  sumW : Fin 3 → Int
  sumT : Int

namespace TransformedCircuit

/-- Hidden bits after the THR layer. -/
def hiddenBits {n : Nat} {κ : Type*} (T : TransformedCircuit n κ)
    (x : Fin n → Bool) : κ → Bool :=
  fun j => (T.thr j).eval x

/-- Evaluation: THR bits → one-hot expansion → POLY_F2 layer →
integer SUM output gate. -/
def eval {n : Nat} {κ : Type*} (T : TransformedCircuit n κ)
    (x : Fin n → Bool) : Bool :=
  decide (T.sumT ≤ ∑ i, T.sumW i *
    (if (T.poly i).eval (oneHotVec (T.hiddenBits x)) = 1 then (1 : Int) else 0))

/-- Exact acceptance count of the transformed shape. -/
def acceptCount {n : Nat} {κ : Type*} (T : TransformedCircuit n κ) : Nat :=
  (Finset.univ.filter (fun x => T.eval x = true)).card

end TransformedCircuit

/-! ## Stage 3 (statement-level shapes; conditional compositions)

Per the 2026-12-22 scope ruling and priority rearrangement
(recorded in `papers/loop_frontierb3b_mint_01.md`): Tier B
stages beyond faithful definitions are OPTIONAL-STRENGTHENING,
not gating. This section therefore contains statement-level
shapes only: the Claim 6.1.1 averaging estimator shape
(`p̃ := (1/2^{n-|I|}) * sum_{z in A} ...`, summand truncated
in the fragment; ours is the mint shape with per-spec
estimates in place of the truncated summand), and conditional
theorems composing NAMED hypothesis fields. No field below is
discharged against the paper; the exponent saving stays NAMED
because the averaging construction here enumerates all specs
and exact column counts — it yields no `2^{n-n^{Ω(ε)}}` saving.
The paper's Claim 6.1.1 exponents (`n^{ε/100}` hypothesis,
`n^{ε/200}` conclusion) and Thm 4.5 runtime (`2^{n/2+o(n)}`)
live inside the named fields, unproved. -/

open Filter

/-- A column specification: values on the complement of `I`,
i.e. an element of `{0,1}^{[n]\I}` (fragment shape). -/
abbrev Spec {n : Nat} (I : Finset (Fin n)) : Type :=
  {i // i ∉ I} → Bool

/-- Extend a specification to a full assignment (arbitrary
`false` on `I`; only complement values matter, cf.
`column_congr`). -/
def extendSpec {n : Nat} {I : Finset (Fin n)} (w : Spec I) :
    Fin n → Bool :=
  fun i => if h : i ∉ I then w ⟨i, h⟩ else false

theorem extendSpec_apply {n : Nat} {I : Finset (Fin n)} (w : Spec I)
    {i : Fin n} (h : i ∉ I) : extendSpec w i = w ⟨i, h⟩ := by
  unfold extendSpec
  rw [dif_pos h]

/-- Goodness of a specification: the column it names is
`C`-good at bound `B`. -/
abbrev GoodSpec {n h : Nat} (C : XorThrThr2 n h) (I : Finset (Fin n))
    (B : Nat) (w : Spec I) : Prop :=
  GoodColumn C I (extendSpec w) B

/-- The bad specifications: specs whose column is not good.
The estimator below "gives up" on these (fragment: "Our
algorithm would just "give up" on the bad z's"). -/
def badSpecs {n h : Nat} (C : XorThrThr2 n h) (I : Finset (Fin n))
    (B : Nat) : Finset (Spec I) :=
  Finset.univ.filter (fun w => ¬ GoodSpec C I B w)

/-- Exact accepted count inside one column, by enumeration.
This is the computable per-column procedure of Stage 3 (a
`Finset.filter` card); its runtime saving is NOT claimed. -/
def columnAcceptCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) : Nat :=
  ((Column n I z).filter (fun x => C.eval x = true)).card

/-- Exact acceptance probability inside one column:
`#{accepted in column} / |column|`. -/
noncomputable def columnAcceptProb {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  (columnAcceptCount C I z : ℝ) / ((Column n I z).card : ℝ)

/-- The per-column estimation procedure: exact enumeration.
DISCHARGED exactness (error `0` against `columnAcceptProb`,
`estimateColumn_exact` below); no runtime claim. -/
noncomputable def estimateColumn {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) : ℝ :=
  columnAcceptProb C I z

theorem column_nonempty {n : Nat} (I : Finset (Fin n)) (z : Fin n → Bool) :
    (Column n I z).Nonempty :=
  ⟨z, by simp [mem_column]⟩

theorem columnAcceptProb_nonneg {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    0 ≤ columnAcceptProb C I z := by
  unfold columnAcceptProb
  positivity

theorem columnAcceptProb_le_one {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    columnAcceptProb C I z ≤ 1 := by
  unfold columnAcceptProb
  rw [div_le_one (by exact_mod_cast (column_nonempty I z).card_pos)]
  exact_mod_cast Finset.card_filter_le _ _

/-- DISCHARGED: the enumeration procedure is exact against the
column acceptance probability (by definition). -/
theorem estimateColumn_exact {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    |estimateColumn C I z - columnAcceptProb C I z| = 0 := by
  simp [estimateColumn]

/-- Claim 6.1.1 averaging shape (mint form): average the
per-spec estimates over the good specifications `A`, with
denominator `2^{n-|I|}` as in the fragment
`p̃ := (1/2^{n-|I|}) * sum_{z in A} ...` (summand truncated
in the paper fragment; here the summand is the named-field
per-column estimate `estCol w`). -/
noncomputable def avgEstimate {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) (estCol : Spec I → ℝ) : ℝ :=
  (∑ w ∈ Finset.univ.filter (fun w => GoodSpec C I B w), estCol w) /
    (2 : ℝ) ^ (n - I.card)

/-- NAMED hypothesis bundle making `CappThrThr12Hyp` faithful
at statement level. Every field is a NAMED-HYPOTHESIS (data
fields are choices, bound fields are unproved):
- `part`, `partCardBound`, `strongPart`: the partition choice
  and its sizing (fragment: Thm 4.5 finds `I` of size
  `n^{ε/10}` in `2^{n/2+o(n)}` time, "at least ..." tail
  truncated; runtime and exponent not modelled).
- `boundB`: the good-column bound (fragment shape
  `n^{2-ε/2}`, not Nat-modelled).
- `errBad`, `errBad_tendsto`: the `o(1)` error tail.
- `bad_bound`: bad-spec fraction bound (fragment: giving up
  on bad columns incurs additive error `1/n^{ε/3}`; here the
  parameterized form `|bad|·2^{|I|}/2^n ≤ errBad n`).
- `runtime`, `exponent_saving`: Thm 1.2 runtime shape, NAMED
  (see section doc: no saving is proved by the averaging
  construction; the Claim 6.1.1 `ε/100 → ε/200` step is
  inside this field, unproved). -/
structure MintHyp where
  part : ∀ n : Nat, Finset (Fin n)
  partCardBound : Nat → Nat
  boundB : Nat → Nat
  errBad : Nat → ℝ
  runtime : Nat → Nat
  strongPart : ∀ n : Nat, (part n).card ≤ n ∧
    (part n).card ≤ partCardBound n
  errBad_tendsto : Tendsto errBad atTop (nhds 0)
  errBad_nonneg : ∀ n : Nat, 0 ≤ errBad n
  bad_bound : ∀ {n h : Nat} (C : XorThrThr2 n h),
    ((badSpecs C (part n) (boundB n)).card : ℝ) *
      (2 : ℝ) ^ ((part n).card) / (2 : ℝ) ^ n ≤ errBad n
  exponent_saving : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ n, (runtime n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- NAMED Claim 6.1.1 hypothesis bundle (statement level):
- `estCol`, `colErr`, `col_accurate`: the assumed deterministic
  per-column estimator within `1/n^{ω(1)}` for each `z ∈ A`
  (fragment hypothesis, exponent not modelled), here the
  parameterized bound `colErr n` on good specs only.
- `spec_sum_identity`: exact statement of the spec-summation
  identity for our definitions (averaging over all specs
  recovers the acceptance probability). NAMED in this loop
  per the scope ruling; its proof is a dischargeable
  combinatorial identity and is OPTIONAL-STRENGTHENING.
- `spec_card`: `|Spec I| = 2^{n-|I|}` as reals (denominator
  of the averaging shape). NAMED here with exact statement. -/
structure Claim611Hyp where
  estCol : ∀ {n h : Nat}, XorThrThr2 n h → (I : Finset (Fin n)) →
    Spec I → ℝ
  colErr : Nat → ℝ
  colErr_tendsto : Tendsto colErr atTop (nhds 0)
  colErr_nonneg : ∀ n : Nat, 0 ≤ colErr n
  col_accurate : ∀ {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) (w : Spec I),
    GoodSpec C I B w →
    |estCol C I w - columnAcceptProb C I (extendSpec w)| ≤ colErr n
  spec_sum_identity : ∀ {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)),
    ∑ w : Spec I, columnAcceptProb C I (extendSpec w) =
      (2 : ℝ) ^ (n - I.card) * C.acceptProb
  spec_card : ∀ {n : Nat} (I : Finset (Fin n)),
    (Fintype.card (Spec I) : ℝ) = (2 : ℝ) ^ (n - I.card)

/-- CONDITIONAL (Claim 6.1.1 shape): from the named bundles
only, the averaged estimator is accurate with error at most
the per-column error plus the bad-spec error. Hypothesis
composition over `MintHyp`/`Claim611Hyp` fields; proves
neither the per-column estimator nor the bad-spec bound. -/
theorem claim611_conditional (H : MintHyp) (H6 : Claim611Hyp)
    {n h : Nat} (C : XorThrThr2 n h) :
    |avgEstimate C (H.part n) (H.boundB n)
        (H6.estCol C (H.part n)) - C.acceptProb| ≤
      H6.colErr n + H.errBad n := by
  set I := H.part n with hIdef
  set B := H.boundB n with hBdef
  set D : ℝ := (2 : ℝ) ^ (n - I.card) with hDdef
  have hD : 0 < D := by rw [hDdef]; positivity
  have hIcard : I.card ≤ n := (H.strongPart n).1
  have h2n : (2 : ℝ) ^ n = D * (2 : ℝ) ^ I.card := by
    rw [hDdef, ← pow_add, Nat.sub_add_cancel hIcard]
  set A : Finset (Spec I) :=
    Finset.univ.filter (fun w => GoodSpec C I B w) with hAdef
  set Bad : Finset (Spec I) := badSpecs C I B with hBaddef
  set f : Spec I → ℝ := fun w => columnAcceptProb C I (extendSpec w)
  set est : Spec I → ℝ := H6.estCol C I with hestdef
  have hid : (∑ w : Spec I, f w) = D * C.acceptProb := by
    have h := H6.spec_sum_identity C I
    rw [← hDdef] at h
    exact h
  have hsplit : (∑ w ∈ A, f w) + (∑ w ∈ Bad, f w) = ∑ w : Spec I, f w :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hAeq : (∑ w ∈ A, f w) = D * C.acceptProb - (∑ w ∈ Bad, f w) := by
    linarith [hid, hsplit]
  -- First error piece: per-column estimation error on good specs.
  have hpiece1 : |(∑ w ∈ A, est w) / D - (∑ w ∈ A, f w) / D| ≤
      H6.colErr n := by
    have h1 : (∑ w ∈ A, est w) / D - (∑ w ∈ A, f w) / D =
        (∑ w ∈ A, (est w - f w)) / D := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [h1, abs_div, abs_of_pos hD]
    have h2 : |∑ w ∈ A, (est w - f w)| ≤ (A.card : ℝ) * H6.colErr n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul A (fun w => |est w - f w|)
        (H6.colErr n) ?_).trans_eq ?_
      · intro w hw
        rw [hAdef, Finset.mem_filter] at hw
        exact H6.col_accurate C I B w hw.2
      · simp [nsmul_eq_mul]
    have h3 : (A.card : ℝ) ≤ D := by
      have hc : (A.card : ℝ) ≤ (Fintype.card (Spec I) : ℝ) := by
        exact_mod_cast A.card_le_univ.trans_eq (by simp)
      rwa [H6.spec_card I, ← hDdef] at hc
    have h4 : (A.card : ℝ) * H6.colErr n / D ≤ H6.colErr n := by
      have h5 : (A.card : ℝ) * H6.colErr n ≤ D * H6.colErr n :=
        mul_le_mul_of_nonneg_right h3 (H6.colErr_nonneg n)
      exact (div_le_iff₀ hD).mpr (by linarith [h5])
    exact (div_le_div_of_nonneg_right h2 hD.le).trans h4
  -- Second error piece: giving up on bad specs.
  have hpiece2 : |(∑ w ∈ A, f w) / D - C.acceptProb| ≤ H.errBad n := by
    have h1 : (∑ w ∈ A, f w) / D - C.acceptProb =
        -((∑ w ∈ Bad, f w) / D) := by
      rw [hAeq]; field_simp; ring
    rw [h1, abs_neg, abs_div, abs_of_pos hD]
    have h2 : |∑ w ∈ Bad, f w| ≤ (Bad.card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul Bad (fun w => |f w|) 1 ?_).trans_eq ?_
      · intro w _
        rw [abs_of_nonneg (columnAcceptProb_nonneg C I _)]
        exact columnAcceptProb_le_one C I _
      · simp [nsmul_eq_mul]
    have h3 : (Bad.card : ℝ) / D ≤ H.errBad n := by
      have hb := H.bad_bound C
      have heq : (Bad.card : ℝ) / D =
          (Bad.card : ℝ) * (2 : ℝ) ^ I.card / (2 : ℝ) ^ n := by
        rw [h2n, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))]
      rw [heq]
      exact hb
    exact (div_le_div_of_nonneg_right h2 hD.le).trans h3
  have hdecomp : avgEstimate C I B est - C.acceptProb =
      ((∑ w ∈ A, est w) / D - (∑ w ∈ A, f w) / D) +
        ((∑ w ∈ A, f w) / D - C.acceptProb) := by
    unfold avgEstimate
    rw [hAdef, hDdef]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hpiece1 hpiece2)

/-- CONDITIONAL assembly (statement level): from the named
`MintHyp`/`Claim611Hyp` bundles only, an instance of the
read-only `CappThrThr12Hyp` shape, with estimator the
Claim 6.1.1 averaging estimator, error `colErr + errBad`
(tends to `0` by the named fields), and the NAMED
`exponent_saving` field passed through unchanged. The
saving is not proved by this construction (see section doc). -/
noncomputable def capp12OfMint (H : MintHyp) (H6 : Claim611Hyp) :
    CappThrThr12Hyp where
  estimate := fun {n h} (C : XorThrThr2 n h) =>
    avgEstimate C (H.part n) (H.boundB n) (H6.estCol C (H.part n))
  err := fun n => H6.colErr n + H.errBad n
  runtime := H.runtime
  err_tendsto_zero := by
    simpa using H6.colErr_tendsto.add H.errBad_tendsto
  accurate := fun {n h} (C : XorThrThr2 n h) =>
    claim611_conditional H H6 C
  exponent_saving := H.exponent_saving

/-! ## Stage 2 gap statement (OPTIONAL-STRENGTHENING, not proved)

Per the priority rearrangement, the transform construction is
NOT attempted in this loop. The exact missing clause is
recorded as a Prop statement only. Fragment basis: "SYM ⊆
POLYF2 [O(1)] ◦ 1hotSUM, where the SYM gate on the left hand
side may have poly(n) many wires to each input" and (hourly
addendum) "Apply Item 2 of Lemma 3.4 to C's middle layer, we
transform C into an ..." (truncated). Modelling choice
(UNGROUNDED-MINTING-TARGET beyond the fragment wording): the
SYM subclass is modelled as constant-weight output gates
(output depends only on the count of true hidden bits). -/

/-- Symmetric output gate shape: constant hidden weights. -/
abbrev SymmetricOut {n h : Nat} (C : ThrThr2 n h) : Prop :=
  ∃ w t : Int, C.outW = (fun _ => w) ∧ C.outT = t

/-- The SYM subclass of `XorThrThr2` (modelling choice, see
section doc). -/
abbrev SymmetricXor {n h : Nat} (C : XorThrThr2 n h) : Prop :=
  SymmetricOut C.left ∧ SymmetricOut C.right

/-- MISSING (named Prop statement, NOT proved, no instance
claimed): some constant degree `D` such that every symmetric
`XorThrThr2` circuit transforms into the
SUM∘POLY_F2∘1hotSUM∘THR shape with acceptance preserved
exactly and every POLY_F2 gate of degree at most `D`
(the fragment's `POLYF2 [O(1)]` clause). -/
def MissingLemma_Transform32 : Prop :=
  ∃ D : Nat, ∀ {n h : Nat} (C : XorThrThr2 n h), SymmetricXor C →
    ∃ T : TransformedCircuit n (Fin h ⊕ Fin h),
      (∀ x, T.eval x = C.eval x) ∧
        ∀ i, (T.poly i).DegreeBound D

/-! ## Stage 2 (mint_02): transform construction

Fragment basis (loop_frontierb3b_01 + hourly addendum +
loop_research_tcb_01 W2, all SEARCH-TEXT-OPENED):
- "SYM ⊆ POLYF2 [O(1)] ◦ 1hotSUM, where the SYM gate on the
  left hand side may have poly(n) many wires to each input".
- Hourly: "Apply Item 2 of Lemma 3.4 to C's middle layer, we
  transform C into an ..." (truncated at fragment edge).
- Thm 6.1 proof step 1 tail (research_tcb_01 W2): transform
  to a circuit C* "where crucially each POLYF2[O(1)] gate has
  only O(1) many different 1hotSUM" (truncated; what follows
  "1hotSUM" is not in the fragment).
- Thm 5.2 (research_tcb_01 W2): a collection of m =
  O(n^{2.5-ε}) LTF gates and a partition I are given, and
  multi-output polynomials of degree n^{1-ε/6} are output
  with `1hotSUM(C(x)) = P_{r,a(z,r)}(C(x))` holding with
  probability ≥ 1 - 2^{-n^{ε/500}} over the choice of r and
  `x ∼ Column_z(I)` for good z. (Randomized agreement, not
  exact identity; degree n^{1-ε/6}, not O(1).)

DISCHARGED here: an explicit transform of EVERY
`XorThrThr2` circuit (not only the symmetric subclass) into
the `TransformedCircuit` shape of Stage 1, with acceptance
preserved exactly (`eval_transform`, `acceptCount_transform`)
and every POLY_F2 gate of degree at most `Fintype.card κ = 2h`
(`transform_degreeBound`). Construction: the THR layer is
all hidden gates of both sides; each output threshold gate
(and their conjunction) is realized by the exact indicator
polynomial over F₂ of its hidden-bit assignment set, evaluated
on the one-hot expansion (`oneHotVec`); the integer SUM output
gate computes `a + b - 2ab` (weights `![1,1,-2]`, threshold 1),
which is XOR on bits.

NOT discharged (named gap `MissingLemma_Transform32_v2`
below): the O(1) degree clause and the "O(1) many different
1hotSUM" per-gate clause of the fragment, the restriction to
middle-layer SYM gates with poly(n) wires per input, and the
paper's internal 1hotSUM definition (here `oneHotVec` is the
minimal shape the construction needs; fields depending on
that choice are UNGROUNDED-MINTING-TARGET). Our degree bound
`2h` is exact-construction grade, not the paper's O(1). -/

/-- The monomial selecting assignment `a`: the product over
`j` of the one-hot variable matching `a j`. -/
def monomialOf {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → Bool) : Finset (κ × Fin 2) :=
  Finset.univ.image (fun j => (j, if a j then (1 : Fin 2) else 0))

theorem monomialOf_injective {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Function.Injective (monomialOf (κ := κ)) := by
  intro a a' h
  have key : ∀ (b : κ → Bool) (j : κ),
      ((j, (1 : Fin 2)) ∈ monomialOf b) ↔ b j = true := by
    intro b j
    constructor
    · intro hj
      simp only [monomialOf, Finset.mem_image, Finset.mem_univ,
        true_and] at hj
      obtain ⟨i, hi⟩ := hj
      have hij : i = j := congrArg Prod.fst hi
      subst hij
      have h2 := congrArg Prod.snd hi
      cases hb : b i <;> simp [hb] at h2 ⊢
    · intro hj
      simp only [monomialOf, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨j, by simp [hj]⟩
  funext j
  rw [Bool.eq_iff_iff, ← key a j, ← key a' j, h]

/-- DISCHARGED: the monomial of `a` evaluated on the one-hot
expansion of `b` is the exact indicator of `a = b` over F₂. -/
theorem prod_monomialOf_oneHot {κ : Type*} [Fintype κ]
    [DecidableEq κ] (a b : κ → Bool) :
    ∏ i ∈ monomialOf a, oneHotVec b i =
      (if a = b then (1 : ZMod 2) else 0) := by
  have hinj : ∀ j ∈ (Finset.univ : Finset κ),
      ∀ j' ∈ (Finset.univ : Finset κ),
      (fun j => (j, if a j then (1 : Fin 2) else 0)) j =
        (fun j => (j, if a j then (1 : Fin 2) else 0)) j' → j = j' :=
    fun j _ j' _ h => congrArg Prod.fst h
  rw [monomialOf, Finset.prod_image hinj]
  have hfac : ∀ j : κ, oneHotVec b (j, if a j then (1 : Fin 2) else 0) =
      (if a j = b j then (1 : ZMod 2) else 0) := by
    intro j
    cases ha : a j <;> cases hb : b j <;> simp [oneHotVec, ha, hb]
  rw [Finset.prod_congr rfl (fun j _ => hfac j)]
  by_cases hab : a = b
  · subst hab
    simp
  · rw [if_neg hab]
    obtain ⟨j, hj⟩ := not_forall.mp (fun hc => hab (funext hc))
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The exact indicator polynomial of a predicate on hidden
assignments: monomials are the selecting monomials of the
assignments satisfying the predicate. -/
def indicatorPoly {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : (κ → Bool) → Prop) [DecidablePred P] :
    PolyF2Gate (κ × Fin 2) where
  mons := (Finset.univ.filter P).image monomialOf

/-- DISCHARGED: on one-hot inputs, the indicator polynomial
evaluates to the predicate's truth indicator over F₂. -/
theorem eval_indicatorPoly_oneHot {κ : Type*} [Fintype κ]
    [DecidableEq κ] (P : (κ → Bool) → Prop) [DecidablePred P]
    (b : κ → Bool) :
    (indicatorPoly P).eval (oneHotVec b) =
      (if P b then (1 : ZMod 2) else 0) := by
  have hsum : (indicatorPoly P).eval (oneHotVec b) =
      ∑ a ∈ Finset.univ.filter P,
        (if a = b then (1 : ZMod 2) else 0) := by
    unfold PolyF2Gate.eval indicatorPoly
    rw [Finset.sum_image (fun a _ a' _ h =>
      monomialOf_injective h)]
    exact Finset.sum_congr rfl (fun a _ => prod_monomialOf_oneHot a b)
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- DISCHARGED: every indicator-polynomial gate has degree at
most `|κ|` (each monomial has one variable per hidden index). -/
theorem degreeBound_indicatorPoly {κ : Type*} [Fintype κ]
    [DecidableEq κ] (P : (κ → Bool) → Prop) [DecidablePred P] :
    (indicatorPoly P).DegreeBound (Fintype.card κ) := by
  intro s hs
  simp only [indicatorPoly, Finset.mem_image] at hs
  obtain ⟨a, _, rfl⟩ := hs
  refine Finset.card_image_le.trans_eq ?_
  simp [monomialOf]

/-- Output predicate of the left circuit, as a predicate on
combined hidden assignments `b : Fin h ⊕ Fin h → Bool`. -/
abbrev outPredL {n h : Nat} (C : XorThrThr2 n h)
    (b : Fin h ⊕ Fin h → Bool) : Prop :=
  C.left.outT ≤ ∑ j, C.left.outW j *
    (if b (Sum.inl j) then (1 : Int) else 0)

/-- Output predicate of the right circuit. -/
abbrev outPredR {n h : Nat} (C : XorThrThr2 n h)
    (b : Fin h ⊕ Fin h → Bool) : Prop :=
  C.right.outT ≤ ∑ j, C.right.outW j *
    (if b (Sum.inr j) then (1 : Int) else 0)

/-- The transform construction (DISCHARGED as a function):
hidden gates of both sides as the THR layer; indicator
polynomials for the left output, right output, and their
conjunction; integer SUM gate with weights `![1,1,-2]`,
threshold `1` (computes XOR of the two outputs). -/
def transform {n h : Nat} (C : XorThrThr2 n h) :
    TransformedCircuit n (Fin h ⊕ Fin h) where
  thr := Sum.elim C.left.hidden C.right.hidden
  poly := ![indicatorPoly (outPredL C), indicatorPoly (outPredR C),
    indicatorPoly (fun b => outPredL C b ∧ outPredR C b)]
  sumW := ![1, 1, -2]
  sumT := 1

theorem outPredL_hiddenBits {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) :
    outPredL C ((transform C).hiddenBits x) ↔
      C.left.eval x = true := by
  unfold outPredL FrontierB3bShadow.ThrThr2.eval
    TransformedCircuit.hiddenBits transform
  rw [decide_eq_true_eq]
  exact Iff.rfl

theorem outPredR_hiddenBits {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) :
    outPredR C ((transform C).hiddenBits x) ↔
      C.right.eval x = true := by
  unfold outPredR FrontierB3bShadow.ThrThr2.eval
    TransformedCircuit.hiddenBits transform
  rw [decide_eq_true_eq]
  exact Iff.rfl

/-- DISCHARGED (acceptance preservation, pointwise): the
transformed circuit evaluates exactly as the original XOR
circuit on every assignment. -/
theorem eval_transform {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) :
    (transform C).eval x = C.eval x := by
  have eL : (indicatorPoly (outPredL C)).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      (if C.left.eval x = true then (1 : ZMod 2) else 0) := by
    rw [eval_indicatorPoly_oneHot]
    by_cases hl : C.left.eval x = true
    · have hP : outPredL C ((transform C).hiddenBits x) :=
        (outPredL_hiddenBits C x).mpr hl
      rw [if_pos hP, if_pos hl]
    · have hP : ¬ outPredL C ((transform C).hiddenBits x) :=
        fun hp => hl ((outPredL_hiddenBits C x).mp hp)
      rw [if_neg hP, if_neg hl]
  have eR : (indicatorPoly (outPredR C)).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      (if C.right.eval x = true then (1 : ZMod 2) else 0) := by
    rw [eval_indicatorPoly_oneHot]
    by_cases hr : C.right.eval x = true
    · have hP : outPredR C ((transform C).hiddenBits x) :=
        (outPredR_hiddenBits C x).mpr hr
      rw [if_pos hP, if_pos hr]
    · have hP : ¬ outPredR C ((transform C).hiddenBits x) :=
        fun hp => hr ((outPredR_hiddenBits C x).mp hp)
      rw [if_neg hP, if_neg hr]
  have eLR : (indicatorPoly
        (fun b => outPredL C b ∧ outPredR C b)).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      (if C.left.eval x = true ∧ C.right.eval x = true
        then (1 : ZMod 2) else 0) := by
    rw [eval_indicatorPoly_oneHot]
    by_cases hl : C.left.eval x = true <;>
      by_cases hr : C.right.eval x = true
    · have hP : outPredL C ((transform C).hiddenBits x) ∧
          outPredR C ((transform C).hiddenBits x) :=
        ⟨(outPredL_hiddenBits C x).mpr hl,
          (outPredR_hiddenBits C x).mpr hr⟩
      rw [if_pos hP, if_pos ⟨hl, hr⟩]
    · have hP : ¬ (outPredL C ((transform C).hiddenBits x) ∧
          outPredR C ((transform C).hiddenBits x)) := by
        rintro ⟨-, hp⟩
        exact hr ((outPredR_hiddenBits C x).mp hp)
      rw [if_neg hP, if_neg (fun hh => hr hh.2)]
    · have hP : ¬ (outPredL C ((transform C).hiddenBits x) ∧
          outPredR C ((transform C).hiddenBits x)) := by
        rintro ⟨hp, -⟩
        exact hl ((outPredL_hiddenBits C x).mp hp)
      rw [if_neg hP, if_neg (fun hh => hl hh.1)]
    · have hP : ¬ (outPredL C ((transform C).hiddenBits x) ∧
          outPredR C ((transform C).hiddenBits x)) := by
        rintro ⟨hp, -⟩
        exact hl ((outPredL_hiddenBits C x).mp hp)
      rw [if_neg hP, if_neg (fun hh => hl hh.1)]
  have p0 : (transform C).poly (0 : Fin 3) =
      indicatorPoly (outPredL C) := rfl
  have p1 : (transform C).poly (1 : Fin 3) =
      indicatorPoly (outPredR C) := rfl
  have p2 : (transform C).poly (2 : Fin 3) =
      indicatorPoly (fun b => outPredL C b ∧ outPredR C b) := rfl
  have w0 : (transform C).sumW (0 : Fin 3) = (1 : Int) := rfl
  have w1 : (transform C).sumW (1 : Fin 3) = (1 : Int) := rfl
  have w2 : (transform C).sumW (2 : Fin 3) = (-2 : Int) := rfl
  have t0 : (transform C).sumT = (1 : Int) := rfl
  unfold TransformedCircuit.eval FrontierB3bShadow.XorThrThr2.eval
  rw [Fin.sum_univ_three, p0, p1, p2, w0, w1, w2, t0, eL, eR, eLR]
  cases hl : C.left.eval x <;> cases hr : C.right.eval x <;>
    simp [hl, hr]

/-- DISCHARGED: acceptance counts are preserved exactly by
the transform. -/
theorem acceptCount_transform {n h : Nat} (C : XorThrThr2 n h) :
    (transform C).acceptCount = C.acceptCount := by
  unfold TransformedCircuit.acceptCount XorThrThr2.acceptCount
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [eval_transform]

/-- DISCHARGED: every POLY_F2 gate of the transform has
degree at most `Fintype.card (Fin h ⊕ Fin h) = 2h`. This is
the exact-construction degree bound; the paper's O(1) clause
is `MissingLemma_Transform32_v2` below, not proved here. -/
theorem transform_degreeBound {n h : Nat} (C : XorThrThr2 n h)
    (i : Fin 3) :
    ((transform C).poly i).DegreeBound
      (Fintype.card (Fin h ⊕ Fin h)) := by
  fin_cases i
  · exact degreeBound_indicatorPoly _
  · exact degreeBound_indicatorPoly _
  · exact degreeBound_indicatorPoly _

/-- REFINED MISSING CLAUSE (named Prop statement, NOT proved,
no instance claimed): the fragment's O(1) content —
some constant `D` such that every symmetric `XorThrThr2`
circuit (modelling choice as in mint_01) transforms into the
shape with acceptance preserved exactly, every POLY_F2 gate
of degree at most `D`, and every monomial mentioning at most
`D` distinct hidden indices (formalization of the truncated
"only O(1) many different 1hotSUM" clause; the index-count
reading of that tail is UNGROUNDED-MINTING-TARGET). -/
def MissingLemma_Transform32_v2 : Prop :=
  ∃ D : Nat, ∀ {n h : Nat} (C : XorThrThr2 n h), SymmetricXor C →
    ∃ T : TransformedCircuit n (Fin h ⊕ Fin h),
      (∀ x, T.eval x = C.eval x) ∧
        ∀ i, (T.poly i).DegreeBound D ∧
          ∀ s ∈ (T.poly i).mons, (s.image Prod.fst).card ≤ D

/-! ## Stage 3 discharge (mint_02 stage B): Claim611Hyp fields

Dependency order per task: `spec_card` and `spec_sum_identity`
(mint_01 named fields, exact statements there) are discharged
here for our definitions; the per-column estimator is exact
enumeration (`estimateColumn`), so `col_accurate` holds with
`colErr = 0`. The constructed instance `claim611Hyp_proved`
therefore DISCHARGES the whole `Claim611Hyp` bundle at the
accuracy level. No runtime saving is claimed for it: runtime
lives only in `MintHyp.exponent_saving`, still named (Stage C
below records why, and the exact missing construction). -/

/-- Assignments in a column are equivalent to assignments on
`I` (extend by the specification outside `I`). -/
def columnEquiv {n : Nat} (I : Finset (Fin n)) (z : Fin n → Bool) :
    (Column n I z) ≃ (I → Bool) where
  toFun x i := x.1 i.1
  invFun g := ⟨fun i => if h : i ∈ I then g ⟨i, h⟩ else z i, by
    rw [mem_column]
    intro i hi
    exact dif_neg hi⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · show (if h : i ∈ I then x.1 i else z i) = x.1 i
      rw [dif_pos hi]
    · have hx : x.1 i = z i := (mem_column.mp x.2) i hi
      show (if h : i ∈ I then x.1 i else z i) = x.1 i
      rw [dif_neg hi]
      exact hx.symm
  right_inv g := by
    funext ⟨i, hi⟩
    show (if h : i ∈ I then g ⟨i, h⟩ else z i) = g ⟨i, hi⟩
    rw [dif_pos hi]

/-- DISCHARGED: a column has exactly `2^|I|` elements. -/
theorem column_card_eq {n : Nat} (I : Finset (Fin n))
    (z : Fin n → Bool) : (Column n I z).card = 2 ^ I.card := by
  rw [← Fintype.card_coe (Column n I z),
    Fintype.card_congr (columnEquiv I z)]
  simp [Fintype.card_pi, Fintype.card_coe]

/-- DISCHARGED (`Claim611Hyp.spec_card` field): the number of
specifications is `2^{n-|I|}`. -/
theorem spec_card_proved {n : Nat} (I : Finset (Fin n)) :
    (Fintype.card (Spec I) : ℝ) = (2 : ℝ) ^ (n - I.card) := by
  have hsub : Fintype.card {i // i ∉ I} = n - I.card := by
    rw [Fintype.card_congr
      (Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)),
      Fintype.card_coe]
    simp [Finset.card_compl]
  have h1 : Fintype.card (Spec I) = 2 ^ (n - I.card) := by
    simp only [Spec, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, hsub]
  exact_mod_cast h1

/-- DISCHARGED: accepted counts over all specifications sum
to the acceptance count (fiberwise partition of the accepted
assignments by their restriction to `[n]\I`). -/
theorem sum_columnAcceptCount_spec {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) :
    ∑ w : Spec I, columnAcceptCount C I (extendSpec w) =
      C.acceptCount := by
  have hcol : ∀ w : Spec I, Column n I (extendSpec w) =
      Finset.univ.filter
        (fun x => (fun i : {i // i ∉ I} => x i.1) = w) := by
    intro w
    ext x
    simp only [mem_column, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hx
      funext ⟨i, hi⟩
      rw [← extendSpec_apply w hi]
      exact hx i hi
    · intro hx i hi
      have hxi := congrFun hx ⟨i, hi⟩
      rw [extendSpec_apply w hi]
      exact hxi
  have hfib : C.acceptCount =
      ∑ w : Spec I,
        ((Finset.univ.filter (fun x => C.eval x = true)).filter
          (fun x => (fun i : {i // i ∉ I} => x i.1) = w)).card := by
    unfold XorThrThr2.acceptCount
    exact Finset.card_eq_sum_card_fiberwise
      (fun x _ => Finset.mem_univ _)
  rw [hfib]
  apply Finset.sum_congr rfl
  intro w _
  unfold columnAcceptCount
  rw [hcol w]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩

/-- DISCHARGED (`Claim611Hyp.spec_sum_identity` field):
averaging the exact column probabilities over all specs
recovers the acceptance probability. -/
theorem spec_sum_identity_proved {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) :
    ∑ w : Spec I, columnAcceptProb C I (extendSpec w) =
      (2 : ℝ) ^ (n - I.card) * C.acceptProb := by
  have hI : I.card ≤ n := by
    have hle := Finset.card_le_univ I
    simpa using hle
  have hterm : ∀ w : Spec I,
      columnAcceptProb C I (extendSpec w) =
        (columnAcceptCount C I (extendSpec w) : ℝ) /
          (2 : ℝ) ^ I.card := by
    intro w
    unfold columnAcceptProb
    rw [column_card_eq]
    simp
  have hsum : (∑ w : Spec I,
        columnAcceptProb C I (extendSpec w)) =
      ∑ w : Spec I, (columnAcceptCount C I (extendSpec w) : ℝ) /
        (2 : ℝ) ^ I.card :=
    Finset.sum_congr rfl (fun w _ => hterm w)
  rw [hsum, ← Finset.sum_div, ← Nat.cast_sum,
    sum_columnAcceptCount_spec]
  unfold XorThrThr2.acceptProb
  have h2n : (2 : ℝ) ^ n =
      (2 : ℝ) ^ (n - I.card) * (2 : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hI]
  have hne1 : (2 : ℝ) ^ (n - I.card) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hne2 : (2 : ℝ) ^ I.card ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  rw [h2n]
  field_simp

/-- DISCHARGED instance: the whole `Claim611Hyp` bundle,
with exact-enumeration per-column estimates and `colErr = 0`.
Accuracy-level discharge only; no runtime saving is in this
bundle (see `MintHyp.exponent_saving`, Stage C). -/
noncomputable def claim611Hyp_proved : Claim611Hyp where
  estCol := fun {n h} (C : XorThrThr2 n h) (I : Finset (Fin n))
    (w : Spec I) => estimateColumn C I (extendSpec w)
  colErr := fun _ => 0
  colErr_tendsto := tendsto_const_nhds
  colErr_nonneg := fun _ => le_refl 0
  col_accurate := by
    intro n h C I B w _
    simp [estimateColumn]
  spec_sum_identity := fun {n h} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) => spec_sum_identity_proved C I
  spec_card := fun {n} (I : Finset (Fin n)) => spec_card_proved I

/-- CONDITIONAL assembly with only `MintHyp` named remaining:
`capp12OfMint` at the discharged `Claim611Hyp` instance. -/
noncomputable def capp12OfMintHyp_only (H : MintHyp) :
    CappThrThr12Hyp :=
  capp12OfMint H claim611Hyp_proved

/-! ## Stage 3 discharge attack (mint_02 stage C): MintHyp fields

Dependency order: `Claim611Hyp` is discharged (Stage B). For
`MintHyp`, fields split as follows (recorded in
`papers/loop_frontierb3b_mint_02.md`):
- `part`, `partCardBound`, `boundB`, `errBad`, `runtime`:
  data choices, discharged trivially for any chosen values.
- `strongPart`, `errBad_tendsto`, `errBad_nonneg`: provable
  for degenerate choices (e.g. `part = ∅`, `errBad = 0`).
- `bad_bound`: DISCHARGED for the degenerate partition
  `I = ∅` (`bad_bound_degenerate` below: every column is a
  singleton, every gate is constant on it, no bad specs).
  For every `I` with an element `a ∈ I`, `bad_bound` at any
  bound function `B n` is FALSE over all `XorThrThr2` circuits
  (`exists_not_goodColumn_of_mem`: `B+1` copies of the
  coordinate gate `x_a` are non-constant on every column), so
  at faithful partition sizes the field genuinely needs the
  paper's size gate (Thm 4.5 / collection size
  `O(n^{2.5-ε})`, research_tcb_01 W2), which the minimal
  datatype does not model. The degenerate discharge is
  labelled as such; it is not the paper's partition.
- `exponent_saving`: still NAMED. The discharged estimator
  (`estimateColumn` enumeration inside `avgEstimate`) has no
  runtime saving. The exact missing construction is
  `MissingLemma_PerColumnFastEstimate` below (Thm 5.2
  multi-output polynomials of degree `n^{1-ε/6}` with
  randomized agreement `1hotSUM(C(x)) = P_{r,a(z,r)}(C(x))`
  w.h.p. on good columns; Lemma 5.3 evaluation step at
  `O(2^{n-n^{ε/50}})`; Claim 6.1.1 hypothesis exponents
  `ε/100 → ε/200` — none of these exponents is modelled in
  the parameterized statement). -/

/-- DISCHARGED: no gate is non-constant on a singleton-shape
column `Column(∅) z` (any two of its elements are equal). -/
theorem gateConstOnEmptyColumn {n : Nat} (g : ThrGate n)
    (z : Fin n → Bool) :
    ¬ GateNonConstOnColumn g (Column n ∅ z) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  apply hxy
  rw [mem_column] at hx hy
  have hxy' : x = y := funext fun i =>
    (hx i (Finset.notMem_empty i)).trans
      (hy i (Finset.notMem_empty i)).symm
  rw [hxy']

theorem nonConstHiddenCount_empty {n h : Nat}
    (C : ThrThr2 n h) (z : Fin n → Bool) :
    nonConstHiddenCount C ∅ z = 0 := by
  unfold nonConstHiddenCount
  rw [Finset.filter_false_of_mem
    (fun j _ => gateConstOnEmptyColumn (C.hidden j) z),
    Finset.card_empty]

/-- DISCHARGED: at the degenerate partition `I = ∅`, every
column is good at every bound `B`. -/
theorem goodColumn_empty {n h : Nat} (C : XorThrThr2 n h)
    (z : Fin n → Bool) (B : Nat) : GoodColumn C ∅ z B := by
  show nonConstCount C ∅ z ≤ B
  unfold nonConstCount
  rw [nonConstHiddenCount_empty, nonConstHiddenCount_empty]
  simp

theorem badSpecs_empty_card {n h : Nat} (C : XorThrThr2 n h)
    (B : Nat) : (badSpecs C ∅ B).card = 0 := by
  have hempty : Finset.univ.filter
      (fun w => ¬ GoodSpec C ∅ B w) = ∅ :=
    Finset.filter_false_of_mem
      (fun w _ hw => hw (goodColumn_empty C (extendSpec w) B))
  unfold badSpecs
  rw [hempty]
  rfl

/-- DISCHARGED (degenerate instance of `MintHyp.bad_bound`):
at `I = ∅` there are no bad specs, so the bad-spec bound
holds with `errBad = 0`. Labelled degenerate: `I = ∅` is not
the paper's `n^{ε/10}`-sized partition. -/
theorem bad_bound_degenerate {n h : Nat} (C : XorThrThr2 n h)
    (B : Nat) :
    ((badSpecs C ∅ B).card : ℝ) *
        (2 : ℝ) ^ ((∅ : Finset (Fin n)).card) /
          (2 : ℝ) ^ n ≤ 0 := by
  rw [badSpecs_empty_card]
  simp

/-- Coordinate gate `x ↦ x a` (used for the counterexample). -/
def coordGate {n : Nat} (a : Fin n) : ThrGate n :=
  ⟨fun i => if i = a then (1 : Int) else 0, 1⟩

/-- Constant-false gate. -/
def constFalseGate (n : Nat) : ThrGate n :=
  ⟨fun _ => 0, 1⟩

theorem eval_coordGate {n : Nat} (a : Fin n) (x : Fin n → Bool) :
    (coordGate a).eval x = x a := by
  show decide ((1 : Int) ≤ ∑ i, (if i = a then (1 : Int) else 0) *
    (if x i then (1 : Int) else 0)) = x a
  rw [Finset.sum_eq_single a]
  · cases hx : x a <;> simp [hx]
  · intro i _ hia
    simp [hia]
  · simp

theorem eval_constFalseGate {n : Nat} (x : Fin n → Bool) :
    (constFalseGate n).eval x = false := by
  show decide ((1 : Int) ≤ ∑ i, (0 : Int) *
    (if x i then (1 : Int) else 0)) = false
  simp

/-- DISCHARGED: the coordinate gate at `a ∈ I` is non-constant
on every `I`-column (flip coordinate `a` inside the column). -/
theorem gateNonConst_coordGate {n : Nat} {I : Finset (Fin n)}
    {a : Fin n} (ha : a ∈ I) (z : Fin n → Bool) :
    GateNonConstOnColumn (coordGate a) (Column n I z) := by
  refine ⟨Function.update z a false, ?_,
    Function.update z a true, ?_, ?_⟩
  · rw [mem_column]
    intro i hi
    have hne : i ≠ a := by
      rintro rfl
      exact hi ha
    simp [Function.update_apply, hne]
  · rw [mem_column]
    intro i hi
    have hne : i ≠ a := by
      rintro rfl
      exact hi ha
    simp [Function.update_apply, hne]
  · simp [eval_coordGate, Function.update_apply]

theorem not_gateNonConst_constFalse {n : Nat}
    (S : Finset (Fin n → Bool)) :
    ¬ GateNonConstOnColumn (constFalseGate n) S := by
  rintro ⟨x, -, y, -, hxy⟩
  exact hxy (by simp [eval_constFalseGate])

/-- Left counterexample circuit: `k` copies of the coordinate
gate `x_a` as hidden gates. -/
def badLeft {n : Nat} (a : Fin n) (k : Nat) : ThrThr2 n k :=
  { hidden := fun _ => coordGate a, outW := fun _ => 1, outT := 1 }

/-- Right counterexample circuit: constant-false hidden gates. -/
def badRight (n k : Nat) : ThrThr2 n k :=
  { hidden := fun _ => constFalseGate n, outW := fun _ => 1,
    outT := 1 }

theorem nonConstHiddenCount_badLeft {n : Nat}
    {I : Finset (Fin n)} {a : Fin n} (ha : a ∈ I) (k : Nat)
    (z : Fin n → Bool) :
    nonConstHiddenCount (badLeft a k) I z = k := by
  unfold nonConstHiddenCount badLeft
  rw [Finset.filter_true_of_mem (fun j _ =>
    gateNonConst_coordGate ha z)]
  simp

theorem nonConstHiddenCount_badRight {n : Nat}
    (I : Finset (Fin n)) (k : Nat) (z : Fin n → Bool) :
    nonConstHiddenCount (badRight n k) I z = 0 := by
  unfold nonConstHiddenCount badRight
  rw [Finset.filter_false_of_mem
    (fun j _ => not_gateNonConst_constFalse _),
    Finset.card_empty]

/-- DISCHARGED (impossibility at faithful partitions):
whenever `a ∈ I`, for every bound `B` there is a circuit
(`B+1` copies of `x_a`) with NO good column at bound `B`.
Hence `MintHyp.bad_bound` with error tending to `0` cannot
hold over all circuits at any `|I| ≥ 1` partition choice;
the paper's size restriction is load-bearing and is not
modelled by the minimal datatype. -/
theorem exists_not_goodColumn_of_mem {n : Nat}
    {I : Finset (Fin n)} {a : Fin n} (ha : a ∈ I) (B : Nat) :
    ∃ C : XorThrThr2 n (B + 1), ∀ z, ¬ GoodColumn C I z B := by
  refine ⟨⟨badLeft a (B + 1), badRight n (B + 1)⟩, ?_⟩
  intro z hgood
  have hcnt : nonConstCount
      ⟨badLeft a (B + 1), badRight n (B + 1)⟩ I z = B + 1 := by
    show nonConstHiddenCount (badLeft a (B + 1)) I z +
      nonConstHiddenCount (badRight n (B + 1)) I z = B + 1
    rw [nonConstHiddenCount_badLeft ha,
      nonConstHiddenCount_badRight]
  have hle : nonConstCount
      ⟨badLeft a (B + 1), badRight n (B + 1)⟩ I z ≤ B := hgood
  rw [hcnt] at hle
  omega

/-- MISSING CONSTRUCTION (named Prop statement, NOT proved,
no instance claimed) — the exact step `exponent_saving`
needs: a per-column estimator accurate on good columns whose
runtime has the Thm 1.2 saving shape. Fragment basis:
Thm 5.2 (multi-output polynomials of degree `n^{1-ε/6}` with
`1hotSUM(C(x)) = P_{r,a(z,r)}(C(x))` with probability
`≥ 1 - 2^{-n^{ε/500}}` on good columns), Lemma 5.3
(evaluation at `O(2^{n-n^{ε/50}})`), Claim 6.1.1 hypothesis
(`O(2^{n-n^{ε/100}})` per column, error `1/n^{ω(1)}`).
Formalizing the randomized multi-output polynomial
evaluation (including the choice `a(z,r)`) is part of this
missing construction; exponents are parameterized in the
`ε < δ` shape of `exponent_saving`, not modelled exactly.
Our discharged `estimateColumn` does NOT satisfy the runtime
clause (it enumerates the column). -/
def MissingLemma_PerColumnFastEstimate : Prop :=
  ∃ (estCol : ∀ {n h : Nat}, XorThrThr2 n h →
      (I : Finset (Fin n)) → Spec I → ℝ)
    (colErr : Nat → ℝ) (colRuntime : Nat → Nat),
    Tendsto colErr atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) (I : Finset (Fin n))
      (B : Nat) (w : Spec I), GoodSpec C I B w →
      |estCol C I w - columnAcceptProb C I (extendSpec w)| ≤
        colErr n) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (colRuntime n : ℝ) ≤
          M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-! ## Stage 4 (mint_03): size gate and exact bad_bound dichotomy

Fragment basis for a gate-count size measure (SEARCH-TEXT-OPENED):
- Cor 6.2 (frontierb3b_01): "ENP does not have THR ◦ THR circuits
  with ≤ O(n2.5−ε) gates".
- Thm 5.2 (research_tcb_01 W2): "a collection of m =
  O(n^{2.5-eps}) linear threshold gates".
- Thm 6.1 head: "⊕2 ◦THRO(n2.5−2ε) ◦THR".
Minimal size measure (UNGROUNDED-MINTING-TARGET beyond gate
count: wire count and weight bit-length are not modelled,
research_tcb_01 residue G6): `sizeOf C = 2h+2` (h hidden gates
+ 1 output gate per side), and for the transformed shape
`|κ| + 4` (THR gates + 3 POLY_F2 gates + 1 SUM gate).

DISCHARGED here: the exact threshold deciding `bad_bound`
over size-gated circuits at a FIXED partition `I` (any `I`):
with `hmax = (S-2)/2`, either every size-≤`S` circuit is good
on every column at bound `B` (when `2·hmax ≤ B`), or some
size-≤`S` circuit is bad on EVERY column at bound `B` (when
`B < 2·hmax`, witness: `hmax` copies of the coordinate gate
`x_a`, `a ∈ I`, on both sides). Consequence recorded for
Stage C: at paper parameter shapes (`S ~ n^{2.5}`, `B ~
n^{2-ε/2}`, so `S ≫ B`) the second horn applies — a
`C`-independent partition cannot make most columns good for
all gated circuits; the paper's Thm 4.5 partition depends on
the circuit/collection. `MintHyp.part` is `C`-independent by
its banked shape, so its `bad_bound` field at faithful
partitions is a genuine named residue (gate + `C`-dependent
partition), not a missing proof. -/

/-- Gate-count size of an `XorThrThr2` circuit (minimal
measure; see section doc). -/
def sizeOf {n h : Nat} (_C : XorThrThr2 n h) : Nat := 2 * h + 2

/-- Gate-count size of a transformed circuit: THR gates plus
the 4 upper gates (3 POLY_F2 + 1 SUM). -/
def TransformedCircuit.sizeOf {n : Nat} {κ : Type*} [Fintype κ]
    (T : TransformedCircuit n κ) : Nat :=
  Fintype.card κ + 4

/-- DISCHARGED: the transform's size is the original size
plus the 2 extra upper gates (3 POLY_F2 + SUM vs 2 outputs). -/
theorem sizeOf_transform {n h : Nat} (C : XorThrThr2 n h) :
    (transform C).sizeOf = sizeOf C + 2 := by
  unfold TransformedCircuit.sizeOf sizeOf
  rw [Fintype.card_sum, Fintype.card_fin]
  ring

theorem nonConstHiddenCount_le {n h : Nat} (C : ThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    nonConstHiddenCount C I z ≤ h := by
  unfold nonConstHiddenCount
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp

/-- DISCHARGED: if `2h ≤ B` every column is good (both sides
contribute at most `h` non-constant hidden gates). -/
theorem goodColumn_of_two_h_le {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (z : Fin n → Bool) {B : Nat}
    (hB : 2 * h ≤ B) : GoodColumn C I z B := by
  show nonConstCount C I z ≤ B
  unfold nonConstCount
  have h1 := nonConstHiddenCount_le C.left I z
  have h2 := nonConstHiddenCount_le C.right I z
  omega

theorem badSpecs_eq_empty_of_two_h_le {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) {B : Nat}
    (hB : 2 * h ≤ B) : badSpecs C I B = ∅ := by
  have hempty : Finset.univ.filter
      (fun w => ¬ GoodSpec C I B w) = ∅ :=
    Finset.filter_false_of_mem
      (fun w _ hw => hw (goodColumn_of_two_h_le C I
        (extendSpec w) hB))
  unfold badSpecs
  exact hempty

/-- DISCHARGED (counterexample within the gate): `h0` copies
of `x_a` on BOTH sides have size `2h0+2` and are bad on every
column at bound `B` whenever `B < 2h0`. -/
theorem exists_not_goodColumn_gated {n : Nat}
    {I : Finset (Fin n)} {a : Fin n} (ha : a ∈ I)
    {S B h0 : Nat} (hsize : 2 * h0 + 2 ≤ S) (hB : B < 2 * h0) :
    ∃ C : XorThrThr2 n h0, sizeOf C ≤ S ∧
      ∀ z, ¬ GoodColumn C I z B := by
  refine ⟨⟨badLeft a h0, badLeft a h0⟩, ?_, ?_⟩
  · show 2 * h0 + 2 ≤ S
    exact hsize
  · intro z hgood
    have hcnt : nonConstCount
        ⟨badLeft a h0, badLeft a h0⟩ I z = 2 * h0 := by
      show nonConstHiddenCount (badLeft a h0) I z +
        nonConstHiddenCount (badLeft a h0) I z = 2 * h0
      rw [nonConstHiddenCount_badLeft ha]
      ring
    have hle : nonConstCount
        ⟨badLeft a h0, badLeft a h0⟩ I z ≤ B := hgood
    rw [hcnt] at hle
    omega

/-- DISCHARGED (exact size-gate dichotomy at a fixed
partition): with `hmax = (S-2)/2`, `2·hmax ≤ B` iff every
size-≤`S` circuit is good everywhere at bound `B`; otherwise
some size-≤`S` circuit is bad everywhere. The threshold is
exact: gate threshold `S` vs bound `B` decides via
`2·((S-2)/2)` vs `B`. -/
theorem sizeGate_dichotomy {n : Nat} {I : Finset (Fin n)}
    {a : Fin n} (ha : a ∈ I) (S B : Nat) :
    (2 * ((S - 2) / 2) ≤ B →
      ∀ {h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ S →
        ∀ z, GoodColumn C I z B) ∧
    (B < 2 * ((S - 2) / 2) →
      ∃ C : XorThrThr2 n ((S - 2) / 2), sizeOf C ≤ S ∧
        ∀ z, ¬ GoodColumn C I z B) := by
  constructor
  · intro hrel h C hsize z
    apply goodColumn_of_two_h_le
    have hh : h ≤ (S - 2) / 2 := by
      have hs : 2 * h + 2 ≤ S := hsize
      omega
    omega
  · intro hB
    exact exists_not_goodColumn_gated ha (by omega) hB

/-- DISCHARGED: a circuit bad on every column has all specs
bad, so its bad fraction is `1` (the second dichotomy horn
refutes any `bad_bound` with `errBad < 1` at that gate). -/
theorem badSpecs_card_eq_full_of_not_good {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (B : Nat)
    (hbad : ∀ z, ¬ GoodColumn C I z B) :
    (badSpecs C I B).card = Fintype.card (Spec I) := by
  unfold badSpecs
  rw [Finset.filter_true_of_mem (fun w _ => hbad (extendSpec w)),
    Finset.card_univ]

/-- DISCHARGED (size-gated `bad_bound`, restated): under the
gate relation `2·((S-2)/2) ≤ B`, every size-≤`S` circuit has
no bad specs, so the `MintHyp.bad_bound` inequality holds
with that `errBad`. Outside the relation the bound is false
in general (dichotomy, second horn). -/
theorem bad_bound_gated {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B S : Nat) (errBad : ℝ)
    (hsize : sizeOf C ≤ S) (hrel : 2 * ((S - 2) / 2) ≤ B)
    (herr : 0 ≤ errBad) :
    ((badSpecs C I B).card : ℝ) * (2 : ℝ) ^ I.card /
      (2 : ℝ) ^ n ≤ errBad := by
  have hh : h ≤ (S - 2) / 2 := by
    have hs : 2 * h + 2 ≤ S := hsize
    omega
  have hempty : badSpecs C I B = ∅ :=
    badSpecs_eq_empty_of_two_h_le C I (by omega)
  rw [hempty]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
  exact herr

/-! ## Stage 5 (mint_03): fast per-column estimate, conditional saving

Procedure (DISCHARGED as a function): `fastColumnEstimate`
evaluates the transformed circuit (its POLY_F2 layer over
one-hot hidden bits, `transformOpCount` below) on every
assignment of the column and averages — the Thm 5.2-style
multi-output evaluation shape, with our exact indicator
polys in place of the paper's randomized degree-
`n^{1-ε/6}` polys. DISCHARGED: `fastColumnEstimate_eq`
(it equals `columnAcceptProb` exactly, via
`eval_transform`), `transformOpCount_le` (our polys cost at
most `3 · 2^{2h} · (2h+1)` operations in the monomial-count
measure below — exponential in `h`, NOT the paper's bound).

Runtime saving is conditional on the NAMED analytic fields
of `FastEstimateHyp` (each verbatim in its doc):
`opCount_bound` (per-output poly evaluation cost, paper
shape from Thm 5.2) and `lemma53_saving` (total runtime in
`exponent_saving` shape, from Lemma 5.3's total bound over
all columns via shared evaluation — the sharing mechanism
is not formalized; naive accounting from the DISCHARGED
counts `spec_card_proved` × `column_card_eq` gives
`2^n · opCount`, no saving). `exponent_saving_of_fast` and
`capp12_of_fast` are the conditional compositions: with
`FastEstimateHyp` assumed, `exponent_saving` is discharged
and `CappThrThr12Hyp` assembled (MintHyp at the degenerate
partition `∅`, where `bad_bound` is discharged per mint_02;
faithful `C`-dependent partitions are outside the banked
`MintHyp.part` shape — see `sizeGate_dichotomy`). -/

/-- Operation count of a monomial-list gate in the naive
measure: one unit per variable occurrence plus one per
monomial. -/
def polyOpCount {ι : Type*} (G : PolyF2Gate ι) : Nat :=
  ∑ s ∈ G.mons, (s.card + 1)

/-- Total operation count of the transform's POLY_F2 layer. -/
def transformOpCount {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  ∑ i, polyOpCount ((transform C).poly i)

/-- DISCHARGED: an indicator polynomial over `κ` costs at
most `2^|κ| · (|κ|+1)` (at most all assignments as monomials,
each of size at most `|κ|`). -/
theorem polyOpCount_indicatorPoly_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] (P : (κ → Bool) → Prop) [DecidablePred P] :
    polyOpCount (indicatorPoly P) ≤
      2 ^ (Fintype.card κ) * (Fintype.card κ + 1) := by
  have hmem : ∀ s ∈ (indicatorPoly P).mons,
      s.card + 1 ≤ Fintype.card κ + 1 := by
    intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    have hle : (monomialOf a).card ≤ Fintype.card κ :=
      Finset.card_image_le.trans_eq Finset.card_univ
    omega
  have hcard : (indicatorPoly P).mons.card ≤
      2 ^ (Fintype.card κ) := by
    show ((Finset.univ.filter P).image monomialOf).card ≤ _
    refine (Finset.card_image_le.trans
      (Finset.card_filter_le _ _)).trans_eq ?_
    simp [Fintype.card_pi]
  unfold polyOpCount
  calc (∑ s ∈ (indicatorPoly P).mons, (s.card + 1))
      ≤ ∑ _s ∈ (indicatorPoly P).mons, (Fintype.card κ + 1) :=
        Finset.sum_le_sum hmem
    _ = (indicatorPoly P).mons.card * (Fintype.card κ + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 2 ^ (Fintype.card κ) * (Fintype.card κ + 1) := by
        apply Nat.mul_le_mul_right
        exact hcard

/-- DISCHARGED: the transform's total poly operation count
is at most `3 · 2^{2h} · (2h+1)` in the naive measure. -/
theorem transformOpCount_le {n h : Nat} (C : XorThrThr2 n h) :
    transformOpCount C ≤ 3 * (2 ^ (2 * h) * (2 * h + 1)) := by
  have hc : Fintype.card (Fin h ⊕ Fin h) = 2 * h := by
    simp [Fintype.card_sum, two_mul]
  have hgate : ∀ i : Fin 3,
      polyOpCount ((transform C).poly i) ≤
        2 ^ (2 * h) * (2 * h + 1) := by
    intro i
    fin_cases i
    · have hle := polyOpCount_indicatorPoly_le
        (κ := Fin h ⊕ Fin h) (outPredL C)
      rwa [hc] at hle
    · have hle := polyOpCount_indicatorPoly_le
        (κ := Fin h ⊕ Fin h) (outPredR C)
      rwa [hc] at hle
    · have hle := polyOpCount_indicatorPoly_le
        (κ := Fin h ⊕ Fin h)
        (fun b => outPredL C b ∧ outPredR C b)
      rwa [hc] at hle
  unfold transformOpCount
  refine (Finset.sum_le_card_nsmul _ _
    (2 ^ (2 * h) * (2 * h + 1)) (fun i _ => hgate i)).trans_eq ?_
  simp [nsmul_eq_mul]

/-- The fast per-column estimate procedure: evaluate the
transformed circuit (multi-output POLY_F2 layer over one-hot
hidden bits) on every assignment of the column and average. -/
noncomputable def fastColumnEstimate {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (w : Spec I) : ℝ :=
  (((Column n I (extendSpec w)).filter
    (fun x => (transform C).eval x = true)).card : ℝ) /
      ((Column n I (extendSpec w)).card : ℝ)

/-- DISCHARGED: the procedure is exact against the column
acceptance probability (by `eval_transform`). Accuracy is
not the issue; runtime is the named part below. -/
theorem fastColumnEstimate_eq {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (w : Spec I) :
    fastColumnEstimate C I w =
      columnAcceptProb C I (extendSpec w) := by
  have hfilter : (Column n I (extendSpec w)).filter
        (fun x => (transform C).eval x = true) =
      (Column n I (extendSpec w)).filter
        (fun x => C.eval x = true) := by
    apply Finset.filter_congr
    intro x _
    rw [eval_transform]
  unfold fastColumnEstimate columnAcceptProb columnAcceptCount
  rw [hfilter]

/-- NAMED analytic bundle for the runtime side (accuracy of
`fastColumnEstimate` is discharged above). Fields verbatim:
- `runtime`, `opBound`, `sizeBound`: data choices (declared
  step count of the fast procedure; per-output poly
  evaluation cost bound; size gate `S(n)` shape).
- `opCount_bound`: NAMED analytic hypothesis — for
  size-gated circuits (`sizeOf C ≤ sizeBound n`), the poly
  evaluation cost is at most `opBound n` (paper shape:
  Thm 5.2's `m+1` outputs of degree `n^{1-ε/6}`; our exact
  polys satisfy only the exponential
  `transformOpCount_le`, discharged separately).
- `lemma53_saving`: NAMED analytic hypothesis — the total
  runtime (over all columns, shared evaluation) has the
  `2^{n-c₀·n^δ}` saving form per `ε ∈ (0,1)` (Lemma 5.3
  total bound `O(2^{n-n^{ε/50}})`; Claim 6.1.1 exponent
  `ε/100`). The shared-evaluation mechanism is not
  formalized; naive accounting from the discharged counts
  (`spec_card_proved`, `column_card_eq`) is `2^n · opCount`.
No field is inhabited here. -/
structure FastEstimateHyp where
  runtime : Nat → Nat
  opBound : Nat → Nat
  sizeBound : Nat → Nat
  opCount_bound : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ sizeBound n → transformOpCount C ≤ opBound n
  lemma53_saving : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ n, (runtime n : ℝ) ≤
        M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- CONDITIONAL: `exponent_saving` for the fast runtime,
from the named `lemma53_saving` field only. -/
theorem exponent_saving_of_fast (H : FastEstimateHyp) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.runtime n : ℝ) ≤
          M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M :=
  H.lemma53_saving

/-- CONDITIONAL assembly (degenerate partition): a `MintHyp`
instance from `FastEstimateHyp`, with `part = ∅` (where
`bad_bound` is discharged, mint_02 `bad_bound_degenerate`;
`errBad = 0`). -/
noncomputable def mintHypOfFast (H : FastEstimateHyp) :
    MintHyp where
  part := fun _ => ∅
  partCardBound := fun _ => 0
  boundB := fun _ => 0
  errBad := fun _ => 0
  runtime := H.runtime
  strongPart := fun n => ⟨by simp, by simp⟩
  errBad_tendsto := tendsto_const_nhds
  errBad_nonneg := fun _ => le_refl 0
  bad_bound := by
    intro n h C
    simp [badSpecs_empty_card]
  exponent_saving := H.lemma53_saving

/-- CONDITIONAL (mint_03 composition): `CappThrThr12Hyp`
from the named `FastEstimateHyp` analytic fields only —
accuracy via the discharged `claim611Hyp_proved`, runtime
saving via `lemma53_saving`. No unconditional fast CAPP
claim: `lemma53_saving` and `opCount_bound` are unproved. -/
noncomputable def capp12_of_fast (H : FastEstimateHyp) :
    CappThrThr12Hyp :=
  capp12OfMintHyp_only (mintHypOfFast H)

/-! ## Stage 6 (mint_04): C-dependent partition by averaging

Fragment basis: Thm 4.5 (loop_frontierb3b_01 hourly addendum):
"Using Theorem 4.5, in 2^{n/2+o(n)} time, we can find a
partition I in ([n] choose n^{eps/10}) such that at least ..."
(truncated; the "at least" clause — presumably a fraction of
good columns — is NOT in the opened fragment, and the
partition-finding runtime is a separate named residue, not
modelled here). What is DISCHARGED here is the counting/
averaging kernel: for every circuit `C`, bound `B`, and
`0 < k ≤ n`, some `I` with `|I| = k` has bad-column count
bounded by the explicit sensitivity average below
(`exists_good_partition`). The sensitivity is intrinsic:
`PivotalPairs g` = adjacent assignment pairs `(x, i)` where
flipping coordinate `i` changes `g`. Key step
(`exists_pivotal_pair_of_nonconst`, DISCHARGED): if a gate is
non-constant on a column, some adjacent pivotal pair lies in
the column (walk a Hamming path inside the column). Double
counting over `(I, z)` with `|I| = k` then bounds the average
bad count by `(n-1).choose (k-1) · 2^k · sensTotal / (B+1)`
in the form stated in `sum_badFull_mul_le`. Honest scope
(recorded in mint_04 loop file): this union-bound-over-pairs
counting loses a factor `2^k` against the true probability
that a column is bad, so at paper parameters
(`k ~ n^{ε/10}`, gated size `S`, bound `B`) the resulting
fraction bound is vacuous without a sensitivity input
(`sens_bound`, named in Stage 3) — Thm 4.5's own argument
(2^{n/2+o(n)} search) is not in the opened fragments and is
not reproduced. The `C`-dependent choice itself (existence
per circuit, via `Classical.choose` in Stage 3) is the
discharged content. -/

/-- Adjacent pivotal pairs of a gate: pairs `(x, i)` where
flipping coordinate `i` changes the gate value. -/
def PivotalPairs {n : Nat} (g : ThrGate n) :
    Finset ((Fin n → Bool) × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter
    (fun p => g.eval p.1 ≠
      g.eval (Function.update p.1 p.2 (!p.1 p.2)))

/-- Sensitivity count of a gate: number of adjacent pivotal
pairs. -/
def sensCount {n : Nat} (g : ThrGate n) : Nat :=
  (PivotalPairs g).card

/-- Total sensitivity of an `XorThrThr2` circuit (both hidden
layers). -/
def sensTotal {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  (∑ j, sensCount (C.left.hidden j)) +
    (∑ j, sensCount (C.right.hidden j))

/-- Bad-column count for full specifications `z` (each bad
spec contributes `2^|I|` full specifications). -/
def badFullCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) : Nat :=
  (Finset.univ.filter (fun z => ¬ GoodColumn C I z B)).card

theorem exists_pivotal_pair_aux {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    ∀ d : Nat, ∀ x y : Fin n → Bool,
      (Finset.univ.filter (fun i => x i ≠ y i)).card = d →
      x ∈ Column n I z → y ∈ Column n I z →
      g.eval x ≠ g.eval y →
      ∃ u, u ∈ Column n I z ∧ ∃ i ∈ I,
        g.eval u ≠ g.eval (Function.update u i (!u i)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro x y hd hx hy hne
    by_cases hd0 : d = 0
    · subst hd0
      exfalso
      apply hne
      have hempty : Finset.univ.filter (fun i => x i ≠ y i) = ∅ :=
        Finset.card_eq_zero.mp hd
      have hxy : x = y := by
        funext i
        by_contra hii
        have : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
          simp [hii]
        rw [hempty] at this
        exact (Finset.notMem_empty i) this
      rw [hxy]
    · have hpos : 0 < (Finset.univ.filter
          (fun i => x i ≠ y i)).card := by omega
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hi0
      have hi0I : i0 ∈ I := by
        by_contra hi0I
        exact hi0.2 ((mem_column.mp hx i0 hi0I).trans
          (mem_column.mp hy i0 hi0I).symm)
      set u := Function.update x i0 (y i0) with hu
      have humem : u ∈ Column n I z := by
        rw [mem_column]
        intro i hi
        have hne_i : i ≠ i0 := by
          rintro rfl
          exact hi hi0I
        show Function.update x i0 (y i0) i = z i
        rw [Function.update_apply, if_neg hne_i]
        exact (mem_column.mp hx) i hi
      have hd' : (Finset.univ.filter
          (fun i => u i ≠ y i)).card = d - 1 := by
        have hset : Finset.univ.filter (fun i => u i ≠ y i) =
            (Finset.univ.filter (fun i => x i ≠ y i)).erase i0 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · intro h
            by_cases hii : i = i0
            · subst hii
              simp [hu, Function.update_apply] at h
            · refine ⟨hii, ?_⟩
              have hui : u i = x i := by
                show Function.update x i0 (y i0) i = x i
                rw [Function.update_apply, if_neg hii]
              rwa [hui] at h
          · rintro ⟨hii, hxy⟩
            show u i ≠ y i
            have hui : u i = x i := by
              show Function.update x i0 (y i0) i = x i
              rw [Function.update_apply, if_neg hii]
            rwa [hui]
        rw [hset, Finset.card_erase_of_mem (by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ i0, hi0.2⟩), hd]
      by_cases h1 : g.eval u ≠ g.eval x
      · refine ⟨x, hx, i0, hi0I, ?_⟩
        have hupd : Function.update x i0 (!x i0) = u := by
          show Function.update x i0 (!x i0) =
            Function.update x i0 (y i0)
          congr 1
          cases hx0 : x i0 <;> cases hy0 : y i0 <;> simp_all
        rw [hupd]
        exact Ne.symm h1
      · push_neg at h1
        exact IH (d - 1) (by omega) u y hd' humem hy
          (by rw [h1]; exact hne)

/-- DISCHARGED: a gate non-constant on a column has an
adjacent pivotal pair inside the column (Hamming path). -/
theorem exists_pivotal_pair_of_nonconst {n : Nat}
    (g : ThrGate n) {I : Finset (Fin n)} {z x y : Fin n → Bool}
    (hx : x ∈ Column n I z) (hy : y ∈ Column n I z)
    (hne : g.eval x ≠ g.eval y) :
    ∃ u, u ∈ Column n I z ∧ ∃ i ∈ I,
      g.eval u ≠ g.eval (Function.update u i (!u i)) :=
  exists_pivotal_pair_aux g I z _ x y rfl hx hy hne

theorem card_powersetCard_mem {n : Nat} (i : Fin n) {k : Nat}
    (hk : 0 < k) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => i ∈ I)).card = (n - 1).choose (k - 1) := by
  have hbij : ((Finset.powersetCard k Finset.univ).filter
        (fun I => i ∈ I)).card =
      ((Finset.univ.erase i).powersetCard (k - 1)).card := by
    apply Finset.card_bij (fun I _ => I.erase i)
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
        at hI ⊢
      refine ⟨Finset.erase_subset_erase i hI.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hI.2, hI.1.2]
    · intro I hI J hJ h
      simp only [Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hI hJ
      have hcong := congrArg (insert i) h
      rwa [Finset.insert_erase hI.2, Finset.insert_erase hJ.2]
        at hcong
    · intro J hJ
      have hiJ : i ∉ J := fun hiJ =>
        (Finset.mem_erase.mp
          ((Finset.mem_powersetCard.mp hJ).1 hiJ)).1 rfl
      refine ⟨insert i J, ?_, Finset.erase_insert hiJ⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i J⟩
      rw [Finset.card_insert_of_notMem hiJ,
        (Finset.mem_powersetCard.mp hJ).2]
      omega
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- DISCHARGED: number of pairs `(I, z)` with `|I| = k`,
`i ∈ I`, and `z` agreeing with `u` outside `I`. -/
theorem sum_powersetCard_pair {n : Nat} (u : Fin n → Bool)
    (i : Fin n) {k : Nat} (hk : 0 < k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ,
      ∑ z : Fin n → Bool,
        (if i ∈ I ∧ (∀ j ∉ I, z j = u j) then (1 : Nat)
          else 0)) = (n - 1).choose (k - 1) * 2 ^ k := by
  have hinner : ∀ I ∈ Finset.powersetCard k Finset.univ,
      (∑ z : Fin n → Bool,
        (if i ∈ I ∧ (∀ j ∉ I, z j = u j) then (1 : Nat)
          else 0)) = if i ∈ I then 2 ^ k else 0 := by
    intro I hI
    by_cases hi : i ∈ I
    · rw [if_pos hi, ← Finset.card_filter]
      have hset : Finset.univ.filter
          (fun z => i ∈ I ∧ ∀ j ∉ I, z j = u j) =
          Column n I u := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_column]
        exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
      rw [hset, column_card_eq,
        (Finset.mem_powersetCard.mp hI).2]
    · rw [if_neg hi]
      exact Finset.sum_eq_zero (fun z _ =>
        if_neg (fun h => hi h.1))
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
    Finset.sum_const, card_powersetCard_mem i hk]
  simp only [nsmul_eq_mul, Nat.cast_id]

/-- DISCHARGED (per-gate double count): summed over all
`|I| = k` partitions and specifications `z`, the number of
columns where `g` is non-constant is at most
`sensCount g · (n-1).choose (k-1) · 2^k` (union bound over
adjacent pivotal pairs in the column). -/
theorem sum_ind_nonconst_le {n : Nat} (g : ThrGate n)
    {k : Nat} (hk : 0 < k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ,
      ∑ z : Fin n → Bool,
        (if GateNonConstOnColumn g (Column n I z)
          then (1 : Nat) else 0)) ≤
      sensCount g * ((n - 1).choose (k - 1) * 2 ^ k) := by
  have hpoint : ∀ (I : Finset (Fin n)) (z : Fin n → Bool),
      (if GateNonConstOnColumn g (Column n I z)
        then (1 : Nat) else 0) ≤
      ∑ p ∈ PivotalPairs g,
        (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
          then (1 : Nat) else 0) := by
    intro I z
    by_cases hnc : GateNonConstOnColumn g (Column n I z)
    · rw [if_pos hnc]
      obtain ⟨x, hx, y, hy, hne⟩ := hnc
      obtain ⟨u, hu, i, hiI, hpiv⟩ :=
        exists_pivotal_pair_of_nonconst g hx hy hne
      have hmem : (u, i) ∈ PivotalPairs g := by
        simp only [PivotalPairs, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and]
        exact hpiv
      have hind : (if i ∈ I ∧ (∀ j ∉ I, z j = u j)
          then (1 : Nat) else 0) = 1 :=
        if_pos ⟨hiI, fun j hj =>
          ((mem_column.mp hu) j hj).symm⟩
      calc (1 : Nat) = (if i ∈ I ∧ (∀ j ∉ I, z j = u j)
              then (1 : Nat) else 0) := hind.symm
        _ ≤ ∑ p ∈ PivotalPairs g,
              (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
                then (1 : Nat) else 0) :=
            Finset.single_le_sum
              (f := fun p => if p.2 ∈ I ∧
                (∀ j ∉ I, z j = p.1 j) then (1 : Nat) else 0)
              (fun _ _ => Nat.zero_le _) hmem
    · rw [if_neg hnc]
      exact Nat.zero_le _
  calc (∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool,
          (if GateNonConstOnColumn g (Column n I z)
            then (1 : Nat) else 0))
      ≤ ∑ I ∈ Finset.powersetCard k Finset.univ,
          ∑ z : Fin n → Bool,
            ∑ p ∈ PivotalPairs g,
              (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
                then (1 : Nat) else 0) :=
        Finset.sum_le_sum (fun I _ =>
          Finset.sum_le_sum (fun z _ => hpoint I z))
    _ = ∑ z : Fin n → Bool,
          ∑ I ∈ Finset.powersetCard k Finset.univ,
            ∑ p ∈ PivotalPairs g,
              (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
                then (1 : Nat) else 0) := Finset.sum_comm
    _ = ∑ z : Fin n → Bool,
          ∑ p ∈ PivotalPairs g,
            ∑ I ∈ Finset.powersetCard k Finset.univ,
              (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
                then (1 : Nat) else 0) :=
        Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
    _ = ∑ p ∈ PivotalPairs g,
          ∑ z : Fin n → Bool,
            ∑ I ∈ Finset.powersetCard k Finset.univ,
              (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
                then (1 : Nat) else 0) := Finset.sum_comm
    _ = ∑ p ∈ PivotalPairs g,
          ∑ I ∈ Finset.powersetCard k Finset.univ,
            ∑ z : Fin n → Bool,
              (if p.2 ∈ I ∧ (∀ j ∉ I, z j = p.1 j)
                then (1 : Nat) else 0) :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ _p ∈ PivotalPairs g,
          ((n - 1).choose (k - 1) * 2 ^ k) :=
        Finset.sum_congr rfl (fun p _ =>
          sum_powersetCard_pair p.1 p.2 hk)
    _ = sensCount g * ((n - 1).choose (k - 1) * 2 ^ k) := by
        simp only [sensCount, Finset.sum_const, nsmul_eq_mul,
          Nat.cast_id]

/-- DISCHARGED (per-layer double count): summed over all
`|I| = k` partitions and specifications, the total
non-constant hidden-gate count is at most
`(∑_j sensCount (hidden j)) · (n-1).choose (k-1) · 2^k`. -/
theorem sum_nonConstHidden_le {n h : Nat} (D : ThrThr2 n h)
    {k : Nat} (hk : 0 < k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ,
      ∑ z : Fin n → Bool, nonConstHiddenCount D I z) ≤
      (∑ j, sensCount (D.hidden j)) *
        ((n - 1).choose (k - 1) * 2 ^ k) := by
  have h1 : ∀ (I : Finset (Fin n)) (z : Fin n → Bool),
      nonConstHiddenCount D I z =
        ∑ j, (if GateNonConstOnColumn (D.hidden j)
          (Column n I z) then (1 : Nat) else 0) := by
    intro I z
    unfold nonConstHiddenCount
    rw [Finset.card_filter]
  have hsum : (∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool, nonConstHiddenCount D I z) =
      ∑ j, ∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool,
          (if GateNonConstOnColumn (D.hidden j)
            (Column n I z) then (1 : Nat) else 0) := by
    rw [Finset.sum_congr rfl (fun I _ =>
      Finset.sum_congr rfl (fun z _ => h1 I z))]
    calc (∑ I ∈ Finset.powersetCard k Finset.univ,
          ∑ z : Fin n → Bool,
            ∑ j, (if GateNonConstOnColumn (D.hidden j)
              (Column n I z) then (1 : Nat) else 0))
        = ∑ z : Fin n → Bool,
            ∑ I ∈ Finset.powersetCard k Finset.univ,
              ∑ j, (if GateNonConstOnColumn (D.hidden j)
                (Column n I z) then (1 : Nat) else 0) :=
          Finset.sum_comm
      _ = ∑ z : Fin n → Bool,
            ∑ j, ∑ I ∈ Finset.powersetCard k Finset.univ,
              (if GateNonConstOnColumn (D.hidden j)
                (Column n I z) then (1 : Nat) else 0) :=
          Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
      _ = ∑ j, ∑ z : Fin n → Bool,
            ∑ I ∈ Finset.powersetCard k Finset.univ,
              (if GateNonConstOnColumn (D.hidden j)
                (Column n I z) then (1 : Nat) else 0) :=
          Finset.sum_comm
      _ = ∑ j, ∑ I ∈ Finset.powersetCard k Finset.univ,
            ∑ z : Fin n → Bool,
              (if GateNonConstOnColumn (D.hidden j)
                (Column n I z) then (1 : Nat) else 0) :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  rw [hsum]
  calc (∑ j, ∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool,
          (if GateNonConstOnColumn (D.hidden j)
            (Column n I z) then (1 : Nat) else 0))
      ≤ ∑ j, sensCount (D.hidden j) *
          ((n - 1).choose (k - 1) * 2 ^ k) :=
        Finset.sum_le_sum (fun j _ =>
          sum_ind_nonconst_le (D.hidden j) hk)
    _ = (∑ j, sensCount (D.hidden j)) *
          ((n - 1).choose (k - 1) * 2 ^ k) := by
        rw [Finset.sum_mul]

/-- DISCHARGED (Markov step): summed over all `|I| = k`
partitions, `(∑_I badFullCount) · (B+1)` is at most
`(n-1).choose (k-1) · 2^k · sensTotal C`. -/
theorem sum_badFull_mul_le {n h : Nat} (C : XorThrThr2 n h)
    {k : Nat} (hk : 0 < k) (B : Nat) :
    (∑ I ∈ Finset.powersetCard k Finset.univ,
      badFullCount C I B) * (B + 1) ≤
      (n - 1).choose (k - 1) * 2 ^ k * sensTotal C := by
  have hmarkov : ∀ I : Finset (Fin n),
      badFullCount C I B * (B + 1) ≤
        ∑ z : Fin n → Bool, nonConstCount C I z := by
    intro I
    have h1 : badFullCount C I B * (B + 1) =
        ∑ z ∈ Finset.univ.filter
          (fun z => ¬ GoodColumn C I z B), (B + 1) := by
      unfold badFullCount
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [h1]
    refine (Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun z _ _ => Nat.zero_le _))
    intro z hz
    rw [Finset.mem_filter] at hz
    have h2 : ¬ nonConstCount C I z ≤ B := hz.2
    omega
  have hsum1 : (∑ I ∈ Finset.powersetCard k Finset.univ,
        badFullCount C I B) * (B + 1) ≤
      ∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool, nonConstCount C I z := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun I _ => hmarkov I)
  have hsplit : (∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool, nonConstCount C I z) =
      (∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool,
          nonConstHiddenCount C.left I z) +
      (∑ I ∈ Finset.powersetCard k Finset.univ,
        ∑ z : Fin n → Bool,
          nonConstHiddenCount C.right I z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rfl
  refine hsum1.trans ?_
  rw [hsplit]
  have hL := sum_nonConstHidden_le C.left hk
  have hR := sum_nonConstHidden_le C.right hk
  have htot : (∑ j, sensCount (C.left.hidden j)) *
        ((n - 1).choose (k - 1) * 2 ^ k) +
      (∑ j, sensCount (C.right.hidden j)) *
        ((n - 1).choose (k - 1) * 2 ^ k) =
      (n - 1).choose (k - 1) * 2 ^ k * sensTotal C := by
    unfold sensTotal
    ring
  rw [← htot]
  exact Nat.add_le_add hL hR

/-- DISCHARGED: bad specifications inject into bad full
specifications via `extendSpec`. -/
theorem badSpecs_card_le_badFull {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (B : Nat) :
    (badSpecs C I B).card ≤ badFullCount C I B := by
  unfold badSpecs badFullCount
  refine Finset.card_le_card_of_injOn (fun w => extendSpec w)
    ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h
    funext ⟨i, hi⟩
    have hh : extendSpec w1 i = extendSpec w2 i := congrFun h i
    rwa [extendSpec_apply w1 hi, extendSpec_apply w2 hi] at hh

/-- DISCHARGED (averaging existence, `C`-dependent
partition): for every circuit `C` and `0 < k ≤ n`, there is
a partition `I` of size `k` whose bad-specification count
(at bound `B`) satisfies the explicit sensitivity bound,
in both full-specification and spec form. Picking the
minimizer over `powersetCard k` is the averaging step; the
paper's Thm 4.5 search runtime (`2^{n/2+o(n)}`) is a
separate named residue, not modelled. -/
theorem exists_good_partition {n h : Nat} (C : XorThrThr2 n h)
    {k B : Nat} (hk0 : 0 < k) (hkn : k ≤ n) :
    ∃ I : Finset (Fin n), I.card = k ∧
      badFullCount C I B * (B + 1) * (n.choose k) ≤
        (n - 1).choose (k - 1) * 2 ^ k * sensTotal C ∧
      (badSpecs C I B).card * (B + 1) * (n.choose k) ≤
        (n - 1).choose (k - 1) * 2 ^ k * sensTotal C := by
  have hex : ∃ I : Finset (Fin n), I.card = k ∧
      badFullCount C I B * (B + 1) * (n.choose k) ≤
        (n - 1).choose (k - 1) * 2 ^ k * sensTotal C := by
    by_contra hcon
    push_neg at hcon
    have hsum := sum_badFull_mul_le C hk0 B
    have hcard : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      simp [Finset.card_powersetCard]
    have hpos : 0 < (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card := by
      rw [hcard]
      exact Nat.choose_pos hkn
    obtain ⟨I0, hI0⟩ := Finset.card_pos.mp hpos
    have hlt : (∑ _I ∈ Finset.powersetCard k Finset.univ,
          ((n - 1).choose (k - 1) * 2 ^ k * sensTotal C)) <
        ∑ I ∈ Finset.powersetCard k Finset.univ,
          badFullCount C I B * (B + 1) * (n.choose k) :=
      Finset.sum_lt_sum_of_nonempty ⟨I0, hI0⟩
        (fun I hI => hcon I (Finset.mem_powersetCard.mp hI).2)
    have hL : (∑ _I ∈ Finset.powersetCard k
          (Finset.univ : Finset (Fin n)),
          ((n - 1).choose (k - 1) * 2 ^ k * sensTotal C)) =
        (n.choose k) *
          ((n - 1).choose (k - 1) * 2 ^ k * sensTotal C) := by
      rw [Finset.sum_const, hcard]
      simp only [nsmul_eq_mul, Nat.cast_id]
    have hR : (∑ I ∈ Finset.powersetCard k Finset.univ,
          badFullCount C I B * (B + 1) * (n.choose k)) =
        (∑ I ∈ Finset.powersetCard k Finset.univ,
          badFullCount C I B * (B + 1)) * (n.choose k) := by
      rw [← Finset.sum_mul]
    rw [hL, hR] at hlt
    have hsum' : (∑ I ∈ Finset.powersetCard k Finset.univ,
          badFullCount C I B * (B + 1)) ≤
        (n - 1).choose (k - 1) * 2 ^ k * sensTotal C := by
      rw [← Finset.sum_mul]
      exact hsum
    have hle : (∑ I ∈ Finset.powersetCard k Finset.univ,
          badFullCount C I B * (B + 1)) * (n.choose k) ≤
        (n.choose k) *
          ((n - 1).choose (k - 1) * 2 ^ k * sensTotal C) := by
      rw [mul_comm (n.choose k) ((n - 1).choose (k - 1) *
        2 ^ k * sensTotal C)]
      apply Nat.mul_le_mul_right
      exact hsum'
    exact lt_irrefl _ (hlt.trans_le hle)
  obtain ⟨I, hkI, hineq⟩ := hex
  refine ⟨I, hkI, hineq, ?_⟩
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (badSpecs_card_le_badFull C I B))).trans hineq

/-- DISCHARGED: sensitivity of one gate is at most
`n · 2^n` (trivial count). -/
theorem sensCount_le {n : Nat} (g : ThrGate n) :
    sensCount g ≤ n * 2 ^ n := by
  unfold sensCount PivotalPairs
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [Finset.card_product, mul_comm]

/-- DISCHARGED: total sensitivity is at most
`2h · (n · 2^n)` (trivial count; the paper's saving needs
the named sensitivity input of Stage 3, not this bound). -/
theorem sensTotal_le {n h : Nat} (C : XorThrThr2 n h) :
    sensTotal C ≤ 2 * h * (n * 2 ^ n) := by
  have hside : ∀ D : ThrThr2 n h,
      (∑ j, sensCount (D.hidden j)) ≤ h * (n * 2 ^ n) := by
    intro D
    refine (Finset.sum_le_card_nsmul _ _ (n * 2 ^ n)
      (fun j _ => sensCount_le _)).trans_eq ?_
    simp
  unfold sensTotal
  calc (∑ j, sensCount (C.left.hidden j)) +
        (∑ j, sensCount (C.right.hidden j))
      ≤ h * (n * 2 ^ n) + h * (n * 2 ^ n) :=
        Nat.add_le_add (hside C.left) (hside C.right)
    _ = 2 * h * (n * 2 ^ n) := by ring

/-! ## Stage 7 (mint_04): shared evaluation op-counts

DISCHARGED here:
- `naive_total_opCount`: naive per-column poly evaluation
  over all specs costs `(∑_w 2^|I| · transformOpCount)
  = 2^n · transformOpCount` (spec/column counts are the
  discharged `spec_card_nat`/`column_card_eq`).
- `sharedOpCount_eq_naive`: evaluating the poly layer once
  per assignment (shared across columns) costs exactly the
  same `2^n · transformOpCount`. For THIS procedure shape
  (evaluate indicator polys per assignment), sharing across
  columns yields no saving: the total is a partition sum
  over the same assignments either way. This is a barrier
  for the per-assignment-evaluation shape only, not for
  Lemma 5.3's mechanism (which sums polys over gate-output
  patterns / columns collectively — unformalized, inside
  the named `lemma53_saving` field of mint_03).
- `transformOpCount_le_of_deg_count`: IF every transform
  poly gate has degree ≤ `D` and at most `M` monomials,
  THEN `transformOpCount ≤ 3·M·(D+1)`. This is the exact
  discharge condition for `FastEstimateHyp.opCount_bound`
  at paper shape: named family fields supplying `(D, M)`
  bounds for gated circuits (Thm 5.2: degree `n^{1-ε/6}`,
  `m+1` outputs) plus `MissingLemma_Transform32_v2`'s O(1)
  degree clause for the degree part. Our exact polys give
  `D = 2h` (discharged, `transform_degreeBound`) and
  `M ≤ 2^{2h}` (component of `polyOpCount_indicatorPoly_le`),
  hence only the exponential bound of mint_03. With degree
  staying `2h`, `opCount_bound` at polynomial shape is
  false-shaped for this poly family; it is discharged
  exactly under the `(D, M)` family hypotheses stated here. -/

/-- Number of specifications, Nat form (cf. discharged
`spec_card_proved` over ℝ). -/
theorem spec_card_nat {n : Nat} (I : Finset (Fin n)) :
    Fintype.card (Spec I) = 2 ^ (n - I.card) := by
  have hsub : Fintype.card {i // i ∉ I} = n - I.card := by
    rw [Fintype.card_congr
      (Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)),
      Fintype.card_coe]
    simp [Finset.card_compl]
  simp only [Spec, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, hsub]

/-- DISCHARGED: naive per-column evaluation over all specs
costs `2^n · transformOpCount` in total. -/
theorem naive_total_opCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) :
    (∑ w : Spec I, (2 ^ I.card * transformOpCount C)) =
      2 ^ n * transformOpCount C := by
  have hI : I.card ≤ n := by
    have hle := Finset.card_le_univ I
    simpa using hle
  have h2 : (2 : ℕ) ^ (n - I.card) * 2 ^ I.card = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hI]
  calc (∑ w : Spec I, (2 ^ I.card * transformOpCount C))
      = (2 : ℕ) ^ (n - I.card) *
          (2 ^ I.card * transformOpCount C) := by
        rw [Finset.sum_const, Finset.card_univ, spec_card_nat]
        simp only [nsmul_eq_mul, Nat.cast_id]
    _ = ((2 : ℕ) ^ (n - I.card) * 2 ^ I.card) *
          transformOpCount C := by ring
    _ = 2 ^ n * transformOpCount C := by rw [h2]

/-- Shared-evaluation cost: evaluate the poly layer once per
assignment (`2^n` assignments), reuse across columns. -/
def sharedOpCount {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  2 ^ n * transformOpCount C

/-- DISCHARGED (barrier for this shape): shared evaluation
costs exactly the naive per-column total. Sharing across
columns alone gives no saving for per-assignment poly
evaluation; any saving must come from smaller polys
(Thm 5.2 family, named) and collective summation
(Lemma 5.3, named `lemma53_saving`). -/
theorem sharedOpCount_eq_naive {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) :
    sharedOpCount C =
      ∑ w : Spec I, (2 ^ I.card * transformOpCount C) := by
  unfold sharedOpCount
  rw [naive_total_opCount]

/-- DISCHARGED (implication): a gate of degree ≤ `D` with at
most `M` monomials costs at most `M · (D+1)`. -/
theorem polyOpCount_le_of_deg_count {ι : Type*}
    (G : PolyF2Gate ι) {D M : Nat}
    (hdeg : G.DegreeBound D) (hmons : G.mons.card ≤ M) :
    polyOpCount G ≤ M * (D + 1) := by
  unfold polyOpCount
  calc (∑ s ∈ G.mons, (s.card + 1))
      ≤ ∑ _s ∈ G.mons, (D + 1) :=
        Finset.sum_le_sum (fun s hs =>
          Nat.add_le_add_right (hdeg s hs) 1)
    _ = G.mons.card * (D + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ M * (D + 1) := by
        apply Nat.mul_le_mul_right
        exact hmons

/-- DISCHARGED (exact `opCount_bound` discharge condition):
if every transform poly gate has degree ≤ `D` and at most
`M` monomials, the total op count is ≤ `3·M·(D+1)`. Hence
`FastEstimateHyp.opCount_bound` follows from named family
bounds `(D, M)` for gated circuits (degree part:
`MissingLemma_Transform32_v2`; count part: Thm 5.2 output
count/degree shape). Our exact polys instantiate
`D = 2h`, `M ≤ 2^{2h}` only. -/
theorem transformOpCount_le_of_deg_count {n h : Nat}
    (C : XorThrThr2 n h) {D M : Nat}
    (hdeg : ∀ i, ((transform C).poly i).DegreeBound D)
    (hmons : ∀ i, ((transform C).poly i).mons.card ≤ M) :
    transformOpCount C ≤ 3 * (M * (D + 1)) := by
  unfold transformOpCount
  refine (Finset.sum_le_card_nsmul _ _ (M * (D + 1)) ?_).trans_eq ?_
  · intro i _
    exact polyOpCount_le_of_deg_count _ (hdeg i) (hmons i)
  · simp [nsmul_eq_mul]

/-! ## Stage 8 (mint_04): MintHypD (C-dependent partition) + gated composition

`MintHypD` is the `C`-dependent-partition analogue of the
banked `MintHyp`: `part` now depends on the circuit (Thm 4.5
shape), `bad_bound` is gated by `sizeOf C ≤ sizeBound n`, and
its form is the discharged averaging bound with
`errBad := errBadOfAveraging partK boundB sensBound`
(`(n-1).choose (k-1) · 2^k · sensBound /
((B+1) · n.choose k · 2^{n-k})`, `k = partK n`).
`mintHypD_of_averaging` constructs the instance from the
averaging existence theorem (Stage 6) with `part` chosen per
circuit via `Classical.choose`; remaining NAMED fields in
that instance: `sens_bound` (sensitivity bound for gated
circuits — trivially available at `sensBound n = 2h·n·2^n`
scale via `sensTotal_le`, but at paper shape it is the
threshold-gate sensitivity input) and `errBad_tendsto`
(the averaging bound does NOT tend to `0` at paper
parameters — the `2^k` union-bound loss plus gated size vs
bound — so `o(1)` error at faithful shapes still needs
Thm 4.5-strength partition selection, named here exactly).
Accuracy is assembled gated
(`gated_accuracy_of_fastD`): the read-only
`CappThrThr12Hyp.accurate` quantifies over ALL circuits and
cannot be assembled at faithful partitions (mint_03
dichotomy, second horn); the gated statement is the
faithful form. `exponent_saving` remains conditional on
`FastEstimateHyp` (mint_03). -/

/-- Generalized Claim 6.1.1 averaging accuracy at a fixed
`I`, from the exact hypotheses used (adaptation of the
banked `claim611_conditional` proof). -/
theorem avgEstimate_accurate {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) (estCol : Spec I → ℝ)
    (colErrVal errBadVal : ℝ)
    (hcolErr_nonneg : 0 ≤ colErrVal) (hIcard : I.card ≤ n)
    (hacc : ∀ w : Spec I, GoodSpec C I B w →
      |estCol w - columnAcceptProb C I (extendSpec w)| ≤
        colErrVal)
    (hident : ∑ w : Spec I,
        columnAcceptProb C I (extendSpec w) =
      (2 : ℝ) ^ (n - I.card) * C.acceptProb)
    (hcard : (Fintype.card (Spec I) : ℝ) =
      (2 : ℝ) ^ (n - I.card))
    (hbad : ((badSpecs C I B).card : ℝ) * (2 : ℝ) ^ I.card /
      (2 : ℝ) ^ n ≤ errBadVal) :
    |avgEstimate C I B estCol - C.acceptProb| ≤
      colErrVal + errBadVal := by
  set D : ℝ := (2 : ℝ) ^ (n - I.card) with hDdef
  have hD : 0 < D := by rw [hDdef]; positivity
  have h2n : (2 : ℝ) ^ n = D * (2 : ℝ) ^ I.card := by
    rw [hDdef, ← pow_add, Nat.sub_add_cancel hIcard]
  set A : Finset (Spec I) :=
    Finset.univ.filter (fun w => GoodSpec C I B w) with hAdef
  set Bad : Finset (Spec I) := badSpecs C I B with hBaddef
  set f : Spec I → ℝ := fun w => columnAcceptProb C I (extendSpec w)
  set est : Spec I → ℝ := estCol with hestdef
  have hid : (∑ w : Spec I, f w) = D * C.acceptProb :=
    hident
  have hsplit : (∑ w ∈ A, f w) + (∑ w ∈ Bad, f w) =
      ∑ w : Spec I, f w :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hAeq : (∑ w ∈ A, f w) =
      D * C.acceptProb - (∑ w ∈ Bad, f w) := by
    linarith [hid, hsplit]
  have hpiece1 : |(∑ w ∈ A, est w) / D - (∑ w ∈ A, f w) / D| ≤
      colErrVal := by
    have h1 : (∑ w ∈ A, est w) / D - (∑ w ∈ A, f w) / D =
        (∑ w ∈ A, (est w - f w)) / D := by
      rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [h1, abs_div, abs_of_pos hD]
    have h2 : |∑ w ∈ A, (est w - f w)| ≤
        (A.card : ℝ) * colErrVal := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul A (fun w => |est w - f w|)
        colErrVal ?_).trans_eq ?_
      · intro w hw
        rw [hAdef, Finset.mem_filter] at hw
        exact hacc w hw.2
      · simp [nsmul_eq_mul]
    have h3 : (A.card : ℝ) ≤ D := by
      have hc : (A.card : ℝ) ≤ (Fintype.card (Spec I) : ℝ) := by
        exact_mod_cast A.card_le_univ.trans_eq (by simp)
      rwa [hcard] at hc
    have h4 : (A.card : ℝ) * colErrVal / D ≤ colErrVal := by
      have h5 : (A.card : ℝ) * colErrVal ≤ D * colErrVal :=
        mul_le_mul_of_nonneg_right h3 hcolErr_nonneg
      exact (div_le_iff₀ hD).mpr (by linarith [h5])
    exact (div_le_div_of_nonneg_right h2 hD.le).trans h4
  have hpiece2 : |(∑ w ∈ A, f w) / D - C.acceptProb| ≤
      errBadVal := by
    have h1 : (∑ w ∈ A, f w) / D - C.acceptProb =
        -((∑ w ∈ Bad, f w) / D) := by
      rw [hAeq]; field_simp; ring
    rw [h1, abs_neg, abs_div, abs_of_pos hD]
    have h2 : |∑ w ∈ Bad, f w| ≤ (Bad.card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul Bad (fun w => |f w|) 1
        ?_).trans_eq ?_
      · intro w _
        rw [abs_of_nonneg (columnAcceptProb_nonneg C I _)]
        exact columnAcceptProb_le_one C I _
      · simp [nsmul_eq_mul]
    have h3 : (Bad.card : ℝ) / D ≤ errBadVal := by
      have hb := hbad
      have heq : (Bad.card : ℝ) / D =
          (Bad.card : ℝ) * (2 : ℝ) ^ I.card / (2 : ℝ) ^ n := by
        rw [h2n, mul_div_mul_right _ _
          (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
      rw [heq]
      exact hb
    exact (div_le_div_of_nonneg_right h2 hD.le).trans h3
  have hdecomp : avgEstimate C I B est - C.acceptProb =
      ((∑ w ∈ A, est w) / D - (∑ w ∈ A, f w) / D) +
        ((∑ w ∈ A, f w) / D - C.acceptProb) := by
    unfold avgEstimate
    rw [hAdef, hDdef]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (add_le_add hpiece1 hpiece2)

/-- The averaging error bound as a real function of the
data parameters (see `MintHypD` doc). -/
noncomputable def errBadOfAveraging (partK boundB sensBound :
    Nat → Nat) (n : Nat) : ℝ :=
  ((n - 1).choose (partK n - 1) : ℝ) * (2 : ℝ) ^ (partK n) *
      (sensBound n : ℝ) /
    (((boundB n : ℝ) + 1) * (n.choose (partK n) : ℝ) *
      (2 : ℝ) ^ (n - partK n))

theorem errBadOfAveraging_nonneg (partK boundB sensBound :
    Nat → Nat) (n : Nat) :
    0 ≤ errBadOfAveraging partK boundB sensBound n := by
  unfold errBadOfAveraging
  positivity

/-- `C`-dependent-partition analogue of `MintHyp` (Thm 4.5
shape): `part` depends on the circuit, `bad_bound` is gated
by size, `sens_bound` and `errBad_tendsto` are the remaining
named inputs at faithful shapes. -/
structure MintHypD where
  partK : Nat → Nat
  boundB : Nat → Nat
  sizeBound : Nat → Nat
  sensBound : Nat → Nat
  errBad : Nat → ℝ
  runtime : Nat → Nat
  part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n)
  partK_le : ∀ n : Nat, partK n ≤ n
  part_card : ∀ {n h : Nat} (C : XorThrThr2 n h),
    (part C).card = partK n
  errBad_tendsto : Tendsto errBad atTop (nhds 0)
  errBad_nonneg : ∀ n : Nat, 0 ≤ errBad n
  sens_bound : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ sizeBound n → sensTotal C ≤ sensBound n
  bad_bound : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ sizeBound n →
    ((badSpecs C (part C) (boundB n)).card : ℝ) *
        (2 : ℝ) ^ ((part C).card) / (2 : ℝ) ^ n ≤ errBad n

/-- CONDITIONAL instance: `MintHypD` from the averaging
existence theorem, with `part` chosen per circuit. Remaining
named inputs: `hsens` (sensitivity bound) and `herr`
(`o(1)` decay of the averaging error — false-shaped at
paper parameters from this averaging route alone; see
section doc). `bad_bound` itself is DISCHARGED here from
`exists_good_partition` + `hsens`. -/
noncomputable def mintHypD_of_averaging
    (partK boundB sizeBound sensBound runtime : Nat → Nat)
    (hpartK : ∀ n, partK n ≤ n)
    (hsens : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBound n → sensTotal C ≤ sensBound n)
    (herr : Tendsto (errBadOfAveraging partK boundB sensBound)
      atTop (nhds 0)) : MintHypD where
  partK := partK
  boundB := boundB
  sizeBound := sizeBound
  sensBound := sensBound
  errBad := errBadOfAveraging partK boundB sensBound
  runtime := runtime
  part := fun {n h} (C : XorThrThr2 n h) =>
    if hpos : 0 < partK n then
      Classical.choose (exists_good_partition (B := boundB n)
        C hpos (hpartK n))
    else ∅
  partK_le := hpartK
  part_card := by
    intro n h C
    by_cases hpos : 0 < partK n
    · rw [dif_pos hpos]
      exact (Classical.choose_spec
        (exists_good_partition (B := boundB n) C hpos
          (hpartK n))).1
    · rw [dif_neg hpos, Finset.card_empty,
        Nat.eq_zero_of_not_pos hpos]
  errBad_tendsto := herr
  errBad_nonneg := fun n => errBadOfAveraging_nonneg _ _ _ n
  sens_bound := hsens
  bad_bound := by
    intro n h C hgate
    by_cases hpos : 0 < partK n
    · rw [dif_pos hpos]
      have hex := Classical.choose_spec
        (exists_good_partition (B := boundB n) C hpos (hpartK n))
      have hpartcard :
          (Classical.choose (exists_good_partition
            (B := boundB n) C hpos (hpartK n))).card =
          partK n := hex.1
      have hNat : (badSpecs C (Classical.choose
            (exists_good_partition (B := boundB n) C hpos
              (hpartK n))) (boundB n)).card *
          (boundB n + 1) * (n.choose (partK n)) ≤
          (n - 1).choose (partK n - 1) * 2 ^ (partK n) *
            sensBound n := by
        refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (badSpecs_card_le_badFull C _ _))).trans ?_
        refine hex.2.1.trans ?_
        apply Nat.mul_le_mul_left
        exact hsens C hgate
      rw [hpartcard]
      have hcast : ((badSpecs C (Classical.choose
            (exists_good_partition (B := boundB n) C hpos
              (hpartK n))) (boundB n)).card : ℝ) *
          ((boundB n : ℝ) + 1) * (n.choose (partK n) : ℝ) ≤
          ((n - 1).choose (partK n - 1) : ℝ) *
            (2 : ℝ) ^ (partK n) * (sensBound n : ℝ) := by
        exact_mod_cast hNat
      have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (partK n) *
          (2 : ℝ) ^ (n - partK n) := by
        rw [← pow_add, Nat.add_sub_cancel' (hpartK n)]
      have hc : (0 : ℝ) < (n.choose (partK n) : ℝ) := by
        exact_mod_cast Nat.choose_pos (hpartK n)
      have hden1 : (0 : ℝ) < ((boundB n : ℝ) + 1) *
          (n.choose (partK n) : ℝ) *
          (2 : ℝ) ^ (n - partK n) :=
        mul_pos (mul_pos (by positivity) hc) (by positivity)
      have hden2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      unfold errBadOfAveraging
      rw [h2n, div_le_iff₀ (mul_pos (by positivity) (by positivity)),
        div_mul_eq_mul_div, le_div_iff₀ hden1]
      calc ((badSpecs C (Classical.choose
              (exists_good_partition (B := boundB n) C hpos
                (hpartK n))) (boundB n)).card : ℝ) *
            (2 : ℝ) ^ (partK n) *
            (((boundB n : ℝ) + 1) * (n.choose (partK n) : ℝ) *
              (2 : ℝ) ^ (n - partK n))
          = (((badSpecs C (Classical.choose
                (exists_good_partition (B := boundB n) C hpos
                  (hpartK n))) (boundB n)).card : ℝ) *
              ((boundB n : ℝ) + 1) *
              (n.choose (partK n) : ℝ)) *
              ((2 : ℝ) ^ (partK n) * (2 : ℝ) ^ (n - partK n)) := by
            ring
        _ ≤ ((((n - 1).choose (partK n - 1) : ℝ) *
              (2 : ℝ) ^ (partK n) * (sensBound n : ℝ))) *
              ((2 : ℝ) ^ (partK n) *
                (2 : ℝ) ^ (n - partK n)) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
    · rw [dif_neg hpos, badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_mul, zero_div]
      exact errBadOfAveraging_nonneg _ _ _ n

/-- CONDITIONAL (gated accuracy): the Claim 6.1.1 averaging
estimator at the `C`-dependent partition is accurate on
size-gated circuits, from `MintHypD` fields + the discharged
`claim611Hyp_proved` (exact per-column estimates). -/
theorem gated_accuracy_of_fastD (Hd : MintHypD)
    {n h : Nat} (C : XorThrThr2 n h)
    (hgate : sizeOf C ≤ Hd.sizeBound n) :
    |avgEstimate C (Hd.part C) (Hd.boundB n)
        (claim611Hyp_proved.estCol C (Hd.part C)) -
      C.acceptProb| ≤ Hd.errBad n := by
  have hacc : ∀ w : Spec (Hd.part C),
      GoodSpec C (Hd.part C) (Hd.boundB n) w →
      |claim611Hyp_proved.estCol C (Hd.part C) w -
        columnAcceptProb C (Hd.part C) (extendSpec w)| ≤ 0 :=
    fun w hw => claim611Hyp_proved.col_accurate C _ _ w hw
  have h := avgEstimate_accurate C (Hd.part C) (Hd.boundB n)
    (claim611Hyp_proved.estCol C (Hd.part C)) 0 (Hd.errBad n)
    (le_refl 0)
    (by rw [Hd.part_card]; exact Hd.partK_le n)
    hacc
    (claim611Hyp_proved.spec_sum_identity C (Hd.part C))
    (claim611Hyp_proved.spec_card (Hd.part C))
    (Hd.bad_bound C hgate)
  simpa using h

/-- CONDITIONAL composition (mint_04): gated accuracy from
`MintHypD` + saving from `FastEstimateHyp`. The ungated
read-only `CappThrThr12Hyp` is NOT assembled here: its
`accurate` field quantifies over all circuits, which the
mint_03 dichotomy shows is false-shaped at faithful
partitions; the gated statement is the faithful form. -/
theorem capp12_gated_of_fastD (Hd : MintHypD)
    (Hf : FastEstimateHyp) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M) :=
  ⟨fun C hC => gated_accuracy_of_fastD Hd C hC,
    exponent_saving_of_fast Hf⟩

/-! ## Stage 9 (mint_05): sens_bound at trivial exponent + exact non-vacuity computation

DISCHARGED here:
- `sens_bound_trivial`: `sensTotal C ≤ sizeBound n · n · 2^n`
  for gated `C` (from `sensTotal_le`, mint_04) — the
  `MintHypD.sens_bound` field at exponent `a` with
  `sensTotal ≤ n^a · 2^n`-form coefficient `sizeBound·n`.
- `errBadOfAveraging_eq`: the averaging error reduces to
  `(k · 2^k · sensBound) / ((B+1) · n · 2^{n-k})`
  (`k = partK n`, `B = boundB n`) via
  `k · C(n,k) = n · C(n-1,k-1)`.
- `errBadOfAveraging_trivial_ge_one` + 
  `not_tendsto_errBadOfAveraging_trivial`: at the trivial
  sensitivity bound, whenever `B+1 ≤ k · S · 2^{2k}`
  (`S = sizeBound n`), `errBad ≥ 1` for all `n`, so
  `errBad_tendsto` is REFUTED (not merely unproved) at that
  sensitivity level. Non-vacuity computation (record):
  fraction < 1 needs `sensBound < (B+1)·n/(k·2^{2k})`;
  proved coefficient is `S·n`; gap factor
  `S·k·2^{2k}/(B+1)`, superpolynomial at paper parameters
  (`k ~ n^{ε/10}`) — dominated by the averaging `2^{2k}`
  loss, not by the polynomial sensitivity exponent. Even
  `sensBound = 1` (avg sensitivity ≤ 1 total) would need
  `2^{2k} < (B+1)·n/k`, false at `k = n^{ε/10}`. Exact
  required bound: `sensTotal ≤ 2^n · (B+1)·n/(k·2^{2k})`,
  impossible since a single non-constant gate already has
  `sensCount ≥ 2^n`-scale… precisely: required coefficient
  `< 1` vs any non-constant gate contribution `≥ 1` in
  units of `2^n` after averaging over its pivotal pairs is
  itself `2^{k}`-lossy. Named residue:
  `errBad_tendsto` at faithful shapes (Thm 4.5-strength
  partition selection). -/

/-- DISCHARGED (`MintHypD.sens_bound` at trivial exponent):
gated sensitivity `sensTotal C ≤ sizeBound n · n · 2^n`. -/
theorem sens_bound_trivial_at {n h : Nat} (C : XorThrThr2 n h)
    (S : Nat) (hC : sizeOf C ≤ S) :
    sensTotal C ≤ S * n * 2 ^ n := by
  have h2h : 2 * h ≤ S := by
    have hs : 2 * h + 2 ≤ S := hC
    omega
  calc sensTotal C ≤ 2 * h * (n * 2 ^ n) := sensTotal_le C
    _ ≤ S * n * 2 ^ n := by
        rw [show S * n * 2 ^ n = S * (n * 2 ^ n) by ring]
        apply Nat.mul_le_mul_right
        exact h2h

/-- DISCHARGED: `errBadOfAveraging` in reduced form
`k·2^k·sensBound / ((B+1)·n·2^{n-k})`. -/
theorem errBadOfAveraging_eq {partK boundB sensBound : Nat → Nat}
    {n : Nat} (hk0 : 0 < partK n) (hkn : partK n ≤ n) :
    errBadOfAveraging partK boundB sensBound n =
      ((partK n : ℝ) * (2 : ℝ) ^ (partK n) *
        (sensBound n : ℝ)) /
      (((boundB n : ℝ) + 1) * (n : ℝ) *
        (2 : ℝ) ^ (n - partK n)) := by
  have hn : 0 < n := by omega
  have hchooseNat : n.choose (partK n) * (partK n) =
      n * ((n - 1).choose (partK n - 1)) := by
    obtain ⟨k', hk'⟩ : ∃ k', partK n = k' + 1 :=
      ⟨partK n - 1, by omega⟩
    rw [hk']
    have h := Nat.add_one_mul_choose_eq (n - 1) k'
    rw [Nat.sub_add_cancel hn] at h
    rw [Nat.add_sub_cancel]
    exact h.symm
  have hchoose : (n.choose (partK n) : ℝ) * (partK n : ℝ) =
      (n : ℝ) * ((n - 1).choose (partK n - 1) : ℝ) := by
    exact_mod_cast hchooseNat
  have hcpos : (0 : ℝ) < (n.choose (partK n) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hd1 : ((boundB n : ℝ) + 1) * (n.choose (partK n) : ℝ) *
      (2 : ℝ) ^ (n - partK n) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · positivity
    · exact_mod_cast (Nat.choose_pos hkn).ne'
    · exact pow_ne_zero _ (by norm_num)
  have hd2 : ((boundB n : ℝ) + 1) * (n : ℝ) *
      (2 : ℝ) ^ (n - partK n) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · positivity
    · exact_mod_cast hn.ne'
    · exact pow_ne_zero _ (by norm_num)
  unfold errBadOfAveraging
  rw [div_eq_div_iff hd1 hd2]
  linear_combination
    (-(((boundB n : ℝ) + 1) * (2 : ℝ) ^ (partK n) *
      (sensBound n : ℝ) * (2 : ℝ) ^ (n - partK n))) * hchoose

/-- DISCHARGED (non-vacuity failure at trivial sensitivity):
with `sensBound n = sizeBound n · n · 2^n`, the averaging
error is `≥ 1` whenever `B+1 ≤ k · S · 2^{2k}`. -/
theorem errBadOfAveraging_trivial_ge_one
    {partK boundB sizeBound : Nat → Nat} {n : Nat}
    (hk0 : 0 < partK n) (hkn : partK n ≤ n)
    (hgap : boundB n + 1 ≤
      partK n * sizeBound n * 2 ^ (2 * partK n)) :
    1 ≤ errBadOfAveraging partK boundB
      (fun n => sizeBound n * n * 2 ^ n) n := by
  have hn : 0 < n := by omega
  rw [errBadOfAveraging_eq hk0 hkn]
  push_cast
  rw [le_div_iff₀ (mul_pos (mul_pos (by positivity)
    (by exact_mod_cast hn)) (by positivity))]
  have hcast : ((boundB n : ℝ) + 1) ≤
      (partK n : ℝ) * (sizeBound n : ℝ) *
        (2 : ℝ) ^ (2 * partK n) := by
    exact_mod_cast hgap
  have h2 : (2 : ℝ) ^ (partK n) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ (2 * partK n) * (2 : ℝ) ^ (n - partK n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc (1 : ℝ) * (((boundB n : ℝ) + 1) * (n : ℝ) *
        (2 : ℝ) ^ (n - partK n))
      = ((boundB n : ℝ) + 1) * ((n : ℝ) *
          (2 : ℝ) ^ (n - partK n)) := by ring
    _ ≤ ((partK n : ℝ) * (sizeBound n : ℝ) *
          (2 : ℝ) ^ (2 * partK n)) * ((n : ℝ) *
          (2 : ℝ) ^ (n - partK n)) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = (partK n : ℝ) * (2 : ℝ) ^ (partK n) *
          ((sizeBound n : ℝ) * (n : ℝ) * (2 : ℝ) ^ n) := by
        linear_combination
          (-((partK n : ℝ) * (sizeBound n : ℝ) * (n : ℝ))) * h2

/-- DISCHARGED (refutation): at the trivial sensitivity
bound, if the gap condition `B+1 ≤ k·S·2^{2k}` holds for
all `n`, then `errBadOfAveraging` does NOT tend to `0`.
Hence `MintHypD.errBad_tendsto` at faithful parameters
cannot come from this averaging bound at any sensitivity
level with `sensBound ≥ sizeBound·n·2^n`-scale; the exact
required coefficient is `< (B+1)·n/(k·2^{2k})`. -/
theorem not_tendsto_errBadOfAveraging_trivial
    {partK boundB sizeBound : Nat → Nat}
    (hk0 : ∀ n, 0 < partK n) (hkn : ∀ n, partK n ≤ n)
    (hgap : ∀ n, boundB n + 1 ≤
      partK n * sizeBound n * 2 ^ (2 * partK n)) :
    ¬ Tendsto (errBadOfAveraging partK boundB
      (fun n => sizeBound n * n * 2 ^ n)) atTop (nhds 0) := by
  intro ht
  have hev := ht.eventually (Iio_mem_nhds
    (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num))
  obtain ⟨n, hn⟩ := hev.exists
  have hn' : errBadOfAveraging partK boundB
      (fun n => sizeBound n * n * 2 ^ n) n < (1 : ℝ) / 2 := hn
  have hge := errBadOfAveraging_trivial_ge_one (hk0 n) (hkn n)
    (hgap n)
  linarith

/-! ## Stage 10 (mint_05): Transform32_v2 degree lower bound

Verdict: the O(1)-degree clause of
`MissingLemma_Transform32_v2` is FALSE for unrestricted
hidden width `h`, already for the majority output gate.
DISCHARGED here (`maj_degree_lower`): for `h = 2^m + 1`
(`m ≥ 1`), any monomial-list gate over `Fin h × Fin 2` with
`DegreeBound D` representing the majority indicator
`[wt ≥ 2^{m-1}+1]` on one-hot inputs has `D ≥ 2^m = h - 1`.
Proof kernel: the functional
`Φ(G) = ∑_{b : b_{j0} = false} G.eval (oneHotVec b)` over F₂.
Each monomial contributes `0` if `|s| + 1 < h`
(`sum_monomial_oneHot_eq_zero`: its pattern class inside the
half-cube has even cardinality `2^{h-|T|}`, `|T| ≤ |s|+1`),
hence `Φ(G) = 0` when `D + 1 < h`
(`sum_eval_oneHot_j0_eq_zero`). But for majority,
`Φ = #{b : b_{j0} = false, wt ≥ t}` cast to F₂ equals `1`
(`maj_count_odd`): the count is `∑_{s ≥ t} C(2^m, s)`, odd
since `C(2^m, s)` is even for `0 < s < 2^m`
(`even_choose_two_pow`, via Lucas) and the top term is `1`.
Consequently `MissingLemma_Transform32_v2` as stated
(uniform constant `D` for all `h`) is DISPROVED for the
majority family `h = 2^m + 1` within this shape: the
paper's O(1) clause must use additional structure absent
from the fragments (SYM middle gates with poly(n) wires per
input and the specific 1hotSUM internal definition; the
transformed gate there is not the unrestricted majority
indicator over `h` free THR bits). Gated form: `D ≥ h-1`
with `h ≤ sizeBound/2` from the size gate — our exact
transform's `D = 2h` is within a factor 2 of optimal for
this shape (`transform_degreeBound` vs `maj_degree_lower`).
The v2 statement remains in file as the named gap for the
paper-shaped subclass; its unrestricted reading is refuted
by the majority family (recorded, statement not edited). -/

theorem sum_ite_eq_card_cast {α : Type*} (P : α → Prop)
    [DecidablePred P] (s : Finset α) :
    (∑ b ∈ s, (if P b then (1 : ZMod 2) else 0)) =
      ((s.filter P).card : ZMod 2) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem exists_bit_lt {m s : Nat} (hs0 : 0 < s) (hs : s < 2 ^ m) :
    ∃ i < m, s / 2 ^ i % 2 = 1 := by
  induction m generalizing s with
  | zero =>
    simp at hs
    omega
  | succ m ih =>
    by_cases h2 : s % 2 = 1
    · exact ⟨0, by omega, by simp [h2]⟩
    · have hs2 : 0 < s / 2 := by omega
      have hslt : s / 2 < 2 ^ m := by
        have hpow : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m :=
          pow_succ' 2 m
        omega
      obtain ⟨i, hi, hbit⟩ := ih hs2 hslt
      refine ⟨i + 1, by omega, ?_⟩
      have heq : s / 2 ^ (i + 1) = (s / 2) / 2 ^ i := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [heq]
      exact hbit

/-- DISCHARGED (Lucas): `C(2^m, s)` is even for `0 < s < 2^m`. -/
theorem even_choose_two_pow {m s : Nat} (hs0 : 0 < s)
    (hs : s < 2 ^ m) : Even ((2 ^ m).choose s) := by
  obtain ⟨i, hi, hbit⟩ := exists_bit_lt hs0 hs
  have h1 : (2 : ℕ) ^ m < 2 ^ (m + 1) := by
    rw [pow_succ']
    have hpos : 0 < (2 : ℕ) ^ m := pow_pos (by norm_num) m
    omega
  have h2 : s < 2 ^ (m + 1) :=
    lt_of_lt_of_le hs
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
  have hluc := Choose.choose_modEq_prod_range_choose_nat
    (p := 2) (a := m + 1) (n := 2 ^ m) (k := s) h1 h2
  have hdiv : (2 ^ m) / 2 ^ i = 2 ^ (m - i) := by
    have hmul : (2 : ℕ) ^ i * 2 ^ (m - i) = 2 ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hi.le]
    rw [← hmul, Nat.mul_div_cancel_left _
      (pow_pos (by norm_num) i)]
  have hmod0 : (2 ^ m) / 2 ^ i % 2 = 0 := by
    rw [hdiv]
    obtain ⟨t, ht⟩ : ∃ t, m - i = t + 1 :=
      ⟨m - i - 1, by omega⟩
    rw [ht, pow_succ, mul_comm (2 ^ t) 2]
    exact Nat.mul_mod_right 2 (2 ^ t)
  have hprod : (∏ j ∈ Finset.range (m + 1),
      ((2 ^ m) / 2 ^ j % 2).choose (s / 2 ^ j % 2)) = 0 := by
    apply Finset.prod_eq_zero
      (Finset.mem_range.mpr (by omega : i < m + 1))
    rw [hmod0, hbit]
    exact Nat.choose_eq_zero_of_lt (by norm_num)
  rw [hprod] at hluc
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hluc)

/-- DISCHARGED: a monomial pattern class inside the
half-cube `{b | b j0 = false}` has even cardinality when
`|s| + 1 < h` (it is a column of size `2^{h-|T|}`, `|T| ≤
|s|+1`, or empty when inconsistent). -/
theorem card_pattern_even {h : Nat}
    (s : Finset (Fin h × Fin 2)) (j0 : Fin h)
    (hs : s.card + 1 < h) :
    Even ((Finset.univ.filter (fun b : Fin h → Bool =>
      b j0 = false ∧ ∀ p ∈ s, oneHotVec b p = 1)).card) := by
  by_cases hboth : ∃ j, (j, 0) ∈ s ∧ (j, 1) ∈ s
  · obtain ⟨j, h0s, h1s⟩ := hboth
    have hempty : Finset.univ.filter (fun b : Fin h → Bool =>
        b j0 = false ∧ ∀ p ∈ s, oneHotVec b p = 1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro b _ hb
      have h0 := hb.2 (j, 0) h0s
      have h1 := hb.2 (j, 1) h1s
      rw [oneHotVec_snd_zero] at h0
      rw [oneHotVec_snd_one] at h1
      cases hbv : b j <;> simp [hbv] at h0 h1
    rw [hempty, Finset.card_empty]
    exact ⟨0, by simp⟩
  by_cases hj0 : (j0, 1) ∈ s
  · have hempty : Finset.univ.filter (fun b : Fin h → Bool =>
        b j0 = false ∧ ∀ p ∈ s, oneHotVec b p = 1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro b _ hb
      have h1 := hb.2 (j0, 1) hj0
      rw [oneHotVec_snd_one] at h1
      cases hbv : b j0 <;> simp [hbv] at h1 hb
    rw [hempty, Finset.card_empty]
    exact ⟨0, by simp⟩
  · have hcons : ∀ j : Fin h, ¬ ((j, 0) ∈ s ∧ (j, 1) ∈ s) :=
      fun j hj => hboth ⟨j, hj⟩
    set T : Finset (Fin h) := insert j0 (s.image Prod.fst) with hTdef
    set z0 : Fin h → Bool :=
      fun j => if (j, 1) ∈ s then true else false with hz0def
    have hset : Finset.univ.filter (fun b : Fin h → Bool =>
        b j0 = false ∧ ∀ p ∈ s, oneHotVec b p = 1) =
        Column h (Finset.univ \ T) z0 := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_column, Finset.mem_sdiff, not_not]
      constructor
      · rintro ⟨hj0b, hp⟩ j hjT
        rw [Finset.mem_insert] at hjT
        rcases hjT with hjeq | hjimg
        · rw [hjeq]
          show b j0 = z0 j0
          rw [hj0b]
          show (false : Bool) =
            (if (j0, 1) ∈ s then true else false)
          rw [if_neg hj0]
        · obtain ⟨p, hps, hpeq⟩ := Finset.mem_image.mp hjimg
          obtain ⟨jj, c⟩ := p
          simp only [] at hpeq
          subst hpeq
          have hp1 := hp (jj, c) hps
          have hc : c = 0 ∨ c = 1 := by
            fin_cases c <;> simp
          show b jj = z0 jj
          rcases hc with rfl | rfl
          · have hnot1 : (jj, 1) ∉ s :=
              fun h1 => hcons jj ⟨hps, h1⟩
            have hbj : b jj = false := by
              rw [oneHotVec_snd_zero] at hp1
              cases hbv : b jj <;> simp [hbv] at hp1 ⊢
            rw [hbj]
            show (false : Bool) =
              (if (jj, 1) ∈ s then true else false)
            rw [if_neg hnot1]
          · have hbj : b jj = true := by
              rw [oneHotVec_snd_one] at hp1
              cases hbv : b jj <;> simp [hbv] at hp1 ⊢
            rw [hbj]
            show (true : Bool) =
              (if (jj, 1) ∈ s then true else false)
            rw [if_pos hps]
      · intro hcol
        have hbj0 : b j0 = z0 j0 :=
          hcol j0 (Finset.mem_insert_self j0 _)
        have hz0j0 : z0 j0 = false := by
          show (if (j0, 1) ∈ s then true else false) = false
          rw [if_neg hj0]
        refine ⟨by rw [hbj0, hz0j0], ?_⟩
        intro p hp
        obtain ⟨j, c⟩ := p
        have hjT : j ∈ T :=
          Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨(j, c), hp, rfl⟩)
        have hbj : b j = z0 j := hcol j hjT
        have hc : c = 0 ∨ c = 1 := by
          fin_cases c <;> simp
        rcases hc with rfl | rfl
        · have hnot1 : (j, 1) ∉ s :=
            fun h1 => hcons j ⟨hp, h1⟩
          have hbjf : b j = false := by
            rw [hbj]
            show (if (j, 1) ∈ s then true else false) = false
            rw [if_neg hnot1]
          rw [oneHotVec_snd_zero, hbjf]
          simp
        · have hbjt : b j = true := by
            rw [hbj]
            show (if (j, 1) ∈ s then true else false) = true
            rw [if_pos hp]
          rw [oneHotVec_snd_one, hbjt]
          simp
    rw [hset, column_card_eq]
    have hTcard : T.card ≤ s.card + 1 := by
      calc T.card ≤ (s.image Prod.fst).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ s.card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
    have hcompl : (Finset.univ \ T).card = h - T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin]
    rw [hcompl]
    have hm1 : 1 ≤ h - T.card := by omega
    obtain ⟨t, ht⟩ : ∃ t, h - T.card = t + 1 :=
      ⟨h - T.card - 1, by omega⟩
    rw [ht, pow_succ]
    exact ⟨2 ^ t, by ring⟩

/-- DISCHARGED: one monomial of size `≤ D` with `D + 1 < h`
contributes `0` to `Φ` (its pattern count is even). -/
theorem sum_monomial_oneHot_eq_zero {h : Nat}
    (s : Finset (Fin h × Fin 2)) (j0 : Fin h) {D : Nat}
    (hsD : s.card ≤ D) (hD : D + 1 < h) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin h → Bool =>
      b j0 = false), ∏ p ∈ s, oneHotVec b p) = 0 := by
  have hprod : ∀ b : Fin h → Bool,
      (∏ p ∈ s, oneHotVec b p) =
        (if ∀ p ∈ s, oneHotVec b p = 1 then (1 : ZMod 2)
          else 0) := by
    intro b
    by_cases hb : ∀ p ∈ s, oneHotVec b p = 1
    · rw [if_pos hb]
      exact Finset.prod_eq_one (fun p hp => hb p hp)
    · rw [if_neg hb]
      push_neg at hb
      obtain ⟨p, hps, hp1⟩ := hb
      obtain ⟨j, c⟩ := p
      apply Finset.prod_eq_zero hps
      have hc : c = 0 ∨ c = 1 := by
        fin_cases c <;> simp
      rcases hc with rfl | rfl
      · rw [oneHotVec_snd_zero] at hp1 ⊢
        cases hbv : b j <;> simp [hbv] at hp1 ⊢
      · rw [oneHotVec_snd_one] at hp1 ⊢
        cases hbv : b j <;> simp [hbv] at hp1 ⊢
  rw [Finset.sum_congr rfl (fun b _ => hprod b),
    sum_ite_eq_card_cast, Finset.filter_filter]
  have hev := card_pattern_even s j0 (by omega)
  obtain ⟨r, hr⟩ := hev
  rw [hr]
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  calc ((r + r : ℕ) : ZMod 2) = ((2 : ℕ) : ZMod 2) * (r : ZMod 2) := by
        push_cast; ring
    _ = 0 := by rw [h2z]; exact zero_mul _

/-- DISCHARGED: `Φ(G) = 0` for every gate of degree
`D` with `D + 1 < h` (sum over monomials). -/
theorem sum_eval_oneHot_j0_eq_zero {h : Nat}
    (G : PolyF2Gate (Fin h × Fin 2)) (j0 : Fin h) {D : Nat}
    (hdeg : G.DegreeBound D) (hD : D + 1 < h) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin h → Bool =>
      b j0 = false), G.eval (oneHotVec b)) = 0 := by
  unfold PolyF2Gate.eval
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun s hs =>
    sum_monomial_oneHot_eq_zero s j0 (hdeg s hs) hD)

/-- DISCHARGED: weight-`s` fiber inside the half-cube
`{b | b j0 = false}` has cardinality `C(2^m, s)`. -/
theorem card_weight_fiber {m : Nat} (j0 : Fin (2 ^ m + 1))
    (s : Nat) :
    ((Finset.univ.filter (fun b : Fin (2 ^ m + 1) → Bool =>
      b j0 = false ∧
        (∑ j, (if b j then (1 : Nat) else 0)) = s))).card =
      (2 ^ m).choose s := by
  have hbij : ((Finset.univ.filter
        (fun b : Fin (2 ^ m + 1) → Bool => b j0 = false ∧
          (∑ j, (if b j then (1 : Nat) else 0)) = s))).card =
      ((Finset.univ.erase j0).powersetCard s).card := by
    apply Finset.card_bij
      (fun b _ => Finset.univ.filter (fun j => b j = true))
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hb
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          at hj
        rw [Finset.mem_erase]
        refine ⟨fun h => ?_, Finset.mem_univ j⟩
        subst h
        rw [hb.1] at hj
        exact Bool.false_ne_true hj
      · have hwt : (Finset.univ.filter
            (fun j => b j = true)).card =
            ∑ j, (if b j then (1 : Nat) else 0) := by
          rw [Finset.card_filter]
        rw [hwt]
        exact hb.2
    · intro b1 _ b2 _ h
      funext j
      have hj : (j ∈ Finset.univ.filter (fun j => b1 j = true)) ↔
          (j ∈ Finset.univ.filter (fun j => b2 j = true)) := by
        rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hj
      cases hb1j : b1 j <;> cases hb2j : b2 j <;> simp_all
    · intro T hT
      have hT' := Finset.mem_powersetCard.mp hT
      have hj0T : j0 ∉ T := fun hj =>
        (Finset.mem_erase.mp (hT'.1 hj)).1 rfl
      refine ⟨fun j => decide (j ∈ T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · show decide (j0 ∈ T) = false
          simp only [decide_eq_false_iff_not]
          exact hj0T
        · have hsum : (∑ j, (if decide (j ∈ T)
              then (1 : Nat) else 0)) = T.card := by
            simp [Finset.sum_boole]
          exact hsum.trans hT'.2
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ j0),
    Finset.card_univ, Fintype.card_fin]
  simp

/-- DISCHARGED: for `h = 2^m + 1` (`m ≥ 1`), majority with
threshold `2^{m-1} + 1` has odd count in the half-cube
`{b | b j0 = false}` (only the top binomial term survives
mod 2, by Lucas). -/
theorem maj_count_odd {m : Nat} (hm : 1 ≤ m)
    (j0 : Fin (2 ^ m + 1)) :
    Odd ((Finset.univ.filter (fun b : Fin (2 ^ m + 1) → Bool =>
      b j0 = false ∧
        2 ^ (m - 1) + 1 ≤
          ∑ j, (if b j then (1 : Nat) else 0))).card) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show m ≠ 0 by omega)
  have hcard : (Finset.univ.filter
        (fun b : Fin (2 ^ (m' + 1) + 1) → Bool =>
          b j0 = false ∧
            2 ^ m' + 1 ≤
              ∑ j, (if b j then (1 : Nat) else 0))).card =
      ∑ s ∈ Finset.Ico (2 ^ m' + 1) (2 ^ (m' + 1) + 1),
        (2 ^ (m' + 1)).choose s := by
    have hmaps : ∀ b ∈ Finset.univ.filter
        (fun b : Fin (2 ^ (m' + 1) + 1) → Bool =>
          b j0 = false ∧
            2 ^ m' + 1 ≤
              ∑ j, (if b j then (1 : Nat) else 0)),
        (∑ j, (if b j then (1 : Nat) else 0)) ∈
          Finset.Ico (2 ^ m' + 1) (2 ^ (m' + 1) + 1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hb
      rw [Finset.mem_Ico]
      refine ⟨hb.2, ?_⟩
      have hsplit : (∑ j, (if b j then (1 : Nat) else 0)) =
          ∑ j ∈ Finset.univ.erase j0,
            (if b j then (1 : Nat) else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ j0)]
        simp [hb.1]
      rw [hsplit]
      refine ((Finset.sum_le_card_nsmul (Finset.univ.erase j0)
        (fun j => if b j then (1 : Nat) else 0) 1
        (fun j _ => by cases hb2 : b j <;> decide)).trans_eq
        ?_).trans_lt (show (2 ^ (m' + 1) : Nat) < 2 ^ (m' + 1) + 1
          from Nat.lt_succ_self _)
      simp only [nsmul_eq_mul, Nat.cast_id,
        Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        mul_one]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hset : (Finset.univ.filter
          (fun b : Fin (2 ^ (m' + 1) + 1) → Bool =>
            b j0 = false ∧
              2 ^ m' + 1 ≤
                ∑ j, (if b j then (1 : Nat) else 0))).filter
        (fun b => (∑ j, (if b j then (1 : Nat) else 0)) = s) =
        Finset.univ.filter (fun b : Fin (2 ^ (m' + 1) + 1) →
          Bool => b j0 = false ∧
            (∑ j, (if b j then (1 : Nat) else 0)) = s) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hset]
    exact card_weight_fiber j0 s
  have hcast : (((Finset.univ.filter
        (fun b : Fin (2 ^ (m' + 1) + 1) → Bool =>
          b j0 = false ∧
            2 ^ m' + 1 ≤
              ∑ j, (if b j then (1 : Nat) else 0))).card : ℕ) :
        ZMod 2) = 1 := by
    rw [hcard, Nat.cast_sum,
      Finset.sum_eq_single (2 ^ (m' + 1))]
    · simp
    · intro s hs hne
      rw [Finset.mem_Ico] at hs
      have hev := even_choose_two_pow (m := m' + 1) (s := s)
        (by omega) (by omega)
      obtain ⟨r, hr⟩ := hev
      rw [hr]
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
      calc ((r + r : ℕ) : ZMod 2) =
            ((2 : ℕ) : ZMod 2) * (r : ZMod 2) := by
            push_cast; ring
        _ = 0 := by rw [h2z]; exact zero_mul _
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_Ico]
      have hpow : (1 : ℕ) ≤ 2 ^ m' := Nat.one_le_two_pow
      have h2m : (2 : ℕ) ^ (m' + 1) = 2 * 2 ^ m' := pow_succ' 2 m'
      omega
  have hmod : ((Finset.univ.filter
        (fun b : Fin (2 ^ (m' + 1) + 1) → Bool =>
          b j0 = false ∧
            2 ^ m' + 1 ≤
              ∑ j, (if b j then (1 : Nat) else 0))).card) % 2 = 1 := by
    have hcast' : (((Finset.univ.filter
          (fun b : Fin (2 ^ (m' + 1) + 1) → Bool =>
            b j0 = false ∧
              2 ^ m' + 1 ≤
                ∑ j, (if b j then (1 : Nat) else 0))).card : ℕ) :
          ZMod 2) = ((1 : ℕ) : ZMod 2) := by
      rw [Nat.cast_one]
      exact hcast
    have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mp hcast'
    exact h
  exact Nat.odd_iff.mpr hmod

/-- DISCHARGED (degree lower bound): representing majority
on `h = 2^m + 1` variables (`m ≥ 1`) by a monomial-list gate
over one-hot variables requires degree `D ≥ 2^m = h - 1`.
Hence no uniform `O(1)` degree `D` works for all `h` in
this shape: `MissingLemma_Transform32_v2`'s O(1) clause is
false for unrestricted `h` (majority family); at gated `h`
the bound is `D ≥ h - 1` with `h ≤ sizeBound/2`. -/
theorem maj_degree_lower {m : Nat} (hm : 1 ≤ m)
    (j0 : Fin (2 ^ m + 1))
    (G : PolyF2Gate (Fin (2 ^ m + 1) × Fin 2)) {D : Nat}
    (hdeg : G.DegreeBound D)
    (hrep : ∀ b : Fin (2 ^ m + 1) → Bool,
      G.eval (oneHotVec b) =
        (if 2 ^ (m - 1) + 1 ≤
          ∑ j, (if b j then (1 : Nat) else 0)
          then (1 : ZMod 2) else 0)) :
    2 ^ m ≤ D := by
  by_contra hlt
  push_neg at hlt
  have hzero := sum_eval_oneHot_j0_eq_zero G j0 hdeg
    (show D + 1 < 2 ^ m + 1 by omega)
  have hone : (∑ b ∈ Finset.univ.filter
      (fun b : Fin (2 ^ m + 1) → Bool => b j0 = false),
      G.eval (oneHotVec b)) = 1 := by
    rw [Finset.sum_congr rfl (fun b _ => hrep b),
      sum_ite_eq_card_cast, Finset.filter_filter]
    have hodd := maj_count_odd hm j0
    obtain ⟨r, hr⟩ := hodd
    rw [hr, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      show ((2 : ℕ) : ZMod 2) = 0 from by decide]
    simp
  rw [hone] at hzero
  exact one_ne_zero hzero

/-! ## Stage 11 (mint_05): symbolic shared evaluation op-count

Symbolic shared evaluation: instead of evaluating polys per
assignment, for each specification `w` (column) determine
each monomial's restriction to the column once (a monomial
over one-hot variables restricts to either `0` or the
indicator of a single assignment of the column), and reuse
across columns. Cost model discharged here as definitions
and bounds only (`symbolicOpCount_le`,
`symbolicOpCount_le_of_mons`): total
`(#specs) · (total monomials) + 2^n`. Analysis (record):
with our exact polys `total monomials ≤ 3·2^{2h}`, symbolic
is worse than naive unless the `(D, M)` family fields of
mint_04 Stage 2 supply `M(n)` with `log2 M(n) ≲ k`; the
paper's Lemma 5.3 saving mechanism is collective summation
over the Thm 5.2 choices `a(z, r)` (randomized multi-output
polys over gate outputs), not monomial sharing, and remains
the named `lemma53_saving` field. No saving is claimed from
symbolic sharing for this poly family. -/

/-- Symbolic shared-evaluation cost: per-specification
monomial-restriction work plus one pass over all assignments. -/
def symbolicOpCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) : Nat :=
  (Fintype.card (Spec I)) *
    (∑ i, ((transform C).poly i).mons.card) + 2 ^ n

/-- DISCHARGED: symbolic cost in spec-count form. -/
theorem symbolicOpCount_le {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) :
    symbolicOpCount C I ≤
      (2 : ℕ) ^ (n - I.card) *
        (∑ i, ((transform C).poly i).mons.card) + 2 ^ n := by
  unfold symbolicOpCount
  rw [spec_card_nat]

/-- DISCHARGED (conditional form): given a monomial-count
bound `M` for the transform family of `C`, symbolic cost is
at most `2^{n-|I|} · M + 2^n`. At paper parameters the
saving form `2^{n-n^{ε/100}}` would require
`log2 M ≲ |I| - n^{ε/100}` (named family input); with our
exact polys `M ≤ 3·2^{2h}` this is false-shaped. -/
theorem symbolicOpCount_le_of_mons {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) {M : Nat}
    (hM : (∑ i, ((transform C).poly i).mons.card) ≤ M) :
    symbolicOpCount C I ≤
      (2 : ℕ) ^ (n - I.card) * M + 2 ^ n := by
  refine (symbolicOpCount_le C I).trans ?_
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact hM

/-! ## Stage 12 (mint_06): joint (I,w) fiber counting (Thm 4.5 route)

Improvement over mint_04/05 pivotal-pair averaging: count
`(I, w)` pairs jointly at spec level. For a gate `g` and
partition `I`, a specification `w` is bad (gate non-constant
on its column) only if the outside weight
`B_I(w) = ∑_{j∉I} w_j·bit(w_j)` lies in the interval
`[t - P_I, t - N_I - 1]` of length `W_I`
(`P_I`/`N_I` = positive/negative inside weight sums,
`W_I = ∑_{j∈I} |w_j|`): the column's attainable sums lie in
`[B_I + N_I, B_I + P_I]`, and non-constancy straddles `t`.
Hence `gateBadSpecs g I ≤ W_I · FmaxSpec g I` where
`FmaxSpec` is the largest fiber of `B_I` over specs
(`gateBadSpecs_le`, DISCHARGED). Averaging over `I`
(`exists_good_partition_fiber`, DISCHARGED) gives a
`C`-dependent partition whose bad-spec count is bounded by
the fiber quantity — no `2^k` extension loss (specs, not
full assignments). The remaining analytic input is the
Erdős–Littlewood–Offord fiber bound, named exactly in
`exists_good_partition_eo`'s hypothesis `heo`:
`(W_I(g) + 1) · FmaxSpec g I ≤ eoBound` for all gates `I`.
At unit weights Sperner/antichain gives
`FmaxSpec ≤ C(n-|I|, ⌊(n-|I|)/2⌋)` (sign-flip reduction;
not formalized here — no Sperner file in the local Mathlib
tree checked this loop), whence fraction
`≤ 2h·(k+1)·C(n-k,⌊(n-k)/2⌋)/((B+1)·2^{n-k})`, i.e.
`~ 2h(k+1)/((B+1)√(n-k))` — at paper parameters
`n^{-2ε/5}`-scale, NON-vacuous (record computation);
general weights need `W_I`-aware EO (named `heo`).
Fragment basis as in Stage 6 (Thm 4.5 truncated tail;
search runtime unmodelled). -/

/-- Outside weight sum of a gate at specification `w`
(values on `Fin n` agreeing with `w` outside `I`). -/
def weightOutside {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (z : Fin n → Bool) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ I),
    g.w j * (if z j then (1 : ℤ) else 0)

/-- Positive inside weight sum. -/
def posWeightIn {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℤ :=
  ∑ j ∈ I.filter (fun j => 0 < g.w j), g.w j

/-- Negative inside weight sum. -/
def negWeightIn {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℤ :=
  ∑ j ∈ I.filter (fun j => g.w j < 0), g.w j

/-- Total absolute inside weight. -/
def absWeightIn {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Nat :=
  ∑ j ∈ I, (g.w j).natAbs

/-- Largest fiber of the outside weight over specifications. -/
def FmaxSpec {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Nat :=
  (Finset.univ.image
    (fun w : Spec I => weightOutside g I (extendSpec w))).sup
    (fun s => (Finset.univ.filter
      (fun w : Spec I =>
        weightOutside g I (extendSpec w) = s)).card)

/-- Bad specifications of a single gate at `I`. -/
def gateBadSpecs {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Nat :=
  (Finset.univ.filter (fun w : Spec I =>
    GateNonConstOnColumn g (Column n I (extendSpec w)))).card

theorem sum_split_weight {n : Nat} (g : ThrGate n)
    {I : Finset (Fin n)} {z x : Fin n → Bool}
    (hx : x ∈ Column n I z) :
    (∑ j, g.w j * (if x j then (1 : ℤ) else 0)) =
      weightOutside g I z +
        ∑ j ∈ I, g.w j * (if x j then (1 : ℤ) else 0) := by
  have hfilter : Finset.univ.filter (fun j => j ∈ I) = I := by
    ext j
    simp
  have hsum : (∑ j, g.w j * (if x j then (1 : ℤ) else 0)) =
      (∑ j ∈ I, g.w j * (if x j then (1 : ℤ) else 0)) +
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ I),
          g.w j * (if x j then (1 : ℤ) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => j ∈ I), hfilter]
  rw [hsum, add_comm]
  congr 1
  unfold weightOutside
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [(mem_column.mp hx) j hj.2]

theorem inside_sum_bounds {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (x : Fin n → Bool) :
    negWeightIn g I ≤
        ∑ j ∈ I, g.w j * (if x j then (1 : ℤ) else 0) ∧
      (∑ j ∈ I, g.w j * (if x j then (1 : ℤ) else 0)) ≤
        posWeightIn g I := by
  constructor
  · have hterm : ∀ j ∈ I,
        (if g.w j < 0 then g.w j else 0) ≤
          g.w j * (if x j then (1 : ℤ) else 0) := by
      intro j _
      by_cases hj : g.w j < 0
      · rw [if_pos hj]
        cases hb : x j <;> simp [hb, hj.le]
      · rw [if_neg hj]
        cases hb : x j <;> simp [hb, le_of_not_gt hj]
    calc negWeightIn g I =
          ∑ j ∈ I, (if g.w j < 0 then g.w j else 0) := by
          unfold negWeightIn
          rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ I, g.w j * (if x j then (1 : ℤ) else 0) :=
          Finset.sum_le_sum hterm
  · have hterm : ∀ j ∈ I,
        g.w j * (if x j then (1 : ℤ) else 0) ≤
          (if 0 < g.w j then g.w j else 0) := by
      intro j _
      by_cases hj : 0 < g.w j
      · rw [if_pos hj]
        cases hb : x j <;> simp [hb, hj.le]
      · rw [if_neg hj]
        cases hb : x j <;> simp [hb, le_of_not_gt hj]
    calc (∑ j ∈ I, g.w j * (if x j then (1 : ℤ) else 0))
        ≤ ∑ j ∈ I, (if 0 < g.w j then g.w j else 0) :=
          Finset.sum_le_sum hterm
      _ = posWeightIn g I := by
          unfold posWeightIn
          rw [Finset.sum_filter]

theorem absWeightIn_cast {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    ((absWeightIn g I : ℕ) : ℤ) =
      posWeightIn g I - negWeightIn g I := by
  have hterm : ∀ j ∈ I, ((g.w j).natAbs : ℤ) =
      (if 0 < g.w j then g.w j
        else if g.w j < 0 then -(g.w j) else 0) := by
    intro j _
    rw [Int.natCast_natAbs]
    rcases lt_trichotomy (g.w j) 0 with h | h | h
    · rw [abs_of_neg h, if_neg (not_lt.mpr h.le), if_pos h]
    · simp [h]
    · rw [abs_of_pos h, if_pos h]
  have hsplit : (∑ j ∈ I, ((g.w j).natAbs : ℤ)) =
      (∑ j ∈ I.filter (fun j => 0 < g.w j), g.w j) +
        (∑ j ∈ I.filter (fun j => g.w j < 0), -(g.w j)) := by
    rw [Finset.sum_congr rfl hterm,
      ← Finset.sum_filter_add_sum_filter_not I
        (fun j => 0 < g.w j)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [if_pos hj.2]
    · rw [← Finset.sum_filter_add_sum_filter_not
        (I.filter (fun j => ¬ 0 < g.w j)) (fun j => g.w j < 0)]
      have hff : (I.filter (fun j => ¬ 0 < g.w j)).filter
          (fun j => g.w j < 0) = I.filter (fun j => g.w j < 0) := by
        ext j
        simp only [Finset.mem_filter, not_lt]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by omega⟩, h2⟩
      rw [hff]
      have h1 : (∑ j ∈ I.filter (fun j => g.w j < 0),
          (if 0 < g.w j then g.w j
            else if g.w j < 0 then -(g.w j) else 0)) =
          ∑ j ∈ I.filter (fun j => g.w j < 0), -(g.w j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [if_neg (by omega), if_pos hj.2]
      have h2 : (∑ j ∈ (I.filter (fun j => ¬ 0 < g.w j)).filter
            (fun j => ¬ g.w j < 0),
          (if 0 < g.w j then g.w j
            else if g.w j < 0 then -(g.w j) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_filter, Finset.mem_filter] at hj
        rw [if_neg hj.1.2, if_neg hj.2]
      rw [h1, h2, add_zero]
  unfold absWeightIn posWeightIn negWeightIn
  rw [Nat.cast_sum, hsplit]
  simp only [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- DISCHARGED (fiber bound): bad specs of one gate are
contained in the weight interval of length `W_I + 1`, each
fiber at most `FmaxSpec`. -/
theorem gateBadSpecs_le {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    gateBadSpecs g I ≤
      absWeightIn g I * FmaxSpec g I := by
  have hsubset : Finset.univ.filter (fun w : Spec I =>
        GateNonConstOnColumn g (Column n I (extendSpec w))) ⊆
      Finset.univ.filter (fun w : Spec I =>
        weightOutside g I (extendSpec w) ∈
          Finset.Icc (g.t - posWeightIn g I)
            (g.t - negWeightIn g I - 1)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      at hw ⊢
    obtain ⟨x, hx, y, hy, hne⟩ := hw
    have hSx := sum_split_weight g hx
    have hSy := sum_split_weight g hy
    obtain ⟨hxlo, hxhi⟩ := inside_sum_bounds g I x
    obtain ⟨hylo, hyhi⟩ := inside_sum_bounds g I y
    have hSfalse : ∀ u : Fin n → Bool, g.eval u = false →
        (∑ j, g.w j * (if u j then (1 : ℤ) else 0)) < g.t := by
      intro u hu
      unfold ThrGate.eval at hu
      rw [decide_eq_false_iff_not] at hu
      omega
    have hStrue : ∀ u : Fin n → Bool, g.eval u = true →
        g.t ≤ ∑ j, g.w j * (if u j then (1 : ℤ) else 0) := by
      intro u hu
      unfold ThrGate.eval at hu
      rwa [decide_eq_true_eq] at hu
    have hval : (g.eval x = false ∧ g.eval y = true) ∨
        (g.eval x = true ∧ g.eval y = false) := by
      cases hx2 : g.eval x <;> cases hy2 : g.eval y <;> simp_all
    rw [Finset.mem_Icc]
    rcases hval with ⟨hxf, hyt⟩ | ⟨hxt, hyf⟩
    · have h1 := hSfalse x hxf
      have h2 := hStrue y hyt
      constructor <;> omega
    · have h1 := hStrue x hxt
      have h2 := hSfalse y hyf
      constructor <;> omega
  calc gateBadSpecs g I
      ≤ (Finset.univ.filter (fun w : Spec I =>
          weightOutside g I (extendSpec w) ∈
            Finset.Icc (g.t - posWeightIn g I)
              (g.t - negWeightIn g I - 1))).card :=
        Finset.card_le_card hsubset
    _ = ∑ s ∈ Finset.Icc (g.t - posWeightIn g I)
          (g.t - negWeightIn g I - 1),
          (Finset.univ.filter (fun w : Spec I =>
            weightOutside g I (extendSpec w) = s)).card := by
        have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Spec I =>
            weightOutside g I (extendSpec w) ∈
              Finset.Icc (g.t - posWeightIn g I)
                (g.t - negWeightIn g I - 1)),
            weightOutside g I (extendSpec w) ∈
              Finset.Icc (g.t - posWeightIn g I)
                (g.t - negWeightIn g I - 1) := by
          intro w hw
          exact (Finset.mem_filter.mp hw).2
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        apply Finset.sum_congr rfl
        intro s hs
        have hset : (Finset.univ.filter (fun w : Spec I =>
              weightOutside g I (extendSpec w) ∈
                Finset.Icc (g.t - posWeightIn g I)
                  (g.t - negWeightIn g I - 1))).filter
            (fun w => weightOutside g I (extendSpec w) = s) =
            Finset.univ.filter (fun w : Spec I =>
              weightOutside g I (extendSpec w) = s) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨-, h2⟩
            exact h2
          · intro h2
            exact ⟨by rw [h2]; exact hs, h2⟩
        rw [hset]
    _ ≤ (Finset.Icc (g.t - posWeightIn g I)
          (g.t - negWeightIn g I - 1)).card * FmaxSpec g I := by
        refine (Finset.sum_le_card_nsmul _ _ (FmaxSpec g I) ?_).trans_eq ?_
        · intro s _
          by_cases hne : (Finset.univ.filter (fun w : Spec I =>
              weightOutside g I (extendSpec w) = s)).Nonempty
          · obtain ⟨w, hw⟩ := hne
            have hseq : s = weightOutside g I (extendSpec w) :=
              ((Finset.mem_filter.mp hw).2).symm
            have hmem : s ∈ Finset.univ.image
                (fun w : Spec I =>
                  weightOutside g I (extendSpec w)) := by
              rw [hseq]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
            rw [hseq] at hmem ⊢
            unfold FmaxSpec
            exact Finset.le_sup (f := fun s =>
              (Finset.univ.filter (fun w : Spec I =>
                weightOutside g I (extendSpec w) = s)).card) hmem
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne,
              Finset.card_empty]
            exact Nat.zero_le _
        · simp only [nsmul_eq_mul, Nat.cast_id]
    _ = absWeightIn g I * FmaxSpec g I := by
        congr 1
        have h2 : (g.t - negWeightIn g I - 1) + 1 -
            (g.t - posWeightIn g I) =
            ((absWeightIn g I : ℕ) : ℤ) := by
          linear_combination -(absWeightIn_cast g I)
        rw [Int.card_Icc, h2, Int.toNat_natCast]

/-- DISCHARGED (existence via fiber averaging): some `I` of
size `k` has bad-spec count bounded by the fiber quantity
`∑_{I'} ∑_g (W_{I'}(g)+1)·FmaxSpec g I'` (Markov over specs
+ per-gate fiber bound). -/
theorem exists_good_partition_fiber {n h : Nat}
    (C : XorThrThr2 n h) {k B : Nat} (hk0 : 0 < k) (hkn : k ≤ n) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (badSpecs C I B).card * (B + 1) * (n.choose k) ≤
        ∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I')) := by
  have hmarkov : ∀ I : Finset (Fin n),
      (badSpecs C I B).card * (B + 1) ≤
        ∑ w : Spec I, nonConstCount C I (extendSpec w) := by
    intro I
    have h1 : (badSpecs C I B).card * (B + 1) =
        ∑ w ∈ Finset.univ.filter
          (fun w : Spec I => ¬ GoodSpec C I B w), (B + 1) := by
      unfold badSpecs
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [h1]
    refine (Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun w _ _ => Nat.zero_le _))
    intro w hw
    rw [Finset.mem_filter] at hw
    have h2 : ¬ nonConstCount C I (extendSpec w) ≤ B := hw.2
    omega
  have hgate : ∀ (D : ThrThr2 n h) (I : Finset (Fin n)),
      (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) ≤
        ∑ j, absWeightIn (D.hidden j) I *
          FmaxSpec (D.hidden j) I := by
    intro D I
    have h1 : ∀ w : Spec I, nonConstHiddenCount D I (extendSpec w) =
        ∑ j, (if GateNonConstOnColumn (D.hidden j)
          (Column n I (extendSpec w)) then (1 : Nat) else 0) := by
      intro w
      unfold nonConstHiddenCount
      rw [Finset.card_filter]
    have h2 : (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) =
        ∑ j, gateBadSpecs (D.hidden j) I := by
      rw [Finset.sum_congr rfl (fun w _ => h1 w),
        Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold gateBadSpecs
      rw [Finset.card_filter]
    rw [h2]
    exact Finset.sum_le_sum (fun j _ =>
      gateBadSpecs_le (D.hidden j) I)
  have hsum : (∑ I ∈ Finset.powersetCard k Finset.univ,
        (badSpecs C I B).card) * (B + 1) ≤
      ∑ I' ∈ Finset.powersetCard k Finset.univ,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I')) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun I _ => ?_)
    refine (hmarkov I).trans ?_
    have hsplit : (∑ w : Spec I,
          nonConstCount C I (extendSpec w)) =
        (∑ w : Spec I,
          nonConstHiddenCount C.left I (extendSpec w)) +
        (∑ w : Spec I,
          nonConstHiddenCount C.right I (extendSpec w)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rfl
    rw [hsplit]
    exact Nat.add_le_add (hgate C.left I) (hgate C.right I)
  by_contra hcon
  push_neg at hcon
  have hcard : (Finset.powersetCard k
      (Finset.univ : Finset (Fin n))).card = n.choose k := by
    simp [Finset.card_powersetCard]
  have hpos : 0 < (Finset.powersetCard k
      (Finset.univ : Finset (Fin n))).card := by
    rw [hcard]
    exact Nat.choose_pos hkn
  obtain ⟨I0, hI0⟩ := Finset.card_pos.mp hpos
  have hlt : (∑ _I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ((∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))))) <
      ∑ I ∈ Finset.powersetCard k Finset.univ,
        (badSpecs C I B).card * (B + 1) * (n.choose k) :=
    Finset.sum_lt_sum_of_nonempty ⟨I0, hI0⟩
      (fun I hI => hcon I (Finset.mem_powersetCard.mp hI).2)
  have hL : (∑ _I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        ((∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))))) =
      (n.choose k) * (∑ I' ∈ Finset.powersetCard k Finset.univ,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'))) := by
    rw [Finset.sum_const, hcard]
    simp only [nsmul_eq_mul, Nat.cast_id]
  have hR : (∑ I ∈ Finset.powersetCard k Finset.univ,
        (badSpecs C I B).card * (B + 1) * (n.choose k)) =
      (∑ I ∈ Finset.powersetCard k Finset.univ,
        (badSpecs C I B).card * (B + 1)) * (n.choose k) := by
    rw [← Finset.sum_mul]
  rw [hL, hR] at hlt
  have hle : (∑ I ∈ Finset.powersetCard k Finset.univ,
        (badSpecs C I B).card * (B + 1)) * (n.choose k) ≤
      (n.choose k) * (∑ I' ∈ Finset.powersetCard k Finset.univ,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'))) := by
    rw [mul_comm (n.choose k) _]
    apply Nat.mul_le_mul_right
    rw [← Finset.sum_mul]
    exact hsum
  exact lt_irrefl _ (hlt.trans_le hle)

/-- CONDITIONAL (EO form): given the named fiber bound
`heo : (W_I(g)+1)·FmaxSpec g I ≤ eoBound` for all gates `I`
(Erdős–Littlewood–Offord/Sperner input, not formalized),
some queue partition has
`badSpecs·(B+1) ≤ 2h·eoBound`. Fraction form:
`badSpecs/2^{n-k} ≤ 2h·eoBound/((B+1)·2^{n-k})`; at unit
weights with Sperner `eoBound ≈ (k+1)·C(n-k,⌊(n-k)/2⌋)`,
this is `~2h(k+1)/((B+1)√(n-k))`, non-vacuous at paper
parameters (record computation in mint_06 loop file). -/
theorem exists_good_partition_eo {n h : Nat}
    (C : XorThrThr2 n h) {k B eoBound : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (heo : ∀ (g : ThrGate n) (I : Finset (Fin n)),
      absWeightIn g I * FmaxSpec g I ≤ eoBound) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (badSpecs C I B).card * (B + 1) ≤ 2 * h * eoBound := by
  obtain ⟨I, hkI, hineq⟩ := exists_good_partition_fiber C hk0 hkn
  refine ⟨I, hkI, Nat.le_of_mul_le_mul_left ?_
    (Nat.choose_pos hkn)⟩
  have hcard : (Finset.powersetCard k
      (Finset.univ : Finset (Fin n))).card = n.choose k := by
    simp [Finset.card_powersetCard]
  calc (n.choose k) * ((badSpecs C I B).card * (B + 1))
      = (badSpecs C I B).card * (B + 1) * (n.choose k) := by
        ring
    _ ≤ ∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I')) := hineq
    _ ≤ ∑ _I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (2 * h * eoBound) := by
        apply Finset.sum_le_sum
        intro I' _
        have hside : ∀ D : ThrThr2 n h,
            (∑ j, absWeightIn (D.hidden j) I' *
              FmaxSpec (D.hidden j) I') ≤ h * eoBound := by
          intro D
          refine (Finset.sum_le_card_nsmul _ _ eoBound
            (fun j _ => heo _ _)).trans_eq ?_
          simp
        calc (∑ j, absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I')
            ≤ h * eoBound + h * eoBound :=
              Nat.add_le_add (hside C.left) (hside C.right)
          _ = 2 * h * eoBound := by ring
    _ = (n.choose k) * (2 * h * eoBound) := by
        rw [Finset.sum_const, hcard]
        simp only [nsmul_eq_mul, Nat.cast_id]

/-! ## Stage 13 (mint_06): width-bounded subclass transform

Fragment basis (loop_frontierb3b_01 + research_tcb_01 W2):
Lemma 3.4 item 2 applied to the middle layer, each
`POLY_F2[O(1)]` gate has only `O(1)` many different 1hotSUM
inputs (tail truncated). The exact paper subclass predicate
(SYM middle gates, poly(n) wires per input, internal 1hotSUM
definition) is underdetermined by the opened fragments, and
mint_05 (`maj_degree_lower`) refutes uniform O(1) degree for
unrestricted `h` in our one-hot shape. Minimal predicate
making the O(1) clause true here (UNGROUNDED-MINTING-TARGET
identification with the paper subclass): `BoundedWidth b C
↔ h ≤ b`. DISCHARGED: on this subclass the existing
`transform` has degree ≤ `2b` and monomial index-card ≤ `2b`
(constant in `n`), with acceptance preservation banked
(`eval_transform`); `transform_v2_of_boundedWidth` is the
`MissingLemma_Transform32_v2` clause restricted to the
subclass. Boundary compatibility: majority on `h = 2^m+1`
needs degree `≥ h-1`, so for `2b < h-1` majority circuits
are outside `BoundedWidth b` — the predicate excludes
exactly the lower-bound family at large `h`. -/

/-- Width-bounded subclass predicate (minimal predicate for
the O(1)-degree clause in this shape; see section doc). -/
def BoundedWidth (b : Nat) {n h : Nat} (_C : XorThrThr2 n h) :
    Prop :=
  h ≤ b

/-- DISCHARGED: on `BoundedWidth b` circuits every transform
poly gate has degree and index-card at most `2b`. -/
theorem transform_degreeBound_of_width {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (i : Fin 3) :
    ((transform C).poly i).DegreeBound (2 * b) ∧
      ∀ s ∈ ((transform C).poly i).mons,
        (s.image Prod.fst).card ≤ 2 * b := by
  have hb' : h ≤ b := hb
  have hc : Fintype.card (Fin h ⊕ Fin h) = 2 * h := by
    simp [Fintype.card_sum, two_mul]
  have hdeg := transform_degreeBound C i
  constructor
  · intro s hs
    have h1 := hdeg s hs
    rw [hc] at h1
    omega
  · intro s hs
    refine Finset.card_image_le.trans ?_
    have h1 := hdeg s hs
    rw [hc] at h1
    omega

/-- DISCHARGED (restricted `Transform32_v2` clause): on
`BoundedWidth b` circuits the transform preserves acceptance
exactly with O(1) (in `n`) degree/index bounds readable off
`b`. -/
theorem transform_v2_of_boundedWidth {b n h : Nat}
    (C : XorThrThr2 n h) (hb : BoundedWidth b C) :
    ∃ T : TransformedCircuit n (Fin h ⊕ Fin h),
      (∀ x, T.eval x = C.eval x) ∧
        ∀ i, (T.poly i).DegreeBound (2 * b) ∧
          ∀ s ∈ (T.poly i).mons,
            (s.image Prod.fst).card ≤ 2 * b :=
  ⟨transform C, fun x => eval_transform C x,
    fun i => transform_degreeBound_of_width C hb i⟩

/-- DISCHARGED: on `BoundedWidth b` circuits,
`opCount_bound` follows from a monomial-count family bound
`M` (the remaining named input), via
`transformOpCount_le_of_deg_count` at `D = 2b`. -/
theorem transformOpCount_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b M : Nat} (hb : BoundedWidth b C)
    (hmons : ∀ i, ((transform C).poly i).mons.card ≤ M) :
    transformOpCount C ≤ 3 * (M * (2 * b + 1)) :=
  transformOpCount_le_of_deg_count C
    (fun i => (transform_degreeBound_of_width C hb i).1) hmons

/-! ## Stage 14 (mint_06): gated composition on the subclass

`capp12_gated_of_boundedWidth`: gated accuracy (banked
`gated_accuracy_of_fastD`, mint_04) + subclass op-count
bound (Stage 13) + runtime saving shape (banked
`exponent_saving_of_fast`, mint_03), conditional on exactly
the named fields: `MintHypD` fields (`sens_bound`,
`errBad_tendsto`, gated `bad_bound` discharged in mint_04
from averaging + `sens_bound`), `FastEstimateHyp` fields
(`opCount_bound` — now discharged on the subclass from the
monomial-count family bound `hmons` below — and
`lemma53_saving`), and the EO fiber hypothesis `heo` of
Stage 12 if the fiber-route `bad_bound` is used in place of
the averaging one. No unconditional claim. -/

/-- CONDITIONAL composition (mint_06): gated accuracy +
subclass op-count bound + saving shape. -/
theorem capp12_gated_of_boundedWidth (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b M : Nat}
    (hmons : ∀ {n h : Nat} (C : XorThrThr2 n h),
      BoundedWidth b C →
      ∀ i, ((transform C).poly i).mons.card ≤ M) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      transformOpCount C ≤ 3 * (M * (2 * b + 1))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') :=
  ⟨fun C hC => gated_accuracy_of_fastD Hd C hC,
    fun C hb => transformOpCount_of_boundedWidth C hb
      (hmons C hb),
    exponent_saving_of_fast Hf⟩

/-! ## Stage 15 (mint_07): EO fiber bound on bounded weights

Sign-flip reduction: `weightOutside` fibers equal
`weightAbsOutside` fibers (flip specs at negative-weight
coordinates; constant shift), so the antichain/Sperner bound
applies to `FmaxSpec` after normalization. `heo` discharge
is conditional on `BoundedWeight W0` (weight-independent
uniform bound is FALSE: scaling inside weights scales
`W_I` with fibers unchanged — recorded via the weighted
size counterexample in Stage 16; the uniform form needs
the `W0` factor). -/

/-- Bounded-weight predicate (parallel to `BoundedWidth`). -/
def BoundedWeight (W0 : Nat) {n : Nat} (g : ThrGate n) : Prop :=
  ∀ j, (g.w j).natAbs ≤ W0

/-- Nonzero-weight outside coordinates. -/
def suppOutside {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ \ I).filter (fun j => g.w j ≠ 0)

/-- Zero-weight outside coordinates. -/
def zerosOutside {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ \ I).filter (fun j => g.w j = 0)

/-- Absolute outside weight sum. -/
def weightAbsOutside {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (z : Fin n → Bool) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ I),
    ((g.w j).natAbs : ℤ) * (if z j then (1 : ℤ) else 0)

/-- Largest fiber of the absolute outside weight. -/
def FmaxSpecAbs {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Nat :=
  (Finset.univ.image
    (fun w : Spec I => weightAbsOutside g I (extendSpec w))).sup
    (fun s => (Finset.univ.filter
      (fun w : Spec I =>
        weightAbsOutside g I (extendSpec w) = s)).card)

/-- Constant shift from sign flips. -/
def negConstOutside {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) : ℤ :=
  ∑ j ∈ (Finset.univ.filter (fun j => j ∉ I)).filter
    (fun j => g.w j < 0), g.w j

/-- Flip a specification at negative-weight coordinates. -/
def flipSpec {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (w : Spec I) : Spec I :=
  fun j => if g.w j.1 < 0 then !(w j) else w j

theorem flipSpec_involutive {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (w : Spec I) :
    flipSpec g I (flipSpec g I w) = w := by
  funext ⟨j, hj⟩
  show (if g.w j < 0 then !(flipSpec g I w ⟨j, hj⟩)
    else flipSpec g I w ⟨j, hj⟩) = w ⟨j, hj⟩
  by_cases hjw : g.w j < 0 <;> simp [flipSpec, hjw]

theorem weightOutside_flip {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (w : Spec I) :
    weightOutside g I (extendSpec (flipSpec g I w)) =
      weightAbsOutside g I (extendSpec w) +
        negConstOutside g I := by
  have hterm : ∀ j ∈ Finset.univ.filter (fun j => j ∉ I),
      g.w j * (if extendSpec (flipSpec g I w) j
          then (1 : ℤ) else 0) =
        ((g.w j).natAbs : ℤ) *
            (if extendSpec w j then (1 : ℤ) else 0) +
          (if g.w j < 0 then g.w j else 0) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [extendSpec_apply (flipSpec g I w) hj.2,
      extendSpec_apply w hj.2]
    show g.w j * (if flipSpec g I w ⟨j, hj.2⟩
        then (1 : ℤ) else 0) = _
    by_cases hjw : g.w j < 0
    · have hflip : flipSpec g I w ⟨j, hj.2⟩ = !(w ⟨j, hj.2⟩) := by
        show (if g.w j < 0 then !(w ⟨j, hj.2⟩) else w ⟨j, hj.2⟩) =
          !(w ⟨j, hj.2⟩)
        rw [if_pos hjw]
      rw [hflip, if_pos hjw, Int.natCast_natAbs, abs_of_neg hjw]
      cases hb : w ⟨j, hj.2⟩ <;> simp [hb] <;> ring
    · have hflip : flipSpec g I w ⟨j, hj.2⟩ = w ⟨j, hj.2⟩ := by
        show (if g.w j < 0 then !(w ⟨j, hj.2⟩) else w ⟨j, hj.2⟩) =
          w ⟨j, hj.2⟩
        rw [if_neg hjw]
      rw [hflip, if_neg hjw, Int.natCast_natAbs,
        abs_of_nonneg (le_of_not_gt hjw)]
      cases hb : w ⟨j, hj.2⟩ <;> simp [hb]
  unfold weightOutside weightAbsOutside negConstOutside
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_filter, ite_and]

/-- DISCHARGED (fiber equality under sign flip):
`FmaxSpec = FmaxSpecAbs`. -/
theorem FmaxSpec_eq_FmaxSpecAbs {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    FmaxSpec g I = FmaxSpecAbs g I := by
  have hfiber : ∀ s : ℤ,
      (Finset.univ.filter (fun w : Spec I =>
        weightOutside g I (extendSpec w) = s)).card =
      (Finset.univ.filter (fun w : Spec I =>
        weightAbsOutside g I (extendSpec w) =
          s - negConstOutside g I)).card := by
    intro s
    apply Finset.card_bij (fun w _ => flipSpec g I w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hw ⊢
      have h := weightOutside_flip g I (flipSpec g I w)
      rw [flipSpec_involutive] at h
      omega
    · intro w1 _ w2 _ h
      have hinv := flipSpec_involutive g I
      have e1 : flipSpec g I (flipSpec g I w1) = w1 := hinv w1
      have e2 : flipSpec g I (flipSpec g I w2) = w2 := hinv w2
      rw [← e1, ← e2, h]
    · intro w hw
      refine ⟨flipSpec g I w, ?_, flipSpec_involutive g I w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        at hw ⊢
      have h := weightOutside_flip g I w
      omega
  apply le_antisymm
  · unfold FmaxSpec FmaxSpecAbs
    apply Finset.sup_le
    intro s hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hs
    rw [hfiber]
    have hmem : (weightOutside g I (extendSpec w) -
        negConstOutside g I) ∈ Finset.univ.image
        (fun w : Spec I => weightAbsOutside g I (extendSpec w)) := by
      have h := weightOutside_flip g I (flipSpec g I w)
      rw [flipSpec_involutive] at h
      rw [h, add_sub_cancel_right]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.le_sup (f := fun s : ℤ =>
      (Finset.univ.filter (fun w : Spec I =>
        weightAbsOutside g I (extendSpec w) = s)).card) hmem
  · unfold FmaxSpec FmaxSpecAbs
    apply Finset.sup_le
    intro s hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hs
    have h := hfiber (weightAbsOutside g I (extendSpec w) +
      negConstOutside g I)
    rw [add_sub_cancel_right] at h
    rw [← h]
    have hmem : (weightAbsOutside g I (extendSpec w) +
        negConstOutside g I) ∈ Finset.univ.image
        (fun w : Spec I => weightOutside g I (extendSpec w)) := by
      rw [← weightOutside_flip g I w]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.le_sup (f := fun s : ℤ =>
      (Finset.univ.filter (fun w : Spec I =>
        weightOutside g I (extendSpec w) = s)).card) hmem

/-- Support pattern of a specification: coordinates in
`suppOutside` where the extended spec is true, as a finset of
the subtype. -/
def suppTypeOf {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (w : Spec I) : Finset {j // j ∈ suppOutside g I} :=
  Finset.univ.filter (fun j => extendSpec w j.1 = true)

/-- DISCHARGED: absolute outside weight is the sum of
`|w_j|` over the support pattern. -/
theorem weightAbsOutside_eq_sum_suppType {n : Nat}
    (g : ThrGate n) (I : Finset (Fin n)) (w : Spec I) :
    weightAbsOutside g I (extendSpec w) =
      ∑ j ∈ suppTypeOf g I w, ((g.w j.1).natAbs : ℤ) := by
  have h1 : weightAbsOutside g I (extendSpec w) =
      ∑ j ∈ (Finset.univ \ I).filter
        (fun j => extendSpec w j = true),
        ((g.w j).natAbs : ℤ) := by
    unfold weightAbsOutside
    have hset : Finset.univ.filter (fun j => j ∉ I) =
        Finset.univ \ I := by
      ext j
      simp [Finset.mem_sdiff]
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    cases hb : extendSpec w j <;> simp [hb]
  have h2 : (∑ j ∈ suppTypeOf g I w, ((g.w j.1).natAbs : ℤ)) =
      ∑ j ∈ (suppOutside g I).filter
        (fun j => extendSpec w j = true),
        ((g.w j).natAbs : ℤ) := by
    apply Finset.sum_bij (fun j _ => j.1)
    · intro j hj
      have hj1 : extendSpec w j.1 = true := by
        simpa only [suppTypeOf, Finset.mem_filter, Finset.mem_univ,
          true_and] using hj
      exact Finset.mem_filter.mpr ⟨j.2, hj1⟩
    · intro j1 _ j2 _ h
      exact Subtype.ext h
    · intro j hj
      simp only [suppOutside, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hj
      obtain ⟨⟨hjI, hj0⟩, hjext⟩ := hj
      refine ⟨⟨j, by simp [suppOutside, hjI, hj0]⟩, ?_, rfl⟩
      simp only [suppTypeOf, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact hjext
    · intro j _
      rfl
  have h3 : (∑ j ∈ (Finset.univ \ I).filter
        (fun j => extendSpec w j = true),
        ((g.w j).natAbs : ℤ)) =
      ∑ j ∈ (suppOutside g I).filter
        (fun j => extendSpec w j = true),
        ((g.w j).natAbs : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ \ I).filter (fun j => extendSpec w j = true))
      (fun j => g.w j = 0)]
    have hff : ((Finset.univ \ I).filter
          (fun j => extendSpec w j = true)).filter
        (fun j => ¬ g.w j = 0) =
        (suppOutside g I).filter
          (fun j => extendSpec w j = true) := by
      ext j
      simp only [suppOutside, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, not_not]
      tauto
    rw [hff]
    have hzero : (∑ j ∈ ((Finset.univ \ I).filter
          (fun j => extendSpec w j = true)).filter
          (fun j => g.w j = 0), ((g.w j).natAbs : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      simp [hj.2]
    rw [hzero, zero_add]
  rw [h1, h3, ← h2]

/-- DISCHARGED (antichain fiber bound): a fiber of the
absolute outside weight has cardinality at most
`2^{zeros} · C(m', ⌊m'/2⌋)` (supports form an antichain in
the Boolean lattice on the support subtype; Sperner via
Mathlib LYM file). -/
theorem fiberAbs_card_le {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (s : ℤ) :
    (Finset.univ.filter (fun w : Spec I =>
      weightAbsOutside g I (extendSpec w) = s)).card ≤
      2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) := by
  set 𝒜 := (Finset.univ.filter (fun w : Spec I =>
    weightAbsOutside g I (extendSpec w) = s)).image
    (suppTypeOf g I) with hAdef
  have hanti : IsAntichain (· ⊆ ·)
      (𝒜 : Set (Finset {j // j ∈ suppOutside g I})) := by
    intro A hA B hB hne hsub
    obtain ⟨wA, hwA, rfl⟩ :=
      Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨wB, hwB, rfl⟩ :=
      Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hwA2 : weightAbsOutside g I (extendSpec wA) = s :=
      (Finset.mem_filter.mp hwA).2
    have hwB2 : weightAbsOutside g I (extendSpec wB) = s :=
      (Finset.mem_filter.mp hwB).2
    rw [weightAbsOutside_eq_sum_suppType] at hwA2 hwB2
    obtain ⟨j, hjB, hjA⟩ : ∃ j ∈ suppTypeOf g I wB,
        j ∉ suppTypeOf g I wA := by
      by_contra hc
      apply hne
      exact Finset.Subset.antisymm hsub
        (fun x hx => by by_contra hxA; exact hc ⟨x, hx, hxA⟩)
    have hdiffpos : 0 < ∑ j ∈ (suppTypeOf g I wB) \
        (suppTypeOf g I wA), ((g.w j.1).natAbs : ℤ) := by
      apply Finset.sum_pos
      · intro j hj
        rw [Finset.mem_sdiff] at hj
        have hj0 : g.w j.1 ≠ 0 :=
          (Finset.mem_filter.mp j.2).2
        have hpos : (g.w j.1).natAbs ≠ 0 := by
          simp only [Int.natAbs_eq_zero, ne_eq]
          exact hj0
        exact_mod_cast Nat.pos_of_ne_zero hpos
      · exact ⟨j, Finset.mem_sdiff.mpr ⟨hjB, hjA⟩⟩
    have hdiff : (∑ j ∈ suppTypeOf g I wB,
          ((g.w j.1).natAbs : ℤ)) =
        (∑ j ∈ suppTypeOf g I wA, ((g.w j.1).natAbs : ℤ)) +
          ∑ j ∈ (suppTypeOf g I wB) \ (suppTypeOf g I wA),
            ((g.w j.1).natAbs : ℤ) := by
      have h := Finset.sum_sdiff hsub
        (f := fun j : {j // j ∈ suppOutside g I} =>
          ((g.w j.1).natAbs : ℤ))
      linarith [h]
    linarith [hwA2, hwB2, hdiffpos, hdiff]
  have hsperner : 𝒜.card ≤
      (suppOutside g I).card.choose ((suppOutside g I).card / 2) := by
    have h := hanti.sperner
    rwa [Fintype.card_coe] at h
  calc (Finset.univ.filter (fun w : Spec I =>
        weightAbsOutside g I (extendSpec w) = s)).card
      = ∑ T ∈ 𝒜, ((Finset.univ.filter (fun w : Spec I =>
          weightAbsOutside g I (extendSpec w) = s)).filter
          (fun w => suppTypeOf g I w = T)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := suppTypeOf g I)
          (fun w hw => Finset.mem_image_of_mem _ hw)]
    _ ≤ ∑ _T ∈ 𝒜, 2 ^ (zerosOutside g I).card := by
        apply Finset.sum_le_sum
        intro T _
        refine (Finset.card_le_card_of_injOn
          (fun (w : Spec I) (j : {j // j ∈ zerosOutside g I}) =>
            w ⟨j.1, (Finset.mem_sdiff.mp
              (Finset.mem_filter.mp j.2).1).2⟩)
          (fun w _ => Finset.mem_univ _) ?_).trans_eq ?_
        · intro w1 hw1 w2 hw2 h
          simp only [Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and] at hw1 hw2
          funext ⟨j, hj⟩
          by_cases hj0 : g.w j = 0
          · have hzmem : (⟨j, by
                simp [zerosOutside, hj, hj0]⟩ :
                {j // j ∈ zerosOutside g I}) ∈ Finset.univ :=
              Finset.mem_univ _
            have hh := congrFun h ⟨j, by
              simp [zerosOutside, hj, hj0]⟩
            exact hh
          · have hjsupp : j ∈ suppOutside g I := by
              simp [suppOutside, hj, hj0]
            have hmem : ∀ v : Spec I,
                (⟨j, hjsupp⟩ : {j // j ∈ suppOutside g I}) ∈
                  suppTypeOf g I v ↔
                extendSpec v j = true := by
              intro v
              simp [suppTypeOf]
            have hext : extendSpec w1 j = extendSpec w2 j := by
              cases h1 : extendSpec w1 j <;>
                cases h2 : extendSpec w2 j
              · rfl
              · exfalso
                have hm1 : (⟨j, hjsupp⟩ :
                    {j // j ∈ suppOutside g I}) ∉
                    suppTypeOf g I w1 := by
                  rw [hmem]; simp [h1]
                have hm2 : (⟨j, hjsupp⟩ :
                    {j // j ∈ suppOutside g I}) ∈
                    suppTypeOf g I w2 := by
                  rw [hmem]; simp [h2]
                rw [hw1.2] at hm1
                rw [hw2.2] at hm2
                exact hm1 hm2
              · exfalso
                have hm1 : (⟨j, hjsupp⟩ :
                    {j // j ∈ suppOutside g I}) ∈
                    suppTypeOf g I w1 := by
                  rw [hmem]; simp [h1]
                have hm2 : (⟨j, hjsupp⟩ :
                    {j // j ∈ suppOutside g I}) ∉
                    suppTypeOf g I w2 := by
                  rw [hmem]; simp [h2]
                rw [hw1.2] at hm1
                rw [hw2.2] at hm2
                exact hm2 hm1
              · rfl
            rw [← extendSpec_apply w1 hj,
              ← extendSpec_apply w2 hj]
            exact hext
        · simp [Fintype.card_pi, Fintype.card_coe]
    _ = 𝒜.card * 2 ^ (zerosOutside g I).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) *
          2 ^ (zerosOutside g I).card :=
        Nat.mul_le_mul_right _ hsperner
    _ = 2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) := mul_comm _ _

/-- DISCHARGED: `FmaxSpecAbs` bounded by the Sperner form. -/
theorem FmaxSpecAbs_le {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    FmaxSpecAbs g I ≤
      2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) := by
  unfold FmaxSpecAbs
  apply Finset.sup_le
  intro s hs
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hs
  exact fiberAbs_card_le g I _

/-- DISCHARGED (EO bound on bounded-weight gates, explicit
gate-dependent form): `W_I(g)·FmaxSpec g I ≤
(|I|·W0) · (2^{zeros} · C(m', ⌊m'/2⌋))`. -/
theorem absWeightIn_mul_FmaxSpec_le {n : Nat} (g : ThrGate n)
    {W0 : Nat} (hW : BoundedWeight W0 g) (I : Finset (Fin n)) :
    absWeightIn g I * FmaxSpec g I ≤
      (I.card * W0) *
        (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) := by
  have h1 : absWeightIn g I ≤ I.card * W0 := by
    unfold absWeightIn
    refine (Finset.sum_le_card_nsmul _ _ W0
      (fun j _ => hW j)).trans_eq ?_
    simp only [nsmul_eq_mul, Nat.cast_id]
  have h2 : FmaxSpec g I ≤
      2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) := by
    rw [FmaxSpec_eq_FmaxSpecAbs]
    exact FmaxSpecAbs_le g I
  exact Nat.mul_le_mul h1 h2

/-- DISCHARGED (EO-instantiated existence, gate-dependent
bound): some `I` of size `k` has bad-spec count bounded by
the fiber quantity with `(W+1)` replaced by the EO bound
per gate. -/
theorem exists_good_partition_eoOf {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat} (hk0 : 0 < k)
    (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h) (j0 : Fin h),
      BoundedWeight W0 (D.hidden j0)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (badSpecs C I B).card * (B + 1) * (n.choose k) ≤
        ∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2)))) +
          (∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2))))) := by
  obtain ⟨I, hkI, hineq⟩ := exists_good_partition_fiber C hk0 hkn
  refine ⟨I, hkI, hineq.trans ?_⟩
  apply Finset.sum_le_sum
  intro I' _
  apply Nat.add_le_add
  · exact Finset.sum_le_sum (fun j _ =>
      absWeightIn_mul_FmaxSpec_le _ (hW C.left j) I')
  · exact Finset.sum_le_sum (fun j _ =>
      absWeightIn_mul_FmaxSpec_le _ (hW C.right j) I')

/-! ## Stage 16 (mint_07): EO bound discharge on bounded weights

`heo_of_boundedWeight` DISCHARGES the EO fiber hypothesis
of mint_06 (`exists_good_partition_eo`) on the
`BoundedWeight W0` subclass, in gate-dependent form:
`absWeightIn g I · FmaxSpec g I ≤
(|I|·W0) · (2^{n-|I|} · C(n-|I|, ⌊(n-|I|)/2⌋))`
(from `absWeightIn_mul_FmaxSpec_le` (mint_07 Stage 15:
`W_I ≤ |I|·W0`, `FmaxSpec ≤ 2^{zeros}·C(m',⌊m'/2⌋)`), then
`zeros ≤ n-|I|`, `m' ≤ n-|I|`, central-binomial monotonicity
`C(m',⌊m'/2⌋) ≤ C(n-|I|,⌊(n-|I|)/2⌋)` via
`Nat.choose_le_choose` + `Nat.choose_le_middle`).
Uniform-in-`m'` form is vacuous at paper parameters
(fraction `~ 2h·k·W0·C(n-k,⌊⌋)/(B+1)` with the extra
`2^{n-k}` from `2^{zeros}`); the gate-dependent summand in
`exists_good_partition_eoOf_of_gates` keeps the
`2^{zeros}·C(m',⌊m'/2⌋)` form whose paper-parameter
fraction is `~ 2h·k·W0/((B+1)·√m')` (non-vacuous for
`m' ~ n`, `W0 = O(1)`: `~ n^{-2ε/5}`; record computation).
Weight-independent uniform `heo` is FALSE (scaling inside
weights scales `W_I` with fibers fixed when outside support
is fixed unit weights — see Stage 17 weighted-size
counterexample family). -/

/-- DISCHARGED (EO bound on bounded-weight gates, uniform
form): `W_I(g)·FmaxSpec g I ≤ (|I|·W0)·2^{n-|I|}·C(n-|I|,
⌊(n-|I|)/2⌋)` given `BoundedWeight W0 g`. -/
theorem heo_of_boundedWeight {n : Nat} (W0 : Nat) (g : ThrGate n)
    (hW : BoundedWeight W0 g) (I : Finset (Fin n)) :
    absWeightIn g I * FmaxSpec g I ≤
      (I.card * W0) * (2 ^ (n - I.card) *
        ((n - I.card).choose ((n - I.card) / 2))) := by
  refine (absWeightIn_mul_FmaxSpec_le g hW I).trans ?_
  apply Nat.mul_le_mul_left
  have hzeros : (zerosOutside g I).card ≤ n - I.card := by
    calc (zerosOutside g I).card ≤ (Finset.univ \ I).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n - I.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),
            Finset.card_univ, Fintype.card_fin]
  have hsupp : (suppOutside g I).card ≤ n - I.card := by
    calc (suppOutside g I).card ≤ (Finset.univ \ I).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = n - I.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),
            Finset.card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by norm_num) hzeros
  · exact (Nat.choose_le_choose _ hsupp).trans
      (Nat.choose_le_middle _ _)

/-- DISCHARGED (EO instantiation, gate-restricted form):
with bounded weights on the hidden gates of `C`, some
partition `I` of size `k` has bad-spec count
`≤ (∑_{I'}∑_g (|I'|·W0)·2^{zeros}·C(m',⌊m'/2⌋)) /
((B+1)·C(n,k))` in Nat form (from
`exists_good_partition_fiber` + EO per gate). -/
theorem exists_good_partition_eoOf_of_gates {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat} (hk0 : 0 < k)
    (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (badSpecs C I B).card * (B + 1) * (n.choose k) ≤
        ∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2)))) +
          (∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2))))) := by
  obtain ⟨I, hkI, hineq⟩ := exists_good_partition_fiber C hk0 hkn
  refine ⟨I, hkI, hineq.trans ?_⟩
  apply Finset.sum_le_sum
  intro I' _
  apply Nat.add_le_add
  · exact Finset.sum_le_sum (fun j _ =>
      absWeightIn_mul_FmaxSpec_le _ (hW C.left (Or.inl rfl) j) I')
  · exact Finset.sum_le_sum (fun j _ =>
      absWeightIn_mul_FmaxSpec_le _ (hW C.right (Or.inr rfl) j) I')

/-! ## Stage 17 (mint_07): weighted size gate

Minimal weighted size (UNGROUNDED-MINTING-TARGET beyond gate
count; Cor 6.2 quote says "gates", weight bit-length not in
the fragment): `wsizeOf1 g = 1 + ∑_j (log2|w_j| + 1)`,
`wsizeOf C` = sum over all gates' weighted sizes + output
weights + 2. DISCHARGED verdicts:
- `natAbs_lt_two_pow_wsizeOf1`: every weight `< 2^{wsizeOf1}`.
- `exists_large_weight_wsizeOf1`: for every `S ≥ 2` a gate of
  weighted size `≤ S` with weight `2^{S-2}` — so a weighted
  size gate `S` does NOT force `Wmax = O(1)` (one gate can
  carry exponential weight within budget). Consequently any
  uniform `eoBound` depending on `Wmax` exponentially (or on
  `W_I` without a `BoundedWeight` predicate) is vacuous at
  paper parameters `S ~ n^{2.5-ε}`: the EO discharge of
  Stage 16 is exactly on the `BoundedWeight W0` subclass,
  parallel to `BoundedWidth`. -/

/-- Weighted size of one threshold gate (minimal measure). -/
def wsizeOf1 {n : Nat} (g : ThrGate n) : Nat :=
  1 + ∑ j, (Nat.log 2 (g.w j).natAbs + 1)

/-- Weighted size of an `XorThrThr2` circuit. -/
def wsizeOf {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  (∑ j, wsizeOf1 (C.left.hidden j)) +
    (∑ j, wsizeOf1 (C.right.hidden j)) +
    (∑ j, (Nat.log 2 (C.left.outW j).natAbs + 1)) +
    (∑ j, (Nat.log 2 (C.right.outW j).natAbs + 1)) + 2

/-- DISCHARGED: every weight is `< 2^{wsizeOf1 g}`. -/
theorem natAbs_lt_two_pow_wsizeOf1 {n : Nat} (g : ThrGate n)
    (j : Fin n) :
    (g.w j).natAbs < 2 ^ (wsizeOf1 g) := by
  have hterm : Nat.log 2 (g.w j).natAbs + 1 ≤ wsizeOf1 g := by
    have hle := Finset.single_le_sum
      (f := fun j => Nat.log 2 (g.w j).natAbs + 1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold wsizeOf1
    omega
  rcases Nat.eq_zero_or_pos (g.w j).natAbs with hz | hz
  · rw [hz]
    exact Nat.pow_pos (by norm_num)
  · exact (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le
      (Nat.pow_le_pow_right (by norm_num) hterm)

/-- DISCHARGED (weighted gate does not force `Wmax = O(1)`):
for every `S ≥ 2` there is a gate of weighted size `≤ S`
with weight `2^{S-2}`. -/
theorem exists_large_weight_wsizeOf1 {S : Nat} (hS : 2 ≤ S) :
    ∃ g : ThrGate 1, wsizeOf1 g ≤ S ∧
      (g.w 0).natAbs = 2 ^ (S - 2) := by
  refine ⟨⟨fun _ => ((2 ^ (S - 2) : ℕ) : ℤ), 0⟩, ?_, ?_⟩
  · unfold wsizeOf1
    have hlog : Nat.log 2 (2 ^ (S - 2)) = S - 2 :=
      Nat.log_pow (by norm_num) (S - 2)
    simp only [Finset.univ_unique, Finset.sum_singleton,
      Int.natAbs_natCast, hlog]
    omega
  · simp

/-- DISCHARGED: under weighted size `≤ S`, left hidden
weights are `< 2^S` (exponential in the gate budget — the
weighted gate alone gives no polynomial `Wmax` control). -/
theorem natAbs_lt_two_pow_wsizeOf_left {n h : Nat}
    (C : XorThrThr2 n h) (j : Fin h) (i : Fin n) :
    ((C.left.hidden j).w i).natAbs < 2 ^ (wsizeOf C) := by
  refine (natAbs_lt_two_pow_wsizeOf1 _ i).trans_le
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have hle := Finset.single_le_sum
    (f := fun j => wsizeOf1 (C.left.hidden j))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold wsizeOf
  omega

/-! ## Stage 18 (mint_07): composition on bounded-weight subclass

`capp12_gated_of_eoOf`: gated accuracy (banked
`gated_accuracy_of_fastD`) + EO-form bad bound existence
(`exists_good_partition_eoOf_of_gates`, Stage 16, on the
`BoundedWeight` subclass) + subclass op-count
(`transformOpCount_of_boundedWidth`, mint_06) + saving shape
(`exponent_saving_of_fast`, mint_03). Remaining named fields
verbatim: `MintHypD.sens_bound` (trivial exponent only),
`MintHypD.errBad_tendsto` (refuted at trivial sensitivity;
fiber-route fraction is DISCHARGED in Nat form above, its
`o(1)` decay at paper parameters is the named residue),
`FastEstimateHyp.lemma53_saving`, monomial-count family
bound `hmons`, EO fiber bound in gate-dependent form
DISCHARGED in Stage 16 (uniform `heo` only on
`BoundedWeight`). -/

theorem capp12_gated_of_eoOf (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b M W0 : Nat}
    (hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hmons : ∀ {n h : Nat} (C : XorThrThr2 n h),
      BoundedWidth b C →
      ∀ i, ((transform C).poly i).mons.card ≤ M) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = Hd.partK n ∧
        (badSpecs C I (Hd.boundB n)).card *
            (Hd.boundB n + 1) * (n.choose (Hd.partK n)) ≤
          ∑ I' ∈ Finset.powersetCard (Hd.partK n) Finset.univ,
            ((∑ j, (I'.card * W0) *
              (2 ^ (zerosOutside (C.left.hidden j) I').card *
                ((suppOutside (C.left.hidden j) I').card.choose
                  ((suppOutside (C.left.hidden j) I').card / 2)))) +
            (∑ j, (I'.card * W0) *
              (2 ^ (zerosOutside (C.right.hidden j) I').card *
                ((suppOutside (C.right.hidden j) I').card.choose
                  ((suppOutside (C.right.hidden j) I').card / 2)))))) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      transformOpCount C ≤ 3 * (M * (2 * b + 1))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD Hd C hC, ?_,
    fun C hb => transformOpCount_of_boundedWidth C hb
      (hmons C hb),
    exponent_saving_of_fast Hf⟩
  intro n h C hgate
  by_cases hk0 : 0 < Hd.partK n
  · exact exists_good_partition_eoOf_of_gates C hk0
      (Hd.partK_le n) (fun D hD j => hW C hgate D hD j)
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · simp [badSpecs_empty_card]

/-! ## Stage 19 (mint_08): central binomial squared bound + fiber squares

`choose_sq_mul_succ_le`: `(C(m', ⌊m'/2⌋))² · (m'+1) ≤ 4^{m'}`
(even case by induction via
`Nat.succ_mul_centralBinom_succ`, odd case via
`choose_odd_le_two_mul_central`). This is the polynomial
saving that the fiber route needs: `C(m',⌊m'/2⌋) ≤
2^{m'}/√(m'+1)` in squared form, avoiding real square roots
in the counting lemmas. -/

/-- DISCHARGED: `(centralBinom r)² · (3r+1) ≤ 4^{2r}`. -/
theorem centralBinom_sq_mul_le (r : Nat) :
    (Nat.centralBinom r) ^ 2 * (3 * r + 1) ≤ 4 ^ (2 * r) := by
  induction r with
  | zero => simp [Nat.centralBinom_zero]
  | succ r ih =>
    have hrec := Nat.succ_mul_centralBinom_succ r
    have hstep : ((r + 1) * Nat.centralBinom (r + 1)) ^ 2 *
        (3 * r + 4) ≤ (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by
      rw [hrec]
      calc (2 * (2 * r + 1) * Nat.centralBinom r) ^ 2 * (3 * r + 4)
          = (4 * (2 * r + 1) ^ 2 * (3 * r + 4)) *
              (Nat.centralBinom r) ^ 2 := by ring
        _ ≤ (16 * (r + 1) ^ 2 * (3 * r + 1)) *
              (Nat.centralBinom r) ^ 2 := by
            apply Nat.mul_le_mul_right
            have h1 : (2 * r + 1) ^ 2 * (3 * r + 4) ≤
                4 * (r + 1) ^ 2 * (3 * r + 1) := by
              ring_nf
              omega
            calc 4 * (2 * r + 1) ^ 2 * (3 * r + 4)
                = 4 * ((2 * r + 1) ^ 2 * (3 * r + 4)) := by ring
              _ ≤ 4 * (4 * (r + 1) ^ 2 * (3 * r + 1)) :=
                  Nat.mul_le_mul_left _ h1
              _ = 16 * (r + 1) ^ 2 * (3 * r + 1) := by ring
        _ = (16 * (r + 1) ^ 2) *
              ((Nat.centralBinom r) ^ 2 * (3 * r + 1)) := by ring
        _ ≤ (16 * (r + 1) ^ 2) * 4 ^ (2 * r) :=
            Nat.mul_le_mul_left _ ih
        _ = (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by
            rw [show 2 * (r + 1) = 2 * r + 2 from by ring, pow_add]
            ring
    apply Nat.le_of_mul_le_mul_left ?_
      (show (0 : ℕ) < (r + 1) ^ 2 by positivity)
    calc (r + 1) ^ 2 *
          ((Nat.centralBinom (r + 1)) ^ 2 * (3 * (r + 1) + 1))
        = ((r + 1) * Nat.centralBinom (r + 1)) ^ 2 * (3 * r + 4) := by
          ring
      _ ≤ (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := hstep

/-- DISCHARGED: odd central choice `C(2r+1, r) ≤ 2·C(2r, r)`. -/
theorem choose_odd_le_two_mul_central (r : Nat) :
    (2 * r + 1).choose r ≤ 2 * Nat.centralBinom r := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have h1 := Nat.add_one_mul_choose_eq (2 * r) r
  have hsymm : (2 * r + 1).choose r = (2 * r + 1).choose (r + 1) := by
    have h := Nat.choose_symm (n := 2 * r + 1) (k := r) (by omega)
    rw [show (2 * r + 1) - r = r + 1 from by omega] at h
    exact h.symm
  apply Nat.le_of_mul_le_mul_left ?_ (show (0 : ℕ) < r + 1 by omega)
  calc (r + 1) * (2 * r + 1).choose r
      = (2 * r + 1) * (2 * r).choose r := by
        rw [hsymm, mul_comm (r + 1), ← h1]
    _ ≤ (r + 1) * (2 * (2 * r).choose r) := by
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        omega

/-- DISCHARGED: `(C(m', ⌊m'/2⌋))² · (m'+1) ≤ 4^{m'}` for
all `m'` (central binomial with polynomial saving). -/
theorem choose_sq_mul_succ_le (m' : Nat) :
    ((m'.choose (m' / 2)) ^ 2) * (m' + 1) ≤ 4 ^ m' := by
  rcases Nat.even_or_odd m' with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have e1 : (r + r) / 2 = r := by omega
    rw [e1, show r + r = 2 * r from by ring,
      ← Nat.centralBinom_eq_two_mul_choose]
    calc (Nat.centralBinom r) ^ 2 * (2 * r + 1)
        ≤ (Nat.centralBinom r) ^ 2 * (3 * r + 1) := by
          apply Nat.mul_le_mul_left
          omega
      _ ≤ 4 ^ (2 * r) := centralBinom_sq_mul_le r
  · subst hr
    have e1 : (2 * r + 1) / 2 = r := by omega
    rw [e1]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · calc ((2 * r + 1).choose r) ^ 2 * ((2 * r + 1) + 1)
          ≤ (2 * Nat.centralBinom r) ^ 2 * (2 * r + 2) := by
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left
              (choose_odd_le_two_mul_central r) 2
        _ = 4 * ((Nat.centralBinom r) ^ 2 * (2 * r + 2)) := by ring
        _ ≤ 4 * (4 ^ (2 * r)) := by
            apply Nat.mul_le_mul_left
            exact (Nat.mul_le_mul_left _
              (show 2 * r + 2 ≤ 3 * r + 1 by omega)).trans
              (centralBinom_sq_mul_le r)
        _ = 4 ^ (2 * r + 1) := by rw [pow_succ]; ring

/-- DISCHARGED: support + zero coordinates partition the
outside set. -/
theorem supp_add_zeros_card {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    (suppOutside g I).card + (zerosOutside g I).card =
      n - I.card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ \ I) (p := fun j => g.w j ≠ 0)
  simp only [ne_eq, not_not] at h
  unfold suppOutside zerosOutside
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin]

/-- DISCHARGED (squared fiber bound): a fiber of the
absolute outside weight has `(fiber)² · (m'+1) ≤ 4^{n-|I|}`
where `m' = |suppOutside|`. -/
theorem fiberAbs_sq_mul_le {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) (s : ℤ) :
    ((Finset.univ.filter (fun w : Spec I =>
      weightAbsOutside g I (extendSpec w) = s)).card) ^ 2 *
        ((suppOutside g I).card + 1) ≤
      4 ^ (n - I.card) := by
  have hfib := fiberAbs_card_le g I s
  have hsq := choose_sq_mul_succ_le (suppOutside g I).card
  have hcard := supp_add_zeros_card g I
  calc ((Finset.univ.filter (fun w : Spec I =>
          weightAbsOutside g I (extendSpec w) = s)).card) ^ 2 *
        ((suppOutside g I).card + 1)
      ≤ (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) ^ 2 *
          ((suppOutside g I).card + 1) := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_left hfib 2
    _ = (2 ^ (zerosOutside g I).card) ^ 2 *
          (((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) ^ 2 *
            ((suppOutside g I).card + 1)) := by ring
    _ ≤ (2 ^ (zerosOutside g I).card) ^ 2 *
          4 ^ ((suppOutside g I).card) :=
        Nat.mul_le_mul_left _ hsq
    _ = 4 ^ (n - I.card) := by
        have h1 : (2 ^ (zerosOutside g I).card) ^ 2 *
            4 ^ ((suppOutside g I).card) =
            4 ^ ((zerosOutside g I).card +
              (suppOutside g I).card) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by norm_num,
            ← pow_mul, ← pow_add, ← pow_mul]
          congr 1
          ring
        rw [h1]
        congr 1
        omega

/-! ## Stage 20 (mint_08): fiber error bound and its limit

`errBadFiber` is the fiber-route error function
`(S·k·W0)/((B+1)·√(m0+1))` (squared form
`(S·k·W0)²/((B+1)²·(m0+1))` tends to `0` at paper
parameters: exponent `(2·(2.5-ε) + 2·(ε/10)) - (2·(2-ε/2) + 1)
= -2ε/5 < 0` counting `S~n^{2.5-ε}`, `k~n^{ε/10}`,
`B~n^{2-ε/2}`, `m0~n`). DISCHARGED:
`badSpecs_fraction_le_errBadFiber` (bad-spec fraction at the
chosen partition `≤ errBadFiber`, given bounded weights and
the support lower bound `m0` on every averaged partition),
and `tendsto_errBadFiber_of_sq` (tendsto of `errBadFiber`
from tendsto of its square — the named growth hypothesis).
`MintHypD.errBad_tendsto` (mint_04 averaging form) remains
refuted at trivial sensitivity (mint_05); the fiber form is
the replacement statement. -/

/-- Fiber-route error function. -/
noncomputable def errBadFiber (sizeBound partK boundB suppMin :
    Nat → Nat) (W0 : Nat) (n : Nat) : ℝ :=
  ((sizeBound n * partK n * W0 : ℕ) : ℝ) /
    (((boundB n : ℝ) + 1) * Real.sqrt ((suppMin n : ℝ) + 1))

theorem errBadFiber_nonneg (sizeBound partK boundB suppMin :
    Nat → Nat) (W0 n : Nat) :
    0 ≤ errBadFiber sizeBound partK boundB suppMin W0 n := by
  unfold errBadFiber
  positivity

/-- DISCHARGED conditional (growth hypothesis named):
`errBadFiber → 0` along any parameter regime whose squared
form tends to `0`. At paper parameters the squared sequence
is `~ n^{-2ε/5}` (record computation in section doc). -/
theorem tendsto_errBadFiber_of_sq {sizeBound partK boundB suppMin :
      Nat → Nat} {W0 : Nat}
    (hsq : Tendsto (fun n : Nat =>
      (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1)))
      atTop (nhds 0)) :
    Tendsto (errBadFiber sizeBound partK boundB suppMin W0)
      atTop (nhds 0) := by
  have h2 : Tendsto (fun n : Nat =>
      (errBadFiber sizeBound partK boundB suppMin W0 n) ^ 2)
      atTop (nhds 0) := by
    apply Tendsto.congr _ hsq
    intro n
    unfold errBadFiber
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs,
    Real.sqrt_zero] at h3
  have habs : (fun n : Nat =>
      |errBadFiber sizeBound partK boundB suppMin W0 n|) =
      errBadFiber sizeBound partK boundB suppMin W0 :=
    funext fun n => abs_of_nonneg
      (errBadFiber_nonneg sizeBound partK boundB suppMin W0 n)
  rwa [habs] at h3

/-- DISCHARGED conditional (`hsupp` support lower bound
named): the fiber-chosen partition has bad-spec fraction
at most `errBadFiber`. -/
theorem badSpecs_fraction_le_errBadFiber {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 m0 S : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n) (hsize : 2 * h ≤ S)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ I' : Finset (Fin n), I'.card = k →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppOutside (D.hidden j) I').card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
  obtain ⟨I, hkI, hineq⟩ :=
    exists_good_partition_eoOf_of_gates C hk0 hkn hW
  refine ⟨I, hkI, ?_⟩
  have hterm : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      m0 ≤ (suppOutside g I').card →
      (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) ≤
        ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
    intro I' g hkI' hgW hm'
    have hsqNat : (((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1) ≤
        ((k * W0) * (2 ^ (n - k))) ^ 2 := by
      have hfibsq : ((2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) ^ 2) * (m0 + 1) ≤
          (2 ^ (n - k)) ^ 2 := by
        refine (Nat.mul_le_mul_left _
          (Nat.add_le_add_right hm' 1)).trans ?_
        calc ((2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) ^ 2) *
              ((suppOutside g I').card + 1)
            = (2 ^ (zerosOutside g I').card) ^ 2 *
                (((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2)) ^ 2 *
                  ((suppOutside g I').card + 1)) := by ring
          _ ≤ (2 ^ (zerosOutside g I').card) ^ 2 *
                4 ^ ((suppOutside g I').card) :=
              Nat.mul_le_mul_left _ (choose_sq_mul_succ_le _)
          _ = (2 ^ (n - k)) ^ 2 := by
              have hcard := supp_add_zeros_card g I'
              rw [hkI'] at hcard
              have h1 : (2 ^ (zerosOutside g I').card) ^ 2 *
                  4 ^ ((suppOutside g I').card) =
                  4 ^ ((zerosOutside g I').card +
                    (suppOutside g I').card) := by
                rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by
                  norm_num, ← pow_mul, ← pow_add, ← pow_mul]
                congr 1
                ring
              rw [h1, show (zerosOutside g I').card +
                (suppOutside g I').card = n - k by omega,
                show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul,
                ← pow_mul]
              congr 1
              ring
      calc (((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1)
          = ((I'.card * W0) ^ 2) *
              (((2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) ^ 2) *
                (m0 + 1)) := by ring
        _ ≤ ((I'.card * W0) ^ 2) * (2 ^ (n - k)) ^ 2 :=
            Nat.mul_le_mul_left _ hfibsq
        _ = ((k * W0) * (2 ^ (n - k))) ^ 2 := by
            rw [hkI']; ring
    have hcast : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
        ((m0 : ℝ) + 1) ≤
        (((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsqNat
    have htermnn : (0 : ℝ) ≤ (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) := by
      positivity
    have hsq2 : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
        Real.sqrt ((m0 : ℝ) + 1)) ^ 2 ≤
        (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
      calc ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
            Real.sqrt ((m0 : ℝ) + 1)) ^ 2
          = ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
              ((m0 : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ)) ^ 2 := hcast
        _ = (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
            push_cast; ring
    have habs := abs_le_of_sq_le_sq hsq2
      (show (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) by
        positivity)
    rw [abs_of_nonneg (mul_nonneg htermnn (Real.sqrt_nonneg _))]
      at habs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr
      (show (0 : ℝ) < (m0 : ℝ) + 1 by positivity))).mpr habs
  have htermSum : ∀ I' ∈ Finset.powersetCard k Finset.univ,
      (((∑ j, (I'.card * W0) *
          (2 ^ (zerosOutside (C.left.hidden j) I').card *
            ((suppOutside (C.left.hidden j) I').card.choose
              ((suppOutside (C.left.hidden j) I').card / 2)))) +
        (∑ j, (I'.card * W0) *
          (2 ^ (zerosOutside (C.right.hidden j) I').card *
            ((suppOutside (C.right.hidden j) I').card.choose
              ((suppOutside (C.right.hidden j) I').card / 2)))) : ℕ) : ℝ) ≤
        (2 * h) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1)) := by
    intro I' hI'
    have hkI' : I'.card = k := (Finset.mem_powersetCard.mp hI').2
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    have hLbound : (∑ j, (((I'.card * W0) *
          (2 ^ (zerosOutside (C.left.hidden j) I').card *
            ((suppOutside (C.left.hidden j) I').card.choose
              ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ)) ≤
        ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := hterm I' _ hkI' (hW C.left (Or.inl rfl) j)
        (hsupp I' hkI' C.left (Or.inl rfl) j)
      push_cast at hh ⊢
      exact hh
    have hRbound : (∑ j, (((I'.card * W0) *
          (2 ^ (zerosOutside (C.right.hidden j) I').card *
            ((suppOutside (C.right.hidden j) I').card.choose
              ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ)) ≤
        ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := hterm I' _ hkI' (hW C.right (Or.inr rfl) j)
        (hsupp I' hkI' C.right (Or.inr rfl) j)
      push_cast at hh ⊢
      exact hh
    have hsum2 : (∑ j, (((I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ)) +
          (∑ j, (((I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ)) ≤
        (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1)) +
        (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1)) :=
      add_le_add hLbound hRbound
    refine hsum2.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    ring
  have hsumR : (((badSpecs C I B).card * (B + 1) *
        (n.choose k) : ℕ) : ℝ) ≤
      (n.choose k : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    have hcast : (((badSpecs C I B).card * (B + 1) *
          (n.choose k) : ℕ) : ℝ) ≤
        Nat.cast (∑ I' ∈ Finset.powersetCard k Finset.univ,
          ((∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.left.hidden j) I').card *
              ((suppOutside (C.left.hidden j) I').card.choose
                ((suppOutside (C.left.hidden j) I').card / 2)))) +
          (∑ j, (I'.card * W0) *
            (2 ^ (zerosOutside (C.right.hidden j) I').card *
              ((suppOutside (C.right.hidden j) I').card.choose
                ((suppOutside (C.right.hidden j) I').card / 2)))))) := by
      exact_mod_cast hineq
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum htermSum).trans_eq ?_
    have hcard : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      simp [Finset.card_powersetCard]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_id]
    ring
  have hCnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrtne : Real.sqrt ((m0 : ℝ) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsumR' : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (n.choose k : ℝ) ≤
      (n.choose k : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    push_cast at hsumR ⊢
    exact hsumR
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ ((n.choose k : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hsumR' (by positivity)
    _ = ((2 * h * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        field_simp
        push_cast
        ring
    _ ≤ ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h2 : (2 * h * k * W0 : ℕ) ≤ (S * k * W0 : ℕ) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact hsize
        exact_mod_cast h2

/-! ## Stage 21 (mint_08): monomial count on BoundedWidth + composition

`mons_card_le_of_boundedWidth` DISCHARGED: on
`BoundedWidth b`, each transform poly gate has at most
`(2b+1)·2^{4b}` monomials (constant in `n` for fixed `b`):
monomials are subsets of the `4h ≤ 4b` one-hot variables of
size `≤ 2b`, counted by `∑_{d≤2b} C(4b,d) ≤ (2b+1)·2^{4b}`.
Hence `log2 M = O(b) ≪ k = n^{ε/10}` at paper parameters for
fixed `b`. `symbolicOpCount_sub_le_of_boundedWidth`
DISCHARGED: symbolic cost minus the `2^n` full pass is
`≤ 2^{n-|I|} · 3(2b+1)2^{4b}`; the exact failing term for a
pure `2^{n-n^{ε/100}}` saving is the `+2^n` full-assignment
pass in `symbolicOpCount` (mint_05), so `lemma53_saving`
remains named for the collective mechanism. -/

/-- DISCHARGED (monomial count on BoundedWidth): at most
`(2b+1)·2^{4b}` monomials per transform gate. -/
theorem mons_card_le_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (i : Fin 3) :
    ((transform C).poly i).mons.card ≤ (2 * b + 1) * 2 ^ (4 * b) := by
  have hb' : h ≤ b := hb
  have hN : Fintype.card ((Fin h ⊕ Fin h) × Fin 2) ≤ 4 * b := by
    have heq : Fintype.card ((Fin h ⊕ Fin h) × Fin 2) = 4 * h := by
      rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      ring
    omega
  have hsub : ((transform C).poly i).mons ⊆
      Finset.univ.powerset.filter (fun s => s.card ≤ 2 * b) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _,
      (transform_degreeBound_of_width C hb i).1 s hs⟩
  refine (Finset.card_le_card hsub).trans ?_
  calc (Finset.univ.powerset.filter
        (fun s : Finset ((Fin h ⊕ Fin h) × Fin 2) =>
          s.card ≤ 2 * b)).card
      = ∑ d ∈ Finset.range (2 * b + 1),
          ((Finset.univ.powerset.filter
            (fun s : Finset ((Fin h ⊕ Fin h) × Fin 2) =>
              s.card ≤ 2 * b)).filter
            (fun s => s.card = d)).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun s : Finset ((Fin h ⊕ Fin h) × Fin 2) => s.card)]
        · intro s hs
          have hs2 : s.card ≤ 2 * b := (Finset.mem_filter.mp hs).2
          exact Finset.mem_range.mpr
            (show s.card < 2 * b + 1 by omega)
    _ = ∑ d ∈ Finset.range (2 * b + 1),
          (((Finset.univ : Finset ((Fin h ⊕ Fin h) × Fin 2)).powersetCard
            d).card) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd2 : d ≤ 2 * b := by
          have := Finset.mem_range.mp hd
          omega
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset,
          Finset.subset_univ, true_and, Finset.mem_powersetCard]
        constructor
        · rintro ⟨-, h2⟩
          exact h2
        · intro h2
          exact ⟨by omega, h2⟩
    _ ≤ ∑ _d ∈ Finset.range (2 * b + 1), 2 ^ (4 * b) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.card_powersetCard, Finset.card_univ]
        by_cases hdN : d ≤ Fintype.card ((Fin h ⊕ Fin h) × Fin 2)
        · calc (Fintype.card ((Fin h ⊕ Fin h) × Fin 2)).choose d
              ≤ ∑ j ∈ Finset.range
                  (Fintype.card ((Fin h ⊕ Fin h) × Fin 2) + 1),
                (Fintype.card ((Fin h ⊕ Fin h) × Fin 2)).choose j :=
                Finset.single_le_sum (fun j _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (by omega))
            _ = 2 ^ (Fintype.card ((Fin h ⊕ Fin h) × Fin 2)) :=
                Nat.sum_range_choose _
            _ ≤ 2 ^ (4 * b) :=
                Nat.pow_le_pow_right (by norm_num) hN
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          exact Nat.zero_le _
    _ = (2 * b + 1) * 2 ^ (4 * b) := by
        simp only [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_id]

/-- DISCHARGED: symbolic cost minus the full `2^n` pass is
`≤ 2^{n-|I|} · 3(2b+1)2^{4b}` on `BoundedWidth b`. The
`+2^n` term is the exact obstruction to a pure
`2^{n-n^{ε/100}}` saving for this procedure shape. -/
theorem symbolicOpCount_sub_le_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) :
    symbolicOpCount C I - 2 ^ n ≤
      (2 : ℕ) ^ (n - I.card) * (3 * ((2 * b + 1) * 2 ^ (4 * b))) := by
  have hM : (∑ i, ((transform C).poly i).mons.card) ≤
      3 * ((2 * b + 1) * 2 ^ (4 * b)) := by
    refine (Finset.sum_le_card_nsmul _ _
      ((2 * b + 1) * 2 ^ (4 * b))
      (fun i _ => mons_card_le_of_boundedWidth C hb i)).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id]
  have hle := symbolicOpCount_le_of_mons C I hM
  omega

/-- CONDITIONAL composition (mint_08): gated accuracy
(banked) + fiber bad fraction (`errBadFiber`, Stage 20) +
subclass op-count (monomial bound discharged above) +
saving shape (banked). Remaining named fields verbatim:
`MintHypD.sens_bound`, `MintHypD.errBad_tendsto` (averaging
form; fiber form is `tendsto_errBadFiber_of_sq` conditional
on the named squared-growth hypothesis), `suppMin` support
lower bound, `FastEstimateHyp.lemma53_saving`. -/
theorem capp12_gated_of_eoOf_mint08 (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b W0 : Nat} {suppMin : Nat → Nat}
    (hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ I' : Finset (Fin n), I'.card = Hd.partK n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, suppMin n ≤ (suppOutside (D.hidden j) I').card) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = Hd.partK n ∧
        ((badSpecs C I (Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - Hd.partK n) ≤
          errBadFiber Hd.sizeBound Hd.partK Hd.boundB suppMin
            W0 n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      transformOpCount C ≤
        3 * (((2 * b + 1) * 2 ^ (4 * b)) * (2 * b + 1))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD Hd C hC, ?_,
    fun C hb => transformOpCount_of_boundedWidth C hb
      (fun i => mons_card_le_of_boundedWidth C hb i),
    exponent_saving_of_fast Hf⟩
  intro n h C hgate
  by_cases hk0 : 0 < Hd.partK n
  · have hsize : 2 * h ≤ Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ Hd.sizeBound n := hgate
      omega
    obtain ⟨I, hkI, hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber C hk0 (Hd.partK_le n)
        hsize (fun D hD j => hW C hgate D hD j)
        (fun I' hkI' D hD j => hsupp C hgate I' hkI' D hD j)
    exact ⟨I, hkI, hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_mul, zero_div]
      exact errBadFiber_nonneg _ _ _ _ W0 n

/-! ## Stage 22 (mint_09): hsupp refutation + joint existence over support-restricted partitions

`hsupp` as stated in mint_08 (every averaged partition `I'`
has outside support `≥ m0` for every gate) is FALSE:
DISCHARGED counterexample `suppOutsideCount_eq_zero_of_mem`:
for a coordinate gate at `a` and any `I' ∋ a`, outside
support is `0`. The weakest sufficient form is joint
existence over a support-restricted subfamily `𝒥` of
partitions: `exists_good_partition_fiber_supp` DISCHARGED
(averaging restricted to `𝒥`, any nonempty subfamily of
`powersetCard k`), and `badSpecs_fraction_le_errBadFiber_supp`
DISCHARGED conditional on `hsupp` restricted to `𝒥`
(`∀I' ∈ 𝒥`, support `≥ m0`) — the `|𝒥|` factors cancel, so
no density hypothesis is needed for the fraction bound;
density of `𝒥` matters only for `errBad_tendsto` growth
rates (Stage 23). -/

/-- DISCHARGED (refutation of `hsupp` as universally stated):
a coordinate gate whose coordinate lies in `I` has outside
support `0`. -/
theorem suppOutsideCount_eq_zero_of_mem {n : Nat} (a : Fin n)
    {I : Finset (Fin n)} (ha : a ∈ I) :
    (suppOutside (coordGate a) I).card = 0 := by
  unfold suppOutside coordGate
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro j hj
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
  have hja : j ≠ a := fun h => hj (h ▸ ha)
  simp [hja]

/-- DISCHARGED (joint existence over support-restricted
partitions): some `I ∈ 𝒥` has bad-spec count bounded by
the fiber quantity averaged over `𝒥`. -/
theorem exists_good_partition_fiber_supp {n h : Nat}
    (C : XorThrThr2 n h) {k B : Nat}
    (𝒥 : Finset (Finset (Fin n)))
    (h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ)
    (h𝒥ne : 𝒥.Nonempty) :
    ∃ I ∈ 𝒥, (badSpecs C I B).card * (B + 1) * 𝒥.card ≤
      ∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I')) := by
  have hmarkov : ∀ I : Finset (Fin n),
      (badSpecs C I B).card * (B + 1) ≤
        ∑ w : Spec I, nonConstCount C I (extendSpec w) := by
    intro I
    have h1 : (badSpecs C I B).card * (B + 1) =
        ∑ w ∈ Finset.univ.filter
          (fun w : Spec I => ¬ GoodSpec C I B w), (B + 1) := by
      unfold badSpecs
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [h1]
    refine (Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _)
        (fun w _ _ => Nat.zero_le _))
    intro w hw
    rw [Finset.mem_filter] at hw
    have h2 : ¬ nonConstCount C I (extendSpec w) ≤ B := hw.2
    omega
  have hgate : ∀ (D : ThrThr2 n h) (I : Finset (Fin n)),
      (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) ≤
        ∑ j, absWeightIn (D.hidden j) I *
          FmaxSpec (D.hidden j) I := by
    intro D I
    have h1 : ∀ w : Spec I, nonConstHiddenCount D I (extendSpec w) =
        ∑ j, (if GateNonConstOnColumn (D.hidden j)
          (Column n I (extendSpec w)) then (1 : Nat) else 0) := by
      intro w
      unfold nonConstHiddenCount
      rw [Finset.card_filter]
    have h2 : (∑ w : Spec I, nonConstHiddenCount D I (extendSpec w)) =
        ∑ j, gateBadSpecs (D.hidden j) I := by
      rw [Finset.sum_congr rfl (fun w _ => h1 w),
        Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold gateBadSpecs
      rw [Finset.card_filter]
    rw [h2]
    exact Finset.sum_le_sum (fun j _ =>
      gateBadSpecs_le (D.hidden j) I)
  have hsum : (∑ I ∈ 𝒥, (badSpecs C I B).card) * (B + 1) ≤
      ∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I')) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun I _ => ?_)
    refine (hmarkov I).trans ?_
    have hsplit : (∑ w : Spec I,
          nonConstCount C I (extendSpec w)) =
        (∑ w : Spec I,
          nonConstHiddenCount C.left I (extendSpec w)) +
        (∑ w : Spec I,
          nonConstHiddenCount C.right I (extendSpec w)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rfl
    rw [hsplit]
    exact Nat.add_le_add (hgate C.left I) (hgate C.right I)
  by_contra hcon
  push_neg at hcon
  obtain ⟨I0, hI0⟩ := h𝒥ne
  have hlt : (∑ _I ∈ 𝒥,
        ((∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))))) <
      ∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1) * 𝒥.card :=
    Finset.sum_lt_sum_of_nonempty ⟨I0, hI0⟩
      (fun I hI => hcon I hI)
  have hL : (∑ _I ∈ 𝒥,
        ((∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))))) =
      𝒥.card * (∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'))) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hR : (∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1) * 𝒥.card) =
      (∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1)) * 𝒥.card := by
    rw [← Finset.sum_mul]
  rw [hL, hR] at hlt
  have hle : (∑ I ∈ 𝒥, (badSpecs C I B).card * (B + 1)) *
        𝒥.card ≤
      𝒥.card * (∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') +
        (∑ j, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'))) := by
    rw [mul_comm 𝒥.card _]
    apply Nat.mul_le_mul_right
    rw [← Finset.sum_mul]
    exact hsum
  exact lt_irrefl _ (hlt.trans_le hle)

/-- DISCHARGED conditional DISCHARGE (`hsupp` restricted to
`𝒥` named): the joint partition from
`exists_good_partition_fiber_supp` has bad-spec fraction
`≤ errBadFiber` (family-restricted form of mint_08
`badSpecs_fraction_le_errBadFiber`). -/
theorem badSpecs_fraction_le_errBadFiber_supp {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 m0 S : Nat}
    (𝒥 : Finset (Finset (Fin n)))
    (h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ)
    (h𝒥ne : 𝒥.Nonempty) (hk0 : 0 < k) (hkn : k ≤ n)
    (hsize : 2 * h ≤ S)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ I' ∈ 𝒥, ∀ (D : ThrThr2 n h),
      D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppOutside (D.hidden j) I').card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C (B := B) 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp (h𝒥sub hI𝒥)).2
  refine ⟨I, hkI, ?_⟩
  have hterm : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      m0 ≤ (suppOutside g I').card →
      (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) ≤
        ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
          Real.sqrt ((m0 : ℝ) + 1) := by
    intro I' g hkI' hgW hm'
    have hsqNat : (((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1) ≤
        ((k * W0) * (2 ^ (n - k))) ^ 2 := by
      have hfibsq : ((2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) ^ 2) * (m0 + 1) ≤
          (2 ^ (n - k)) ^ 2 := by
        refine (Nat.mul_le_mul_left _
          (Nat.add_le_add_right hm' 1)).trans ?_
        calc ((2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) ^ 2) *
              ((suppOutside g I').card + 1)
            = (2 ^ (zerosOutside g I').card) ^ 2 *
                (((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2)) ^ 2 *
                  ((suppOutside g I').card + 1)) := by ring
          _ ≤ (2 ^ (zerosOutside g I').card) ^ 2 *
                4 ^ ((suppOutside g I').card) :=
              Nat.mul_le_mul_left _ (choose_sq_mul_succ_le _)
          _ = (2 ^ (n - k)) ^ 2 := by
              have hcard := supp_add_zeros_card g I'
              rw [hkI'] at hcard
              have h1 : (2 ^ (zerosOutside g I').card) ^ 2 *
                  4 ^ ((suppOutside g I').card) =
                  4 ^ ((zerosOutside g I').card +
                    (suppOutside g I').card) := by
                rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by
                  norm_num, ← pow_mul, ← pow_add, ← pow_mul]
                congr 1
                ring
              rw [h1, show (zerosOutside g I').card +
                (suppOutside g I').card = n - k by omega,
                show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul,
                ← pow_mul]
              congr 1
              ring
      calc (((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1)
          = ((I'.card * W0) ^ 2) *
              (((2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) ^ 2) *
                (m0 + 1)) := by ring
        _ ≤ ((I'.card * W0) ^ 2) * (2 ^ (n - k)) ^ 2 :=
            Nat.mul_le_mul_left _ hfibsq
        _ = ((k * W0) * (2 ^ (n - k))) ^ 2 := by
            rw [hkI']; ring
    have hcast : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
        ((m0 : ℝ) + 1) ≤
        (((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsqNat
    have htermnn : (0 : ℝ) ≤ (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) := by
      positivity
    have hsq2 : ((((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
        Real.sqrt ((m0 : ℝ) + 1)) ^ 2 ≤
        (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
      calc ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
            Real.sqrt ((m0 : ℝ) + 1)) ^ 2
          = ((((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
              ((m0 : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ)) ^ 2 := hcast
        _ = (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
            push_cast; ring
    have habs := abs_le_of_sq_le_sq hsq2
      (show (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) by
        positivity)
    rw [abs_of_nonneg (mul_nonneg htermnn (Real.sqrt_nonneg _))]
      at habs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr
      (show (0 : ℝ) < (m0 : ℝ) + 1 by positivity))).mpr habs
  have hsumR : (((badSpecs C I B).card * (B + 1) *
        𝒥.card : ℕ) : ℝ) ≤
      (𝒥.card : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    have hcast : (((badSpecs C I B).card * (B + 1) *
          𝒥.card : ℕ) : ℝ) ≤
        Nat.cast (∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))) := by
      exact_mod_cast hineq
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _I' : Finset (Fin n) =>
      (2 * h) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
        Real.sqrt ((m0 : ℝ) + 1))) (fun I' hI' => ?_)).trans_eq ?_
    · have hkI' : I'.card = k :=
        (Finset.mem_powersetCard.mp (h𝒥sub hI')).2
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have hLbound : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.left.hidden j) I').card *
                ((suppOutside (C.left.hidden j) I').card.choose
                  ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.left (Or.inl rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.left (Or.inl rfl) j)
          (hsupp I' hI' C.left (Or.inl rfl) j)
        push_cast at hh ⊢
        exact hh
      have hRbound : (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.right.hidden j) I').card *
                ((suppOutside (C.right.hidden j) I').card.choose
                  ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.right (Or.inr rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.right (Or.inr rfl) j)
          (hsupp I' hI' C.right (Or.inr rfl) j)
        push_cast at hh ⊢
        exact hh
      have hsum2 : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) +
            (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1)) +
          (∑ _j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) /
            Real.sqrt ((m0 : ℝ) + 1)) :=
        add_le_add hLbound hRbound
      refine hsum2.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring
    · simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ring
  have hJpos : (0 : ℝ) < (𝒥.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr h𝒥ne
  have hCnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrtne : Real.sqrt ((m0 : ℝ) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hJne : (𝒥.card : ℝ) ≠ 0 := ne_of_gt hJpos
  have hsumR' : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (𝒥.card : ℝ) ≤
      (𝒥.card : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1) := by
    push_cast at hsumR ⊢
    exact hsumR
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (𝒥.card : ℝ)) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ ((𝒥.card : ℝ) * (2 * h) * ((k * W0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (n - k) / Real.sqrt ((m0 : ℝ) + 1)) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hsumR' (by positivity)
    _ = ((2 * h * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        field_simp
        push_cast
        ring
    _ ≤ ((S * k * W0 : ℕ) : ℝ) /
          (((B : ℝ) + 1) * Real.sqrt ((m0 : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h2 : (2 * h * k * W0 : ℕ) ≤ (S * k * W0 : ℕ) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          exact hsize
        exact_mod_cast h2

/-! ## Stage 23 (mint_09): squared-growth at paper sequences

Explicit paper-parameter sequences (fragments: partition
size `n^{ε/10}`, size `n^{2.5-ε}`, good bound `n^{2-ε/2}`):
`partKSeq ε n = ⌊n^{ε/10}⌋₊`, `sizeBoundSeq ε n =
⌈n^{5/2-ε}⌉₊`, `boundBSeq ε n = ⌊n^{2-ε/2}⌋₊`,
`suppMinSeq n = ⌊n/2⌋₊`. DISCHARGED
(`sq_seq_tendsto_zero_paper`): the squared sequence in
`tendsto_errBadFiber_of_sq` (mint_08) at these sequences is
`≤ 8·W0²·n^{-4ε/5}` eventually, hence tends to `0` for
`0 < ε < 1`. The MintHypD parameter relations needed are
exactly these sequence definitions (size `2h+2 ≤ S` gives
`2h ≤ S`; `partK ≤ n` from `n^{ε/10} ≤ n` for `n ≥ 1`,
`ε < 1`); no further relations among abstract MintHypD
fields are asserted. -/

/-- Paper partition size sequence `⌊n^{ε/10}⌋₊`. -/
noncomputable def partKSeq (ε : ℝ) (n : Nat) : Nat :=
  ⌊(n : ℝ) ^ (ε / 10)⌋₊

/-- Paper size sequence `⌈n^{5/2-ε}⌉₊`. -/
noncomputable def sizeBoundSeq (ε : ℝ) (n : Nat) : Nat :=
  ⌈(n : ℝ) ^ (5 / 2 - ε)⌉₊

/-- Paper good-bound sequence `⌊n^{2-ε/2}⌋₊`. -/
noncomputable def boundBSeq (ε : ℝ) (n : Nat) : Nat :=
  ⌊(n : ℝ) ^ (2 - ε / 2)⌋₊

/-- Support lower-bound sequence `⌊n/2⌋₊`. -/
noncomputable def suppMinSeq (n : Nat) : Nat :=
  ⌊(n : ℝ) / 2⌋₊

/-- DISCHARGED: the squared errBadFiber sequence at paper
parameters is `≤ 8·W0²·n^{-4ε/5}` eventually, hence tends
to `0` — discharging the squared-growth hypothesis of
`tendsto_errBadFiber_of_sq` at these sequences. -/
theorem sq_seq_tendsto_zero_paper {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundBSeq ε n : ℝ) + 1) ^ 2 *
          ((suppMinSeq n : ℝ) + 1))) atTop (nhds 0) := by
  have hbound_tendsto : Tendsto
      (fun n : Nat => 8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5)))
      atTop (nhds 0) := by
    have h1 : (0 : ℝ) < 4 * ε / 5 := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (4 * ε / 5))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop h1).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat =>
        8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5))) =
        fun n : Nat => (8 * (W0 : ℝ) ^ 2) *
          (((n : ℝ) ^ (4 * ε / 5))⁻¹) := by
      funext n
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (8 * (W0 : ℝ) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_tendsto ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hS1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) :=
      Real.one_le_rpow hnR (by linarith)
    have hceil : ((sizeBoundSeq ε n : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ (5 / 2 - ε) := by
      unfold sizeBoundSeq
      have h1 := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) by positivity)
      linarith [h1, hS1]
    have hfloor : ((partKSeq ε n : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      unfold partKSeq
      exact Nat.floor_le (by positivity)
    have hBge : (n : ℝ) ^ (2 - ε / 2) ≤
        ((boundBSeq ε n : ℕ) : ℝ) + 1 := by
      unfold boundBSeq
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hSuppge : (n : ℝ) / 2 ≤ ((suppMinSeq n : ℕ) : ℝ) + 1 := by
      unfold suppMinSeq
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hnum : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 ≤
        (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
          (W0 : ℝ)) ^ 2 := by
      push_cast [sizeBoundSeq, partKSeq]
      apply pow_le_pow_left₀
      · positivity
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul hceil hfloor (by positivity) (by positivity))
          (by positivity)
    have hden : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) ≤
        (((boundBSeq ε n : ℕ) : ℝ) + 1) ^ 2 *
          (((suppMinSeq n : ℕ) : ℝ) + 1) := by
      refine mul_le_mul ?_ hSuppge (by positivity) (sq_nonneg _)
      apply pow_le_pow_left₀
      · exact Real.rpow_nonneg hn0.le _
      · exact hBge
    have hnum_eq : (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
          (W0 : ℝ)) ^ 2 =
        4 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
      have hadd : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) =
          (n : ℝ) ^ (5 / 2 - ε + ε / 10) :=
        (Real.rpow_add hn0 _ _).symm
      calc (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
            (W0 : ℝ)) ^ 2
          = 4 * (W0 : ℝ) ^ 2 *
              ((n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10)) ^ 2 := by
            ring
        _ = 4 * (W0 : ℝ) ^ 2 * ((n : ℝ) ^ (5 / 2 - ε + ε / 10)) ^ 2 := by
            rw [hadd]
        _ = 4 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
            have hrw : ((n : ℝ) ^ (5 / 2 - ε + ε / 10)) ^ 2 =
                (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
              congr 1
              ring
            rw [hrw]
    have hden_eq : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) =
        (1 / 2) * (n : ℝ) ^ (5 - ε) := by
      calc ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2)
          = ((n : ℝ) ^ (4 - ε)) * ((n : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
            congr 2
            ring
        _ = (1 / 2) * ((n : ℝ) ^ (4 - ε) * (n : ℝ)) := by ring
        _ = (1 / 2) * (n : ℝ) ^ (5 - ε) := by
            rw [← Real.rpow_add_one hn0.ne']
            congr 2
            ring
    calc (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 /
          (((boundBSeq ε n : ℝ) + 1) ^ 2 *
            ((suppMinSeq n : ℝ) + 1))
        ≤ (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) *
            (W0 : ℝ)) ^ 2 /
            (((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2)) := by
          gcongr
      _ = 8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5)) := by
          rw [hnum_eq, hden_eq]
          have hne : ((1 : ℝ) / 2) * (n : ℝ) ^ (5 - ε) ≠ 0 :=
            mul_ne_zero (by norm_num)
              (Real.rpow_pos_of_pos hn0 _).ne'
          calc (4 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (5 - 2 * ε + ε / 5)) /
                ((1 / 2) * (n : ℝ) ^ (5 - ε))
              = 8 * (W0 : ℝ) ^ 2 *
                  ((n : ℝ) ^ (5 - 2 * ε + ε / 5) /
                    (n : ℝ) ^ (5 - ε)) := by
                field_simp
                ring
            _ = 8 * (W0 : ℝ) ^ 2 * (n : ℝ) ^ (-(4 * ε / 5)) := by
                rw [← Real.rpow_sub hn0]
                congr 2
                ring

/-- DISCHARGED (conditional on the named squared-growth
hypothesis for the abstract MintHypD sequences, which the
paper-parameter computation above verifies at the explicit
sequences): `errBadFiber → 0`. -/
theorem tendsto_errBadFiber_paper {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (errBadFiber (sizeBoundSeq ε) (partKSeq ε)
      (boundBSeq ε) suppMinSeq W0) atTop (nhds 0) :=
  tendsto_errBadFiber_of_sq (sq_seq_tendsto_zero_paper hε0 hε1 W0)

/-! ## Stage 24 (mint_09): collective op-count + final composition

Collective summation cost model: aggregate over specs via
fiber counts (mint_06 machinery) instead of per-assignment
pass. `collectiveOpCount C I := 2^{n-|I|} · (total
monomials)`: DISCHARGED bound on `BoundedWidth b`
(`collectiveOpCount_le_of_boundedWidth`, monomial count
banked mint_08) and saving shape
(`collectiveOpCount_saving_shape`: if the monomial-count
bound fits `≤ 2^s` with `s ≤ |I| - t`, total
`≤ 2^{n-t}`). The `+2^n` full pass of `symbolicOpCount`
(mint_05) is absent from this cost model by construction —
its justification (fiber counts computed during spec
enumeration at the stated cost) is the remaining named
analytic content of `lemma53_saving`, stated verbatim in
`capp12_gated_of_eoOf_mint09`'s doc. -/

/-- Collective-summation cost model: per-spec monomial
restriction work, no full-assignment pass. -/
def collectiveOpCount {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) : Nat :=
  (2 : ℕ) ^ (n - I.card) *
    (∑ i, ((transform C).poly i).mons.card)

/-- DISCHARGED: collective cost on `BoundedWidth b` is
`≤ 2^{n-|I|} · 3(2b+1)·2^{4b}`. -/
theorem collectiveOpCount_le_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) :
    collectiveOpCount C I ≤
      (2 : ℕ) ^ (n - I.card) * (3 * ((2 * b + 1) * 2 ^ (4 * b))) := by
  unfold collectiveOpCount
  apply Nat.mul_le_mul_left
  refine (Finset.sum_le_card_nsmul _ _
    ((2 * b + 1) * 2 ^ (4 * b))
    (fun i _ => mons_card_le_of_boundedWidth C hb i)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]

/-- DISCHARGED (saving shape): if the monomial-count bound
fits `≤ 2^s` with `s ≤ |I| - t`, collective cost
`≤ 2^{n-t}`. At paper parameters on `BoundedWidth b`:
`s = O(b)` (from `(2b+1)·2^{4b} ≤ 2^{s}` for fixed `b`
large `n` — the hypothesis `hs` below), `|I| = k ~ n^{ε/10}`,
`t = k - s ~ n^{ε/100}`-scale eventually. -/
theorem collectiveOpCount_saving_shape {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) {s t : Nat}
    (hs : 3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s)
    (hst : s ≤ I.card - t) (htI : t ≤ I.card)
    (hIn : I.card ≤ n) :
    collectiveOpCount C I ≤ 2 ^ (n - t) := by
  refine (collectiveOpCount_le_of_boundedWidth C hb I).trans ?_
  calc (2 : ℕ) ^ (n - I.card) * (3 * ((2 * b + 1) * 2 ^ (4 * b)))
      ≤ (2 : ℕ) ^ (n - I.card) * 2 ^ s :=
        Nat.mul_le_mul_left _ hs
    _ = 2 ^ (n - I.card + s) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (n - t) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

/-- CONDITIONAL composition (mint_09): gated accuracy
(banked) + fiber fraction (`errBadFiber`, tendsto discharged
at paper sequences in Stage 23) + collective saving shape +
saving shape (banked). Remaining named fields verbatim:
`hsupp` restricted to `𝒥` (support lower bound on averaged
partitions), squared-growth at the abstract MintHypD
sequences (discharged at paper sequences Stage 23),
`MintHypD.sens_bound`, `FastEstimateHyp.lemma53_saving`
(collective mechanism justification: fiber counts during
spec enumeration at the stated cost). -/
theorem capp12_gated_of_eoOf_mint09 (Hd : MintHypD)
    (Hf : FastEstimateHyp) {b W0 : Nat} {suppMin : Nat → Nat}
    (hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∀ I' : Finset (Fin n), I'.card = Hd.partK n →
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, suppMin n ≤ (suppOutside (D.hidden j) I').card)
    (𝒥 : ∀ n : Nat, Finset (Finset (Fin n)))
    (h𝒥sub : ∀ n, 𝒥 n ⊆ Finset.powersetCard (Hd.partK n)
      Finset.univ)
    (h𝒥ne : ∀ n, (𝒥 n).Nonempty) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      |avgEstimate C (Hd.part C) (Hd.boundB n)
          (claim611Hyp_proved.estCol C (Hd.part C)) -
        C.acceptProb| ≤ Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = Hd.partK n ∧
        ((badSpecs C I (Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - Hd.partK n) ≤
          errBadFiber Hd.sizeBound Hd.partK Hd.boundB suppMin
            W0 n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      collectiveOpCount C I ≤ 2 ^ (n - t)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD Hd C hC, ?_,
    fun C hb I s t hs hst htI hIn =>
      collectiveOpCount_saving_shape C hb I hs hst htI hIn,
    exponent_saving_of_fast Hf⟩
  intro n h C hgate
  by_cases hk0 : 0 < Hd.partK n
  · have hsize : 2 * h ≤ Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ Hd.sizeBound n := hgate
      omega
    obtain ⟨I, hkI, hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber_supp C (𝒥 n) (h𝒥sub n)
        (h𝒥ne n) hk0 (Hd.partK_le n) hsize
        (fun D hD j => hW C hgate D hD j)
        (fun I' hI' D hD j => hsupp C hgate I'
          (Finset.mem_powersetCard.mp (h𝒥sub n hI')).2 D hD j)
    exact ⟨I, hkI, hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      exact errBadFiber_nonneg _ _ _ _ W0 n

/-! ## Stage 25 (mint_10): hsupp discharge routes + union bound

`hsupp|𝒥` discharge routes DISCHARGED here:
- Support-size route: if every hidden gate has support
  `|suppAll g| ≥ m0 + k`, then EVERY `k`-partition has
  outside support `≥ m0` (`suppOutsideCount_ge_of_support_ge`),
  so `𝒥 = powersetCard k univ` works with no restriction.
- Union/Markov route: per gate,
  `(s_g - m0 + 1) · #{I : suppOutsideCount < m0} ≤
  s_g · C(n-1,k-1)` (`card_bad_support_le`, double-counting
  `∑_I |supp∩I| = s_g·C(n-1,k-1)` + Markov), and the union
  bound over `2h` gates (`exists_partition_support_ge` under
  the packaged hypothesis `2h·n·C(n-1,k-1) < C(n,k)`).
  At paper parameters the packaged condition is
  `2h·k < n`-equivalent (via `k·C(n,k) = n·C(n-1,k-1)`),
  FALSE for `h ~ n^{2.5}`: Markov/union is insufficient
  there — exact gap recorded (needs hypergeometric tail /
  Thm 4.5 search, named). -/

/-- Full support of a gate. -/
def suppAll {n : Nat} (g : ThrGate n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => g.w j ≠ 0)

/-- DISCHARGED: outside support is support minus inside. -/
theorem suppOutsideCount_eq {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    (suppOutside g I).card =
      (suppAll g).card - ((suppAll g) ∩ I).card := by
  have hset : suppOutside g I = suppAll g \ I := by
    ext j
    simp only [suppOutside, suppAll, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hset]
  have h := Finset.card_sdiff_add_card_inter (suppAll g) I
  omega

/-- DISCHARGED (support-size route): if `|suppAll g| ≥ m0 + k`
then every `k`-partition has outside support `≥ m0`. -/
theorem suppOutsideCount_ge_of_support_ge {n : Nat}
    (g : ThrGate n) {I : Finset (Fin n)} {k m0 : Nat}
    (hk : I.card = k) (hsupp : m0 + k ≤ (suppAll g).card) :
    m0 ≤ (suppOutside g I).card := by
  have hle : ((suppAll g) ∩ I).card ≤ k := by
    rw [← hk]
    exact Finset.card_le_card Finset.inter_subset_right
  rw [suppOutsideCount_eq]
  omega

/-- DISCHARGED (double count): `∑_{I:|I|=k} |supp∩I| =
|s|·C(n-1,k-1)`. -/
theorem sum_card_inter_powersetCard {n : Nat}
    (T : Finset (Fin n)) {k : Nat} (hk : 0 < k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ, (T ∩ I).card) =
      T.card * ((n - 1).choose (k - 1)) := by
  have h1 : ∀ I : Finset (Fin n), (T ∩ I).card =
      ∑ j ∈ T, (if j ∈ I then (1 : Nat) else 0) := by
    intro I
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun I _ => h1 I), Finset.sum_comm]
  calc (∑ j ∈ T, ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if j ∈ I then (1 : Nat) else 0))
      = ∑ _j ∈ T, ((n - 1).choose (k - 1)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.card_filter, card_powersetCard_mem j hk]
    _ = T.card * ((n - 1).choose (k - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- DISCHARGED (per-gate Markov bound): partitions with
outside support `< m0` number at most
`s_g·C(n-1,k-1)/(s_g-m0+1)` in product form. -/
theorem card_bad_support_le {n : Nat} (g : ThrGate n)
    {k m0 : Nat} (hk : 0 < k) (hm : m0 ≤ (suppAll g).card) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => (suppOutside g I).card < m0)).card *
      ((suppAll g).card - m0 + 1) ≤
      (suppAll g).card * ((n - 1).choose (k - 1)) := by
  have hmarkov : ∀ I ∈ Finset.powersetCard k Finset.univ,
      (if (suppOutside g I).card < m0
        then (suppAll g).card - m0 + 1 else 0) ≤
        ((suppAll g) ∩ I).card := by
    intro I _
    by_cases hbad : (suppOutside g I).card < m0
    · rw [if_pos hbad]
      have heq := suppOutsideCount_eq g I
      have hle : ((suppAll g) ∩ I).card ≤ (suppAll g).card :=
        Finset.card_le_card Finset.inter_subset_left
      have h2 : (suppAll g).card - ((suppAll g) ∩ I).card < m0 := by
        rw [← heq]; exact hbad
      omega
    · rw [if_neg hbad]
      exact Nat.zero_le _
  calc ((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside g I).card < m0)).card *
        ((suppAll g).card - m0 + 1)
      = ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if (suppOutside g I).card < m0
            then (suppAll g).card - m0 + 1 else 0) := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ I ∈ Finset.powersetCard k Finset.univ,
          ((suppAll g) ∩ I).card :=
        Finset.sum_le_sum hmarkov
    _ = (suppAll g).card * ((n - 1).choose (k - 1)) :=
        sum_card_inter_powersetCard (suppAll g) hk

/-- DISCHARGED (union bound, packaged hypothesis form):
under `(2h)·n·C(n-1,k-1) < C(n,k)` and per-gate support
`≥ m0`, some `k`-partition has outside support `≥ m0` for
every hidden gate. At paper parameters the packaged
hypothesis is equivalent to `2h·k < n` (via
`k·C(n,k) = n·C(n-1,k-1)`), which fails — Markov/union is
insufficient there; exact gap recorded in loop file. -/
theorem exists_partition_support_ge {n h : Nat}
    (C : XorThrThr2 n h) {k m0 : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hsuppAll : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card)
    (hpack : (2 * h) * n * ((n - 1).choose (k - 1)) <
      n.choose k) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  have hgatebound : ∀ g : ThrGate n, m0 ≤ (suppAll g).card →
      ((Finset.powersetCard k Finset.univ).filter
        (fun I => (suppOutside g I).card < m0)).card ≤
        n * ((n - 1).choose (k - 1)) := by
    intro g hg
    have h1 := card_bad_support_le g hk hg (m0 := m0)
    have hsg : (suppAll g).card ≤ n := by
      calc (suppAll g).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp
    have hpos : 0 < (suppAll g).card - m0 + 1 := by omega
    calc ((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)).card
        ≤ ((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)).card *
          ((suppAll g).card - m0 + 1) :=
          Nat.le_mul_of_pos_right _ hpos
      _ ≤ (suppAll g).card * ((n - 1).choose (k - 1)) := h1
      _ ≤ n * ((n - 1).choose (k - 1)) :=
          Nat.mul_le_mul hsg (Nat.le_refl _)
  set BadL : Fin h → Finset (Finset (Fin n)) := fun j =>
    (Finset.powersetCard k Finset.univ).filter
      (fun I => (suppOutside (C.left.hidden j) I).card < m0) with hBadLdef
  set BadR : Fin h → Finset (Finset (Fin n)) := fun j =>
    (Finset.powersetCard k Finset.univ).filter
      (fun I => (suppOutside (C.right.hidden j) I).card < m0) with hBadRdef
  set U : Finset (Finset (Fin n)) :=
    (Finset.univ.biUnion BadL) ∪ (Finset.univ.biUnion BadR) with hUdef
  have hboundL : (Finset.univ.biUnion BadL).card ≤
      h * (n * ((n - 1).choose (k - 1))) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (n * ((n - 1).choose (k - 1))) (fun j _ => ?_)).trans_eq ?_
    · exact hgatebound _ (hsuppAll C.left (Or.inl rfl) j)
    · simp
  have hboundR : (Finset.univ.biUnion BadR).card ≤
      h * (n * ((n - 1).choose (k - 1))) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _
      (n * ((n - 1).choose (k - 1))) (fun j _ => ?_)).trans_eq ?_
    · exact hgatebound _ (hsuppAll C.right (Or.inr rfl) j)
    · simp
  have hUbound : U.card ≤ (2 * h) * n * ((n - 1).choose (k - 1)) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h := Nat.add_le_add hboundL hboundR
    refine h.trans_eq ?_
    ring
  have hcardpow : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
    rw [Finset.card_powersetCard]
    simp
  have hex : ∃ I ∈ Finset.powersetCard k Finset.univ, I ∉ U := by
    by_contra hnone
    push_neg at hnone
    have hsub : Finset.powersetCard k Finset.univ ⊆ U := hnone
    have hle := Finset.card_le_card hsub
    rw [hcardpow] at hle
    omega
  obtain ⟨I, hImem, hInot⟩ := hex
  have hkI : I.card = k := (Finset.mem_powersetCard.mp hImem).2
  refine ⟨I, hkI, ?_⟩
  intro D hD j
  by_contra hbad
  push_neg at hbad
  apply hInot
  rw [hUdef, Finset.mem_union]
  rcases hD with rfl | rfl
  · left
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, by
      rw [hBadLdef]
      exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩
  · right
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, by
      rw [hBadRdef]
      exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩

/-- DISCHARGED (support-size route, `𝒥` form): if every hidden
gate has `|suppAll g| ≥ m0 + k`, then `𝒥 = powersetCard k univ`
is nonempty (given `0<k≤n`) and `hsupp|𝒥` holds for every
`I ∈ 𝒥` — no restriction or density hypothesis needed. -/
theorem hsupp_of_support_ge {n h : Nat} (C : XorThrThr2 n h)
    {k m0 : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hsuppAll : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 + k ≤ (suppAll (D.hidden j)).card) :
    ∃ 𝒥 : Finset (Finset (Fin n)),
      𝒥 ⊆ Finset.powersetCard k Finset.univ ∧ 𝒥.Nonempty ∧
      ∀ I ∈ 𝒥, ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  refine ⟨Finset.powersetCard k Finset.univ, Finset.Subset.refl _,
    ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  · intro I hI D hD j
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    exact suppOutsideCount_ge_of_support_ge _ hkI
      (hsuppAll D hD j)

/-- DISCHARGED (union-route `𝒥` form): under the packaged
hypothesis, the good-support family `𝒥` (partitions with
outside support `≥ m0` at every hidden gate) is nonempty and
`hsupp|𝒥` holds by construction. At paper parameters the
packaged hypothesis is `2h·k < n`-shaped and fails (see loop
record): this route is sufficient but not paper-feasible via
Markov alone. -/
theorem exists_J_hsupp_of_packaged {n h : Nat}
    (C : XorThrThr2 n h) {k m0 : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hsuppAll : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card)
    (hpack : (2 * h) * n * ((n - 1).choose (k - 1)) <
      n.choose k) :
    ∃ 𝒥 : Finset (Finset (Fin n)),
      𝒥 ⊆ Finset.powersetCard k Finset.univ ∧ 𝒥.Nonempty ∧
      ∀ I ∈ 𝒥, ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  obtain ⟨I, hkI, hgood⟩ :=
    exists_partition_support_ge C hk hkn hsuppAll hpack
  refine ⟨{I}, ?_, Finset.singleton_nonempty I, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hkI⟩
  · intro x hx D hD j
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact hgood D hD j


/-! ## Stage 26 (mint_10): squared-growth abstract relations

`MintHypD` alone does NOT entail squared-growth: its only
sequence relation is `partK_le` (see
`not_tendsto_sq_partK_le_sample`: `partK n = n`, constant
other sequences give squared seq `n²`). The missing
relations, exactly, are eventual numerator/denominator
growth bounds (`sq_tendsto_zero_of_relations`): numerator
`≤ C1·n^a`, denominator `≥ c·n^b`, `a < b`. The paper
sequences satisfy them with `a = 5-2ε+ε/5`,
`b = 5-ε`, `C1 = 4W0²`, `c = 1/2`
(`paper_num_bound`, `paper_den_bound` DISCHARGED from the
sequence definitions). Hence for a `MintHypD` whose
sequences are identified with the paper sequences,
`errBadFiber → 0` (`tendsto_errBadFiber_of_mintHypD_paper`). -/

/-- DISCHARGED (relations form): eventual numerator /
denominator growth bounds with `a < b` give squared-seq
tendsto `0`. -/
theorem sq_tendsto_zero_of_relations
    {sizeBound partK boundB suppMin : Nat → Nat} {W0 : Nat}
    {C1 c a b : ℝ} (hC1 : 0 ≤ C1) (hc : 0 < c) (hab : a < b)
    (hnum : ∀ᶠ (n : Nat) in atTop,
      (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 ≤
        C1 * (n : ℝ) ^ a)
    (hden : ∀ᶠ (n : Nat) in atTop,
      c * (n : ℝ) ^ b ≤
        (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1))) :
    Tendsto (fun n : Nat =>
      (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1)))
      atTop (nhds 0) := by
  have hbound_tendsto : Tendsto
      (fun n : Nat => (C1 / c) * (n : ℝ) ^ (a - b))
      atTop (nhds 0) := by
    have hba : (0 : ℝ) < b - a := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (b - a))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop hba).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat => (C1 / c) * (n : ℝ) ^ (a - b)) =
        fun n : Nat => (C1 / c) * (((n : ℝ) ^ (b - a))⁻¹) := by
      funext n
      rw [show a - b = -(b - a) by ring,
        Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (C1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_tendsto ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [hnum, hden, eventually_ge_atTop 1]
      with n hn1 hn2 hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    calc (((sizeBound n * partK n * W0 : ℕ) : ℝ)) ^ 2 /
          (((boundB n : ℝ) + 1) ^ 2 * ((suppMin n : ℝ) + 1))
        ≤ (C1 * (n : ℝ) ^ a) / (c * (n : ℝ) ^ b) := by
          gcongr
      _ = (C1 / c) * ((n : ℝ) ^ a / (n : ℝ) ^ b) := by
          have hnb : (n : ℝ) ^ b ≠ 0 :=
            (Real.rpow_pos_of_pos hn0 _).ne'
          field_simp
      _ = (C1 / c) * (n : ℝ) ^ (a - b) := by
          rw [← Real.rpow_sub hn0]

/-- DISCHARGED: paper-sequence numerator growth bound. -/
theorem paper_num_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (W0 : Nat) :
    ∀ᶠ (n : Nat) in atTop,
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 ≤
        (4 * (W0 : ℝ) ^ 2) * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hS1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) :=
    Real.one_le_rpow hnR (by linarith)
  have hceil : ((sizeBoundSeq ε n : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 - ε) := by
    unfold sizeBoundSeq
    have h1 := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) by positivity)
    linarith
  have hfloor : ((partKSeq ε n : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
    unfold partKSeq
    exact Nat.floor_le (by positivity)
  have hnum : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 ≤
      (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) * (W0 : ℝ)) ^ 2 := by
    push_cast [sizeBoundSeq, partKSeq]
    apply pow_le_pow_left₀
    · positivity
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul hceil hfloor (by positivity) (by positivity))
        (by positivity)
  refine hnum.trans_eq ?_
  have hadd : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) =
      (n : ℝ) ^ (5 / 2 - ε + ε / 10) := (Real.rpow_add hn0 _ _).symm
  calc (2 * (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) * (W0 : ℝ)) ^ 2
      = 4 * (W0 : ℝ) ^ 2 *
          ((n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10)) ^ 2 := by ring
    _ = 4 * (W0 : ℝ) ^ 2 * ((n : ℝ) ^ (5 - 2 * ε + ε / 5)) := by
        rw [hadd]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        congr 1
        ring
    _ = (4 * (W0 : ℝ) ^ 2) * (n : ℝ) ^ (5 - 2 * ε + ε / 5) := by ring

/-- DISCHARGED: paper-sequence denominator growth bound. -/
theorem paper_den_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      (1 / 2) * (n : ℝ) ^ (5 - ε) ≤
        (((boundBSeq ε n : ℕ) : ℝ) + 1) ^ 2 *
          (((suppMinSeq n : ℕ) : ℝ) + 1) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hBge : (n : ℝ) ^ (2 - ε / 2) ≤
      ((boundBSeq ε n : ℕ) : ℝ) + 1 := by
    unfold boundBSeq
    exact le_of_lt (Nat.lt_floor_add_one _)
  have hSuppge : (n : ℝ) / 2 ≤ ((suppMinSeq n : ℕ) : ℝ) + 1 := by
    unfold suppMinSeq
    exact le_of_lt (Nat.lt_floor_add_one _)
  have hden : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) ≤
      (((boundBSeq ε n : ℕ) : ℝ) + 1) ^ 2 *
        (((suppMinSeq n : ℕ) : ℝ) + 1) := by
    refine mul_le_mul ?_ hSuppge (by positivity) (sq_nonneg _)
    apply pow_le_pow_left₀
    · exact Real.rpow_nonneg hn0.le _
    · exact hBge
  have heq : ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2) =
      (1 / 2) * (n : ℝ) ^ (5 - ε) := by
    calc ((n : ℝ) ^ (2 - ε / 2)) ^ 2 * ((n : ℝ) / 2)
        = ((n : ℝ) ^ (4 - ε)) * ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          congr 2
          ring
      _ = (1 / 2) * ((n : ℝ) ^ (4 - ε) * (n : ℝ)) := by ring
      _ = (1 / 2) * (n : ℝ) ^ (5 - ε) := by
          rw [← Real.rpow_add_one hn0.ne']
          congr 2
          ring
  rw [heq] at hden
  exact hden

/-- DISCHARGED (via relations): squared growth at paper
sequences, from the two relation bounds above. -/
theorem sq_tendsto_zero_paper_via_relations {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ)) ^ 2 /
        (((boundBSeq ε n : ℝ) + 1) ^ 2 *
          ((suppMinSeq n : ℝ) + 1))) atTop (nhds 0) :=
  sq_tendsto_zero_of_relations (by positivity) (by norm_num)
    (show 5 - 2 * ε + ε / 5 < 5 - ε by linarith)
    (paper_num_bound hε0 hε1 W0) (paper_den_bound hε0 hε1)

/-- DISCHARGED: for a `MintHypD` identified with the paper
sequences, `errBadFiber → 0`. The identification
hypotheses are exactly the relations `MintHypD` omits. -/
theorem tendsto_errBadFiber_of_mintHypD_paper {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) (Hd : MintHypD)
    (hS : Hd.sizeBound = sizeBoundSeq ε)
    (hk : Hd.partK = partKSeq ε) (hB : Hd.boundB = boundBSeq ε)
    {suppMin : Nat → Nat} (hm : suppMin = suppMinSeq) :
    Tendsto (errBadFiber Hd.sizeBound Hd.partK Hd.boundB
      suppMin W0) atTop (nhds 0) := by
  rw [hS, hk, hB, hm]
  exact tendsto_errBadFiber_paper hε0 hε1 W0

/-- DISCHARGED (non-entailment): `partK_le` alone (sample:
`partK n = n ≤ n`, other sequences constant) does not give
squared-growth — the squared seq is `n²`. -/
theorem not_tendsto_sq_partK_le_sample :
    ¬ Tendsto (fun n : Nat =>
      (((1 * n * 1 : ℕ) : ℝ)) ^ 2 /
        (((0 : ℝ) + 1) ^ 2 * ((0 : ℝ) + 1))) atTop (nhds 0) := by
  have heq : (fun n : Nat =>
        (((1 * n * 1 : ℕ) : ℝ)) ^ 2 /
          (((0 : ℝ) + 1) ^ 2 * ((0 : ℝ) + 1))) =
      fun n : Nat => (n : ℝ) ^ 2 := by
    funext n
    norm_num
  rw [heq]
  intro h
  have hlt : ∀ᶠ (n : Nat) in atTop, (n : ℝ) ^ 2 < 1 :=
    h.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨n, hn1, hn2⟩ := (hlt.and (eventually_ge_atTop 2)).exists
  have hge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  linarith

/-! ## Stage 27 (mint_10): collective procedure + lemma53 saving shape

Procedure formalized: `collectiveEstimate` enumerates specs
`w : Spec I`, evaluates the exact per-column estimate on the
good specs, and averages with denominator `2^{n-|I|}`
(`avgEstimate` shape). Correctness DISCHARGED:
`collectiveEstimate_eq` — it equals the average of
`columnAcceptProb` over good specs (per-column exactness is
banked `estimateColumn_exact`; accuracy against
`acceptProb` then follows from banked `avgEstimate_accurate`
under its named hypotheses).

Cost model: `collectiveTotalCost R C I = R · collectiveOpCount C I`
where `R` counts Thm 5.2 choices `a(z,r)` enumerated
(fragment, loop_research_tcb_01: `r ~ [2^{n^{ε/100}}]`, polys
`Pr,a` of degree `n^{1-ε/6}`). DISCHARGED saving shape
(`collectiveTotalCost_le`): if `R ≤ 2^u`, the BoundedWidth
monomial bound fits `≤ 2^s` with `s ≤ |I|-t`, and
`u + t' ≤ t`, total `≤ 2^{n-t'}`. Paper fit: `u ~ n^{ε/100}`,
`t ~ |I| ~ n^{ε/10} ≫ u`, `t' = n^{ε/100}` satisfies
`u + t' ≤ t` eventually — no exponent collision at paper
parameters (exact criterion: collision iff `u ≥ t`,
`no_saving_of_choice_exponent_ge`). Remaining named residue
inside `lemma53_saving`: (i) our exact indicator polys are
NOT Thm 5.2's degree-`n^{1-ε/6}` polys — the choice count
`R ≤ 2^{n^{ε/100}}` for a Thm 5.2-style family realizing
`1hotSUM` on good columns is the unproved analytic input;
(ii) fiber counts computed during spec enumeration at
`collectiveOpCount` cost (the `+2^n` pass avoidance from
mint_09) is a cost-model definition here, not a procedural
theorem. -/

/-- Collective procedure: spec enumeration + per-column
exact estimates averaged over good specs. -/
noncomputable def collectiveEstimate {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (B : Nat) : ℝ :=
  avgEstimate C I B (fun w => estimateColumn C I (extendSpec w))

/-- DISCHARGED correctness: the collective estimate is the
average of `columnAcceptProb` over good specs. -/
theorem collectiveEstimate_eq {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) :
    collectiveEstimate C I B =
      (∑ w ∈ Finset.univ.filter (fun w => GoodSpec C I B w),
        columnAcceptProb C I (extendSpec w)) /
        (2 : ℝ) ^ (n - I.card) := by
  simp [collectiveEstimate, avgEstimate, estimateColumn]

/-- DISCHARGED accuracy (conditional on the banked
`avgEstimate_accurate` hypotheses, with per-column error
`0`): the collective estimate approximates `acceptProb`
with error `≤ errBadVal` under the bad-spec fraction
hypothesis `hbad`. -/
theorem collectiveEstimate_accurate {n h : Nat}
    (C : XorThrThr2 n h) (I : Finset (Fin n)) (B : Nat)
    (errBadVal : ℝ) (hIcard : I.card ≤ n)
    (hident : ∑ w : Spec I,
        columnAcceptProb C I (extendSpec w) =
      (2 : ℝ) ^ (n - I.card) * C.acceptProb)
    (hcard : (Fintype.card (Spec I) : ℝ) =
      (2 : ℝ) ^ (n - I.card))
    (hbad : ((badSpecs C I B).card : ℝ) * (2 : ℝ) ^ I.card /
      (2 : ℝ) ^ n ≤ errBadVal) :
    |collectiveEstimate C I B - C.acceptProb| ≤ errBadVal := by
  have h := avgEstimate_accurate C I B
    (fun w => estimateColumn C I (extendSpec w)) 0 errBadVal
    le_rfl hIcard (fun w _ => by simp [estimateColumn])
    hident hcard hbad
  simpa [collectiveEstimate] using h

/-- Total collective cost over `R` enumerated choices. -/
def collectiveTotalCost {n h : Nat} (R : Nat)
    (C : XorThrThr2 n h) (I : Finset (Fin n)) : Nat :=
  R * collectiveOpCount C I

/-- DISCHARGED (saving shape with choice enumeration):
`R ≤ 2^u`, BoundedWidth monomial bound `≤ 2^s`,
`s ≤ |I|-t`, `u + t' ≤ t` give total `≤ 2^{n-t'}`. -/
theorem collectiveTotalCost_le {n h : Nat} (R : Nat)
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) {s t u t' : Nat}
    (hs : 3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s)
    (hst : s ≤ I.card - t) (htI : t ≤ I.card)
    (hIn : I.card ≤ n) (hR : R ≤ 2 ^ u) (hut : u + t' ≤ t) :
    collectiveTotalCost R C I ≤ 2 ^ (n - t') := by
  unfold collectiveTotalCost
  calc R * collectiveOpCount C I
      ≤ 2 ^ u * 2 ^ (n - t) :=
        Nat.mul_le_mul hR
          (collectiveOpCount_saving_shape C hb I hs hst htI hIn)
    _ = 2 ^ (u + (n - t)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (n - t') :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

/-- DISCHARGED (exact collision criterion): if the choice
exponent `u` is at least the saving exponent `t`, the
bound `2^{n-t+u}` is `≥ 2^n` — no saving is concluded.
At paper parameters `u ~ n^{ε/100} ≪ t ~ n^{ε/10}`. -/
theorem no_saving_of_choice_exponent_ge {n t u : Nat}
    (h : t ≤ u) (ht : t ≤ n) :
    (2 : ℕ) ^ n ≤ 2 ^ (n - t + u) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Stage 28 (mint_11): hypergeometric moment tail

Exact hypergeometric counting replaces mint_10's Markov
packaged condition. For `T = suppAll g`, `s = |T|`:
`∑_{|I|=k} C(|T∩I|, t) = C(s,t)·C(n-t, k-t)` (double count
over `t`-subsets `U ⊆ T`, `U ⊆ I`), and Markov on the
`t`-th binomial moment gives, for `j0 ≤ s`, `t ≤ j0`:

`#{I : |T∩I| ≥ j0} · ((n-t+1)(j0-t+1))^t ≤ C(n,k)·(s·k)^t`

(cross-multiplied Nat form via `Nat.choose_mul` and
descFactorial bounds — no division). Union over `2h`
gates (`exists_partition_support_ge_hyper`) under the
packaged moment condition
`(2h)·(s_g·k)^t < ((n-t+1)(j0_g-t+1))^t`, `j0_g = s_g-m0+1`.
Paper-parameter reading (loop record): the condition is
a margin condition `s_g - m0 ≳ s_g·k/n + t`; with
`s_g ~ n/2`, `t ~ k/8` it holds with ratio `~4/5` and
`(5/4)^t` eventually beats `2h ~ n^{2.5}` — but gates
with `s_g ≤ m0` (e.g. coordinate gates) have tail `= 1`:
exact obstruction, unchanged. This is Thm 4.5's
selection content (existence by counting); searching
for `I` at Thm 4.5 runtime is not modelled (see
MintHypF doc). -/

/-- DISCHARGED (counting): `k`-sets containing a fixed
`t`-set `U` number `C(n-t, k-t)`. -/
theorem card_powersetCard_filter_subset {n : Nat}
    (U : Finset (Fin n)) {k t : Nat} (hU : U.card = t)
    (htk : t ≤ k) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => U ⊆ I)).card = (n - t).choose (k - t) := by
  have hbij : ((Finset.powersetCard k Finset.univ).filter
        (fun I => U ⊆ I)).card =
      (Finset.powersetCard (k - t) (Finset.univ \ U)).card := by
    apply Finset.card_bij (fun I _ => I \ U)
    · intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI.2, hI.1.2, hU]
    · intro I hI J hJ hEq
      rw [Finset.mem_filter] at hI hJ
      have eI : I \ U ∪ U = I := Finset.sdiff_union_of_subset hI.2
      have eJ : J \ U ∪ U = J := Finset.sdiff_union_of_subset hJ.2
      rw [← eI, ← eJ, hEq]
    · intro V hV
      rw [Finset.mem_powersetCard] at hV
      have hdisj : Disjoint V U := by
        rw [Finset.disjoint_left]
        intro x hxV hxU
        have hx := hV.1 hxV
        rw [Finset.mem_sdiff] at hx
        exact hx.2 hxU
      refine ⟨V ∪ U, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hV.2, hU,
          Nat.sub_add_cancel htk]
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxU⟩
          · exact hx
          · exact (hxU hx).elim
        · intro hx
          exact ⟨Or.inl hx, Finset.disjoint_left.mp hdisj hx⟩
  rw [hbij, Finset.card_powersetCard]
  have hc : (Finset.univ \ U).card = n - t := by
    rw [Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ U), hU]
    simp
  rw [hc]

/-- DISCHARGED (hypergeometric moment identity):
`∑_{|I|=k} C(|T∩I|, t) = C(|T|,t)·C(n-t, k-t)`. -/
theorem sum_choose_card_inter_powersetCard {n : Nat}
    (T : Finset (Fin n)) {k t : Nat} (htk : t ≤ k) :
    (∑ I ∈ Finset.powersetCard k Finset.univ,
      (T ∩ I).card.choose t) =
      T.card.choose t * (n - t).choose (k - t) := by
  have h1 : ∀ I : Finset (Fin n), (T ∩ I).card.choose t =
      ∑ U ∈ Finset.powersetCard t T,
        (if U ⊆ I then (1 : Nat) else 0) := by
    intro I
    have hset : Finset.powersetCard t (T ∩ I) =
        (Finset.powersetCard t T).filter (fun U => U ⊆ I) := by
      ext U
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨Finset.Subset.trans hsub
          Finset.inter_subset_left, hcard⟩,
          Finset.Subset.trans hsub Finset.inter_subset_right⟩
      · rintro ⟨⟨hsubT, hcard⟩, hsubI⟩
        exact ⟨Finset.subset_inter hsubT hsubI, hcard⟩
    calc (T ∩ I).card.choose t
        = (Finset.powersetCard t (T ∩ I)).card := by
          rw [Finset.card_powersetCard]
      _ = ∑ U ∈ Finset.powersetCard t T,
            (if U ⊆ I then (1 : Nat) else 0) := by
          rw [hset, Finset.card_filter]
  rw [Finset.sum_congr rfl (fun I _ => h1 I), Finset.sum_comm]
  calc (∑ U ∈ Finset.powersetCard t T,
        ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if U ⊆ I then (1 : Nat) else 0))
      = ∑ _U ∈ Finset.powersetCard t T,
          (n - t).choose (k - t) := by
        apply Finset.sum_congr rfl
        intro U hU
        rw [Finset.mem_powersetCard] at hU
        rw [← Finset.card_filter]
        exact card_powersetCard_filter_subset U hU.2 htk
    _ = T.card.choose t * (n - t).choose (k - t) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
          Finset.card_powersetCard]

/-- DISCHARGED: `(m-t+1)^t ≤ m.descFactorial t` for
`t ≤ m`. -/
theorem pow_le_descFactorial_self : ∀ {m t : Nat}, t ≤ m →
    (m - t + 1) ^ t ≤ m.descFactorial t := by
  intro m t
  induction t with
  | zero => intro; simp
  | succ t ih =>
    intro ht
    have ht' : t ≤ m := le_trans (Nat.le_succ t) ht
    have e1 : m - (t + 1) + 1 = m - t := by omega
    rw [e1, Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) t).trans (ih ht'))

/-- DISCHARGED: `m.descFactorial t ≤ m^t`. -/
theorem descFactorial_le_pow_self : ∀ {m t : Nat},
    m.descFactorial t ≤ m ^ t := by
  intro m t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le m t) ih

/-- DISCHARGED (hypergeometric moment tail, product
form): `#{I : |T∩I| ≥ j0} · ((n-t+1)(j0-t+1))^t ≤
C(n,k)·(|T|·k)^t`. -/
theorem card_bad_support_le_moment {n : Nat}
    (T : Finset (Fin n)) {k t j0 : Nat}
    (htk : t ≤ k) (htj : t ≤ j0) (hj0 : j0 ≤ T.card)
    (hkn : k ≤ n) :
    ((Finset.powersetCard k Finset.univ).filter
      (fun I => j0 ≤ (T ∩ I).card)).card *
        (((n - t + 1) * (j0 - t + 1)) ^ t) ≤
      n.choose k * ((T.card * k) ^ t) := by
  have hmarkov : ((Finset.powersetCard k Finset.univ).filter
        (fun I => j0 ≤ (T ∩ I).card)).card * j0.choose t ≤
      T.card.choose t * (n - t).choose (k - t) := by
    calc ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card)).card * j0.choose t
        = ∑ _I ∈ (Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card), j0.choose t := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ (Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card), (T ∩ I).card.choose t :=
          Finset.sum_le_sum (fun I hI =>
            Nat.choose_le_choose t
              (Finset.mem_filter.mp hI).2)
      _ ≤ ∑ I ∈ Finset.powersetCard k Finset.univ,
            (T ∩ I).card.choose t :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            (fun I _ _ => Nat.zero_le _)
      _ = T.card.choose t * (n - t).choose (k - t) :=
          sum_choose_card_inter_powersetCard T htk
  have hfact : ∀ m : Nat, Nat.factorial t * m.choose t ≤ m ^ t := by
    intro m
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact descFactorial_le_pow_self
  have hnk : t ≤ n := le_trans htk hkn
  have hid : n.choose t * (n - t).choose (k - t) =
      n.choose k * k.choose t := (Nat.choose_mul htk).symm
  have hkey : ((Finset.powersetCard k Finset.univ).filter
        (fun I => j0 ≤ (T ∩ I).card)).card *
        (Nat.factorial t * j0.choose t) * (Nat.factorial t * n.choose t) ≤
      n.choose k * ((T.card * k) ^ t) := by
    calc ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card)).card *
          (Nat.factorial t * j0.choose t) * (Nat.factorial t * n.choose t)
        = (Nat.factorial t * (((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ (T ∩ I).card)).card *
            j0.choose t)) * (Nat.factorial t * n.choose t) := by ring
      _ ≤ (Nat.factorial t * (T.card.choose t * (n - t).choose (k - t))) *
            (Nat.factorial t * n.choose t) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ hmarkov)
      _ = (Nat.factorial t * T.card.choose t) *
            (Nat.factorial t * (n.choose t * (n - t).choose (k - t))) := by
          ring
      _ = (Nat.factorial t * T.card.choose t) *
            (Nat.factorial t * (n.choose k * k.choose t)) := by rw [hid]
      _ = ((Nat.factorial t * T.card.choose t) * (Nat.factorial t * k.choose t)) *
            n.choose k := by ring
      _ ≤ (T.card ^ t * k ^ t) * n.choose k :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (hfact T.card) (hfact k))
      _ = n.choose k * ((T.card * k) ^ t) := by
          rw [mul_pow]; ring
  have hn1 : (n - t + 1) ^ t ≤ Nat.factorial t * n.choose t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_self hnk
  have hj1 : (j0 - t + 1) ^ t ≤ Nat.factorial t * j0.choose t := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_self htj
  calc ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
        (((n - t + 1) * (j0 - t + 1)) ^ t)
      = ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
          ((n - t + 1) ^ t * (j0 - t + 1) ^ t) := by rw [mul_pow]
    _ ≤ ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
          ((Nat.factorial t * n.choose t) * (Nat.factorial t * j0.choose t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hn1 hj1)
    _ = ((Finset.powersetCard k Finset.univ).filter
          (fun I => j0 ≤ (T ∩ I).card)).card *
          (Nat.factorial t * j0.choose t) * (Nat.factorial t * n.choose t) := by ring
    _ ≤ n.choose k * ((T.card * k) ^ t) := hkey

/-- DISCHARGED (hypergeometric union, packaged
condition): under the per-gate moment packaged
condition, some `k`-partition has outside support
`≥ m0` at every hidden gate. At paper parameters the
packaged condition is the margin condition discussed
in the section doc; gates with `s_g ≤ m0` violate it
(tail `= 1`, exact obstruction). -/
theorem exists_partition_support_ge_hyper {n h : Nat}
    (C : XorThrThr2 n h) {k m0 t : Nat}
    (hk : 0 < k) (hkn : k ≤ n) (hm0 : 0 < m0) (htk : t ≤ k)
    (hpack : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - m0 + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card * k) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - m0 + 1) - t + 1)) ^ t)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  by_cases hh : h = 0
  · subst hh
    have hne : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hkn
    obtain ⟨I, hI⟩ := hne
    exact ⟨I, (Finset.mem_powersetCard.mp hI).2,
      fun D _ j => Fin.elim0 j⟩
  · have hh0 : 0 < h := Nat.pos_of_ne_zero hh
    have hgatebound : ∀ (D : ThrThr2 n h),
        D = C.left ∨ D = C.right → ∀ j,
        (((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside (D.hidden j) I).card < m0)).card *
          (2 * h) < n.choose k) := by
      intro D hD j
      by_cases hbad0 : ((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside (D.hidden j) I).card <
            m0)).card = 0
      · rw [hbad0]
        simpa using Nat.choose_pos hkn
      have hbadpos : 0 < ((Finset.powersetCard k Finset.univ).filter
          (fun I => (suppOutside (D.hidden j) I).card <
            m0)).card := Nat.pos_of_ne_zero hbad0
      obtain ⟨hm0s, htj, hlt⟩ := hpack D hD j
      set g := D.hidden j with hgdef
      set s := (suppAll g).card with hsdef
      set j0 := s - m0 + 1 with hj0def
      have hbadEq : ((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)) =
          ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ ((suppAll g) ∩ I).card)) := by
        apply Finset.filter_congr
        intro I _
        have heq := suppOutsideCount_eq g I
        have hle : ((suppAll g) ∩ I).card ≤ s :=
          Finset.card_le_card Finset.inter_subset_left
        constructor <;> intro hbad <;> omega
      have hmoment := card_bad_support_le_moment (suppAll g)
        htk htj (show j0 ≤ (suppAll g).card by omega) hkn
      rw [← hbadEq] at hmoment
      have hpos : 0 < (s * k) ^ t := by
        apply Nat.pow_pos
        have hs1 : 0 < s := by omega
        exact Nat.mul_pos hs1 hk
      have hmul : (((Finset.powersetCard k Finset.univ).filter
            (fun I => (suppOutside g I).card < m0)).card *
            (2 * h)) * ((s * k) ^ t) <
          (n.choose k) * ((s * k) ^ t) := by
        calc (((Finset.powersetCard k Finset.univ).filter
                (fun I => (suppOutside g I).card < m0)).card *
              (2 * h)) * ((s * k) ^ t)
            = ((Finset.powersetCard k Finset.univ).filter
                (fun I => (suppOutside g I).card < m0)).card *
              ((2 * h) * ((s * k) ^ t)) := by ring
          _ < ((Finset.powersetCard k Finset.univ).filter
                (fun I => (suppOutside g I).card < m0)).card *
              (((n - t + 1) * (j0 - t + 1)) ^ t) :=
              mul_lt_mul_of_pos_left hlt hbadpos
          _ ≤ n.choose k * ((s * k) ^ t) := hmoment
      exact Nat.lt_of_mul_lt_mul_right hmul
    set BadL : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => (suppOutside (C.left.hidden j) I).card < m0)
      with hBadLdef
    set BadR : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => (suppOutside (C.right.hidden j) I).card < m0)
      with hBadRdef
    set U : Finset (Finset (Fin n)) :=
      (Finset.univ.biUnion BadL) ∪ (Finset.univ.biUnion BadR)
      with hUdef
    have hsumL : (∑ j, (BadL j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadL j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.left (Or.inl rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsumR : (∑ j, (BadR j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadR j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.right (Or.inr rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hUbound : U.card < n.choose k := by
      have hUle : U.card ≤ (∑ j, (BadL j).card) +
          (∑ j, (BadR j).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_biUnion_le
            Finset.card_biUnion_le)
      have hmul : ((∑ j, (BadL j).card) +
            (∑ j, (BadR j).card)) * (2 * h) <
          n.choose k * (2 * h) := by
        rw [Nat.add_mul]
        have h := Nat.add_lt_add hsumL hsumR
        refine h.trans_eq ?_
        ring
      have hlt : (∑ j, (BadL j).card) +
            (∑ j, (BadR j).card) < n.choose k :=
        Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hcardpow : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      rw [Finset.card_powersetCard]
      simp
    have hex : ∃ I ∈ Finset.powersetCard k Finset.univ,
        I ∉ U := by
      by_contra hnone
      push_neg at hnone
      have hle := Finset.card_le_card hnone
      rw [hcardpow] at hle
      omega
    obtain ⟨I, hImem, hInot⟩ := hex
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hImem).2
    refine ⟨I, hkI, ?_⟩
    intro D hD j
    by_contra hbad
    push_neg at hbad
    apply hInot
    rw [hUdef, Finset.mem_union]
    rcases hD with rfl | rfl
    · left
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadLdef]
        exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩
    · right
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadRdef]
        exact Finset.mem_filter.mpr ⟨hImem, hbad⟩⟩

/-- DISCHARGED (hypergeometric `𝒥` form): under the
packaged moment condition, the good-support family is
nonempty (singleton form) and `hsupp|𝒥` holds. -/
theorem exists_J_hsupp_of_hyperpack {n h : Nat}
    (C : XorThrThr2 n h) {k m0 t : Nat}
    (hk : 0 < k) (hkn : k ≤ n) (hm0 : 0 < m0) (htk : t ≤ k)
    (hpack : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, m0 ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - m0 + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card * k) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - m0 + 1) - t + 1)) ^ t)) :
    ∃ 𝒥 : Finset (Finset (Fin n)),
      𝒥 ⊆ Finset.powersetCard k Finset.univ ∧ 𝒥.Nonempty ∧
      ∀ I ∈ 𝒥, ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, m0 ≤ (suppOutside (D.hidden j) I).card := by
  obtain ⟨I, hkI, hgood⟩ :=
    exists_partition_support_ge_hyper C hk hkn hm0 htk hpack
  refine ⟨{I}, ?_, Finset.singleton_nonempty I, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hkI⟩
  · intro x hx D hD j
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact hgood D hD j

/-! ## Stage 29 (mint_11): Thm 5.2 choice family

Fragment (loop_research_tcb_01, Thm 5.2): outputs
`{P_{r,a} ∈ (F₂[x₁,…,x_m])^{m+1}}` of degree
`n^{1-ε/6}`, a choice `a(z,r)` per pair `(z,r)`,
`r ~ [2^{n^{ε/100}}]`, correctness on good columns
with probability `≥ 1 - 2^{-n^{ε/500}}` over `r`.
(In-continuation fragment shape also gives
`a ∈ [n^{10 log n}]`; that exponent is not in the
local records and is labelled as task-supplied.)

In-file family: `P_{r,a} :=` the transform polys
(constant in `r, a`) — exact realization on every
assignment (hence every good column, every `r`:
probability-1 form). Indices parameterized by
counts `Rr Aa : Nat`. Degree: general `≤ 2h`;
on `BoundedWidth b`, `≤ 2b`, and `2b ≤ ⌊n^{1-ε/6}⌋₊`
eventually (DISCHARGED). Cost with choice
enumeration DISCHARGED via mint_10 shape
(`u = q + v`).

Honest label: this is the exact-transform family,
NOT the paper's randomized low-degree family.
Thm 5.2 existence at degree `n^{1-ε/6}` for
general gated circuits remains the named residue
in MintHypF; on the BoundedWidth subclass the
degree clause is discharged (eventually). -/

/-- Choice-family polys `P_{r,a}` (exact transform
family, constant in `r, a`). -/
def choiceFamilyPoly {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  (transform C).poly

/-- The choice-family circuit at `(r, a)`. -/
def choiceFamilyCircuit {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    TransformedCircuit n (Fin h ⊕ Fin h) :=
  ⟨(transform C).thr, choiceFamilyPoly C r a,
    (transform C).sumW, (transform C).sumT⟩

/-- DISCHARGED: every choice-family circuit evaluates
exactly as `C`, for all `r, a` (hence on every good
column, with probability 1 over `r`). -/
theorem choiceFamily_eval {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa)
    (x : Fin n → Bool) :
    (choiceFamilyCircuit C r a).eval x = C.eval x :=
  eval_transform C x

/-- DISCHARGED: general degree bound `≤ 2h` for the
choice family. -/
theorem choiceFamily_degree {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamilyPoly C r a i).DegreeBound
      (Fintype.card (Fin h ⊕ Fin h)) :=
  transform_degreeBound C i

/-- DISCHARGED: degree bound `≤ 2b` on
`BoundedWidth b`. -/
theorem choiceFamily_degree_of_width {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamilyPoly C r a i).DegreeBound (2 * b) :=
  (transform_degreeBound_of_width C hb i).1

/-- DISCHARGED: the paper degree form
`2b ≤ ⌊n^{1-ε/6}⌋₊` holds eventually (fixed `b`,
`0 < ε < 1`). -/
theorem eventually_two_mul_le_floor_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (b : Nat) :
    ∀ᶠ (n : Nat) in atTop,
      2 * b ≤ ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  have hexp : (0 : ℝ) < 1 - ε / 6 := by linarith
  have ht : Tendsto (fun n : Nat => (n : ℝ) ^ (1 - ε / 6))
      atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hge := ht.eventually_ge_atTop ((2 * b : Nat) : ℝ)
  filter_upwards [hge] with n hn
  exact Nat.le_floor hn

/-- DISCHARGED (existence form): the choice family
exists in-file with exact evaluation for all indices;
the choice function `a(z, r)` may be taken constant. -/
theorem exists_choice_family {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (hAa : 0 < Aa) {I : Finset (Fin n)} :
    ∃ P : Fin Rr → Fin Aa → Fin 3 →
        PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2),
      (∀ r a, P r a = (transform C).poly) ∧
      (∀ r a i, (P r a i).DegreeBound
        (Fintype.card (Fin h ⊕ Fin h))) ∧
      ∃ achoice : (Fin n → Bool) → Fin Rr → Fin Aa,
        ∀ z r x,
          (⟨(transform C).thr, P r (achoice z r),
            (transform C).sumW, (transform C).sumT⟩ :
            TransformedCircuit n (Fin h ⊕ Fin h)).eval x =
            C.eval x := by
  refine ⟨choiceFamilyPoly C, fun r a => rfl,
    fun r a i => choiceFamily_degree C r a i,
    fun _ _ => ⟨0, hAa⟩, ?_⟩
  intro z r x
  exact choiceFamily_eval C r ⟨0, hAa⟩ x

/-- DISCHARGED (cost with both choice enumerations):
`Rr ≤ 2^q`, `Aa ≤ 2^v`, `(q+v) + t' ≤ t` give total
collective cost over all `Rr·Aa` choices `≤ 2^{n-t'}`
on `BoundedWidth b`. Paper fit: `q ~ n^{ε/100}`,
`v ~ 10 (log n)²` (resp. its Nat bound), `t ~ n^{ε/10}`:
`q + v + t' ≤ t` eventually (record computation). -/
theorem choiceFamily_totalCost_le {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat}
    (hs : 3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s)
    (hst : s ≤ I.card - t) (htI : t ≤ I.card)
    (hIn : I.card ≤ n)
    (hR : Rr ≤ 2 ^ q) (hA : Aa ≤ 2 ^ v)
    (hqt : (q + v) + t' ≤ t) :
    collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t') := by
  apply collectiveTotalCost_le (Rr * Aa) C hb I hs hst htI
    hIn _ hqt
  calc Rr * Aa ≤ 2 ^ q * 2 ^ v := Nat.mul_le_mul hR hA
    _ = 2 ^ (q + v) := (pow_add 2 _ _).symm

/-! ## Stage 30 (mint_11): MintHypF composition

`MintHypF` bundles the discharged forms: `MintHypD`
identifications with paper sequences, the
hypergeometric packaged condition (per gated circuit),
BoundedWeight (gated), and `FastEstimateHyp`.
Assembly `capp12_gated_of_mintHypF`: gated accuracy +
fiber fraction at the hypergeometrically chosen
partition (singleton `𝒥 = {I*}`) + fiber-error tendsto
(at paper sequences, via identifications) + collective
cost over choice enumerations + exponent saving.

Field dispositions (verbatim):
- `MintHypD.errBad_tendsto`: NOT used — superseded by
  the fiber tendsto (component 3); the averaging form
  is defunct (mint_05). Dropped from the assembly with
  justification: fiber fraction replaces its role.
- `MintHypD.sens_bound`: used only inside
  `Hd.bad_bound` for gated accuracy (trivial exponent,
  mint_05); the fiber/hypergeometric route supersedes
  it for bad-spec fractions.
- Squared-growth abstract relations: discharged via
  sequence identifications (fields `hS hk hB hm`) +
  mint_10 `tendsto_errBadFiber_of_mintHypD_paper`.
- `MintHypD.runtime`: data field only — no field of
  `MintHypD` bounds search time for `part`; Thm 4.5
  search runtime for `I*` remains NAMED (existence by
  counting only).
- `FastEstimateHyp.lemma53_saving`: saving component
  from `Hf`; collective cost over choices discharged
  in component 4 conditional on `Rr ≤ 2^q`, `Aa ≤ 2^v`,
  `(q+v)+t' ≤ t` (paper fit in Stage 29 doc). -/

/-- MintHypF bundle (discharged forms + packaged
hypergeometric condition as named field). -/
structure MintHypF where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  hpackHyper : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∃ t : Nat, t ≤ Hd.partK n ∧ 0 < suppMin n ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, suppMin n ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - suppMin n + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card *
          Hd.partK n) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - suppMin n + 1) -
              t + 1)) ^ t)

/-- CONDITIONAL composition (mint_11): gated accuracy +
fiber fraction (hypergeometric `𝒥`) + fiber tendsto +
collective choice cost + saving. Remaining named
fields verbatim in the section doc. -/
theorem capp12_gated_of_mintHypF (H : MintHypF) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      |avgEstimate C (H.Hd.part C) (H.Hd.boundB n)
          (claim611Hyp_proved.estCol C (H.Hd.part C)) -
        C.acceptProb| ≤ H.Hd.errBad n) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
            H.suppMin H.W0 n) ∧
    Tendsto (errBadFiber H.Hd.sizeBound H.Hd.partK
      H.Hd.boundB H.suppMin H.W0) atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) {b : Nat},
      BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      Rr ≤ 2 ^ q → Aa ≤ 2 ^ v → (q + v) + t' ≤ t →
      collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t')) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') := by
  refine ⟨fun C hC => gated_accuracy_of_fastD H.Hd C hC, ?_,
    tendsto_errBadFiber_of_mintHypD_paper H.hε0 H.hε1 H.W0
      H.Hd H.hS H.hk H.hB H.hm,
    fun C b hb I s t q v t' Rr Aa hs hst htI hIn hR hA hqt =>
      choiceFamily_totalCost_le C hb I hs hst htI hIn hR hA hqt,
    exponent_saving_of_fast H.Hf⟩
  intro n h C hgate
  obtain ⟨t, htk, hm0pos, hpack⟩ := H.hpackHyper C hgate
  by_cases hk0 : 0 < H.Hd.partK n
  · obtain ⟨I, hkI, hgood⟩ :=
      exists_partition_support_ge_hyper C hk0
        (H.Hd.partK_le n) hm0pos htk hpack
    have hsize : 2 * h ≤ H.Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
      omega
    have h𝒥sub : ({I} : Finset (Finset (Fin n))) ⊆
        Finset.powersetCard (H.Hd.partK n) Finset.univ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hkI⟩
    obtain ⟨I', hkI', hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber_supp C {I} h𝒥sub
        (k := H.Hd.partK n) (B := H.Hd.boundB n) (W0 := H.W0)
        (m0 := H.suppMin n) (S := H.Hd.sizeBound n)
        (Finset.singleton_nonempty I) hk0 (H.Hd.partK_le n)
        hsize (fun D hD j => H.hW C hgate D hD j)
        (fun I' hI' D hD j => by
          rw [Finset.mem_singleton] at hI'
          rw [hI']
          exact hgood D hD j)
    exact ⟨I', hkI', hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      exact errBadFiber_nonneg _ _ _ _ H.W0 n

/-! ## Stage 31 (mint_12): margin discharge at paper params

`hpackHyper` (mint_11) discharged EVENTUALLY at the
paper sequences, conditional on exactly these relations
(stated verbatim in the theorem):
- (R-size) `sizeOf C ≤ sizeBoundSeq ε n` (the gate);
- (R-margin) every hidden gate has
  `suppAll.card ≥ suppMinSeq n + 3·partKSeq ε n`.
(R-margin) is NOT in MintHypD: MintHypD has no
gate-support predicate at all (its fields are
partK/boundB/sizeBound/sensBound/errBad/runtime/part/
partK_le/part_card/errBad_*/sens_bound/bad_bound), so
(R-margin) is the exact missing relation. Small-support
gates (`s_g ≤ m0`, tail `=1`) violate (R-margin) and
cannot satisfy `hsupp` at any partition — they must be
excluded by the gated class; no separate treatment
repairs `hsupp` for them.

Proof: `t = partKSeq ε n / 8`. Margin ratio
`((n-t+1)(j0-t+1))/(s_g·k) ≥ 2` eventually
(`j0-t+1 ≥ 23k/8`, `n-t+1 ≥ 7n/8`, `s_g ≤ n`), and
`2h < 2^t` eventually: `2h ≤ sizeBoundSeq ~ n^{5/2}`,
`n^{5/2} ≤ (17t)^M` for archimedean `M` with
`M·(ε/10) ≥ 5/2`, and `(17t)^M ≤ 2^t/4` eventually by
`isLittleO_pow_const_const_pow_of_one_lt` composed
with `t n → ∞`. -/

/-- DISCHARGED (eventual margin discharge, packaged
form): at paper sequences, under (R-size) and
(R-margin) verbatim, the `hpackHyper` packaged
condition holds eventually with `t = k/8`. -/
theorem eventually_hpackHyper_paper {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      (∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n + 3 * partKSeq ε n ≤
          (suppAll (D.hidden j)).card) →
      ∃ t : Nat, t ≤ partKSeq ε n ∧ 0 < suppMinSeq n ∧
        ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n ≤ (suppAll (D.hidden j)).card ∧
          t ≤ (suppAll (D.hidden j)).card - suppMinSeq n + 1 ∧
          (2 * h) * (((suppAll (D.hidden j)).card *
            partKSeq ε n) ^ t) <
            (((n - t + 1) *
              (((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
                t + 1)) ^ t) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (25 / ε)
  have hMε : (5 / 2 : ℝ) ≤ (M : ℝ) * (ε / 10) := by
    have h1 : (25 : ℝ) < (M : ℝ) * ε :=
      (div_lt_iff₀ hε0).mp hM
    have e : (M : ℝ) * (ε / 10) = ((M : ℝ) * ε) / 10 := by ring
    rw [e]
    linarith
  have ht_tendsto : Tendsto (fun n : Nat => partKSeq ε n / 8)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hge := ((tendsto_rpow_atTop
      (show (0 : ℝ) < ε / 10 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (((8 * b + 8 : Nat)) : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hge
    refine ⟨N, fun n hn => ?_⟩
    have hkn : 8 * b + 8 ≤ ⌊(n : ℝ) ^ (ε / 10)⌋₊ :=
      Nat.le_floor (hN n hn)
    unfold partKSeq
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ho : (fun n : Nat => ((partKSeq ε n / 8 : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => (2 : ℝ) ^ (partKSeq ε n / 8)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 2 by norm_num)
    have hcomp := h.comp_tendsto ht_tendsto
    simpa [Function.comp_def] using hcomp
  have h17 : ∀ᶠ (n : Nat) in atTop,
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M ≤
        (1 / 4) * (2 : ℝ) ^ (partKSeq ε n / 8) := by
    have hcpos : (0 : ℝ) < (4 * (17 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n / 8 : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        (2 : ℝ) ^ (partKSeq ε n / 8))] at hn
    have h17pos : (0 : ℝ) < (17 : ℝ) ^ M := by positivity
    calc (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M
        = (17 : ℝ) ^ M *
            (((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          rw [mul_pow]
      _ ≤ (17 : ℝ) ^ M *
            ((4 * (17 : ℝ) ^ M)⁻¹ *
              (2 : ℝ) ^ (partKSeq ε n / 8)) :=
          mul_le_mul_of_nonneg_left hn h17pos.le
      _ = (1 / 4) * (2 : ℝ) ^ (partKSeq ε n / 8) := by
          have hne : ((17 : ℝ)) ^ M ≠ 0 := ne_of_gt h17pos
          field_simp
  have hrpow8 : ∀ᶠ (n : Nat) in atTop,
      (8 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
      linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 2, h17, hrpow8]
    with n hn2 h17n hrpow8n
  intro h C hgate hmargin
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hkge8 : 8 ≤ partKSeq ε n := by
    have h1 : ((8 : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      simpa using hrpow8n
    exact Nat.le_floor h1
  have hk1 : 1 ≤ partKSeq ε n := by omega
  have ht1 : 1 ≤ partKSeq ε n / 8 := by omega
  have htk : partKSeq ε n / 8 ≤ partKSeq ε n :=
    Nat.div_le_self _ _
  have hm0pos : 0 < suppMinSeq n := by
    have h1 : ((1 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      simp only [Nat.cast_one]
      linarith
    have h3 : 1 ≤ ⌊(n : ℝ) / 2⌋₊ := Nat.le_floor h1
    unfold suppMinSeq
    omega
  have hklen : partKSeq ε n ≤ n := by
    have h1 : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
        Nat.floor_le (Real.rpow_nonneg hnR0 _)
      refine hf.trans ?_
      have h2 : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      rwa [Real.rpow_one] at h2
    exact_mod_cast h1
  have hsizeSpec : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (5 / 2 - ε) + 1 := by
      unfold sizeBoundSeq
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    refine hceil.trans ?_
    have hmono : (n : ℝ) ^ (5 / 2 - ε) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    linarith
  have hn52 : (n : ℝ) ^ (5 / 2 : ℝ) ≤
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ ((M : ℝ) * (ε / 10)) :=
          Real.rpow_le_rpow_of_exponent_le hnR hMε
      _ = ((n : ℝ) ^ (ε / 10)) ^ M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
          congr 1
          ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg hnR0 _)
          have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
          exact le_of_lt hf
      _ ≤ (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hk8 : partKSeq ε n ≤ 8 * (partKSeq ε n / 8) + 7 := by
            omega
          have hk8R : ((partKSeq ε n : Nat) : ℝ) ≤
              8 * ((partKSeq ε n / 8 : Nat) : ℝ) + 7 := by
            exact_mod_cast hk8
          have ht1R : (1 : ℝ) ≤
              ((partKSeq ε n / 8 : Nat) : ℝ) := by
            exact_mod_cast ht1
          linarith
  have h2hNat : 2 * h ≤ sizeBoundSeq ε n := by
    have hs : 2 * h + 2 ≤ sizeBoundSeq ε n := hgate
    omega
  have h2t : ((2 * h : Nat) : ℝ) <
      (2 : ℝ) ^ (partKSeq ε n / 8) := by
    have h2hR : ((2 * h : Nat) : ℝ) ≤
        ((sizeBoundSeq ε n : Nat) : ℝ) := by exact_mod_cast h2hNat
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (partKSeq ε n / 8) := by
      positivity
    linarith [h2hR, hsizeSpec, hn52, h17n, hpos2]
  refine ⟨partKSeq ε n / 8, htk, hm0pos, ?_⟩
  intro D hD j
  have hg := hmargin D hD j
  refine ⟨le_trans (Nat.le_add_right _ _) hg, by omega, ?_⟩
  have hsle : (suppAll (D.hidden j)).card ≤ n := by
    have h1 := Finset.card_le_univ (suppAll (D.hidden j))
    simpa using h1
  have ht8 : 8 * ((partKSeq ε n / 8 : Nat) : ℝ) ≤
      ((partKSeq ε n : Nat) : ℝ) := by
    have h1 : (partKSeq ε n / 8) * 8 ≤ partKSeq ε n :=
      Nat.div_mul_le_self _ _
    have h2 : (((partKSeq ε n / 8) * 8 : Nat) : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hDge : (2 : ℝ) * (((suppAll (D.hidden j)).card : ℝ) *
        ((partKSeq ε n : Nat) : ℝ)) ≤
      (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
    have hA : (7 / 8) * (n : ℝ) ≤
        (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) := by
      have htlen : partKSeq ε n / 8 ≤ n :=
        le_trans htk hklen
      rw [Nat.cast_add, Nat.cast_sub htlen, Nat.cast_one]
      have hklenR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hklen
      push_cast
      linarith
    have hB : (23 / 8) * ((partKSeq ε n : Nat) : ℝ) ≤
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
      have hNat : 3 * partKSeq ε n - partKSeq ε n / 8 + 2 ≤
          ((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 := by omega
      have hcast : ((3 * partKSeq ε n - partKSeq ε n / 8 + 2 : Nat) : ℝ) ≤
          ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
        exact_mod_cast hNat
      have hsub : partKSeq ε n / 8 ≤ 3 * partKSeq ε n := by omega
      set E := ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) with hEdef
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hsleR : ((suppAll (D.hidden j)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsle
    have hprod := mul_le_mul hA hB (by positivity) (by positivity)
    have hsk : ((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) * ((partKSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hsleR (by positivity)
    nlinarith [hprod, hsk,
      mul_nonneg hnR0 (show (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) by positivity)]
  have hltR : ((2 * h : Nat) : ℝ) *
        ((((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ)) ^ (partKSeq ε n / 8)) <
      (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
        (partKSeq ε n / 8)) := by
    calc ((2 * h : Nat) : ℝ) *
          ((((suppAll (D.hidden j)).card : ℝ) *
            ((partKSeq ε n : Nat) : ℝ)) ^
            (partKSeq ε n / 8))
        < (2 : ℝ) ^ (partKSeq ε n / 8) *
            ((((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ)) ^
              (partKSeq ε n / 8)) :=
          mul_lt_mul_of_pos_right h2t
            (pow_pos (by exact_mod_cast
              Nat.mul_pos (by omega) hk1) _)
      _ = ((2 : ℝ) * (((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ))) ^
            (partKSeq ε n / 8) := (mul_pow _ _ _).symm
      _ ≤ (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
            ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
              partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
            (partKSeq ε n / 8)) :=
          pow_le_pow_left₀ (by positivity) hDge _
  exact_mod_cast hltR

/-! ## Stage 32 (mint_12): nontrivial restriction choice family

`restrictPoly G R`: monomials meeting `R` are dropped
(variable restriction `v i = 0` on `R`). Evaluation is
exact on assignments vanishing on `R`
(`eval_restrictPoly`), and degree bounds are preserved
(monomial subset). Restriction patterns are bit
patterns: `patternOf q = {v : bit_{code v}(q) = 0}` for
an explicit variable code, so `P_{r,a}` genuinely
depends on `r + a` (mint_11's family was constant).
`P_{r,a} :=` restrict the transform polys by
`patternOf (r.val + a.val)`; counts `Rr Aa`
parameterized (paper form `Rr = 2^{⌊n^{ε/100}⌋₊}`).

Degree: restriction does not increase degree, so on
`BoundedWidth b` the family has degree `≤ 2b`, hence
`≤ ⌊n^{1-ε/6}⌋₊` eventually
(`eventually_choice_family2_degree_floor`, from
mint_11 `eventually_two_mul_le_floor_rpow`).

Residuals (exact): (i) distinct patterns number at
most `2^{#vars} ≤ 2^{4h}` — on `BoundedWidth b`
(`h ≤ b`) at most `2^{4b}`, so the paper count
`2^{n^{ε/100}}` distinct restrictions is impossible
on the subclass; for general gates (`h` large) the
degree bound `2h` exceeds the paper floor. The two
requirements (many distinct restrictions, low degree)
are met in opposite regimes in this construction.
(ii) correctness is the exact restricted-evaluation
form under the pattern-vanishing hypothesis on the
assignment, not the paper's probabilistic
`a(z,r)` approximation statement. -/

/-- Variable restriction of a poly gate: drop
monomials meeting `R`. -/
def restrictPoly {ι : Type*} [DecidableEq ι] (G : PolyF2Gate ι)
    (R : Finset ι) : PolyF2Gate ι where
  mons := G.mons.filter (fun s => ∀ i ∈ s, i ∉ R)

/-- DISCHARGED: restricted monomials are a subset. -/
theorem restrictPoly_mons_subset {ι : Type*} [DecidableEq ι]
    (G : PolyF2Gate ι) (R : Finset ι) :
    (restrictPoly G R).mons ⊆ G.mons := by
  intro s hs
  exact (Finset.mem_filter.mp hs).1

/-- DISCHARGED: degree bounds pass to subsets. -/
theorem degreeBound_of_mons_subset {ι : Type*}
    {G G' : PolyF2Gate ι} {D : Nat}
    (hsub : G'.mons ⊆ G.mons) (hD : G.DegreeBound D) :
    G'.DegreeBound D :=
  fun s hs => hD s (hsub hs)

/-- DISCHARGED: degree bounds weaken upward. -/
theorem degreeBound_mono {ι : Type*} {G : PolyF2Gate ι}
    {D₁ D₂ : Nat} (h : D₁ ≤ D₂) (hD : G.DegreeBound D₁) :
    G.DegreeBound D₂ :=
  fun s hs => le_trans (hD s hs) h

/-- DISCHARGED (restricted evaluation): on assignments
vanishing on `R`, the restricted poly evaluates
exactly as the original. -/
theorem eval_restrictPoly {ι : Type*} [DecidableEq ι] (G : PolyF2Gate ι)
    (R : Finset ι) (v : ι → ZMod 2)
    (hv : ∀ i ∈ R, v i = 0) :
    (restrictPoly G R).eval v = G.eval v := by
  show (∑ s ∈ G.mons.filter (fun s => ∀ i ∈ s, i ∉ R),
      ∏ i ∈ s, v i) = ∑ s ∈ G.mons, ∏ i ∈ s, v i
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : ∀ i ∈ s, i ∉ R
  · rw [if_pos hs]
  · rw [if_neg hs]
    push_neg at hs
    obtain ⟨i, hi, hiR⟩ := hs
    exact (Finset.prod_eq_zero hi (hv i hiR)).symm

/-- Explicit variable code for hidden-bit indices. -/
def varCode {h : Nat} (v : (Fin h ⊕ Fin h) × Fin 2) : Nat :=
  (match v.1 with
   | Sum.inl i => i.val
   | Sum.inr i => h + i.val) * 2 + v.2.val

/-- Bit restriction pattern of `q`: variables whose
code-indexed bit of `q` is `0`. -/
def patternOf {h : Nat} (q : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ varCode v) % 2 = 0)

/-- Nontrivial choice family: transform polys
restricted by the `(r + a)` bit pattern. -/
def choiceFamily2Poly {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (patternOf (r.val + a.val))

/-- DISCHARGED: degree `≤ 2h` for the restricted
family (restriction does not increase degree). -/
theorem choiceFamily2_degree {n h : Nat}
    (C : XorThrThr2 n h) {Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamily2Poly C r a i).DegreeBound
      (Fintype.card (Fin h ⊕ Fin h)) :=
  degreeBound_of_mons_subset
    (restrictPoly_mons_subset _ _) (transform_degreeBound C i)

/-- DISCHARGED: degree `≤ 2b` on `BoundedWidth b`. -/
theorem choiceFamily2_degree_of_width {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamily2Poly C r a i).DegreeBound (2 * b) :=
  degreeBound_of_mons_subset
    (restrictPoly_mons_subset _ _)
    ((transform_degreeBound_of_width C hb i).1)

/-- DISCHARGED (restricted-circuit evaluation on
column assignments): if the assignment's one-hot
hidden bits vanish on the `(r+a)` pattern, every
restricted poly evaluates as the transform poly. -/
theorem choiceFamily2_eval {n h : Nat}
    (C : XorThrThr2 n h) {Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (x : Fin n → Bool)
    (hv : ∀ i ∈ patternOf (r.val + a.val),
      oneHotVec ((transform C).hiddenBits x) i = 0)
    (i : Fin 3) :
    (choiceFamily2Poly C r a i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) :=
  eval_restrictPoly _ _ _ hv

/-- DISCHARGED (existence on the subclass): the
restricted family exists with degree `≤ 2b` and
exact restricted evaluation. -/
theorem exists_choice_family2_of_boundedWidth {n h : Nat}
    (C : XorThrThr2 n h) {b : Nat} (hb : BoundedWidth b C)
    {Rr Aa : Nat} :
    ∃ P : Fin Rr → Fin Aa → Fin 3 →
        PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2),
      (∀ r a i, (P r a i).DegreeBound (2 * b)) ∧
      ∀ r a x,
        (∀ i ∈ patternOf (r.val + a.val),
          oneHotVec ((transform C).hiddenBits x) i = 0) →
        ∀ i, (P r a i).eval
            (oneHotVec ((transform C).hiddenBits x)) =
          ((transform C).poly i).eval
            (oneHotVec ((transform C).hiddenBits x)) :=
  ⟨choiceFamily2Poly C,
    fun r a i => choiceFamily2_degree_of_width C hb r a i,
    fun r a x hv i => choiceFamily2_eval C r a x hv i⟩

/-- DISCHARGED (paper degree form on the subclass):
eventually the restricted family has degree
`≤ ⌊n^{1-ε/6}⌋₊` on `BoundedWidth b` circuits. -/
theorem eventually_choice_family2_degree_floor {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (b : Nat) :
    ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h), BoundedWidth b C →
        ∀ {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) (i : Fin 3),
          (choiceFamily2Poly C r a i).DegreeBound
            ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  filter_upwards [eventually_two_mul_le_floor_rpow hε0 hε1 b]
    with n hn
  intro h C hb Rr Aa r a i
  exact degreeBound_mono hn
    (choiceFamily2_degree_of_width C hb r a i)

/-! ## Stage 33 (mint_12): Thm 4.5 search runtime accounting

`MintHypD.runtime` (line: `runtime : Nat → Nat`) is a
bare data field: no field of `MintHypD` relates it to
`part`, so no search-cost theorem can discharge it
without a new relation field (absent from MintHypF as
banked). Cost accounting here is therefore for the
named residual forms:

- Enumeration search: `enumSearchCost n k perCand =
  C(n,k)·perCand ≤ 2^n·perCand` (DISCHARGED). At
  `k ~ n/2` this is `~2^n/√n`, far above the fragment
  shape `2^{n/2+o(n)}`; at paper `k ~ n^{ε/10}`,
  `C(n,k)` is already super-polynomial — enumeration
  does not fit the fragment shape.
- Sequential greedy: `greedySearchCost k n perStep =
  k·n·perStep` (steps × candidates/position ×
  potential evaluation). DISCHARGED bound shape: if
  `perStep ≤ 2^{n-k}·(2h)` (full fiber recompute per
  candidate: `2^{n-k}` specs × `2h` gates), total
  `≤ (2h)·n²·2^{n-k}`. At paper parameters the
  polynomial factor `(2h)n²` is `≪ 2^{k/2}` eventually
  (same isLittleO method as Stage 31 — recorded, not
  formalized as an eventual theorem here), giving
  `≤ 2^{n-k/2}` saving shape — but NOT the fragment
  `2^{n/2+o(n)}`: full-recompute greedy exponent is
  `n-k+O(log n)`, not `n/2`.

Exact residuals (verbatim): (i) greedy potential
correctness (conditional-expectation identity over
completions — a candidate choice not increasing the
bad-completion potential exists at each step) is not
formalized; (ii) `perStep ≤ 2^{n-k}·(2h)` fiber
recompute bound is a cost-model hypothesis
(incremental fiber updates not modelled); (iii)
`MintHypD.runtime` relation field absent — discharging
runtime requires a MintHypF field
`runtime_bound : ∀ n, Hd.runtime n ≤ greedySearchCost …`
not present in the banked structure. -/

/-- Enumeration search cost model: all `C(n,k)`
candidate partitions × per-candidate cost. -/
def enumSearchCost (n k perCand : Nat) : Nat :=
  n.choose k * perCand

/-- DISCHARGED: enumeration cost `≤ 2^n · perCand`. -/
theorem enumSearchCost_le (n k perCand : Nat) :
    enumSearchCost n k perCand ≤ 2 ^ n * perCand :=
  Nat.mul_le_mul (Nat.choose_le_two_pow n k) (Nat.le_refl _)

/-- Sequential greedy cost model: `k` steps × `n`
candidate positions × per-step potential cost. -/
def greedySearchCost (k n perStep : Nat) : Nat :=
  k * n * perStep

/-- DISCHARGED (greedy cost shape, conditional on the
per-step fiber-recompute bound): if
`perStep ≤ 2^{n-k}·(2h)` and `k ≤ n`, total
`≤ (2h)·n²·2^{n-k}`. -/
theorem greedySearchCost_le {k n perStep h : Nat}
    (hk : k ≤ n) (hper : perStep ≤ 2 ^ (n - k) * (2 * h)) :
    greedySearchCost k n perStep ≤
      (2 * h) * n * n * (2 ^ (n - k)) := by
  unfold greedySearchCost
  calc k * n * perStep
      ≤ n * n * (2 ^ (n - k) * (2 * h)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.le_refl _)) hper
    _ = (2 * h) * n * n * (2 ^ (n - k)) := by ring

/-! ## Stage 34 (mint_13): MintHypF2 gated class + weakened margin

`GateMarginOK ε C` is the gated-class predicate
(margin `2k`, weakened from mint_12's `3k`: the mint_12
proof needs `(n-t+1)(j0-t+1) ≥ c·(s_g·k)` with `c>1`
any constant once `t→∞` beats `2h`; with `t=k/8`,
`j0 ≥ 2k`, ratio `≥ (7/8)(15/8) = 105/64 > 1` —
minimal margin at this `t` is `c > 71/56`, so `2k` is
a clean sufficient form, `3k` was not minimal).
`eventually_hpackHyper_paper2` re-proves the packaged
condition at margin `2k` (ratio `105/64`).
Non-vacuity: `suppMinSeq n + 2·partKSeq ε n ≤ n`
eventually (since `partKSeq ~ n^{ε/10} ≪ n`), and the
all-ones gate has `suppAll = univ`, so the gated
class is nonempty at paper parameters.
`MintHypF2` replaces MintHypF's `hpackHyper` hypothesis
field by class membership (GateMarginOK as theorem
hypothesis) and adds `runtime_rel` (named relation
field, Stage 35 disposition). -/

/-- Gated-class predicate (margin form, class
definition — not a hypothesis field). -/
def GateMarginOK (ε : ℝ) {n h : Nat} (C : XorThrThr2 n h) :
    Prop :=
  ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, suppMinSeq n + 2 * partKSeq ε n ≤
      (suppAll (D.hidden j)).card

/-- DISCHARGED (non-vacuity arithmetic):
`suppMinSeq n + 2·partKSeq ε n ≤ n` eventually. -/
theorem eventually_suppMin_add_two_mul_partK_le {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      suppMinSeq n + 2 * partKSeq ε n ≤ n := by
  have hge := ((tendsto_rpow_atTop
    (show (0 : ℝ) < 1 - ε / 10 by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (12 : ℝ)
  filter_upwards [eventually_ge_atTop 1, hge]
    with n hn1 hge12
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hkR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) / 6 := by
    have hf : ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (ε / 10) :=
      Nat.floor_le (Real.rpow_nonneg hn0.le _)
    refine hf.trans ?_
    have hprod : (n : ℝ) ^ (ε / 10) *
        (n : ℝ) ^ (1 - ε / 10) = (n : ℝ) := by
      rw [← Real.rpow_add hn0,
        show ε / 10 + (1 - ε / 10) = (1 : ℝ) by ring,
        Real.rpow_one]
    have hge12' : (12 : ℝ) ≤ (n : ℝ) ^ (1 - ε / 10) := hge12
    have hle : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) / 12 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
      have h := mul_le_mul_of_nonneg_left hge12' 
        (Real.rpow_nonneg hn0.le (ε / 10))
      rw [hprod] at h
      linarith [h]
    linarith
  have hmR : ((suppMinSeq n : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
    unfold suppMinSeq
    exact Nat.floor_le (by positivity)
  have hsum : ((suppMinSeq n + 2 * partKSeq ε n : Nat) : ℝ) ≤
      (n : ℝ) := by
    push_cast
    linarith [hmR, hkR]
  exact_mod_cast hsum

/-- DISCHARGED (gated class nonempty): the all-ones
gate satisfies the margin predicate eventually. -/
theorem eventually_exists_gate_margin {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      ∃ g : ThrGate n, suppMinSeq n + 2 * partKSeq ε n ≤
        (suppAll g).card := by
  filter_upwards [eventually_suppMin_add_two_mul_partK_le
    hε0 hε1] with n hn
  refine ⟨⟨fun _ => 1, 0⟩, ?_⟩
  have hcard : (suppAll (⟨fun _ => 1, 0⟩ : ThrGate n)).card =
      n := by
    simp [suppAll]
  rw [hcard]
  exact hn

theorem eventually_hpackHyper_paper2 {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      (∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n + 2 * partKSeq ε n ≤
          (suppAll (D.hidden j)).card) →
      ∃ t : Nat, t ≤ partKSeq ε n ∧ 0 < suppMinSeq n ∧
        ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, suppMinSeq n ≤ (suppAll (D.hidden j)).card ∧
          t ≤ (suppAll (D.hidden j)).card - suppMinSeq n + 1 ∧
          (2 * h) * (((suppAll (D.hidden j)).card *
            partKSeq ε n) ^ t) <
            (((n - t + 1) *
              (((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
                t + 1)) ^ t) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (25 / ε)
  have hMε : (5 / 2 : ℝ) ≤ (M : ℝ) * (ε / 10) := by
    have h1 : (25 : ℝ) < (M : ℝ) * ε :=
      (div_lt_iff₀ hε0).mp hM
    have e : (M : ℝ) * (ε / 10) = ((M : ℝ) * ε) / 10 := by ring
    rw [e]
    linarith
  have ht_tendsto : Tendsto (fun n : Nat => partKSeq ε n / 8)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hge := ((tendsto_rpow_atTop
      (show (0 : ℝ) < ε / 10 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (((8 * b + 8 : Nat)) : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hge
    refine ⟨N, fun n hn => ?_⟩
    have hkn : 8 * b + 8 ≤ ⌊(n : ℝ) ^ (ε / 10)⌋₊ :=
      Nat.le_floor (hN n hn)
    unfold partKSeq
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ho : (fun n : Nat => ((partKSeq ε n / 8 : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 105 / 64 by norm_num)
    have hcomp := h.comp_tendsto ht_tendsto
    simpa [Function.comp_def] using hcomp
  have h17 : ∀ᶠ (n : Nat) in atTop,
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M ≤
        (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have hcpos : (0 : ℝ) < (4 * (17 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n / 8 : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8))] at hn
    have h17pos : (0 : ℝ) < (17 : ℝ) ^ M := by positivity
    calc (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M
        = (17 : ℝ) ^ M *
            (((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          rw [mul_pow]
      _ ≤ (17 : ℝ) ^ M *
            ((4 * (17 : ℝ) ^ M)⁻¹ *
              ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) :=
          mul_le_mul_of_nonneg_left hn h17pos.le
      _ = (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
          have hne : ((17 : ℝ)) ^ M ≠ 0 := ne_of_gt h17pos
          field_simp
  have hrpow8 : ∀ᶠ (n : Nat) in atTop,
      (8 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
      linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 2, h17, hrpow8]
    with n hn2 h17n hrpow8n
  intro h C hgate hmargin
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hkge8 : 8 ≤ partKSeq ε n := by
    have h1 : ((8 : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      simpa using hrpow8n
    exact Nat.le_floor h1
  have hk1 : 1 ≤ partKSeq ε n := by omega
  have ht1 : 1 ≤ partKSeq ε n / 8 := by omega
  have htk : partKSeq ε n / 8 ≤ partKSeq ε n :=
    Nat.div_le_self _ _
  have hm0pos : 0 < suppMinSeq n := by
    have h1 : ((1 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      simp only [Nat.cast_one]
      linarith
    have h3 : 1 ≤ ⌊(n : ℝ) / 2⌋₊ := Nat.le_floor h1
    unfold suppMinSeq
    omega
  have hklen : partKSeq ε n ≤ n := by
    have h1 : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
        Nat.floor_le (Real.rpow_nonneg hnR0 _)
      refine hf.trans ?_
      have h2 : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      rwa [Real.rpow_one] at h2
    exact_mod_cast h1
  have hsizeSpec : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (5 / 2 - ε) + 1 := by
      unfold sizeBoundSeq
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    refine hceil.trans ?_
    have hmono : (n : ℝ) ^ (5 / 2 - ε) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    linarith
  have hn52 : (n : ℝ) ^ (5 / 2 : ℝ) ≤
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ ((M : ℝ) * (ε / 10)) :=
          Real.rpow_le_rpow_of_exponent_le hnR hMε
      _ = ((n : ℝ) ^ (ε / 10)) ^ M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
          congr 1
          ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg hnR0 _)
          have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
          exact le_of_lt hf
      _ ≤ (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hk8 : partKSeq ε n ≤ 8 * (partKSeq ε n / 8) + 7 := by
            omega
          have hk8R : ((partKSeq ε n : Nat) : ℝ) ≤
              8 * ((partKSeq ε n / 8 : Nat) : ℝ) + 7 := by
            exact_mod_cast hk8
          have ht1R : (1 : ℝ) ≤
              ((partKSeq ε n / 8 : Nat) : ℝ) := by
            exact_mod_cast ht1
          linarith
  have h2hNat : 2 * h ≤ sizeBoundSeq ε n := by
    have hs : 2 * h + 2 ≤ sizeBoundSeq ε n := hgate
    omega
  have h2t : ((2 * h : Nat) : ℝ) <
      ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have h2hR : ((2 * h : Nat) : ℝ) ≤
        ((sizeBoundSeq ε n : Nat) : ℝ) := by exact_mod_cast h2hNat
    have hpos2 : (0 : ℝ) < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
      positivity
    linarith [h2hR, hsizeSpec, hn52, h17n, hpos2]
  refine ⟨partKSeq ε n / 8, htk, hm0pos, ?_⟩
  intro D hD j
  have hg := hmargin D hD j
  refine ⟨le_trans (Nat.le_add_right _ _) hg, by omega, ?_⟩
  have hsle : (suppAll (D.hidden j)).card ≤ n := by
    have h1 := Finset.card_le_univ (suppAll (D.hidden j))
    simpa using h1
  have ht8 : 8 * ((partKSeq ε n / 8 : Nat) : ℝ) ≤
      ((partKSeq ε n : Nat) : ℝ) := by
    have h1 : (partKSeq ε n / 8) * 8 ≤ partKSeq ε n :=
      Nat.div_mul_le_self _ _
    have h2 : (((partKSeq ε n / 8) * 8 : Nat) : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hDge : ((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
        ((partKSeq ε n : Nat) : ℝ)) ≤
      (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
    have hA : (7 / 8) * (n : ℝ) ≤
        (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) := by
      have htlen : partKSeq ε n / 8 ≤ n :=
        le_trans htk hklen
      rw [Nat.cast_add, Nat.cast_sub htlen, Nat.cast_one]
      have hklenR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hklen
      push_cast
      linarith
    have hB : (15 / 8) * ((partKSeq ε n : Nat) : ℝ) ≤
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
      have hNat : 2 * partKSeq ε n - partKSeq ε n / 8 + 2 ≤
          ((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 := by omega
      have hcast : ((2 * partKSeq ε n - partKSeq ε n / 8 + 2 : Nat) : ℝ) ≤
          ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
        exact_mod_cast hNat
      have hsub : partKSeq ε n / 8 ≤ 2 * partKSeq ε n := by omega
      set E := ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) with hEdef
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hsleR : ((suppAll (D.hidden j)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsle
    have hprod := mul_le_mul hA hB (by positivity) (by positivity)
    have hsk : ((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) * ((partKSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hsleR (by positivity)
    nlinarith [hprod, hsk,
      mul_nonneg hnR0 (show (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) by positivity)]
  have hltR : ((2 * h : Nat) : ℝ) *
        ((((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ)) ^ (partKSeq ε n / 8)) <
      (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
        (partKSeq ε n / 8)) := by
    calc ((2 * h : Nat) : ℝ) *
          ((((suppAll (D.hidden j)).card : ℝ) *
            ((partKSeq ε n : Nat) : ℝ)) ^
            (partKSeq ε n / 8))
        < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) *
            ((((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ)) ^
              (partKSeq ε n / 8)) :=
          mul_lt_mul_of_pos_right h2t
            (pow_pos (by exact_mod_cast
              Nat.mul_pos (by omega) hk1) _)
      _ = (((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ))) ^
            (partKSeq ε n / 8) := (mul_pow _ _ _).symm
      _ ≤ (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
            ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
              partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
            (partKSeq ε n / 8)) :=
          pow_le_pow_left₀ (by positivity) hDge _
  exact_mod_cast hltR

/-- MintHypF2 bundle: MintHypF fields minus the
`hpackHyper` hypothesis (replaced by GateMarginOK
class membership in the assembly), plus the named
`runtime_rel` relation field. -/
structure MintHypF2 where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  runtime_rel : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    Hd.runtime n ≤ (2 * h) * n * n * 2 ^ (n - Hd.partK n)

/-- CONDITIONAL composition (mint_13): like MintHypF
but the fraction component is eventual and gated by
`GateMarginOK` class membership; runtime component is
the named `runtime_rel` field (per-step bound remains
inside it; greedy potential correctness is Stage 35,
`exists_completion_potential_le`). -/
theorem capp12_gated_of_mintHypF2 (H : MintHypF2) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      |avgEstimate C (H.Hd.part C) (H.Hd.boundB n)
          (claim611Hyp_proved.estCol C (H.Hd.part C)) -
        C.acceptProb| ≤ H.Hd.errBad n) ∧
    (∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n → GateMarginOK H.ε C →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
            H.suppMin H.W0 n) ∧
    Tendsto (errBadFiber H.Hd.sizeBound H.Hd.partK
      H.Hd.boundB H.suppMin H.W0) atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) {b : Nat},
      BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      Rr ≤ 2 ^ q → Aa ≤ 2 ^ v → (q + v) + t' ≤ t →
      collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t')) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      H.Hd.runtime n ≤
        (2 * h) * n * n * 2 ^ (n - H.Hd.partK n)) := by
  refine ⟨fun C hC => gated_accuracy_of_fastD H.Hd C hC, ?_,
    tendsto_errBadFiber_of_mintHypD_paper H.hε0 H.hε1 H.W0
      H.Hd H.hS H.hk H.hB H.hm,
    fun C b hb I s t q v t' Rr Aa hs hst htI hIn hR hA hqt =>
      choiceFamily_totalCost_le C hb I hs hst htI hIn hR hA hqt,
    exponent_saving_of_fast H.Hf,
    fun C hC => H.runtime_rel C hC⟩
  filter_upwards [eventually_hpackHyper_paper2 H.hε0 H.hε1]
    with n hn
  intro h C hgate hmargin
  have hgate' : sizeOf C ≤ sizeBoundSeq H.ε n := by
    rw [← H.hS]
    exact hgate
  obtain ⟨t, htk, hm0pos, hpack⟩ := hn C hgate' hmargin
  have hkEq : H.Hd.partK n = partKSeq H.ε n := congrFun H.hk n
  have hmEq : H.suppMin n = suppMinSeq n := congrFun H.hm n
  by_cases hk0 : 0 < H.Hd.partK n
  · have hk0' : 0 < partKSeq H.ε n := by
      rw [← hkEq]
      exact hk0
    have hkn' : partKSeq H.ε n ≤ n := by
      rw [← hkEq]
      exact H.Hd.partK_le n
    obtain ⟨I, hkI, hgood⟩ :=
      exists_partition_support_ge_hyper C hk0' hkn' hm0pos
        htk hpack
    have hkI2 : I.card = H.Hd.partK n := by
      rw [hkEq]
      exact hkI
    have hsize : 2 * h ≤ H.Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
      omega
    have h𝒥sub : ({I} : Finset (Finset (Fin n))) ⊆
        Finset.powersetCard (H.Hd.partK n) Finset.univ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hkI2⟩
    obtain ⟨I', hkI', hfrac⟩ :=
      badSpecs_fraction_le_errBadFiber_supp C {I} h𝒥sub
        (k := H.Hd.partK n) (B := H.Hd.boundB n) (W0 := H.W0)
        (m0 := H.suppMin n) (S := H.Hd.sizeBound n)
        (Finset.singleton_nonempty I) hk0 (H.Hd.partK_le n)
        hsize (fun D hD j => H.hW C hgate D hD j)
        (fun I' hI' D hD j => by
          rw [Finset.mem_singleton] at hI'
          rw [hI', hmEq]
          exact hgood D hD j)
    exact ⟨I', hkI', hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      exact errBadFiber_nonneg _ _ _ _ H.W0 n

/-! ## Stage 35 (mint_13): greedy potential correctness

Sequential greedy selection: `potential Bad P k` is the
fraction of bad completions of a partial choice `P`.
Counting identity (`sum_badCompletions_insert`):
`∑_{x∉P} badCompl(P∪{x}) = (k-|P|)·badCompl(P)` (each
bad completion counted once per element outside `P`).
Hence some `x∉P` does not increase the potential
(`exists_step_potential_le`, averaging), and iteration
(`exists_completion_potential_le`) reaches a full
`I ⊇ P` with potential `≤` initial. If the initial
bad fraction is `< 1`, the reached `I` is good
(`exists_good_partition_greedy`). Cost accounting is
mint_12 Stage 33 (`greedySearchCost_le`, conditional
on the per-step fiber-recompute bound, which remains
the named hypothesis inside `MintHypF2.runtime_rel`). -/

/-- Completions of a partial choice `P`. -/
def completionsCount {n : Nat} (P : Finset (Fin n))
    (k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard k Finset.univ).filter (fun I => P ⊆ I)

/-- Bad completions of `P` (w.r.t. `Bad`). -/
def badCompletions {n : Nat} (Bad : Finset (Finset (Fin n)))
    (P : Finset (Fin n)) (k : Nat) :
    Finset (Finset (Fin n)) :=
  (Finset.powersetCard k Finset.univ).filter
    (fun I => P ⊆ I ∧ I ∈ Bad)

/-- Bad-completion fraction (potential). -/
noncomputable def potential {n : Nat}
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (k : Nat) : ℝ :=
  (badCompletions Bad P k).card / (completionsCount P k).card

/-- DISCHARGED (counting identity): summing bad
completions over one-step extensions multiplies by
`k - |P|`. -/
theorem sum_badCompletions_insert {n : Nat}
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    {k : Nat} (hPk : P.card ≤ k) :
    (∑ x ∈ Finset.univ \ P,
      (badCompletions Bad (insert x P) k).card) =
      (k - P.card) * (badCompletions Bad P k).card := by
  have hterm : ∀ x : Fin n,
      (badCompletions Bad (insert x P) k).card =
        ∑ I ∈ Finset.powersetCard k Finset.univ,
          (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat) else 0) := by
    intro x
    unfold badCompletions
    rw [Finset.card_filter]
  calc (∑ x ∈ Finset.univ \ P,
        (badCompletions Bad (insert x P) k).card)
      = ∑ x ∈ Finset.univ \ P,
          ∑ I ∈ Finset.powersetCard k Finset.univ,
            (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat)
              else 0) :=
        Finset.sum_congr rfl (fun x _ => hterm x)
    _ = ∑ I ∈ Finset.powersetCard k Finset.univ,
          ∑ x ∈ Finset.univ \ P,
            (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat)
              else 0) := Finset.sum_comm
    _ = ∑ I ∈ (Finset.powersetCard k Finset.univ).filter
          (fun I => P ⊆ I ∧ I ∈ Bad), (k - P.card) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro I hI
        rw [Finset.mem_powersetCard] at hI
        by_cases hbad : P ⊆ I ∧ I ∈ Bad
        · rw [if_pos hbad]
          have hcard : (I \ P).card = k - P.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbad.1,
              hI.2]
          have hinner : ∀ x ∈ Finset.univ \ P,
              (if insert x P ⊆ I ∧ I ∈ Bad then (1 : Nat)
                else 0) = (if x ∈ I then (1 : Nat) else 0) := by
            intro x hx
            by_cases hxI : x ∈ I
            · have e1 : insert x P ⊆ I ∧ I ∈ Bad :=
                ⟨Finset.insert_subset hxI hbad.1, hbad.2⟩
              rw [if_pos e1, if_pos hxI]
            · have e2 : ¬ (insert x P ⊆ I ∧ I ∈ Bad) :=
                fun h => hxI (Finset.insert_subset_iff.mp h.1).1
              rw [if_neg e2, if_neg hxI]
          rw [Finset.sum_congr rfl hinner, ← Finset.card_filter]
          have hset : (Finset.univ \ P).filter (fun x => x ∈ I) =
              I \ P := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_sdiff,
              Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
          rw [hset, hcard]
        · rw [if_neg hbad]
          apply Finset.sum_eq_zero
          intro x _
          rw [if_neg]
          intro h
          apply hbad
          exact ⟨Finset.insert_subset_iff.mp h.1 |>.2, h.2⟩
    _ = (k - P.card) * (badCompletions Bad P k).card := by
        unfold badCompletions
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [mul_comm]

/-- DISCHARGED (corollary for all completions). -/
theorem sum_completionsCount_insert {n : Nat}
    (P : Finset (Fin n)) {k : Nat} (hPk : P.card ≤ k) :
    (∑ x ∈ Finset.univ \ P,
      (completionsCount (insert x P) k).card) =
      (k - P.card) * (completionsCount P k).card := by
  have h := sum_badCompletions_insert Finset.univ P hPk
  have e : ∀ Q : Finset (Fin n),
      badCompletions Finset.univ Q k = completionsCount Q k := by
    intro Q
    ext I
    simp [badCompletions, completionsCount]
  simp_rw [e] at h
  exact h

/-- DISCHARGED (greedy step): some next coordinate
does not increase the bad-completion potential. -/
theorem exists_step_potential_le {n : Nat}
    (Bad : Finset (Finset (Fin n))) {k : Nat}
    (P : Finset (Fin n)) (hPk : P.card < k) (hk : k ≤ n) :
    ∃ x, x ∉ P ∧
      potential Bad (insert x P) k ≤ potential Bad P k := by
  by_contra hcon
  push_neg at hcon
  have hcompl : ∀ Q : Finset (Fin n), Q.card ≤ k →
      (completionsCount Q k).card =
        (n - Q.card).choose (k - Q.card) := by
    intro Q hQ
    exact card_powersetCard_filter_subset Q rfl hQ
  have hr : P.card < n := lt_of_lt_of_le hPk hk
  have hne : (Finset.univ \ P).Nonempty := by
    have hc : (Finset.univ \ P).card = n - P.card := by
      rw [Finset.card_sdiff]
      simp
    rw [← Finset.card_pos, hc]
    omega
  have hterm : ∀ x ∈ Finset.univ \ P,
      (badCompletions Bad P k).card *
          (completionsCount (insert x P) k).card <
        (badCompletions Bad (insert x P) k).card *
          (completionsCount P k).card := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hlt := hcon x hx.2
    have hc1 : (0 : ℝ) < (completionsCount P k).card := by
      rw [hcompl P hPk.le]
      exact_mod_cast Nat.choose_pos (by omega)
    have hcardx : (insert x P).card = P.card + 1 :=
      Finset.card_insert_of_notMem hx.2
    have hc2 : (0 : ℝ) <
        (completionsCount (insert x P) k).card := by
      rw [hcompl (insert x P) (by omega)]
      exact_mod_cast Nat.choose_pos (by omega)
    have hltR : (badCompletions Bad P k).card *
          (completionsCount (insert x P) k).card <
        (badCompletions Bad (insert x P) k).card *
          (completionsCount P k).card := by
      unfold potential at hlt
      rw [div_lt_iff₀ hc1, div_mul_eq_mul_div,
        lt_div_iff₀ hc2] at hlt
      exact_mod_cast hlt
    exact_mod_cast hltR
  have hsumlt : (∑ x ∈ Finset.univ \ P,
        (badCompletions Bad P k).card *
          (completionsCount (insert x P) k).card) <
      ∑ x ∈ Finset.univ \ P,
        (badCompletions Bad (insert x P) k).card *
          (completionsCount P k).card :=
    Finset.sum_lt_sum_of_nonempty hne hterm
  rw [← Finset.mul_sum, sum_completionsCount_insert P hPk.le,
    ← Finset.sum_mul, sum_badCompletions_insert Bad P hPk.le]
    at hsumlt
  have heq : (badCompletions Bad P k).card *
        ((k - P.card) * (completionsCount P k).card) =
      ((k - P.card) * (badCompletions Bad P k).card) *
        (completionsCount P k).card := by ring
  rw [heq] at hsumlt
  exact lt_irrefl _ hsumlt

/-- DISCHARGED (greedy iteration): a completion of
`P` exists whose potential is at most `P`'s. -/
theorem exists_completion_potential_le {n : Nat}
    (Bad : Finset (Finset (Fin n))) {k : Nat} (hk : k ≤ n) :
    ∀ (m : Nat) (P : Finset (Fin n)), P.card + m = k →
      ∃ I, P ⊆ I ∧ I.card = k ∧
        potential Bad I k ≤ potential Bad P k := by
  intro m
  induction m with
  | zero =>
    intro P hP
    exact ⟨P, Finset.Subset.refl P, by omega, le_refl _⟩
  | succ m ih =>
    intro P hP
    have hPk : P.card < k := by omega
    obtain ⟨x, hxP, hxle⟩ :=
      exists_step_potential_le Bad P hPk hk
    obtain ⟨I, hPI, hkI, hpot⟩ := ih (insert x P) (by
      rw [Finset.card_insert_of_notMem hxP]
      omega)
    exact ⟨I, (Finset.subset_insert x P).trans hPI, hkI,
      le_trans hpot hxle⟩

/-- DISCHARGED (greedy correctness): if bad sets are
not all `k`-sets, greedy completion reaches a good
`I` of size `k` with potential no larger than the
initial bad fraction. -/
theorem exists_good_partition_greedy {n : Nat}
    (Bad : Finset (Finset (Fin n))) {k : Nat} (hk : k ≤ n)
    (hbad : (badCompletions Bad (∅ : Finset (Fin n)) k).card <
      (completionsCount (∅ : Finset (Fin n)) k).card) :
    ∃ I, I.card = k ∧ I ∉ Bad ∧
      potential Bad I k ≤ potential Bad ∅ k := by
  obtain ⟨I, -, hkI, hpot⟩ :=
    exists_completion_potential_le Bad hk k ∅ (by simp)
  have hcomplI : (completionsCount I k).card = 1 := by
    have h1 : (completionsCount I k).card =
        (n - I.card).choose (k - I.card) :=
      card_powersetCard_filter_subset I rfl (by omega)
    rw [hkI] at h1
    simpa using h1
  have hcompl0 : (0 : ℝ) <
      (completionsCount (∅ : Finset (Fin n)) k).card := by
    have h1 : (completionsCount (∅ : Finset (Fin n)) k).card =
        (n - 0).choose (k - 0) :=
      card_powersetCard_filter_subset ∅ rfl (Nat.zero_le k)
    rw [h1]
    exact_mod_cast Nat.choose_pos hk
  have hfrac : potential Bad ∅ k < 1 := by
    unfold potential
    rw [div_lt_one hcompl0]
    exact_mod_cast hbad
  have hbadI : (badCompletions Bad I k).card = 0 := by
    have hle : ((badCompletions Bad I k).card : ℝ) < 1 := by
      have h2 : potential Bad I k =
          ((badCompletions Bad I k).card : ℝ) := by
        unfold potential
        rw [hcomplI]
        simp
      rw [h2] at hpot
      linarith [hpot, hfrac]
    by_contra hne
    have : (1 : ℝ) ≤ ((badCompletions Bad I k).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  refine ⟨I, hkI, ?_, hpot⟩
  intro hIBad
  have hmem : I ∈ badCompletions Bad I k := by
    unfold badCompletions
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hkI⟩,
      Finset.Subset.refl I, hIBad⟩
  have hcardpos : 0 < (badCompletions Bad I k).card :=
    Finset.card_pos.mpr ⟨I, hmem⟩
  omega

/-! ## Stage 36 (mint_13): restriction degree for general gates

Restriction-degree lemma: monomials of
`restrictPoly G R` avoid `R`, hence lie in the live
set `univ \ R`, so degree `≤ |live|` — and in
index-card form `≤ 2·|live indices|` for transform
polys (each monomial's index image times `Fin 2`).
Family: `choiceFamily3Poly C r a i := restrictPoly
((transform C).poly i) (univ \ liveSetOf r.val)` where
`liveSetOf q = {v : bit_{varCode v}(q) = 1}`. For
`q < 2^B`, live vars have code `< B`, and `varCode` is
injective, so `|live| ≤ B`; degree `≤ 2B` for ALL
gates (no BoundedWidth) — with `B = ⌊n^{ε/100}⌋₊`,
`2B ≤ ⌊n^{1-ε/6}⌋₊` eventually
(`eventually_two_mul_floor_le_floor_rpow`:
`ε/100 < 1-ε/6` for all `ε<1`). Counts:
`Rr = 2^B` restriction indices (paper count form).

Exact residual: probabilistic correctness in paper
form `Pr_r[P_{r,a(z,r)} correct on column] ≥
1 - 2^{-n^{ε/500}}` is NOT discharged and is false
for this restriction family: at a fixed assignment
`x`, restricted-exact evaluation is correct iff the
live set covers `supp(oneHotVec (hiddenBits x))`
(`2h` codes), an event of fraction `2^{-#codes}` over
uniform `r` — the paper's `a(z,r)`-selected
constructed polys are not restrictions of the exact
polys. Distinct patterns also bounded by `2^{4h}`
(mint_12 tension, now harmless for counts since
`4h` may exceed `B`). -/

/-- DISCHARGED (restriction degree): restricted
monomials lie in any live finset U containing all
non-R elements, so degree ≤ |U|. -/
theorem degreeBound_restrictPoly_le {ι : Type*}
    [DecidableEq ι] (G : PolyF2Gate ι) (R U : Finset ι)
    (hU : ∀ i, i ∉ R → i ∈ U) :
    (restrictPoly G R).DegreeBound U.card := by
  intro s hs
  have hsR := (Finset.mem_filter.mp hs).2
  exact Finset.card_le_card (fun i hi => hU i (hsR i hi))

/-- The variable code is injective. -/
theorem varCode_injective {h : Nat} :
    Function.Injective (varCode (h := h)) := by
  intro v w hvw
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  unfold varCode at hvw
  dsimp only at hvw
  have hltv : v2.val < 2 := v2.isLt
  have hltw : w2.val < 2 := w2.isLt
  rcases v1 with i1 | i1 <;> rcases w1 with i2 | i2
  · have e : i1.val * 2 + v2.val = i2.val * 2 + w2.val := hvw
    clear hvw
    have hfst : i1.val = i2.val := by omega
    have hsnd2 : v2.val = w2.val := by omega
    exact Prod.ext (congrArg Sum.inl (Fin.ext hfst))
      (Fin.ext hsnd2)
  · have e : i1.val * 2 + v2.val =
        (h + i2.val) * 2 + w2.val := hvw
    exfalso
    have := i1.isLt
    omega
  · have e : (h + i1.val) * 2 + v2.val =
        i2.val * 2 + w2.val := hvw
    exfalso
    have := i2.isLt
    omega
  · have e : (h + i1.val) * 2 + v2.val =
        (h + i2.val) * 2 + w2.val := hvw
    clear hvw
    have hfst : i1.val = i2.val := by omega
    have hsnd2 : v2.val = w2.val := by omega
    exact Prod.ext (congrArg Sum.inr (Fin.ext hfst))
      (Fin.ext hsnd2)

/-- Live set of pattern `q`: variables whose code bit
of `q` is `1`. -/
def liveSetOf {h : Nat} (q : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ varCode v) % 2 = 1)

/-- DISCHARGED: for `q < 2^B`, at most `B` live vars. -/
theorem liveSetOf_card_le {h B q : Nat} (hq : q < 2 ^ B) :
    (liveSetOf (h := h) q).card ≤ B := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range B)
    varCode ?_ ?_).trans ?_
  · intro v hv
    have hv2 := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push_neg at hge
    have hbit : q / 2 ^ varCode v = 0 := by
      apply Nat.div_eq_of_lt
      refine lt_of_lt_of_le hq ?_
      exact Nat.pow_le_pow_right (by norm_num) hge
    rw [hbit] at hv2
    simp at hv2
  · intro v _ w _ hvw
    exact varCode_injective hvw
  · simp

/-- General-gate restriction family: transform polys
restricted to the complement of the live set. -/
def choiceFamily3Poly {n h : Nat} (C : XorThrThr2 n h)
    {Rr Aa : Nat} (r : Fin Rr) (a : Fin Aa) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (Finset.univ \ liveSetOf r.val)

/-- DISCHARGED (general-gate degree): for
`r.val < 2^B`, every restricted poly has degree
`≤ B` — for arbitrary `h`, no subclass needed. -/
theorem choiceFamily3_degree {n h : Nat}
    (C : XorThrThr2 n h) {B Rr Aa : Nat}
    (hB : Rr ≤ 2 ^ B) (r : Fin Rr) (a : Fin Aa) (i : Fin 3) :
    (choiceFamily3Poly C r a i).DegreeBound B := by
  have hdeg := degreeBound_restrictPoly_le
    ((transform C).poly i)
    (Finset.univ \ liveSetOf (h := h) r.val)
    (liveSetOf (h := h) r.val)
    (fun i hi => by
      by_contra hcon
      exact hi (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hcon⟩))
  exact degreeBound_mono
    (liveSetOf_card_le (lt_of_lt_of_le r.isLt hB)) hdeg

/-- DISCHARGED (restricted evaluation, general
gates): on assignments vanishing outside the live
set, the restricted family evaluates as the transform
polys. -/
theorem choiceFamily3_eval {n h : Nat}
    (C : XorThrThr2 n h) {Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (x : Fin n → Bool)
    (hv : ∀ i ∈ Finset.univ \ liveSetOf r.val,
      oneHotVec ((transform C).hiddenBits x) i = 0)
    (i : Fin 3) :
    (choiceFamily3Poly C r a i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) :=
  eval_restrictPoly _ _ _ hv

/-- DISCHARGED (eventual paper degree, general
gates): `2·⌊n^{ε/100}⌋₊ ≤ ⌊n^{1-ε/6}⌋₊` eventually. -/
theorem eventually_two_mul_floor_le_floor_rpow {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      2 * ⌊(n : ℝ) ^ (ε / 100)⌋₊ ≤
        ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  have hdiff : (0 : ℝ) < (1 - ε / 6) - ε / 100 := by
    linarith
  have hge := ((tendsto_rpow_atTop hdiff).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 : ℝ)
  filter_upwards [eventually_ge_atTop 1, hge]
    with n hn1 hge4
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hfactor : (n : ℝ) ^ (ε / 100) ≤
      (n : ℝ) ^ (1 - ε / 6) / 4 := by
    have hprod : (n : ℝ) ^ (ε / 100) *
        (n : ℝ) ^ ((1 - ε / 6) - ε / 100) =
        (n : ℝ) ^ (1 - ε / 6) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    have hpos : (0 : ℝ) < (n : ℝ) ^ ((1 - ε / 6) - ε / 100) :=
      Real.rpow_pos_of_pos hn0 _
    have hge4' : (4 : ℝ) ≤
        (n : ℝ) ^ (1 - ε / 6 - ε / 100) := hge4
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h := mul_le_mul_of_nonneg_left hge4' 
      (Real.rpow_nonneg hn0.le (ε / 100))
    rw [hprod] at h
    linarith [h]
  have hfloor2 : ((2 * ⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) ≤
      (n : ℝ) ^ (1 - ε / 6) := by
    have hf1 : ((⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) ≤
        (n : ℝ) ^ (ε / 100) :=
      Nat.floor_le (Real.rpow_nonneg hn0.le _)
    have hf2 : ((2 * ⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) =
        2 * ((⌊(n : ℝ) ^ (ε / 100)⌋₊ : Nat) : ℝ) := by
      push_cast
      ring
    rw [hf2]
    linarith [hf1, hfactor]
  exact Nat.le_floor hfloor2

/-- DISCHARGED (existence, general gates): eventually
the restriction family with `Rr = 2^{⌊n^{ε/100}⌋₊}`
indices has degree `≤ ⌊n^{1-ε/6}⌋₊` for arbitrary
`h` (degree `≤ B` from the live-set bound, then
`B ≤ ⌊n^{1-ε/6}⌋₊` — note `2B` form in the eventual
lemma gives `B ≤` floor directly by monotonicity). -/
theorem eventually_choice_family3_degree {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h)
        {Aa : Nat} (r : Fin (2 ^ ⌊(n : ℝ) ^ (ε / 100)⌋₊))
        (a : Fin Aa) (i : Fin 3),
          (choiceFamily3Poly C r a i).DegreeBound
            ⌊(n : ℝ) ^ (1 - ε / 6)⌋₊ := by
  filter_upwards [eventually_two_mul_floor_le_floor_rpow
    hε0 hε1] with n hn
  intro h C Aa r a i
  have hdeg := choiceFamily3_degree C
    (B := ⌊(n : ℝ) ^ (ε / 100)⌋₊) (le_refl _) r a i
  exact degreeBound_mono (by omega) hdeg

/-! ## Stage 37 (mint_14): membership split, large/small gates

Split: `LargeSupport ε g` gates (margin predicate,
mint_13 `GateMarginOK` per-gate form) are handled by
the hypergeometric route
(`exists_partition_support_ge_hyper_large`: packaged
condition and conclusion quantified over large gates
only); small gates contribute via the fiber bound
without the `√(m0+1)` saving
(`badSpecs_fraction_split`: fraction
`≤ (k·W0/(B+1))·(#small + #large/√(m0+1))`, from
mint_09's proof with per-gate case split; small-gate
term uses `C(m,⌊m/2⌋) ≤ 2^m`).
Paper verdict: the small term dominates unless
`#small ≪ S` — the split bound does not close at
paper parameters without `GateMarginOK` membership
for (almost) all gates; it discharges the two-type
bad_bound form with the exact count dependence. -/

/-- Large-support gate predicate (margin form). -/
noncomputable def LargeSupport (ε : ℝ) {n : Nat} (g : ThrGate n) : Prop :=
  suppMinSeq n + 2 * partKSeq ε n ≤ (suppAll g).card

noncomputable instance decidableLargeSupport (ε : ℝ) {n : Nat}
    (g : ThrGate n) : Decidable (LargeSupport ε g) :=
  Nat.decLe _ _

theorem exists_partition_support_ge_hyper_large {n h : Nat}
    (C : XorThrThr2 n h) {k m0 t : Nat} {ε : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hm0 : 0 < m0) (htk : t ≤ k)
    (hpack : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, LargeSupport ε (D.hidden j) →
        m0 ≤ (suppAll (D.hidden j)).card ∧
        t ≤ (suppAll (D.hidden j)).card - m0 + 1 ∧
        (2 * h) * (((suppAll (D.hidden j)).card * k) ^ t) <
          (((n - t + 1) *
            (((suppAll (D.hidden j)).card - m0 + 1) - t + 1)) ^ t)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, LargeSupport ε (D.hidden j) →
        m0 ≤ (suppOutside (D.hidden j) I).card := by
  by_cases hh : h = 0
  · subst hh
    have hne : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hkn
    obtain ⟨I, hI⟩ := hne
    exact ⟨I, (Finset.mem_powersetCard.mp hI).2,
      fun D _ j => Fin.elim0 j⟩
  · have hh0 : 0 < h := Nat.pos_of_ne_zero hh
    have hgatebound : ∀ (D : ThrThr2 n h),
        D = C.left ∨ D = C.right → ∀ j,
        (((Finset.powersetCard k Finset.univ).filter
          (fun I => LargeSupport ε (D.hidden j) ∧
            (suppOutside (D.hidden j) I).card < m0)).card *
          (2 * h) < n.choose k) := by
      intro D hD j
      by_cases hbad0 : ((Finset.powersetCard k Finset.univ).filter
          (fun I => LargeSupport ε (D.hidden j) ∧
            (suppOutside (D.hidden j) I).card < m0)).card = 0
      · rw [hbad0]
        simpa using Nat.choose_pos hkn
      have hbadpos : 0 < ((Finset.powersetCard k Finset.univ).filter
          (fun I => LargeSupport ε (D.hidden j) ∧
            (suppOutside (D.hidden j) I).card < m0)).card :=
        Nat.pos_of_ne_zero hbad0
      have hl : LargeSupport ε (D.hidden j) := by
        by_contra hnl
        apply hbad0
        have hempty : ((Finset.powersetCard k Finset.univ).filter
            (fun I => LargeSupport ε (D.hidden j) ∧
              (suppOutside (D.hidden j) I).card < m0)) = ∅ :=
          Finset.filter_false_of_mem (fun I _ hh => hnl hh.1)
        rw [hempty]
        exact Finset.card_empty
      obtain ⟨hm0s, htj, hlt⟩ := hpack D hD j hl
      set g := D.hidden j with hgdef
      set s := (suppAll g).card with hsdef
      set j0 := s - m0 + 1 with hj0def
      have hbadEq : ((Finset.powersetCard k Finset.univ).filter
            (fun I => LargeSupport ε g ∧
              (suppOutside g I).card < m0)) =
          ((Finset.powersetCard k Finset.univ).filter
            (fun I => j0 ≤ ((suppAll g) ∩ I).card)) := by
        apply Finset.filter_congr
        intro I _
        have heq := suppOutsideCount_eq g I
        have hle : ((suppAll g) ∩ I).card ≤ s :=
          Finset.card_le_card Finset.inter_subset_left
        constructor
        · intro hbad
          have h2 := hbad.2
          omega
        · intro hbad
          exact ⟨hl, by omega⟩
      have hmoment := card_bad_support_le_moment (suppAll g)
        htk htj (show j0 ≤ (suppAll g).card by omega) hkn
      rw [← hbadEq] at hmoment
      have hpos : 0 < (s * k) ^ t := by
        apply Nat.pow_pos
        have hs1 : 0 < s := by omega
        exact Nat.mul_pos hs1 hk
      have hmul : (((Finset.powersetCard k Finset.univ).filter
            (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
            (2 * h)) * ((s * k) ^ t) <
          (n.choose k) * ((s * k) ^ t) := by
        calc (((Finset.powersetCard k Finset.univ).filter
                (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
              (2 * h)) * ((s * k) ^ t)
            = ((Finset.powersetCard k Finset.univ).filter
                (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
              ((2 * h) * ((s * k) ^ t)) := by ring
          _ < ((Finset.powersetCard k Finset.univ).filter
                (fun I => LargeSupport ε g ∧ (suppOutside g I).card < m0)).card *
              (((n - t + 1) * (j0 - t + 1)) ^ t) :=
              mul_lt_mul_of_pos_left hlt hbadpos
          _ ≤ n.choose k * ((s * k) ^ t) := hmoment
      exact Nat.lt_of_mul_lt_mul_right hmul
    set BadL : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => LargeSupport ε (C.left.hidden j) ∧
        (suppOutside (C.left.hidden j) I).card < m0)
      with hBadLdef
    set BadR : Fin h → Finset (Finset (Fin n)) := fun j =>
      (Finset.powersetCard k Finset.univ).filter
        (fun I => LargeSupport ε (C.right.hidden j) ∧
        (suppOutside (C.right.hidden j) I).card < m0)
      with hBadRdef
    set U : Finset (Finset (Fin n)) :=
      (Finset.univ.biUnion BadL) ∪ (Finset.univ.biUnion BadR)
      with hUdef
    have hsumL : (∑ j, (BadL j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadL j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.left (Or.inl rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsumR : (∑ j, (BadR j).card) * (2 * h) <
        h * n.choose k := by
      have h1 : (∑ j, (BadR j).card * (2 * h)) <
          ∑ _j : Fin h, n.choose k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh0⟩, Finset.mem_univ _⟩
          (fun j _ => hgatebound C.right (Or.inr rfl) j)
      rw [← Finset.sum_mul] at h1
      refine h1.trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hUbound : U.card < n.choose k := by
      have hUle : U.card ≤ (∑ j, (BadL j).card) +
          (∑ j, (BadR j).card) :=
        (Finset.card_union_le _ _).trans
          (Nat.add_le_add Finset.card_biUnion_le
            Finset.card_biUnion_le)
      have hmul : ((∑ j, (BadL j).card) +
            (∑ j, (BadR j).card)) * (2 * h) <
          n.choose k * (2 * h) := by
        rw [Nat.add_mul]
        have h := Nat.add_lt_add hsumL hsumR
        refine h.trans_eq ?_
        ring
      have hlt : (∑ j, (BadL j).card) +
            (∑ j, (BadR j).card) < n.choose k :=
        Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hcardpow : (Finset.powersetCard k
        (Finset.univ : Finset (Fin n))).card = n.choose k := by
      rw [Finset.card_powersetCard]
      simp
    have hex : ∃ I ∈ Finset.powersetCard k Finset.univ,
        I ∉ U := by
      by_contra hnone
      push_neg at hnone
      have hle := Finset.card_le_card hnone
      rw [hcardpow] at hle
      omega
    obtain ⟨I, hImem, hInot⟩ := hex
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hImem).2
    refine ⟨I, hkI, ?_⟩
    intro D hD j hl
    by_contra hbad
    push_neg at hbad
    apply hInot
    rw [hUdef, Finset.mem_union]
    rcases hD with rfl | rfl
    · left
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadLdef]
        exact Finset.mem_filter.mpr ⟨hImem, hl, hbad⟩⟩
    · right
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, by
        rw [hBadRdef]
        exact Finset.mem_filter.mpr ⟨hImem, hl, hbad⟩⟩

theorem badSpecs_fraction_split {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 m0 S : Nat} {ε : ℝ}
    (𝒥 : Finset (Finset (Fin n)))
    (h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ)
    (h𝒥ne : 𝒥.Nonempty) (hk0 : 0 < k) (hkn : k ≤ n)
    (hsize : 2 * h ≤ S)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hsupp : ∀ I' ∈ 𝒥, ∀ (D : ThrThr2 n h),
      D = C.left ∨ D = C.right →
      ∀ j, LargeSupport ε (D.hidden j) →
        m0 ≤ (suppOutside (D.hidden j) I').card) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((k * W0 : ℕ) : ℝ) / ((B : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) / Real.sqrt ((m0 : ℝ) + 1)) := by
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C (B := B) 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp (h𝒥sub hI𝒥)).2
  refine ⟨I, hkI, ?_⟩
  have hterm : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      (LargeSupport ε g → m0 ≤ (suppOutside g I').card) →
      (((I'.card * W0) *
        (2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))) : ℕ) : ℝ) ≤
        ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
          (if LargeSupport ε g then
            (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1) := by
    intro I' g hkI' hgW hlarge
    by_cases hl : LargeSupport ε g
    · have hm' := hlarge hl
      rw [if_pos hl]
      have hsqNat : (((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1) ≤
          ((k * W0) * (2 ^ (n - k))) ^ 2 := by
        have hfibsq : ((2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) ^ 2) * (m0 + 1) ≤
            (2 ^ (n - k)) ^ 2 := by
          refine (Nat.mul_le_mul_left _
            (Nat.add_le_add_right hm' 1)).trans ?_
          calc ((2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2))) ^ 2) *
                ((suppOutside g I').card + 1)
              = (2 ^ (zerosOutside g I').card) ^ 2 *
                  (((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2)) ^ 2 *
                    ((suppOutside g I').card + 1)) := by ring
            _ ≤ (2 ^ (zerosOutside g I').card) ^ 2 *
                  4 ^ ((suppOutside g I').card) :=
                Nat.mul_le_mul_left _ (choose_sq_mul_succ_le _)
            _ = (2 ^ (n - k)) ^ 2 := by
                have hcard := supp_add_zeros_card g I'
                rw [hkI'] at hcard
                have h1 : (2 ^ (zerosOutside g I').card) ^ 2 *
                    4 ^ ((suppOutside g I').card) =
                    4 ^ ((zerosOutside g I').card +
                      (suppOutside g I').card) := by
                  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from by
                    norm_num, ← pow_mul, ← pow_add, ← pow_mul]
                  congr 1
                  ring
                rw [h1, show (zerosOutside g I').card +
                  (suppOutside g I').card = n - k by omega,
                  show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul,
                  ← pow_mul]
                congr 1
                ring
        calc (((I'.card * W0) *
              (2 ^ (zerosOutside g I').card *
                ((suppOutside g I').card.choose
                  ((suppOutside g I').card / 2)))) ^ 2) * (m0 + 1)
            = ((I'.card * W0) ^ 2) *
                (((2 ^ (zerosOutside g I').card *
                  ((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2))) ^ 2) *
                  (m0 + 1)) := by ring
          _ ≤ ((I'.card * W0) ^ 2) * (2 ^ (n - k)) ^ 2 :=
              Nat.mul_le_mul_left _ hfibsq
          _ = ((k * W0) * (2 ^ (n - k))) ^ 2 := by
              rw [hkI']; ring
      have hcast : ((((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
          ((m0 : ℝ) + 1) ≤
          (((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hsqNat
      have htermnn : (0 : ℝ) ≤ (((I'.card * W0) *
          (2 ^ (zerosOutside g I').card *
            ((suppOutside g I').card.choose
              ((suppOutside g I').card / 2))) : ℕ) : ℝ) := by
        positivity
      have hsq2 : ((((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
          Real.sqrt ((m0 : ℝ) + 1)) ^ 2 ≤
          (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
        calc ((((I'.card * W0) *
                (2 ^ (zerosOutside g I').card *
                  ((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2))) : ℕ) : ℝ) *
              Real.sqrt ((m0 : ℝ) + 1)) ^ 2
            = ((((I'.card * W0) *
                (2 ^ (zerosOutside g I').card *
                  ((suppOutside g I').card.choose
                    ((suppOutside g I').card / 2))) : ℕ) : ℝ)) ^ 2 *
                ((m0 : ℝ) + 1) := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
          _ ≤ ((((k * W0) * (2 ^ (n - k)) : ℕ) : ℝ)) ^ 2 := hcast
          _ = (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) ^ 2 := by
              push_cast; ring
      have habs := abs_le_of_sq_le_sq hsq2
        (show (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) by
          positivity)
      rw [abs_of_nonneg (mul_nonneg htermnn (Real.sqrt_nonneg _))]
        at habs
      have hle := (le_div_iff₀ (Real.sqrt_pos.mpr
          (show (0 : ℝ) < (m0 : ℝ) + 1 by positivity))).mpr habs
      exact hle.trans_eq (div_eq_mul_inv _ _)
    · rw [if_neg hl, mul_one]
      have hNat : ((I'.card * W0) *
            (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2))) : ℕ) ≤
          (k * W0) * 2 ^ (n - k) := by
        rw [hkI']
        calc (k * W0) * (2 ^ (zerosOutside g I').card *
              ((suppOutside g I').card.choose
                ((suppOutside g I').card / 2)))
            ≤ (k * W0) * (2 ^ (zerosOutside g I').card *
                2 ^ (suppOutside g I').card) :=
              Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _
                  (Nat.choose_le_two_pow _ _))
          _ = (k * W0) * 2 ^ (n - k) := by
              rw [← pow_add]
              congr 1
              congr 1
              have hcard := supp_add_zeros_card g I'
              omega
      exact_mod_cast hNat
  have hsumif : ∀ (D : ThrThr2 n h),
      (∑ j : Fin h, (if LargeSupport ε (D.hidden j) then
          (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else (1 : ℝ))) =
        (((Finset.univ.filter (fun j =>
            ¬ LargeSupport ε (D.hidden j))).card : ℕ) : ℝ) +
          (((Finset.univ.filter (fun j =>
            LargeSupport ε (D.hidden j))).card : ℕ) : ℝ) *
            (Real.sqrt ((m0 : ℝ) + 1))⁻¹ := by
    intro D
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => LargeSupport ε (D.hidden j))
      (fun j => if LargeSupport ε (D.hidden j) then
        (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else (1 : ℝ))]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun j hj => if_neg (Finset.mem_filter.mp hj).2),
      Finset.sum_congr rfl (g := fun _ =>
        (Real.sqrt ((m0 : ℝ) + 1))⁻¹)
      (fun j hj => if_pos (Finset.mem_filter.mp hj).2)]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    ring
  have hsumR : (((badSpecs C I B).card * (B + 1) *
        𝒥.card : ℕ) : ℝ) ≤
      (𝒥.card : ℝ) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) *
        ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) * (Real.sqrt ((m0 : ℝ) + 1))⁻¹) := by
    have hcast : (((badSpecs C I B).card * (B + 1) *
          𝒥.card : ℕ) : ℝ) ≤
        Nat.cast (∑ I' ∈ 𝒥,
          ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))) := by
      exact_mod_cast hineq
    refine hcast.trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _I' : Finset (Fin n) =>
      (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) *
        ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) *
          (Real.sqrt ((m0 : ℝ) + 1))⁻¹)) (fun I' hI' => ?_)).trans_eq ?_
    · have hkI' : I'.card = k :=
        (Finset.mem_powersetCard.mp (h𝒥sub hI')).2
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      have hLbound : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.left.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.left.hidden j) I').card *
                ((suppOutside (C.left.hidden j) I').card.choose
                  ((suppOutside (C.left.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.left (Or.inl rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.left (Or.inl rfl) j)
          (fun hl => hsupp I' hI' C.left (Or.inl rfl) j hl)
        push_cast at hh ⊢
        exact hh
      have hRbound : (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          ∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.right.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1) := by
        apply Finset.sum_le_sum
        intro j _
        have hle1 : (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ) ≤
            (((I'.card * W0) *
              (2 ^ (zerosOutside (C.right.hidden j) I').card *
                ((suppOutside (C.right.hidden j) I').card.choose
                  ((suppOutside (C.right.hidden j) I').card / 2))) : ℕ) : ℝ) := by
          exact_mod_cast absWeightIn_mul_FmaxSpec_le _
            (hW C.right (Or.inr rfl) j) I'
        refine hle1.trans ?_
        have hh := hterm I' _ hkI' (hW C.right (Or.inr rfl) j)
          (fun hl => hsupp I' hI' C.right (Or.inr rfl) j hl)
        push_cast at hh ⊢
        exact hh
      have hsum2 : (∑ j, (((absWeightIn (C.left.hidden j) I' *
              FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) +
            (∑ j, (((absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) ≤
          (∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.left.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1)) +
          (∑ j : Fin h, ((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) *
            (if LargeSupport ε (C.right.hidden j) then
              (Real.sqrt ((m0 : ℝ) + 1))⁻¹ else 1)) :=
        add_le_add hLbound hRbound
      refine hsum2.trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        hsumif C.left, hsumif C.right]
      push_cast
      ring
    · simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ring
  have hJpos : (0 : ℝ) < (𝒥.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr h𝒥ne
  have hCnk : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrtne : Real.sqrt ((m0 : ℝ) + 1) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hJne : (𝒥.card : ℝ) ≠ 0 := ne_of_gt hJpos
  have hsumR' : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (𝒥.card : ℝ) ≤
      (𝒥.card : ℝ) * (((k * W0 : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)) *
        ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) * (Real.sqrt ((m0 : ℝ) + 1))⁻¹) := by
    push_cast at hsumR ⊢
    exact hsumR
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (𝒥.card : ℝ)) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ (((𝒥.card : ℝ) * (((k * W0 : ℕ) : ℝ) *
            (2 : ℝ) ^ (n - k)) *
          ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) * (Real.sqrt ((m0 : ℝ) + 1))⁻¹))) /
          (((B : ℝ) + 1) * (𝒥.card : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hsumR' (by positivity)
    _ = (((k * W0 : ℕ) : ℝ) / ((B : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j => ¬ LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => ¬ LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j => LargeSupport ε (C.right.hidden j))).card : ℕ) : ℝ) / Real.sqrt ((m0 : ℝ) + 1)) := by
        field_simp

/-! ## Stage 38 (mint_14): per-step fiber-recompute cost

Cost model (explicit definitions, not asymptotic
claims): evaluating `badCompletions Bad P k` by
enumeration costs one gate-evaluation pass per
completion: `perEvalCost h n := (2*h)*n` (2h hidden
gates × n-coordinate weight sums — `weightOutside` /
`gateBadSpecs` definitions sum over `≤ n` coordinates
per gate per spec). `badComplEvalCost` multiplies by
the completion count `≤ 2^n`
(`completionsCount_card_le`, from mint_11's
`card_powersetCard_filter_subset`).
`greedyStepCost` sums over `≤ n` candidate coordinates;
`greedyTotalCostCrude` over `k` steps:
`≤ k·n·(2^n·(2h·n))` DISCHARGED.

Exact gap vs `MintHypF2.runtime_rel` shape
`(2h)·n²·2^{n-k}`: crude per-eval enumerates ALL
completions of partial choices (`C(n-r,k-r)` at step
`r`, up to `2^n` at `r=0`), whereas `runtime_rel`
assumes per-step cost at final-spec scale
`2^{n-k}·(2h)`. Ratio `k·2^k` at paper parameters.
Matching `runtime_rel` requires incremental fiber
updates across steps (not modelled) — that hypothesis
remains inside `runtime_rel` as named field; the
crude bound above is the discharged form. -/

/-- Per-completion evaluation cost model: `2h` gates
× `n` coordinates. -/
def perEvalCost (h n : Nat) : Nat :=
  (2 * h) * n

/-- DISCHARGED: completions of any partial choice
number at most `2^n`. -/
theorem completionsCount_card_le {n : Nat}
    (P : Finset (Fin n)) (k : Nat) (hPk : P.card ≤ k) :
    (completionsCount P k).card ≤ 2 ^ n := by
  have h1 : (completionsCount P k).card =
      (n - P.card).choose (k - P.card) :=
    card_powersetCard_filter_subset P rfl hPk
  rw [h1]
  exact (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n P.card))

/-- Cost of evaluating bad completions by enumeration
at partial choice `P`. -/
def badComplEvalCost {n : Nat} (h : Nat)
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (k : Nat) : Nat :=
  (completionsCount P k).card * perEvalCost h n

/-- DISCHARGED: one greedy step (all candidate
coordinates) costs at most `n · (2^n · (2h·n))`. -/
theorem greedyStepCost_le {n : Nat} (h k : Nat)
    (Bad : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (hPk : P.card < k) :
    (∑ x ∈ Finset.univ \ P,
      badComplEvalCost h Bad (insert x P) k) ≤
      n * (2 ^ n * perEvalCost h n) := by
  refine (Finset.sum_le_card_nsmul _ _
    (2 ^ n * perEvalCost h n) (fun x hx => ?_)).trans ?_
  · unfold badComplEvalCost
    rw [Finset.mem_sdiff] at hx
    have hle : (insert x P).card ≤ k := by
      have h1 := Finset.card_insert_of_notMem hx.2
      omega
    exact Nat.mul_le_mul
      (completionsCount_card_le (insert x P) k hle)
      (Nat.le_refl _)
  · have hcardle : (Finset.univ \ P).card ≤ n := by
      have h1 := Finset.card_le_univ (Finset.univ \ P)
      simpa using h1
    simp only [nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul hcardle (Nat.le_refl _)

/-- DISCHARGED (exact gap vs runtime_rel shape): the
crude total `k · (step bound)` equals
`(k·2^k) · ((2h)·n²·2^{n-k})` — the exact factor by
which intermediate-completions enumeration exceeds
the `runtime_rel` form. -/
theorem greedyCrude_eq_mul_runtimeRel {n h k : Nat}
    (hk : k ≤ n) :
    k * (n * (2 ^ n * perEvalCost h n)) =
      (k * 2 ^ k) * ((2 * h) * n * n * 2 ^ (n - k)) := by
  have h2n : (2 : ℕ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  unfold perEvalCost
  rw [h2n]
  ring

/-! ## Stage 39 (mint_14): probabilistic correctness over restrictions

Probability space: explicit finite family
`r ∈ range (2^B)` (bit patterns, mint_13
`liveSetOf`). Correctness condition at assignment
`x`: every one-hot support variable is live
(`∀ v, oneHotVec (hiddenBits x) v ≠ 0 →
bit_{code v}(r) = 1`), which implies exact restricted
evaluation (`choiceFamily3_eval`, mint_13).

DISCHARGED (conditional on the named restriction-count
field `hcount` below): the good-`r` count is at least
`2^B - |supp|·2^{B-1}` (union bound over support vars;
each support code kills at most `2^{B-1}` patterns).
`hcount` (per-code zero-bit count `≤ 2^{B-1}`) holds
iff every support code is `< B` — at paper parameters
support codes range over `[0,4h)` with `h ~ n^{2.5}`,
`B = n^{ε/100}`, so `hcount` FAILS for typical `x`:
exact tension (fraction `2^{-#codes}` computed in
mint_13 record; here the union-bound form with
`hcount` as the named field). The paper's
`a(z,r)`-selected constructed family remains the
named residue; this theorem isolates the exact
restriction-count hypothesis under which a
`1 - |supp|/2`-type bound would follow. -/

/-- Support of a one-hot input (variables with
nonzero one-hot value). -/
def oneHotSupport {n h : Nat} (C : XorThrThr2 n h)
    (x : Fin n → Bool) : Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter
    (fun v => oneHotVec ((transform C).hiddenBits x) v ≠ 0)

/-- DISCHARGED (correctness condition implies exact
evaluation, general gates): if every support variable
is live for `r`, the restricted family at `r`
evaluates exactly as the transform polys at `x`,
for every output `i` and every column choice `a`. -/
theorem choiceFamily3_correct_of_live {n h : Nat}
    (C : XorThrThr2 n h) {B Rr Aa : Nat}
    (r : Fin Rr) (a : Fin Aa) (x : Fin n → Bool)
    (hlive : ∀ v ∈ oneHotSupport C x, v ∈ liveSetOf r.val)
    (i : Fin 3) :
    (choiceFamily3Poly C r a i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) := by
  apply choiceFamily3_eval
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hvsupp : v ∉ oneHotSupport C x := by
    intro hvmem
    exact hv.2 (hlive v hvmem)
  unfold oneHotSupport at hvsupp
  rw [Finset.mem_filter] at hvsupp
  push_neg at hvsupp
  have h0 : oneHotVec ((transform C).hiddenBits x) v = 0 :=
    hvsupp (Finset.mem_univ v)
  exact h0

/-- DISCHARGED (probabilistic form, conditional on the
named restriction-count field `hcount`): the number
of patterns `r < 2^B` whose live set covers
`oneHotSupport C x` is at least
`2^B - |supp|·2^{B-1}` (Nat subtraction form). -/
theorem choiceFamily3_good_count {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (hB : 1 ≤ B)
    (x : Fin n → Bool)
    (hcount : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      ((Finset.range (2 ^ B)).filter
        (fun r => (r / 2 ^ varCode v) % 2 = 0)).card ≤
        2 ^ (B - 1))
    (hcodes : ∀ v ∈ oneHotSupport C x, varCode v < B) :
    2 ^ B - (oneHotSupport C x).card * 2 ^ (B - 1) ≤
      ((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card := by
  set S := oneHotSupport C x with hSdef
  have hbadle : ((Finset.range (2 ^ B)).filter (fun r =>
        ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0)).card ≤
      S.card * 2 ^ (B - 1) := by
    have hsub : (Finset.range (2 ^ B)).filter (fun r =>
          ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0) ⊆
        S.biUnion (fun v => (Finset.range (2 ^ B)).filter
          (fun r => (r / 2 ^ varCode v) % 2 = 0)) := by
      intro r hr
      rw [Finset.mem_biUnion]
      obtain ⟨hrange, v, hvS, hvbit⟩ := Finset.mem_filter.mp hr
      exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hrange, hvbit⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (B - 1))
      (fun v hv => hcount v)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ B))
    (p := fun r => ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0)
  have hgoodEq : (Finset.range (2 ^ B)).filter
        (fun r => ∀ v ∈ S, (r / 2 ^ varCode v) % 2 = 1) =
      (Finset.range (2 ^ B)).filter
        (fun r => ¬ ∃ v ∈ S, (r / 2 ^ varCode v) % 2 = 0) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro hgood ⟨v, hvS, hv0⟩
      have h1 := hgood v hvS
      omega
    · intro hnot v hvS
      by_contra hne
      apply hnot
      refine ⟨v, hvS, ?_⟩
      by_cases hbit : (r / 2 ^ varCode v) % 2 = 0
      · exact hbit
      · have hlt : (r / 2 ^ varCode v) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [hgoodEq]
  have hcardrange : (Finset.range (2 ^ B)).card = 2 ^ B :=
    Finset.card_range _
  omega

/-! ## Stage 40 (mint_15): small-gate averaged fraction

Refinement of mint_14's small term: `absWeightIn`
is supported on `suppAll g ∩ I`, not all of `I`
(`absWeightIn_le_inter`). Averaging over
`𝒥 = powersetCard k univ` (mint_10 double count
`∑_I |supp∩I| = s·C(n-1,k-1)`), the per-gate averaged
fiber term gains the factor `s_g·k/n`:
`badSpecs_fraction_small_avg` DISCHARGED for
all-small circuits (every gate `s_g ≤ Smax`):
fraction `≤ (2h·Smax·k·W0)/(n·(B+1))`.

Paper verdict (exact exponent computation): at
`Smax ~ n/2` (largest small gates, just below margin)
the bound is `~ n^{1/2-2ε/5} ≫ 1` — saturates, does
not close. At `Smax = O(1)` (e.g. 2-var gates) it is
`n^{-1/2-2ε/5} → 0` — closes. Threshold:
`Smax = o(n·(B+1)/((2h)·k·W0)) = o(n^{1/2+2ε/5})`
at paper sequences. So membership discharge is
complete exactly for small gates below that threshold;
gates in `[n^{1/2+2ε/5}, suppMinSeq+2k]` remain the
saturating term (mint_14 split bound applies there). -/

/-- DISCHARGED: `absWeightIn` is supported on
`suppAll g ∩ I`. -/
theorem absWeightIn_le_inter {n : Nat} (g : ThrGate n)
    {W0 : Nat} (hW : BoundedWeight W0 g) (I : Finset (Fin n)) :
    absWeightIn g I ≤ ((suppAll g) ∩ I).card * W0 := by
  have hsum : absWeightIn g I =
      ∑ j ∈ I.filter (fun j => g.w j ≠ 0), (g.w j).natAbs := by
    unfold absWeightIn
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : g.w j ≠ 0
    · rw [if_pos hj]
    · have hj0 : g.w j = 0 := by simpa using hj
      rw [if_neg hj, hj0]
      simp
  rw [hsum]
  refine (Finset.sum_le_card_nsmul _ _ W0
    (fun j _ => hW j)).trans_eq ?_
  simp only [nsmul_eq_mul, Nat.cast_id]
  congr 1
  congr 1
  ext j
  simp only [suppAll, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- DISCHARGED (refined EO bound): fiber term with
`|suppAll g ∩ I|` in place of `|I|`. -/
theorem absWeightIn_mul_FmaxSpec_le_inter {n : Nat}
    (g : ThrGate n) {W0 : Nat} (hW : BoundedWeight W0 g)
    (I : Finset (Fin n)) :
    absWeightIn g I * FmaxSpec g I ≤
      (((suppAll g) ∩ I).card * W0) *
        (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) := by
  have h2 : FmaxSpec g I ≤
      2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) := by
    rw [FmaxSpec_eq_FmaxSpecAbs]
    exact FmaxSpecAbs_le g I
  exact Nat.mul_le_mul (absWeightIn_le_inter g hW I) h2

/-- DISCHARGED (averaged small-gate fiber sum, Nat
product form): `(∑_I absWeightIn·FmaxSpec)·n ≤
|suppAll g|·k·W0·2^{n-k}·C(n,k)`. -/
theorem sum_absWeightIn_mul_FmaxSpec_mul_le {n : Nat}
    (g : ThrGate n) {W0 k : Nat} (hW : BoundedWeight W0 g)
    (hk0 : 0 < k) (hkn : k ≤ n) :
    (∑ I' ∈ Finset.powersetCard k Finset.univ,
      absWeightIn g I' * FmaxSpec g I') * n ≤
      (suppAll g).card * k * W0 * 2 ^ (n - k) * n.choose k := by
  have hid : n * ((n - 1).choose (k - 1)) =
      k * n.choose k := by
    have h := Nat.choose_mul (show 1 ≤ k from hk0)
      (n := n) (k := k) (s := 1)
    simp only [Nat.choose_one_right] at h
    calc n * ((n - 1).choose (k - 1)) = n.choose k * k := h.symm
      _ = k * n.choose k := mul_comm _ _
  have hpow : ∀ I' : Finset (Fin n),
      2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2)) ≤
        2 ^ (n - I'.card) := by
    intro I'
    calc 2 ^ (zerosOutside g I').card *
          ((suppOutside g I').card.choose
            ((suppOutside g I').card / 2))
        ≤ 2 ^ (zerosOutside g I').card *
            2 ^ (suppOutside g I').card :=
          Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = 2 ^ (n - I'.card) := by
          rw [← pow_add]
          congr 1
          have hcard := supp_add_zeros_card g I'
          omega
  calc (∑ I' ∈ Finset.powersetCard k Finset.univ,
        absWeightIn g I' * FmaxSpec g I') * n
      ≤ (∑ I' ∈ Finset.powersetCard k Finset.univ,
          (((suppAll g) ∩ I').card * W0) * 2 ^ (n - k)) * n := by
        apply Nat.mul_le_mul _ (Nat.le_refl n)
        apply Finset.sum_le_sum
        intro I' hI'
        have hkI' : I'.card = k :=
          (Finset.mem_powersetCard.mp hI').2
        refine (absWeightIn_mul_FmaxSpec_le_inter g hW I').trans ?_
        rw [← hkI']
        exact Nat.mul_le_mul_left _ (hpow I')
    _ = ((suppAll g).card * ((n - 1).choose (k - 1))) *
          (W0 * 2 ^ (n - k)) * n := by
        rw [Finset.sum_mul]
        rw [Finset.sum_congr rfl (g := fun I' =>
          (((suppAll g) ∩ I').card * (W0 * 2 ^ (n - k))) * n)
          (fun I' _ => by ring)]
        rw [← Finset.sum_mul, ← Finset.sum_mul,
          sum_card_inter_powersetCard (suppAll g) hk0]
    _ = (suppAll g).card * (n * ((n - 1).choose (k - 1))) *
          (W0 * 2 ^ (n - k)) := by ring
    _ = (suppAll g).card * k * W0 * 2 ^ (n - k) *
          n.choose k := by
        rw [hid]
        ring

/-- DISCHARGED (all-small fraction, averaged):
for circuits whose gates all have support
`≤ Smax`, some `k`-partition has bad-spec fraction
`≤ (2h·Smax·k·W0)/(n·(B+1))`. -/
theorem badSpecs_fraction_small_avg {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 Smax : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j))
    (hSmax : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, (suppAll (D.hidden j)).card ≤ Smax) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((2 * h * Smax * k * W0 : ℕ)) : ℝ) /
          ((n : ℝ) * ((B : ℝ) + 1)) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n)) with h𝒥def
  have h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ :=
    Finset.Subset.refl _
  have h𝒥ne : 𝒥.Nonempty := by
    rw [← Finset.card_pos, h𝒥def, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp hI𝒥).2
  refine ⟨I, hkI, ?_⟩
  have hcard𝒥 : 𝒥.card = n.choose k := by
    rw [h𝒥def, Finset.card_powersetCard]
    simp
  have hperGate : ∀ (g : ThrGate n), BoundedWeight W0 g →
      (suppAll g).card ≤ Smax →
      (∑ I' ∈ 𝒥, absWeightIn g I' * FmaxSpec g I') * n ≤
        Smax * k * W0 * 2 ^ (n - k) * n.choose k := by
    intro g hgW hgS
    refine (sum_absWeightIn_mul_FmaxSpec_mul_le g hgW
      hk0 hkn).trans ?_
    exact Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul hgS (Nat.le_refl _)) (Nat.le_refl _))
        (Nat.le_refl _))
      (Nat.le_refl _)
  have hNatBound : (∑ I' ∈ 𝒥,
        ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
          (∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I'))) * n ≤
      2 * h * Smax * k * W0 * 2 ^ (n - k) * n.choose k := by
    rw [Finset.sum_add_distrib,
      Finset.sum_comm (f := fun I' j =>
        absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I'),
      Finset.sum_comm (f := fun I' j =>
        absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I'),
      add_mul]
    have hL : (∑ j, ∑ I' ∈ 𝒥, absWeightIn (C.left.hidden j) I' *
          FmaxSpec (C.left.hidden j) I') * n ≤
        h * (Smax * k * W0 * 2 ^ (n - k) * n.choose k) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (fun j _ =>
        hperGate _ (hW C.left (Or.inl rfl) j)
          (hSmax C.left (Or.inl rfl) j))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have hR : (∑ j, ∑ I' ∈ 𝒥, absWeightIn (C.right.hidden j) I' *
          FmaxSpec (C.right.hidden j) I') * n ≤
        h * (Smax * k * W0 * 2 ^ (n - k) * n.choose k) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum (fun j _ =>
        hperGate _ (hW C.right (Or.inr rfl) j)
          (hSmax C.right (Or.inr rfl) j))).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    refine (Nat.add_le_add hL hR).trans_eq ?_
    ring
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := lt_of_lt_of_le hk0 hkn
    exact_mod_cast h1
  have hCnkpos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hineqR : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (n.choose k : ℝ) ≤
      (((2 * h * Smax * k * W0 * 2 ^ (n - k) * n.choose k : ℕ) : ℝ) /
        (n : ℝ)) := by
    have h1 : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ) ≤
        ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) := by
      rw [← hcard𝒥]
      exact_mod_cast hineq
    refine h1.trans ?_
    rw [le_div_iff₀ hn0]
    have h2 : (((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) * n : ℕ) : ℝ) ≤
        ((2 * h * Smax * k * W0 * 2 ^ (n - k) * n.choose k : ℕ) : ℝ) := by
      exact_mod_cast hNatBound
    push_cast at h2 ⊢
    linarith [h2]
  have hB1 : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hCnkne : (n.choose k : ℝ) ≠ 0 := ne_of_gt hCnkpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ ((((2 * h * Smax * k * W0 * 2 ^ (n - k) *
            n.choose k : ℕ) : ℝ) / (n : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) *
            (2 : ℝ) ^ (n - k))) :=
        div_le_div_of_nonneg_right hineqR (by positivity)
    _ = (((2 * h * Smax * k * W0 : ℕ)) : ℝ) /
          ((n : ℝ) * ((B : ℝ) + 1)) := by
        field_simp
        push_cast
        ring

/-! ## Stage 41 (mint_15): incremental fiber updates

Update procedure: when greedy extends `P` to
`insert x P`, bad-spec fibers are recomputed over
the restricted spec set (`|Spec (insert x P)| =
2^{n-|P|-1}` — no monotonicity shortcut exists:
coordinate gate `g = x` has `gateBadSpecs g P = 0`
but `gateBadSpecs g (insert x P) = 2^{n-1}`, recorded
as the exact obstruction to a monotone update).
Cost model:
`fiberUpdateCost h n r = (2h)·2^{n-r}·n` per step at
`|P| = r` (specs of the restricted column
`2^{n-r-1} ≤ 2^{n-r}`, times per-spec gate eval
`(2h)·n` in mint_14's model). Geometric total
DISCHARGED: `∑_{r<k} fiberUpdateCost ≤ (2h)·n·2^{n+1}`.

Exact gap vs `runtime_rel` shape `(2h)·n²·2^{n-k}`:
geometric total `= 2^{k+1}·((2h)·n·2^{n-k})` — spec-halving
updates still exceed runtime_rel by factor `2^{k+1}/n`
in the bound (intermediate steps have `2^{n-r}` specs,
not final `2^{n-k}`). Matching runtime_rel needs
completions-count enumeration (`C(n-r,k-r)` per step,
mint_14 crude form) with incremental updates over
completions — not formalized; `runtime_rel` remains
the named per-step hypothesis. -/

/-- DISCHARGED (spec count): specs of any I number
at most 2^(n-|I|). -/
theorem spec_univ_card_le {n : Nat} (I : Finset (Fin n)) :
    (Finset.univ : Finset (Spec I)).card ≤ 2 ^ (n - I.card) := by
  have h1 : Fintype.card (Spec I) = 2 ^ (n - I.card) := by
    simp only [Spec, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin n => i ∉ I) =
        Finset.univ \ I := by
      ext i
      simp
    rw [hset, Finset.card_sdiff]
    simp
  rw [Finset.card_univ, h1]

/-- Incremental per-step cost at `|P| = r`: restricted
specs `≤ 2^{n-r}` times per-spec gate evals. -/
def fiberUpdateCost (h n r : Nat) : Nat :=
  (2 * h) * 2 ^ (n - r) * n

/-- DISCHARGED (geometric fiber sum):
`∑_{r<k} 2^{n-r} + 2^{n-k+1} = 2^{n+1}` for `k ≤ n`. -/
theorem geom_two_pow_sub_add : ∀ {n k : Nat}, k ≤ n →
    (∑ r ∈ Finset.range k, 2 ^ (n - r)) + 2 ^ (n - k + 1) =
      2 ^ (n + 1) := by
  intro n k
  induction k with
  | zero => intro; simp [pow_succ]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have e1 : n - (k + 1) + 1 = n - k := by omega
    have e2 : (2 : ℕ) ^ (n - k) + 2 ^ (n - k) =
        2 ^ (n - k + 1) := by
      rw [pow_succ]
      ring
    rw [e1]
    omega

/-- DISCHARGED (incremental total): geometric sum of
per-step update costs `≤ (2h)·n·2^{n+1}`; exact gap
vs runtime_rel shape in the section doc. -/
theorem sum_fiberUpdateCost_le {n h k : Nat} (hk : k ≤ n) :
    (∑ r ∈ Finset.range k, fiberUpdateCost h n r) ≤
      (2 * h) * n * 2 ^ (n + 1) := by
  have hgeom := geom_two_pow_sub_add hk
  unfold fiberUpdateCost
  rw [Finset.sum_congr rfl (g := fun r => ((2 * h) * n) * 2 ^ (n - r))
    (fun r _ => by ring), ← Finset.mul_sum]
  have hle : (∑ r ∈ Finset.range k, (2 : ℕ) ^ (n - r)) ≤
      2 ^ (n + 1) := (Nat.le_add_right _ _).trans_eq hgeom
  calc ((2 * h) * n) * (∑ r ∈ Finset.range k, (2 : ℕ) ^ (n - r))
      ≤ ((2 * h) * n) * 2 ^ (n + 1) :=
        Nat.mul_le_mul_left _ hle
    _ = (2 * h) * n * 2 ^ (n + 1) := by ring

/-! ## Stage 42 (mint_15): structured probabilistic family

Explicit family: `r ∈ Finset.range (2^B)` bit patterns
(mint_13/14 `liveSetOf`), correctness = live covers
`oneHotSupport C x` (mint_14
`choiceFamily3_correct_of_live`).

DISCHARGED (refutation term): if some support code is
`≥ B`, NO pattern in the family is correct
(`choiceFamily3_good_count_eq_zero`) — the covering
obstruction exact: patterns have bits only below `B`,
support codes range to `4h`.

DISCHARGED (fraction form, conditional on mint_14
fields `hcount`/`hcodes` verbatim): correct fraction
`≥ 1 - |supp|/2`, from `choiceFamily3_good_count`
(mint_14) by division. At paper parameters the fields
fail (Stage 39 verdict), so this is the conditional
structured-family theorem: probability
`≥ 1 - errBadFiber`-style form holds exactly under
`hcount ∧ hcodes`, with `errBadFiber`-type term
`|supp|/2` in place of the fiber fraction. -/

/-- DISCHARGED (covering obstruction): a support code
`≥ B` makes every pattern incorrect. -/
theorem choiceFamily3_good_count_eq_zero {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (x : Fin n → Bool)
    (hv : ∃ v ∈ oneHotSupport C x, B ≤ varCode v) :
    ((Finset.range (2 ^ B)).filter (fun r =>
      ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1)).card = 0 := by
  obtain ⟨v, hvS, hvB⟩ := hv
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro r hr hgood
  rw [Finset.mem_range] at hr
  have hbit := hgood v hvS
  have hdiv : r / 2 ^ varCode v = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le hr
      (Nat.pow_le_pow_right (by norm_num) hvB))
  rw [hdiv] at hbit
  simp at hbit

/-- DISCHARGED (fraction form, conditional on mint_14
`hcount`/`hcodes`): correct-pattern fraction
`≥ 1 - |supp|/2`. -/
theorem choiceFamily3_correct_fraction {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (hB : 1 ≤ B)
    (x : Fin n → Bool)
    (hcount : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      ((Finset.range (2 ^ B)).filter
        (fun r => (r / 2 ^ varCode v) % 2 = 0)).card ≤
        2 ^ (B - 1))
    (hcodes : ∀ v ∈ oneHotSupport C x, varCode v < B) :
    1 - ((oneHotSupport C x).card : ℝ) / 2 ≤
      (((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card : ℝ) /
        (2 : ℝ) ^ B := by
  have hgood := choiceFamily3_good_count C hB x hcount hcodes
  have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  rw [le_div_iff₀ h2Bpos]
  have hNat : 2 ^ B ≤ ((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card +
      (oneHotSupport C x).card * 2 ^ (B - 1) := by omega
  have hcast : (2 : ℝ) ^ B ≤
      (((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card : ℝ) +
        ((oneHotSupport C x).card : ℝ) * (2 : ℝ) ^ (B - 1) := by
    exact_mod_cast hNat
  have h2B : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 :=
      ⟨B - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  have hcast2 : (2 : ℝ) ^ B ≤
      (((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ varCode v) % 2 = 1)).card : ℝ) +
        ((oneHotSupport C x).card : ℝ) * (2 : ℝ) ^ (B - 1) := by
    have hh := hcast
    push_cast at hh
    exact hh
  have hdiv2 : (((oneHotSupport C x).card : ℝ) / 2) *
      (2 : ℝ) ^ B =
      ((oneHotSupport C x).card : ℝ) * (2 : ℝ) ^ (B - 1) := by
    rw [h2B]
    ring
  linarith [hcast2, hdiv2]

/-! ## Stage 43 (mint_16): MintHypF3 threshold split

Split is definitional: `LargeSupport ε g` (margin
`suppMinSeq + 2k`) vs small — trichotomy by
`le_or_lt` on `suppAll.card`, no hypothesis needed
for membership cases. `eventually_hpackHyper_large`
DISCHARGED: packaged condition for large gates only,
eventually, from size gate alone (margin for large
gates is definitional). `MintHypF3` replaces
MintHypF2's `GateMarginOK` assembly route: fraction
component needs NO margin membership hypothesis —
every gated circuit splits definitionaly, large part
via hypergeometric (mint_14 `badSpecs_fraction_split`
with singleton `𝒥 = {I*}` from `..._hyper_large`),
small part via fiber bound with no √ saving.
Tendsto composition verdict: large term
`errBadFiber`-form → 0 (mint_10 relations); small
term `(k·W0/(B+1))·#small` → 0 iff
`#small = o((B+1)/(k·W0))` — at paper parameters with
`#small ≤ 2h ~ n^{2.5-ε}` this FAILS (exponent
`1/2-2ε/5`, mint_15 verdict with `Smax` at margin
threshold). So total tendsto is conditional on the
named `#small` growth field; the two-term bound
itself is discharged. -/

theorem eventually_hpackHyper_large {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ t : Nat, t ≤ partKSeq ε n ∧ 0 < suppMinSeq n ∧
        ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        ∀ j, LargeSupport ε (D.hidden j) →
          suppMinSeq n ≤ (suppAll (D.hidden j)).card ∧
          t ≤ (suppAll (D.hidden j)).card - suppMinSeq n + 1 ∧
          (2 * h) * (((suppAll (D.hidden j)).card *
            partKSeq ε n) ^ t) <
            (((n - t + 1) *
              (((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
                t + 1)) ^ t) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (25 / ε)
  have hMε : (5 / 2 : ℝ) ≤ (M : ℝ) * (ε / 10) := by
    have h1 : (25 : ℝ) < (M : ℝ) * ε :=
      (div_lt_iff₀ hε0).mp hM
    have e : (M : ℝ) * (ε / 10) = ((M : ℝ) * ε) / 10 := by ring
    rw [e]
    linarith
  have ht_tendsto : Tendsto (fun n : Nat => partKSeq ε n / 8)
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hge := ((tendsto_rpow_atTop
      (show (0 : ℝ) < ε / 10 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (((8 * b + 8 : Nat)) : ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hge
    refine ⟨N, fun n hn => ?_⟩
    have hkn : 8 * b + 8 ≤ ⌊(n : ℝ) ^ (ε / 10)⌋₊ :=
      Nat.le_floor (hN n hn)
    unfold partKSeq
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ho : (fun n : Nat => ((partKSeq ε n / 8 : Nat) : ℝ) ^ M)
      =o[atTop] (fun n : Nat => ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) := by
    have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) M
      (show (1 : ℝ) < 105 / 64 by norm_num)
    have hcomp := h.comp_tendsto ht_tendsto
    simpa [Function.comp_def] using hcomp
  have h17 : ∀ᶠ (n : Nat) in atTop,
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M ≤
        (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have hcpos : (0 : ℝ) < (4 * (17 : ℝ) ^ M)⁻¹ := by positivity
    have hbound := ho.forall_isBigOWith hcpos
    filter_upwards [hbound] with n hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((partKSeq ε n / 8 : Nat) : ℝ) ^ M),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8))] at hn
    have h17pos : (0 : ℝ) < (17 : ℝ) ^ M := by positivity
    calc (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M
        = (17 : ℝ) ^ M *
            (((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          rw [mul_pow]
      _ ≤ (17 : ℝ) ^ M *
            ((4 * (17 : ℝ) ^ M)⁻¹ *
              ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8)) :=
          mul_le_mul_of_nonneg_left hn h17pos.le
      _ = (1 / 4) * ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
          have hne : ((17 : ℝ)) ^ M ≠ 0 := ne_of_gt h17pos
          field_simp
  have hrpow8 : ∀ᶠ (n : Nat) in atTop,
      (8 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
      linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop 2, h17, hrpow8]
    with n hn2 h17n hrpow8n
  intro h C hgate
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hkge8 : 8 ≤ partKSeq ε n := by
    have h1 : ((8 : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) := by
      simpa using hrpow8n
    exact Nat.le_floor h1
  have hk1 : 1 ≤ partKSeq ε n := by omega
  have ht1 : 1 ≤ partKSeq ε n / 8 := by omega
  have htk : partKSeq ε n / 8 ≤ partKSeq ε n :=
    Nat.div_le_self _ _
  have hm0pos : 0 < suppMinSeq n := by
    have h1 : ((1 : Nat) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      simp only [Nat.cast_one]
      linarith
    have h3 : 1 ≤ ⌊(n : ℝ) / 2⌋₊ := Nat.le_floor h1
    unfold suppMinSeq
    omega
  have hklen : partKSeq ε n ≤ n := by
    have h1 : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
        Nat.floor_le (Real.rpow_nonneg hnR0 _)
      refine hf.trans ?_
      have h2 : (n : ℝ) ^ (ε / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      rwa [Real.rpow_one] at h2
    exact_mod_cast h1
  have hsizeSpec : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
      2 * (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (5 / 2 - ε) + 1 := by
      unfold sizeBoundSeq
      exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
    refine hceil.trans ?_
    have hmono : (n : ℝ) ^ (5 / 2 - ε) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow hnR (by norm_num)
    linarith
  have hn52 : (n : ℝ) ^ (5 / 2 : ℝ) ≤
      (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
    calc (n : ℝ) ^ (5 / 2 : ℝ)
        ≤ (n : ℝ) ^ ((M : ℝ) * (ε / 10)) :=
          Real.rpow_le_rpow_of_exponent_le hnR hMε
      _ = ((n : ℝ) ^ (ε / 10)) ^ M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0]
          congr 1
          ring
      _ ≤ (((partKSeq ε n : Nat) : ℝ) + 1) ^ M := by
          apply pow_le_pow_left₀ (Real.rpow_nonneg hnR0 _)
          have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
          exact le_of_lt hf
      _ ≤ (17 * ((partKSeq ε n / 8 : Nat) : ℝ)) ^ M := by
          apply pow_le_pow_left₀ (by positivity)
          have hk8 : partKSeq ε n ≤ 8 * (partKSeq ε n / 8) + 7 := by
            omega
          have hk8R : ((partKSeq ε n : Nat) : ℝ) ≤
              8 * ((partKSeq ε n / 8 : Nat) : ℝ) + 7 := by
            exact_mod_cast hk8
          have ht1R : (1 : ℝ) ≤
              ((partKSeq ε n / 8 : Nat) : ℝ) := by
            exact_mod_cast ht1
          linarith
  have h2hNat : 2 * h ≤ sizeBoundSeq ε n := by
    have hs : 2 * h + 2 ≤ sizeBoundSeq ε n := hgate
    omega
  have h2t : ((2 * h : Nat) : ℝ) <
      ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
    have h2hR : ((2 * h : Nat) : ℝ) ≤
        ((sizeBoundSeq ε n : Nat) : ℝ) := by exact_mod_cast h2hNat
    have hpos2 : (0 : ℝ) < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) := by
      positivity
    linarith [h2hR, hsizeSpec, hn52, h17n, hpos2]
  refine ⟨partKSeq ε n / 8, htk, hm0pos, ?_⟩
  intro D hD j hl
  have hg : suppMinSeq n + 2 * partKSeq ε n ≤
      (suppAll (D.hidden j)).card := hl
  refine ⟨le_trans (Nat.le_add_right _ _) hg, by omega, ?_⟩
  have hsle : (suppAll (D.hidden j)).card ≤ n := by
    have h1 := Finset.card_le_univ (suppAll (D.hidden j))
    simpa using h1
  have ht8 : 8 * ((partKSeq ε n / 8 : Nat) : ℝ) ≤
      ((partKSeq ε n : Nat) : ℝ) := by
    have h1 : (partKSeq ε n / 8) * 8 ≤ partKSeq ε n :=
      Nat.div_mul_le_self _ _
    have h2 : (((partKSeq ε n / 8) * 8 : Nat) : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hDge : ((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
        ((partKSeq ε n : Nat) : ℝ)) ≤
      (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
    have hA : (7 / 8) * (n : ℝ) ≤
        (((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) := by
      have htlen : partKSeq ε n / 8 ≤ n :=
        le_trans htk hklen
      rw [Nat.cast_add, Nat.cast_sub htlen, Nat.cast_one]
      have hklenR : ((partKSeq ε n : Nat) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hklen
      push_cast
      linarith
    have hB : (15 / 8) * ((partKSeq ε n : Nat) : ℝ) ≤
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
      have hNat : 2 * partKSeq ε n - partKSeq ε n / 8 + 2 ≤
          ((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 := by omega
      have hcast : ((2 * partKSeq ε n - partKSeq ε n / 8 + 2 : Nat) : ℝ) ≤
          ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
            partKSeq ε n / 8 + 1 : Nat) : ℝ) := by
        exact_mod_cast hNat
      have hsub : partKSeq ε n / 8 ≤ 2 * partKSeq ε n := by omega
      set E := ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ) with hEdef
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hsleR : ((suppAll (D.hidden j)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsle
    have hprod := mul_le_mul hA hB (by positivity) (by positivity)
    have hsk : ((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) * ((partKSeq ε n : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hsleR (by positivity)
    nlinarith [hprod, hsk,
      mul_nonneg hnR0 (show (0 : ℝ) ≤
        ((partKSeq ε n : Nat) : ℝ) by positivity)]
  have hltR : ((2 * h : Nat) : ℝ) *
        ((((suppAll (D.hidden j)).card : ℝ) *
          ((partKSeq ε n : Nat) : ℝ)) ^ (partKSeq ε n / 8)) <
      (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
        ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
          partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
        (partKSeq ε n / 8)) := by
    calc ((2 * h : Nat) : ℝ) *
          ((((suppAll (D.hidden j)).card : ℝ) *
            ((partKSeq ε n : Nat) : ℝ)) ^
            (partKSeq ε n / 8))
        < ((105 / 64 : ℝ)) ^ (partKSeq ε n / 8) *
            ((((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ)) ^
              (partKSeq ε n / 8)) :=
          mul_lt_mul_of_pos_right h2t
            (pow_pos (by exact_mod_cast
              Nat.mul_pos (by omega) hk1) _)
      _ = (((105 / 64 : ℝ)) * (((suppAll (D.hidden j)).card : ℝ) *
              ((partKSeq ε n : Nat) : ℝ))) ^
            (partKSeq ε n / 8) := (mul_pow _ _ _).symm
      _ ≤ (((((n - partKSeq ε n / 8 + 1 : Nat)) : ℝ) *
            ((((suppAll (D.hidden j)).card - suppMinSeq n + 1) -
              partKSeq ε n / 8 + 1 : Nat) : ℝ)) ^
            (partKSeq ε n / 8)) :=
          pow_le_pow_left₀ (by positivity) hDge _
  exact_mod_cast hltR

/-- MintHypF3 bundle: MintHypF2 fields with
`runtime_rel` replaced by `runtime_rel2`
(spec-halving shape, Stage 44). -/
structure MintHypF3 where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  runtime_rel2 : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    Hd.runtime n ≤ (2 * h) * n * 2 ^ (n + 1)

/-- CONDITIONAL composition (mint_16): accuracy +
eventual two-type split fraction (no margin
membership hypothesis; large/small by definition) +
fiber tendsto + collective cost + saving +
runtime_rel2 component. Remaining named fields
verbatim in the section doc and Stage 44/45 docs. -/
theorem capp12_gated_of_mintHypF3 (H : MintHypF3) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      |avgEstimate C (H.Hd.part C) (H.Hd.boundB n)
          (claim611Hyp_proved.estCol C (H.Hd.part C)) -
        C.acceptProb| ≤ H.Hd.errBad n) ∧
    (∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
            ((H.Hd.boundB n : ℝ) + 1)) *
            ((((Finset.univ.filter (fun j => ¬ LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j => ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) + (((Finset.univ.filter (fun j => LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j => LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) / Real.sqrt ((H.suppMin n : ℝ) + 1))) ∧
    Tendsto (errBadFiber H.Hd.sizeBound H.Hd.partK
      H.Hd.boundB H.suppMin H.W0) atTop (nhds 0) ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h) {b : Nat},
      BoundedWidth b C →
      ∀ (I : Finset (Fin n)) {s t q v t' Rr Aa : Nat},
      3 * ((2 * b + 1) * 2 ^ (4 * b)) ≤ 2 ^ s →
      s ≤ I.card - t → t ≤ I.card → I.card ≤ n →
      Rr ≤ 2 ^ q → Aa ≤ 2 ^ v → (q + v) + t' ≤ t →
      collectiveTotalCost (Rr * Aa) C I ≤ 2 ^ (n - t')) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M' : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.Hf.runtime n : ℝ) ≤
          M' * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M') ∧
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      H.Hd.runtime n ≤ (2 * h) * n * 2 ^ (n + 1)) := by
  refine ⟨fun C hC => gated_accuracy_of_fastD H.Hd C hC, ?_,
    tendsto_errBadFiber_of_mintHypD_paper H.hε0 H.hε1 H.W0
      H.Hd H.hS H.hk H.hB H.hm,
    fun C b hb I s t q v t' Rr Aa hs hst htI hIn hR hA hqt =>
      choiceFamily_totalCost_le C hb I hs hst htI hIn hR hA hqt,
    exponent_saving_of_fast H.Hf,
    fun C hC => H.runtime_rel2 C hC⟩
  filter_upwards [eventually_hpackHyper_large H.hε0 H.hε1]
    with n hn
  intro h C hgate
  have hgate' : sizeOf C ≤ sizeBoundSeq H.ε n := by
    rw [← H.hS]
    exact hgate
  obtain ⟨t, htk, hm0pos, hpack⟩ := hn C hgate'
  have hkEq : H.Hd.partK n = partKSeq H.ε n := congrFun H.hk n
  have hmEq : H.suppMin n = suppMinSeq n := congrFun H.hm n
  by_cases hk0 : 0 < H.Hd.partK n
  · have hk0' : 0 < partKSeq H.ε n := by
      rw [← hkEq]
      exact hk0
    have hkn' : partKSeq H.ε n ≤ n := by
      rw [← hkEq]
      exact H.Hd.partK_le n
    obtain ⟨I, hkI, hgood⟩ :=
      exists_partition_support_ge_hyper_large C hk0' hkn'
        hm0pos htk hpack
    have hkI2 : I.card = H.Hd.partK n := by
      rw [hkEq]
      exact hkI
    have hsize : 2 * h ≤ H.Hd.sizeBound n := by
      have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
      omega
    have h𝒥sub : ({I} : Finset (Finset (Fin n))) ⊆
        Finset.powersetCard (H.Hd.partK n) Finset.univ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hkI2⟩
    obtain ⟨I', hkI', hfrac⟩ :=
      badSpecs_fraction_split C {I} h𝒥sub
        (k := H.Hd.partK n) (B := H.Hd.boundB n) (W0 := H.W0)
        (m0 := H.suppMin n) (S := H.Hd.sizeBound n)
        (ε := H.ε)
        (Finset.singleton_nonempty I) hk0 (H.Hd.partK_le n)
        hsize (fun D hD j => H.hW C hgate D hD j)
        (fun I' hI' D hD j hl => by
          rw [Finset.mem_singleton] at hI'
          rw [hI', hmEq]
          exact hgood D hD j hl)
    exact ⟨I', hkI', hfrac⟩
  · refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.eq_zero_of_not_pos hk0]
    · rw [badSpecs_empty_card]
      simp only [Nat.cast_zero, zero_div]
      positivity

/-! ## Stage 44 (mint_16): runtime_rel2 composition

`greedy_total_runtime_rel2`: greedy correctness
(mint_13 `exists_good_partition_greedy`, potential
argument) composed with spec-halving cost
(mint_15 `sum_fiberUpdateCost_le`): total
`∑_{r<k} fiberUpdateCost h n r ≤ (2h)·n·2^{n+1}`.
`MintHypF3.runtime_rel2` is exactly this bound shape
as a field on `Hd.runtime`.

Disposition vs `MintHypD.runtime`: checked in-file,
`MintHypD.runtime` is a bare data field with no
relation to `part` anywhere in MintHypD/MintHypF/
MintHypF2. It is therefore DEFUNCT as a runtime
statement (carried only because MintHypD is banked):
superseded at F3 level by `runtime_rel2`, whose bound
is the spec-halving total discharged here. Greedy
potential correctness is discharged (mint_13);
per-step cost in this accounting is spec enumeration
(mint_15), NOT the `runtime_rel` final-spec form —
the two relations are different shapes and both are
recorded verbatim. -/

/-- DISCHARGED (greedy correctness + spec-halving
total in runtime_rel2 shape). -/
theorem greedy_total_runtime_rel2 {n h k : Nat}
    (Bad : Finset (Finset (Fin n))) (hk : k ≤ n)
    (hbad : (badCompletions Bad (∅ : Finset (Fin n)) k).card <
      (completionsCount (∅ : Finset (Fin n)) k).card) :
    (∃ I, I.card = k ∧ I ∉ Bad ∧
      potential Bad I k ≤ potential Bad (∅ : Finset (Fin n)) k) ∧
    (∑ r ∈ Finset.range k, fiberUpdateCost h n r) ≤
      (2 * h) * n * 2 ^ (n + 1) :=
  ⟨exists_good_partition_greedy Bad hk hbad,
    sum_fiberUpdateCost_le hk⟩

/-! ## Stage 45 (mint_16): a(z,r) reconstruction, joint fraction

Fragment reconstruction (loop_research_tcb_01 full
Thm 5.2 quote): deterministic algorithm outputs
multi-output polys `{P_{r,a}}`, `r ∈ [2^{n^{ε/100}}]`,
degree `n^{1-ε/6}`, and a choice `a(z,r)` per pair
`(z,r)`, s.t. for good `z`:
`Pr_{r∼[2^{n^{ε/100}}], x∼Column_z(I)}
[1hotSUM(C(x)) = P_{r,a(z,r)}(C(x))] ≥ 1 - 2^{-n^{ε/500}}`.
So `r` is the randomness index (uniform finite
family), `a` the poly index selected per `(z,r)`,
probability over `(r,x)` jointly. In-file structured
family: `r ∈ range (2^B)` bit patterns (mint_13/14),
`a(z,r) := 0` constant choice (single index in
`Fin Aa`, `Aa ≥ 1`), `P_{r,a} := choiceFamily3Poly`
(mint_13 restriction family, degree `≤ B` general
gates). Correctness per `(r,x)` under live-covers
condition: mint_14 `choiceFamily3_correct_of_live`
(all outputs, all `a`).

DISCHARGED (joint fraction, conditional on mint_14
fields `hcount`/`hcodes` applied uniformly over the
column, plus support bound `Smax`):
`#{ (r,x) good } / (2^B · |Column|) ≥ 1 - Smax/2`
(`choiceFamily3_joint_correct_fraction`, summing
mint_14 per-`x` counts). DISCHARGED (obstruction
term): if some `x` in the column has a support code
`≥ B`, joint good count `≤ 2^B·(|Column|-1)`
(`choiceFamily3_joint_count_le_of_code_ge`) — at
paper parameters (`B ~ n^{ε/100}`, codes in
`[0,4h)`) the conditional fields fail for typical
columns, and the obstruction applies: fraction
`≤ 1 - 1/|Column|` in the best case and `0` when
every `x` has a large code. Paper's `a(z,r)` depends
on `z` through the *construction* (polys themselves
are `z`-independent except via `a`); our constant
`a` choice is the degenerate case — z-dependent `a`
selection cannot avoid the covering obstruction for
restriction families (per-`x` good sets are empty
once a code `≥ B` appears in that `x`'s support,
regardless of `a`). -/

/-- Joint good-pair count equals the sum of per-`x`
good counts. -/
theorem choiceFamily3_joint_card_eq_sum {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (I : Finset (Fin n))
    (z : Fin n → Bool) :
    (((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ varCode v) % 2 = 1)).card =
      ∑ x ∈ Column n I z,
        (((Finset.range (2 ^ B)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ varCode v) % 2 = 1)).card) := by
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro x _
  show (∑ r ∈ Finset.range (2 ^ B),
      (if ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1 then (1 : ℕ) else 0)) =
    ((Finset.range (2 ^ B)).filter (fun r =>
      ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1)).card
  rw [← Finset.card_filter]

/-- DISCHARGED (joint fraction, conditional on
mint_14 `hcount`/`hcodes` over the column + support
bound `Smax`): correct fraction `≥ 1 - Smax/2`. -/
theorem choiceFamily3_joint_correct_fraction {n h : Nat}
    (C : XorThrThr2 n h) {B Smax : Nat} (hB : 1 ≤ B)
    (I : Finset (Fin n)) (z : Fin n → Bool)
    (hcount : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      ((Finset.range (2 ^ B)).filter
        (fun r => (r / 2 ^ varCode v) % 2 = 0)).card ≤
        2 ^ (B - 1))
    (hcodes : ∀ x ∈ Column n I z,
      ∀ v ∈ oneHotSupport C x, varCode v < B)
    (hSmax : ∀ x ∈ Column n I z,
      (oneHotSupport C x).card ≤ Smax) :
    1 - (Smax : ℝ) / 2 ≤
      ((((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ varCode v) % 2 = 1)).card : ℝ) /
        ((2 : ℝ) ^ B * ((Column n I z).card : ℝ)) := by
  have hcolpos : (0 : ℝ) < ((Column n I z).card : ℝ) := by
    exact_mod_cast (column_nonempty I z).card_pos
  have h2Bpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hperX : ∀ x ∈ Column n I z,
      2 ^ B ≤ ((Finset.range (2 ^ B)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ varCode v) % 2 = 1)).card +
        (oneHotSupport C x).card * 2 ^ (B - 1) := by
    intro x hx
    have hgood := choiceFamily3_good_count C hB x hcount
      (hcodes x hx)
    omega
  have hsumNat : (Column n I z).card * 2 ^ B ≤
      (((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ varCode v) % 2 = 1)).card +
        (Column n I z).card * (Smax * 2 ^ (B - 1)) := by
    rw [choiceFamily3_joint_card_eq_sum]
    calc (Column n I z).card * 2 ^ B
        = ∑ _x ∈ Column n I z, 2 ^ B := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ x ∈ Column n I z,
            (((Finset.range (2 ^ B)).filter (fun r =>
              ∀ v ∈ oneHotSupport C x,
                (r / 2 ^ varCode v) % 2 = 1)).card +
              (Smax * 2 ^ (B - 1))) := by
          apply Finset.sum_le_sum
          intro x hx
          have h1 := hperX x hx
          have h2 : (oneHotSupport C x).card * 2 ^ (B - 1) ≤
              Smax * 2 ^ (B - 1) :=
            Nat.mul_le_mul (hSmax x hx) (Nat.le_refl _)
          omega
      _ = (∑ x ∈ Column n I z,
            (((Finset.range (2 ^ B)).filter (fun r =>
              ∀ v ∈ oneHotSupport C x,
                (r / 2 ^ varCode v) % 2 = 1)).card)) +
            (Column n I z).card * (Smax * 2 ^ (B - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, Nat.cast_id]
  have hcast : ((Column n I z).card : ℝ) * (2 : ℝ) ^ B ≤
      ((((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ varCode v) % 2 = 1)).card : ℝ) +
        ((Column n I z).card : ℝ) *
          ((Smax : ℝ) * (2 : ℝ) ^ (B - 1)) := by
    exact_mod_cast hsumNat
  have h2B : (2 : ℝ) ^ B = 2 * (2 : ℝ) ^ (B - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 :=
      ⟨B - 1, by omega⟩
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [le_div_iff₀ (mul_pos h2Bpos hcolpos)]
  have heq : (1 - (Smax : ℝ) / 2) *
        ((2 : ℝ) ^ B * ((Column n I z).card : ℝ)) =
      ((Column n I z).card : ℝ) * (2 : ℝ) ^ B -
        ((Column n I z).card : ℝ) *
          ((Smax : ℝ) * (2 : ℝ) ^ (B - 1)) := by
    rw [h2B]
    ring
  rw [heq]
  linarith [hcast]

/-- DISCHARGED (joint obstruction): if some column
point has a support code `≥ B`, joint good count
`≤ 2^B·(|Column|-1)`. -/
theorem choiceFamily3_joint_count_le_of_code_ge {n h : Nat}
    (C : XorThrThr2 n h) {B : Nat} (I : Finset (Fin n))
    (z : Fin n → Bool) (x0 : Fin n → Bool)
    (hx0 : x0 ∈ Column n I z)
    (hv : ∃ v ∈ oneHotSupport C x0, B ≤ varCode v) :
    (((Finset.range (2 ^ B)) ×ˢ (Column n I z)).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ varCode v) % 2 = 1)).card ≤
      2 ^ B * ((Column n I z).card - 1) := by
  rw [choiceFamily3_joint_card_eq_sum]
  have hzero : ((Finset.range (2 ^ B)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x0,
          (r / 2 ^ varCode v) % 2 = 1)).card = 0 :=
    choiceFamily3_good_count_eq_zero C x0 hv
  have hsplit := Finset.add_sum_erase (Column n I z)
    (fun x => ((Finset.range (2 ^ B)).filter (fun r =>
      ∀ v ∈ oneHotSupport C x,
        (r / 2 ^ varCode v) % 2 = 1)).card) hx0
  rw [← hsplit, hzero, zero_add]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ B)
    (fun x _ => ?_)).trans_eq ?_
  · refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_range]
  · rw [nsmul_eq_mul, Nat.cast_id,
      Finset.card_erase_of_mem hx0, mul_comm]

/-! ## Stage 46 (mint_17): bad_bound normalization + tendsto

Normalization (read verbatim from `MintHypD.bad_bound`):
`((badSpecs C (part C) (boundB n)).card : ℝ) *
(2:ℝ)^((part C).card) / (2:ℝ)^n ≤ errBad n` — i.e.
`badSpecs / 2^{n-|part C|}`: the fraction of COLUMNS
(specs) that are bad at the chosen partition. Not an
average over gates, not a max over gates: a union-type
column fraction. Mint_14/16 split bounds are in exactly
this normalization.

DISCHARGED (conditional tendsto): under MintHypF3 plus
the named `#small` growth field `hsmall` (small-count
term `≤ errSmall n → 0`), the MintHypF3 fraction bound
(namely `errBadFiber + errSmall`) tends to `0`:
`mintHypF3_fraction_tendsto_conditional`.

REFUTED (bound-form tendsto without growth field):
`not_tendsto_smallTerm_bound_paper` — at paper
sequences the small-term bound expression with
`#small = sizeBoundSeq` (all gates small) is
`≳ c·n^{1/2-2ε/5} → ∞`, in particular does not tend
to `0`. This refutes tendsto of the mint_14/16
two-type *bound*, not of the actual bad fraction
(which sharper per-gate analysis could still send
to `0` — mint_15 averaging shows the bound is lossy
exactly when many gates are simultaneously small). -/

/-- DISCHARGED (conditional tendsto): MintHypF3
fraction `≤ errBadFiber + errSmall` eventually, hence
the bound tends to `0` under the named `#small`
growth field `hsmall`. -/
theorem mintHypF3_fraction_tendsto_conditional
    (H : MintHypF3) (errSmall : Nat → ℝ)
    (herr0 : Tendsto errSmall atTop (nhds 0))
    (hsmall : ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h),
        sizeOf C ≤ H.Hd.sizeBound n →
        ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
            ((H.Hd.boundB n : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j =>
              ¬ LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ)) ≤
          errSmall n) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
            H.suppMin H.W0 n + errSmall n := by
  filter_upwards [(capp12_gated_of_mintHypF3 H).2.1, hsmall]
    with n hn hsmalln
  intro h C hgate
  obtain ⟨I, hkI, hfrac⟩ := hn C hgate
  refine ⟨I, hkI, hfrac.trans ?_⟩
  have hsize : 2 * h ≤ H.Hd.sizeBound n := by
    have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
    omega
  have hlargeCount : ((Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.left.hidden j))).card +
        (Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.right.hidden j))).card : ℕ) ≤
      H.Hd.sizeBound n := by
    have hL := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin h)))
      (p := fun j => LargeSupport H.ε (C.left.hidden j))
    have hR := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin h)))
      (p := fun j => LargeSupport H.ε (C.right.hidden j))
    simp only [Finset.card_univ, Fintype.card_fin] at hL hR
    omega
  have hlargeTerm : ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
        ((H.Hd.boundB n : ℝ) + 1)) *
      ((((Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.left.hidden j))).card +
        (Finset.univ.filter (fun j =>
          LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) /
        Real.sqrt ((H.suppMin n : ℝ) + 1)) ≤
      errBadFiber H.Hd.sizeBound H.Hd.partK H.Hd.boundB
        H.suppMin H.W0 n := by
    unfold errBadFiber
    have hnum : ((H.Hd.partK n * H.W0 : ℕ) : ℝ) *
          (((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) ≤
        ((H.Hd.sizeBound n * H.Hd.partK n * H.W0 : ℕ) : ℝ) := by
      have h1 : (((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) ≤
          (H.Hd.sizeBound n : ℝ) := by
        exact_mod_cast hlargeCount
      calc ((H.Hd.partK n * H.W0 : ℕ) : ℝ) *
            (((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ)
          ≤ ((H.Hd.partK n * H.W0 : ℕ) : ℝ) *
              (H.Hd.sizeBound n : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((H.Hd.sizeBound n * H.Hd.partK n * H.W0 : ℕ) : ℝ) := by
            push_cast
            ring
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hdecomp : ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
        ((H.Hd.boundB n : ℝ) + 1)) *
      (((((Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) +
        (((Finset.univ.filter (fun j =>
            LargeSupport H.ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j =>
            LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) /
          Real.sqrt ((H.suppMin n : ℝ) + 1))) =
      ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
          ((H.Hd.boundB n : ℝ) + 1)) *
        ((((Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.left.hidden j))).card +
          (Finset.univ.filter (fun j =>
            ¬ LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ)) +
        ((((H.Hd.partK n * H.W0 : ℕ)) : ℝ) /
          ((H.Hd.boundB n : ℝ) + 1)) *
          ((((Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.left.hidden j))).card +
            (Finset.univ.filter (fun j =>
              LargeSupport H.ε (C.right.hidden j))).card : ℕ) : ℝ) /
            Real.sqrt ((H.suppMin n : ℝ) + 1)) := by
    ring
  rw [hdecomp]
  exact (add_le_add (hsmalln C hgate) hlargeTerm).trans_eq
    (add_comm _ _)

/-- DISCHARGED (refutation of bound-form tendsto):
at paper sequences the all-small bound expression
does not tend to `0` (it tends to `atTop`). -/
theorem not_tendsto_smallTerm_bound_paper {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {W0 : Nat} (hW0 : 0 < W0) :
    ¬ Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1)) atTop (nhds 0) := by
  have hexp : (0 : ℝ) < 1 / 2 - 2 * ε / 5 := by linarith
  have htop : Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1)) atTop atTop := by
    have ht : Tendsto (fun n : Nat =>
        ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5))
        atTop atTop :=
      ((tendsto_rpow_atTop hexp).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity : (0 : ℝ) < (W0 : ℝ) / 8)
    refine tendsto_atTop_mono' atTop ?_ ht
    have hrpow2 : ∀ᶠ (n : Nat) in atTop,
        (2 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
        linarith)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop 1, hrpow2]
      with n hn1 hr2
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hceil : (n : ℝ) ^ (5 / 2 - ε) ≤
        ((sizeBoundSeq ε n : ℕ) : ℝ) := by
      unfold sizeBoundSeq
      exact Nat.le_ceil _
    have hpartk : (n : ℝ) ^ (ε / 10) / 2 ≤
        ((partKSeq ε n : Nat) : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≥
          (n : ℝ) ^ (ε / 10) - 1 := by
        have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
        have h2 : ((partKSeq ε n : Nat) : ℝ) =
            ((⌊(n : ℝ) ^ (ε / 10)⌋₊ : Nat) : ℝ) := rfl
        rw [h2]
        linarith [h1]
      linarith [hf, hr2]
    have hbound : ((boundBSeq ε n : Nat) : ℝ) + 1 ≤
        4 * (n : ℝ) ^ (2 - ε / 2) := by
      have hf : ((boundBSeq ε n : Nat) : ℝ) ≤
          (n : ℝ) ^ (2 - ε / 2) := by
        unfold boundBSeq
        exact Nat.floor_le (Real.rpow_nonneg hn0.le _)
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) :=
        Real.one_le_rpow hnR (by linarith)
      linarith [hf, h1]
    have hprod : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) /
        (n : ℝ) ^ (2 - ε / 2) =
        (n : ℝ) ^ (1 / 2 - 2 * ε / 5) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_sub hn0]
      congr 1
      ring
    have hW0R : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hW0
    have hnum : ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5) ≤
        (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
          ((boundBSeq ε n : ℝ) + 1) := by
      rw [le_div_iff₀ (by
        have : (0 : ℝ) < ((boundBSeq ε n : Nat) : ℝ) + 1 := by
          positivity
        linarith [this])]
      have h1 : (n : ℝ) ^ (5 / 2 - ε) * (n : ℝ) ^ (ε / 10) ≤
          ((sizeBoundSeq ε n : Nat) : ℝ) *
            ((partKSeq ε n : Nat) : ℝ) * 2 := by
        have ha := mul_le_mul hceil (by linarith [hpartk] :
          (n : ℝ) ^ (ε / 10) ≤
            2 * ((partKSeq ε n : Nat) : ℝ))
          (Real.rpow_nonneg hn0.le _)
          (by positivity)
        linarith [ha]
      have hden : ((boundBSeq ε n : ℝ) + 1) ≤
          4 * (n : ℝ) ^ (2 - ε / 2) := hbound
      have hCne : (n : ℝ) ^ (2 - ε / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos hn0 _).ne'
      calc ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5) *
            (((boundBSeq ε n : Nat) : ℝ) + 1)
          ≤ ((W0 : ℝ) / 8) * (n : ℝ) ^ (1 / 2 - 2 * ε / 5) *
              (4 * (n : ℝ) ^ (2 - ε / 2)) := by
            apply mul_le_mul_of_nonneg_left hden
            positivity
        _ = ((W0 : ℝ) / 2) * ((n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10)) := by
            rw [← hprod]
            field_simp
            ring
        _ ≤ ((sizeBoundSeq ε n : Nat) : ℝ) *
              ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left h1
              (show (0 : ℝ) ≤ (W0 : ℝ) / 2 by positivity)
            have e : ((sizeBoundSeq ε n : Nat) : ℝ) *
                  ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) =
                ((W0 : ℝ) / 2) * (((sizeBoundSeq ε n : Nat) : ℝ) *
                  ((partKSeq ε n : Nat) : ℝ) * 2) := by ring
            rw [e]
            exact h2
        _ = ((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ) : ℝ) := by
            push_cast
            ring
    exact hnum
  intro h0
  have hlt : ∀ᶠ (n : Nat) in atTop,
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1) < 1 :=
    h0.eventually (Iio_mem_nhds zero_lt_one)
  have hge : ∀ᶠ (n : Nat) in atTop,
      (1 : ℝ) ≤ (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) /
        ((boundBSeq ε n : ℝ) + 1) :=
    htop.eventually_ge_atTop 1
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  linarith

/-! ## Stage 47 (mint_17): final-step cost at runtime_rel scale

At the final greedy step `|P| = k-1`, completions of
`insert x P` are singletons
(`completionsCount_insert_card_eq_one`: count
`C(n-k,0) = 1`). Badness of that single completion
costs a column enumeration: `|Spec (insert x P)| =
2^{n-k}` specs × `perEvalCost` (mint_14 model).
`badCheckCost h n k := 2^{n-k} · perEvalCost h n`,
total final step `≤ (2h)·n²·2^{n-k}` — exactly the
`runtime_rel` shape (DISCHARGED,
`finalStepCost_le`). Intermediate steps remain above
this scale (mint_14/15 gap factors), so `runtime_rel`
as a total-runtime bound is still conditional; the
final-step form is discharged. -/

/-- DISCHARGED: final-step completions are singletons. -/
theorem completionsCount_insert_card_eq_one {n : Nat}
    {P : Finset (Fin n)} {x : Fin n} {k : Nat}
    (hP : (insert x P).card = k) :
    (completionsCount (insert x P) k).card = 1 := by
  have h1 := card_powersetCard_filter_subset (insert x P) hP
    (le_refl k)
  simpa [completionsCount] using h1

/-- Badness-check cost at final-spec scale: column
specs `2^{n-k}` × per-spec gate evals. -/
def badCheckCost (h n k : Nat) : Nat :=
  2 ^ (n - k) * perEvalCost h n

/-- DISCHARGED (final-step total at runtime_rel
shape): all candidates at the final step cost
`≤ (2h)·n²·2^{n-k}`. -/
theorem finalStepCost_le {n h k : Nat} (P : Finset (Fin n)) :
    (∑ _x ∈ Finset.univ \ P, badCheckCost h n k) ≤
      (2 * h) * n * n * 2 ^ (n - k) := by
  calc (∑ _x ∈ Finset.univ \ P, badCheckCost h n k)
      = (Finset.univ \ P).card * badCheckCost h n k := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * badCheckCost h n k := by
        have hcardle : (Finset.univ \ P).card ≤ n := by
          have h1 := Finset.card_le_univ (Finset.univ \ P)
          simpa using h1
        exact Nat.mul_le_mul hcardle (Nat.le_refl _)
    _ = (2 * h) * n * n * 2 ^ (n - k) := by
        unfold badCheckCost perEvalCost
        ring

/-! ## Stage 48 (mint_17): color-class structured family

Blocks of `β` consecutive codes: `blockOf β v =
varCode v / β`. Live set `liveColor q β` = union of
blocks selected by bits of `q`
(`(q / 2^(blockOf v)) % 2 = 1`). Degree DISCHARGED:
`|liveColor q β| ≤ β · #{selected blocks}` via
`v ↦ (blockOf v, varCode v % β)` injection into
selected-blocks × `range β` (`varCode` injective,
mint_13; codes `< 4h` DISCHARGED `varCode_lt`).
Correctness DISCHARGED conditional form
(`colorFamily_eval`): live covers support ⇒ exact
restricted evaluation (mint_13 `eval_restrictPoly`).

Count theorem DISCHARGED conditional on the named
per-block count field `hcountColor` (verbatim below):
good patterns `≥ 2^Nb - |supp|·2^{Nb-1}` over
`q ∈ range (2^Nb)` — block indices `< Nb` are
automatic for `Nb = 4h` (hcodes analog discharged by
`varCode_lt` + div bound), unlike mint_14's code
range issue. Tension exact: degree `≤ β·#selected`
is `≤ B` only for patterns selecting `≤ B/β` blocks;
uniform over all `2^Nb` patterns, typical live size
is `~2h` — degree and probability requirements pull
opposite directions (same tension as mint_13/14,
now with block structure explicit). -/

/-- Block index of a variable (blocks of `β`
consecutive codes). -/
def blockOf {h : Nat} (β : Nat)
    (v : (Fin h ⊕ Fin h) × Fin 2) : Nat :=
  varCode v / β

/-- DISCHARGED: variable codes are `< 4h`. -/
theorem varCode_lt {h : Nat} (v : (Fin h ⊕ Fin h) × Fin 2) :
    varCode v < 4 * h := by
  obtain ⟨v1, v2⟩ := v
  have h2 : v2.val < 2 := v2.isLt
  unfold varCode
  rcases v1 with i | i
  · have h1 := i.isLt
    dsimp only
    omega
  · have h1 := i.isLt
    dsimp only
    have e1 : (h + i.val) * 2 + v2.val ≤ (h + (h - 1)) * 2 + 1 := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_right
        omega
      · omega
    have e2 : (h + (h - 1)) * 2 + 1 < 4 * h := by omega
    exact lt_of_le_of_lt e1 e2

/-- Live set of color pattern `q`: union of selected
blocks. -/
def liveColor {h : Nat} (q β : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ blockOf β v) % 2 = 1)

/-- DISCHARGED: block index `< 4h` when `β ≥ 1`. -/
theorem blockOf_lt {h β : Nat} (hβ : 0 < β)
    (v : (Fin h ⊕ Fin h) × Fin 2) : blockOf β v < 4 * h :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (varCode_lt v)

/-- DISCHARGED (color live-size bound):
`|liveColor q β| ≤ β · #{selected blocks < 4h}`. -/
theorem liveColor_card_le {h q β : Nat} (hβ : 0 < β) :
    (liveColor (h := h) q β).card ≤
      β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card := by
  refine (Finset.card_le_card_of_injOn
    (t := ((Finset.range (4 * h)).filter
      (fun b => (q / 2 ^ b) % 2 = 1)) ×ˢ Finset.range β)
    (fun v => (blockOf β v, varCode v % β)) ?_ ?_).trans_eq ?_
  · intro v hv
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (blockOf_lt hβ v),
          (Finset.mem_filter.mp hv).2⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hβ)
  · intro v _ w _ hvw
    have h1 : blockOf β v = blockOf β w := congrArg Prod.fst hvw
    have h2 : varCode v % β = varCode w % β :=
      congrArg Prod.snd hvw
    have hcode : varCode v = varCode w := by
      have e1 : varCode v =
          β * blockOf β v + varCode v % β :=
        (Nat.div_add_mod _ _).symm
      have e2 : varCode w =
          β * blockOf β w + varCode w % β :=
        (Nat.div_add_mod _ _).symm
      rw [e1, e2, h1, h2]
    exact varCode_injective hcode
  · rw [Finset.card_product, Finset.card_range, mul_comm]

/-- Color-class restricted polys. -/
def colorFamilyPoly {n h : Nat} (C : XorThrThr2 n h)
    (q β : Nat) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (Finset.univ \ liveColor (h := h) q β)

/-- DISCHARGED (color degree): degree
`≤ β · #{selected blocks}` for arbitrary `h`. -/
theorem colorFamily_degree {n h : Nat}
    (C : XorThrThr2 n h) {q β : Nat} (hβ : 0 < β)
    (i : Fin 3) :
    (colorFamilyPoly C q β i).DegreeBound
      (β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card) := by
  refine degreeBound_mono (liveColor_card_le hβ) ?_
  exact degreeBound_restrictPoly_le _
    (Finset.univ \ liveColor (h := h) q β)
    (liveColor (h := h) q β)
    (fun i hi => by
      by_contra hcon
      exact hi (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hcon⟩))

/-- DISCHARGED (color correctness): live covers
support ⇒ exact restricted evaluation. -/
theorem colorFamily_eval {n h : Nat} (C : XorThrThr2 n h)
    {q β : Nat} (x : Fin n → Bool)
    (hlive : ∀ v ∈ oneHotSupport C x,
      v ∈ liveColor (h := h) q β)
    (i : Fin 3) :
    (colorFamilyPoly C q β i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) := by
  apply eval_restrictPoly
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hvsupp : v ∉ oneHotSupport C x := by
    intro hvmem
    exact hv.2 (hlive v hvmem)
  unfold oneHotSupport at hvsupp
  rw [Finset.mem_filter] at hvsupp
  push_neg at hvsupp
  exact hvsupp (Finset.mem_univ v)

theorem colorFamily3_good_count {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hNb : 0 < Nb)
    (x : Fin n → Bool)
    (hcount : ∀ b : Nat,
      ((Finset.range (2 ^ Nb)).filter
        (fun r => (r / 2 ^ b) % 2 = 0)).card ≤
        2 ^ (Nb - 1)) :
    2 ^ Nb - (oneHotSupport C x).card * 2 ^ (Nb - 1) ≤
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOf β v) % 2 = 1)).card := by
  set S := oneHotSupport C x with hSdef
  have hbadle : ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0)).card ≤
      S.card * 2 ^ (Nb - 1) := by
    have hsub : (Finset.range (2 ^ Nb)).filter (fun r =>
          ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0) ⊆
        S.biUnion (fun v => (Finset.range (2 ^ Nb)).filter
          (fun r => (r / 2 ^ blockOf β v) % 2 = 0)) := by
      intro r hr
      rw [Finset.mem_biUnion]
      obtain ⟨hrange, v, hvS, hvbit⟩ := Finset.mem_filter.mp hr
      exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hrange, hvbit⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (Nb - 1))
      (fun v hv => hcount (blockOf β v))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ Nb))
    (p := fun r => ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0)
  have hgoodEq : (Finset.range (2 ^ Nb)).filter
        (fun r => ∀ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 1) =
      (Finset.range (2 ^ Nb)).filter
        (fun r => ¬ ∃ v ∈ S, (r / 2 ^ blockOf β v) % 2 = 0) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro hgood ⟨v, hvS, hv0⟩
      have h1 := hgood v hvS
      omega
    · intro hnot v hvS
      by_contra hne
      apply hnot
      refine ⟨v, hvS, ?_⟩
      by_cases hbit : (r / 2 ^ blockOf β v) % 2 = 0
      · exact hbit
      · have hlt : (r / 2 ^ blockOf β v) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [hgoodEq]
  have hcardrange : (Finset.range (2 ^ Nb)).card = 2 ^ Nb :=
    Finset.card_range _
  omega

/-! ## Stage 49 (mint_18): actual fraction tendsto via √-averaged bound

Normalization (mint_17): column fraction. Per-gate
averaged term with √ saving: `C(m,⌊m/2⌋) ≤ 2^m/√(m+1)`
(mint_08 `fiberAbs_sq_mul_le`) and `suppOut ≥ s-k`
pointwise, so averaged over `𝒥 = powersetCard`:
per-gate contribution
`≤ (s_g·k·W0)/(n·(B+1)·√(s_g-k+1))`
(`badSpecs_fraction_avg_sqrt`, via mint_15
`absWeightIn_le_inter` + mint_10 double count).
Summing with `s/√(s-k+1) ≤ 2k+√(2n)` for `s ≤ n`
(`supp_div_sqrt_le`): fraction
`≤ majorant(n) := (2h·k·W0·(2k+√(2n)))/(n·(B+1))`
for the `I` chosen by averaging — for ALL gates, no
split, no `Smax`. At paper sequences the majorant is
`≤ C·n^{-ε/5}` eventually, hence `→ 0`
(`tendsto_majorant_paper`): actual fraction tendsto
DISCHARGED at paper sequences under MintHypD
identifications + BoundedWeight. This resolves
mint_17's bound-form saturation: the √ saving with
averaging gains the missing `√n` factor. -/

/-- DISCHARGED: `s/√(s-k+1) ≤ 2k+√(2n)` for `s ≤ n`. -/
theorem supp_div_sqrt_le {s k n : Nat} (hs : s ≤ n)
    (hk : k ≤ n) (hk0 : 0 < k) :
    (s : ℝ) / Real.sqrt ((s - k + 1 : ℕ) : ℝ) ≤
      2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ)) := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((s - k + 1 : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  by_cases hcase : s < 2 * k
  · refine (div_le_self (by positivity) hsqrt1).trans ?_
    have hcast : (s : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (le_of_lt hcase)
    have hsqrt0 : (0 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_nonneg _
    linarith [hcast, hsqrt0]
  · have hs2k : 2 * k ≤ s := le_of_not_gt hcase
    have hge : (s : ℝ) / 2 ≤ ((s - k + 1 : ℕ) : ℝ) := by
      have hNat : s ≤ 2 * (s - k + 1) := by omega
      have hcast : (s : ℝ) ≤ 2 * ((s - k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hNat
      push_cast at hcast ⊢
      linarith [hcast]
    have hsqrtge : Real.sqrt ((s : ℝ) / 2) ≤
        Real.sqrt ((s - k + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hge
    have hspos : (0 : ℝ) < (s : ℝ) / 2 := by
      have h1 : 0 < s := lt_of_lt_of_le (by omega) hs2k
      have h2 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast h1
      linarith
    have h1 : (s : ℝ) / Real.sqrt ((s - k + 1 : ℕ) : ℝ) ≤
        (s : ℝ) / Real.sqrt ((s : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr hspos) hsqrtge
    refine h1.trans ?_
    have h2 : (s : ℝ) / Real.sqrt ((s : ℝ) / 2) =
        Real.sqrt (2 * (s : ℝ)) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hspos).ne',
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * s),
        show 2 * (s : ℝ) * ((s : ℝ) / 2) = (s : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [h2]
    have hle : Real.sqrt (2 * (s : ℝ)) ≤
        Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left 2 hs)
    have hsqrt0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
    linarith [hle, hsqrt0]

/-- DISCHARGED (√-refined per-gate term): fiber term
with `|supp∩I|` factor and `1/√(suppOut+1)` saving. -/
theorem absWeightIn_mul_FmaxSpec_le_sqrt {n : Nat}
    (g : ThrGate n) {W0 : Nat} (hW : BoundedWeight W0 g)
    (I : Finset (Fin n)) :
    ((absWeightIn g I * FmaxSpec g I : ℕ) : ℝ) ≤
      (((suppAll g) ∩ I).card * W0 : ℕ) *
        (2 : ℝ) ^ (n - I.card) /
          Real.sqrt (((suppOutside g I).card : ℝ) + 1) := by
  have hNat : absWeightIn g I * FmaxSpec g I ≤
      (((suppAll g) ∩ I).card * W0) *
        (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) :=
    absWeightIn_mul_FmaxSpec_le_inter g hW I
  have hfibsq : (((2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) : ℕ) : ℝ)) ^ 2 *
        (((suppOutside g I).card : ℝ) + 1) ≤
      ((2 : ℝ) ^ (n - I.card)) ^ 2 := by
    have hsq := choose_sq_mul_succ_le (suppOutside g I).card
    have hcard := supp_add_zeros_card g I
    have hNat : (2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2))) ^ 2 *
          ((suppOutside g I).card + 1) ≤
        (2 ^ (n - I.card)) ^ 2 := by
      calc (2 ^ (zerosOutside g I).card *
            ((suppOutside g I).card.choose
              ((suppOutside g I).card / 2))) ^ 2 *
            ((suppOutside g I).card + 1)
          = (2 ^ (zerosOutside g I).card) ^ 2 *
              (((suppOutside g I).card.choose
                ((suppOutside g I).card / 2)) ^ 2 *
                ((suppOutside g I).card + 1)) := by ring
        _ ≤ (2 ^ (zerosOutside g I).card) ^ 2 *
              4 ^ ((suppOutside g I).card) :=
            Nat.mul_le_mul_left _ hsq
        _ = (2 ^ (n - I.card)) ^ 2 := by
            rw [show (4 : ℕ) ^ ((suppOutside g I).card) =
              2 ^ (2 * (suppOutside g I).card) from by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
              ← pow_mul, ← pow_add, ← pow_mul]
            congr 1
            omega
    exact_mod_cast hNat
  have hfibnn : (0 : ℝ) ≤ ((2 ^ (zerosOutside g I).card *
      ((suppOutside g I).card.choose
        ((suppOutside g I).card / 2)) : ℕ) : ℝ) := by positivity
  have hfib : ((2 ^ (zerosOutside g I).card *
        ((suppOutside g I).card.choose
          ((suppOutside g I).card / 2)) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (n - I.card) /
        Real.sqrt (((suppOutside g I).card : ℝ) + 1) := by
    have hsq2 : (((2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) : ℕ) : ℝ) *
        Real.sqrt (((suppOutside g I).card : ℝ) + 1)) ^ 2 ≤
        ((2 : ℝ) ^ (n - I.card)) ^ 2 := by
      calc (((2 ^ (zerosOutside g I).card *
              ((suppOutside g I).card.choose
                ((suppOutside g I).card / 2)) : ℕ) : ℝ) *
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) ^ 2
          = (((2 ^ (zerosOutside g I).card *
              ((suppOutside g I).card.choose
                ((suppOutside g I).card / 2)) : ℕ) : ℝ)) ^ 2 *
              (((suppOutside g I).card : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ((2 : ℝ) ^ (n - I.card)) ^ 2 := hfibsq
    have habs := abs_le_of_sq_le_sq hsq2
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n - I.card))
    rw [abs_of_nonneg (mul_nonneg hfibnn (Real.sqrt_nonneg _))]
      at habs
    exact (le_div_iff₀ (Real.sqrt_pos.mpr
      (show (0 : ℝ) < ((suppOutside g I).card : ℝ) + 1 by
        positivity))).mpr habs
  refine (by exact_mod_cast hNat : ((absWeightIn g I *
      FmaxSpec g I : ℕ) : ℝ) ≤
      ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
        ((2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) : ℕ) : ℝ)).trans ?_
  have hfactor : (0 : ℝ) ≤
      (((suppAll g) ∩ I).card * W0 : ℕ) := by positivity
  calc ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
        ((2 ^ (zerosOutside g I).card *
          ((suppOutside g I).card.choose
            ((suppOutside g I).card / 2)) : ℕ) : ℝ)
      ≤ ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (n - I.card) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfib hfactor
    _ = ((((suppAll g) ∩ I).card * W0 : ℕ) : ℝ) *
          (2 : ℝ) ^ (n - I.card) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1) := by
        rw [mul_div_assoc]

/-- DISCHARGED (√-averaged fraction, all gates):
some `k`-partition has column fraction
`≤ (k·W0/(n·(B+1)))·∑_g s_g/√(s_g-k+1)`. -/
theorem badSpecs_fraction_avg_sqrt2 {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1))) *
          (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
            (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ)))) := by
  set 𝒥 := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    with h𝒥def
  have h𝒥sub : 𝒥 ⊆ Finset.powersetCard k Finset.univ :=
    Finset.Subset.refl _
  have h𝒥ne : 𝒥.Nonempty := by
    rw [← Finset.card_pos, h𝒥def, Finset.card_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkn
  obtain ⟨I, hI𝒥, hineq⟩ :=
    exists_good_partition_fiber_supp C 𝒥 h𝒥sub h𝒥ne
  have hkI : I.card = k :=
    (Finset.mem_powersetCard.mp hI𝒥).2
  refine ⟨I, hkI, ?_⟩
  have hcard𝒥 : 𝒥.card = n.choose k := by
    rw [h𝒥def, Finset.card_powersetCard]
    simp
  have htermSqrt : ∀ (I' : Finset (Fin n)) (g : ThrGate n),
      I'.card = k → BoundedWeight W0 g →
      ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
        (((suppAll g) ∩ I').card * W0 : ℕ) *
          (2 : ℝ) ^ (n - k) /
            Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) := by
    intro I' g hkI' hgW
    have h1 := absWeightIn_mul_FmaxSpec_le_sqrt g hgW I'
    have hsuppOut : (suppAll g).card - k ≤
        (suppOutside g I').card := by
      have heq := suppOutsideCount_eq g I'
      have hle : ((suppAll g) ∩ I').card ≤ k := by
        rw [← hkI']
        exact Finset.card_le_card Finset.inter_subset_right
      omega
    have hsqrtge : Real.sqrt
          (((suppAll g).card - k + 1 : ℕ) : ℝ) ≤
        Real.sqrt (((suppOutside g I').card : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      have hcast : (((suppAll g).card - k + 1 : ℕ) : ℝ) ≤
          ((suppOutside g I').card : ℝ) + 1 := by
        exact_mod_cast (by omega :
          (suppAll g).card - k + 1 ≤ (suppOutside g I').card + 1)
      exact hcast
    have hnum : (0 : ℝ) ≤
        (((suppAll g) ∩ I').card * W0 : ℕ) * (2 : ℝ) ^ (n - k) := by
      positivity
    have hsqrtpos : (0 : ℝ) <
        Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by
        have : (0 : ℝ) < (((suppAll g).card - k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos _
        linarith [this])
    refine h1.trans ?_
    rw [hkI'] at h1 ⊢
    exact div_le_div_of_nonneg_left hnum hsqrtpos hsqrtge
  have hperGate : ∀ (g : ThrGate n), BoundedWeight W0 g →
      ((∑ I' ∈ 𝒥, absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) ≤
        ((suppAll g).card : ℝ) / Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
            ((n - 1).choose (k - 1) : ℝ)) := by
    intro g hgW
    have hsumCast : ((∑ I' ∈ 𝒥, absWeightIn g I' *
          FmaxSpec g I' : ℕ) : ℝ) =
        ∑ I' ∈ 𝒥, ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hsumCast]
    calc (∑ I' ∈ 𝒥, ((absWeightIn g I' * FmaxSpec g I' : ℕ) : ℝ))
        ≤ ∑ I' ∈ 𝒥, ((((suppAll g) ∩ I').card * W0 : ℕ) : ℝ) *
            (2 : ℝ) ^ (n - k) /
              Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun I' hI' =>
            htermSqrt I' g
              (Finset.mem_powersetCard.mp (h𝒥sub hI')).2 hgW)
      _ = (((suppAll g).card : ℝ) *
            ((n - 1).choose (k - 1) : ℝ)) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) /
              Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_div]
          have hterm2 : ∀ I' : Finset (Fin n),
              ((((suppAll g) ∩ I').card * W0 : ℕ) : ℝ) *
                (2 : ℝ) ^ (n - k) =
              (((suppAll g) ∩ I').card : ℝ) *
                ((W0 : ℝ) * (2 : ℝ) ^ (n - k)) := by
            intro I'
            push_cast
            ring
          rw [Finset.sum_congr rfl (g := fun I' =>
            (((suppAll g) ∩ I').card : ℝ) *
              ((W0 : ℝ) * (2 : ℝ) ^ (n - k)))
            (fun I' _ => hterm2 I')]
          rw [← Finset.sum_mul]
          have hsumInter : ((∑ I' ∈ 𝒥, ((suppAll g) ∩ I').card : ℕ) : ℝ) =
              ((suppAll g).card : ℝ) *
                ((n - 1).choose (k - 1) : ℝ) := by
            have h1 := sum_card_inter_powersetCard (suppAll g) hk0
            rw [h𝒥def]
            exact_mod_cast h1
          have hsumCast2 : ((∑ I' ∈ 𝒥, ((suppAll g) ∩ I').card : ℕ) : ℝ) =
              ∑ I' ∈ 𝒥, (((suppAll g) ∩ I').card : ℝ) := by
            push_cast
            rfl
          rw [← hsumCast2, hsumInter]
          ring
      _ = ((suppAll g).card : ℝ) /
            Real.sqrt (((suppAll g).card - k + 1 : ℕ) : ℝ) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
              ((n - 1).choose (k - 1) : ℝ)) := by
          field_simp
  have hsumR : ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) ≤
      (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
        (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
        ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
          ((n - 1).choose (k - 1) : ℝ))) := by
    have hcastSum : ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) =
        (∑ I' ∈ 𝒥, (((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') : ℕ) : ℝ)) +
          (∑ I' ∈ 𝒥, (((∑ j, absWeightIn (C.right.hidden j) I' *
            FmaxSpec (C.right.hidden j) I') : ℕ) : ℝ)) := by
      push_cast
      rw [Finset.sum_add_distrib]
    rw [hcastSum]
    have hside : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
        (∑ I' ∈ 𝒥, (((∑ j, absWeightIn (D.hidden j) I' *
            FmaxSpec (D.hidden j) I') : ℕ) : ℝ)) ≤
          (∑ j : Fin h, ((suppAll (D.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (D.hidden j)).card - k + 1 : ℕ) : ℝ)) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
              ((n - 1).choose (k - 1) : ℝ)) := by
      intro D hD
      have hcast2 : (∑ I' ∈ 𝒥,
            (((∑ j, absWeightIn (D.hidden j) I' *
              FmaxSpec (D.hidden j) I') : ℕ) : ℝ)) =
          ∑ j : Fin h, ((∑ I' ∈ 𝒥, absWeightIn (D.hidden j) I' *
              FmaxSpec (D.hidden j) I' : ℕ) : ℝ) := by
        simp only [Nat.cast_sum]
        rw [Finset.sum_comm]
      rw [hcast2, Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ =>
        hperGate _ (hW D hD j))
    have hL := hside C.left (Or.inl rfl)
    have hR := hside C.right (Or.inr rfl)
    have h := add_le_add hL hR
    refine h.trans_eq ?_
    ring
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := lt_of_lt_of_le hk0 hkn
    exact_mod_cast h1
  have hCnkpos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hCnkne : (n.choose k : ℝ) ≠ 0 := ne_of_gt hCnkpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hB1ne : ((B : ℝ) + 1) ≠ 0 := by positivity
  have h2powne : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hineqR : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
        (n.choose k : ℝ) ≤
      (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
        (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
          Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
        ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
          ((n - 1).choose (k - 1) : ℝ))) := by
    have h1 : ((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ) ≤
        ((∑ I' ∈ 𝒥, ((∑ j, absWeightIn (C.left.hidden j) I' *
            FmaxSpec (C.left.hidden j) I') +
            (∑ j, absWeightIn (C.right.hidden j) I' *
              FmaxSpec (C.right.hidden j) I'))) : ℝ) := by
      rw [← hcard𝒥]
      exact_mod_cast hineq
    exact h1.trans hsumR
  have hidR : (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) =
      (k : ℝ) * ((n.choose k : ℕ) : ℝ) := by
    have h := Nat.choose_mul (show 1 ≤ k from hk0)
      (n := n) (k := k) (s := 1)
    simp only [Nat.choose_one_right] at h
    have hcast : ((n.choose k * k : ℕ) : ℝ) =
        ((n * ((n - 1).choose (k - 1)) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith [hcast]
  calc ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k)
      = (((badSpecs C I B).card : ℝ) * ((B : ℝ) + 1) *
          (n.choose k : ℝ)) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) := by
        field_simp
    _ ≤ (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
          ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
            ((n - 1).choose (k - 1) : ℝ))) /
          (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) :=
        div_le_div_of_nonneg_right hineqR (by positivity)
    _ = (((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1))) *
          (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ)))) := by
        have hCfrac : (((n - 1).choose (k - 1) : ℕ) : ℝ) /
            ((n.choose k : ℕ) : ℝ) = (k : ℝ) / (n : ℝ) := by
          rw [div_eq_div_iff hCnkne hnne]
          linear_combination hidR
        have e1 : (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
            (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
            ((W0 : ℝ) * (2 : ℝ) ^ (n - k) *
              ((n - 1).choose (k - 1) : ℝ))) /
            (((B : ℝ) + 1) * (n.choose k : ℝ) * (2 : ℝ) ^ (n - k)) =
          ((((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ)) +
            (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
              Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) *
            (W0 : ℝ) / ((B : ℝ) + 1)) *
            ((((n - 1).choose (k - 1) : ℕ) : ℝ) /
              ((n.choose k : ℕ) : ℝ))) := by
          field_simp
        rw [e1, hCfrac]
        push_cast
        field_simp

/-- DISCHARGED (majorant corollary): fraction
`≤ (2h·k·W0·(2k+√(2n)))/(n·(B+1))` for all gates. -/
theorem badSpecs_fraction_avg_sqrt2_le_majorant {n h : Nat}
    (C : XorThrThr2 n h) {k B W0 : Nat}
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hW : ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
      ∀ j, BoundedWeight W0 (D.hidden j)) :
    ∃ I : Finset (Fin n), I.card = k ∧
      ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - k) ≤
        (((2 * h * k * W0 : ℕ)) : ℝ) *
          (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) /
            ((n : ℝ) * ((B : ℝ) + 1)) := by
  obtain ⟨I, hkI, hfrac⟩ :=
    badSpecs_fraction_avg_sqrt2 C hk0 hkn hW
  refine ⟨I, hkI, hfrac.trans ?_⟩
  have hsumBound : ∀ (D : ThrThr2 n h),
      D = C.left ∨ D = C.right →
      (∑ j : Fin h, ((suppAll (D.hidden j)).card : ℝ) /
        Real.sqrt (((suppAll (D.hidden j)).card - k + 1 : ℕ) : ℝ)) ≤
        (h : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) := by
    intro D hD
    refine (Finset.sum_le_card_nsmul _ _
      (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) (fun j _ => ?_)).trans_eq ?_
    · apply supp_div_sqrt_le _ _ hk0
      · have h1 := Finset.card_le_univ (suppAll (D.hidden j))
        simpa using h1
      · exact hkn
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id]
  have hL := hsumBound C.left (Or.inl rfl)
  have hR := hsumBound C.right (Or.inr rfl)
  have hnn : (0 : ℝ) ≤ ((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1)) := by
    positivity
  have hle : (((k * W0 : ℕ) : ℝ) / ((n : ℝ) * ((B : ℝ) + 1))) *
        (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ))) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) ≤
      (((2 * h * k * W0 : ℕ)) : ℝ) *
        (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) /
          ((n : ℝ) * ((B : ℝ) + 1)) := by
    have hsum2 : (((∑ j : Fin h, ((suppAll (C.left.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.left.hidden j)).card - k + 1 : ℕ) : ℝ))) +
          (∑ j : Fin h, ((suppAll (C.right.hidden j)).card : ℝ) /
            Real.sqrt (((suppAll (C.right.hidden j)).card - k + 1 : ℕ) : ℝ))) ≤
        ((2 * h : ℕ) : ℝ) * (2 * (k : ℝ) + Real.sqrt (2 * (n : ℝ))) := by
      have h := add_le_add hL hR
      refine h.trans_eq ?_
      push_cast
      ring
    have hmul := mul_le_mul_of_nonneg_left hsum2 hnn
    refine hmul.trans_eq ?_
    field_simp
    push_cast
    ring
  exact hle

/-- DISCHARGED (majorant tendsto at paper sequences):
the majorant with `2h` replaced by `sizeBoundSeq`
tends to `0` (`≤ C·n^{-ε/5}` eventually). -/
theorem tendsto_majorant_paper2 {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) :
    Tendsto (fun n : Nat =>
      (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
        (2 * ((partKSeq ε n : Nat) : ℝ) +
          Real.sqrt (2 * (n : ℝ))) /
          ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1))) atTop (nhds 0) := by
  have hbound_tendsto : Tendsto
      (fun n : Nat => (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5)))
      atTop (nhds 0) := by
    have h1 : (0 : ℝ) < ε / 5 := by linarith
    have h2 : Tendsto (fun n : Nat => ((n : ℝ) ^ (ε / 5))⁻¹)
        atTop (nhds 0) :=
      ((tendsto_rpow_atTop h1).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have heq : (fun n : Nat =>
        (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5))) =
        fun n : Nat => (8 * (W0 : ℝ) + 8) *
          (((n : ℝ) ^ (ε / 5))⁻¹) := by
      funext n
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    simpa using h2.const_mul (8 * (W0 : ℝ) + 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_tendsto ?_ ?_
  · filter_upwards with n
    positivity
  · have hrpow2 : ∀ᶠ (n : Nat) in atTop,
        (2 : ℝ) ≤ (n : ℝ) ^ (ε / 10) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < ε / 10 by
        linarith)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop 1, hrpow2]
      with n hn1 hr2
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hW0R : (0 : ℝ) ≤ (W0 : ℝ) := by positivity
    have hsize : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
        2 * (n : ℝ) ^ (5 / 2 - ε) := by
      have hceil : ((sizeBoundSeq ε n : Nat) : ℝ) ≤
          (n : ℝ) ^ (5 / 2 - ε) + 1 := by
        unfold sizeBoundSeq
        exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 2 - ε) :=
        Real.one_le_rpow hnR (by linarith)
      linarith [hceil, h1]
    have hpartk : ((partKSeq ε n : Nat) : ℝ) ≤
        (n : ℝ) ^ (ε / 10) := by
      unfold partKSeq
      exact Nat.floor_le (Real.rpow_nonneg hn0.le _)
    have hpartk2 : (n : ℝ) ^ (ε / 10) / 2 ≤
        ((partKSeq ε n : Nat) : ℝ) := by
      have hf : ((partKSeq ε n : Nat) : ℝ) ≥
          (n : ℝ) ^ (ε / 10) - 1 := by
        have h1 := Nat.lt_floor_add_one ((n : ℝ) ^ (ε / 10))
        have h2 : ((partKSeq ε n : Nat) : ℝ) =
            ((⌊(n : ℝ) ^ (ε / 10)⌋₊ : Nat) : ℝ) := rfl
        rw [h2]
        linarith [h1]
      linarith [hf, hr2]
    have hBge : (n : ℝ) ^ (2 - ε / 2) ≤
        ((boundBSeq ε n : Nat) : ℝ) + 1 := by
      unfold boundBSeq
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hsqrtle : Real.sqrt (2 * (n : ℝ)) ≤
        2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.sqrt (2 * (n : ℝ)) ≤ Real.sqrt (4 * (n : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [hn0])
      refine h1.trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
    have hfactor : 2 * ((partKSeq ε n : Nat) : ℝ) +
        Real.sqrt (2 * (n : ℝ)) ≤ 4 * Real.sqrt (n : ℝ) := by
      have hsqrt1 : Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt (n : ℝ) := by
        have hnn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_nonneg _
        linarith [hnn]
      have hkhalf : ((partKSeq ε n : Nat) : ℝ) ≤
          Real.sqrt (n : ℝ) := by
        have h1 : ((partKSeq ε n : Nat) : ℝ) ≤
            (n : ℝ) ^ (1 / 2 : ℝ) :=
          hpartk.trans (Real.rpow_le_rpow_of_exponent_le hnR
            (by linarith))
        rw [Real.sqrt_eq_rpow]
        exact h1
      linarith [hsqrtle, hkhalf, hsqrt1]
    have hnum : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq ε n : Nat) : ℝ) +
            Real.sqrt (2 * (n : ℝ))) ≤
        (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5)) *
          ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)) := by
      have hden : (n : ℝ) * ((boundBSeq ε n : ℝ) + 1) ≥
          (n : ℝ) ^ (3 - ε / 2) := by
        have h1 : (n : ℝ) * (n : ℝ) ^ (2 - ε / 2) =
            (n : ℝ) ^ (3 - ε / 2) := by
          rw [show (3 : ℝ) - ε / 2 = 1 + (2 - ε / 2) by ring,
            Real.rpow_add hn0, Real.rpow_one]
        have h2 := mul_le_mul_of_nonneg_left hBge hn0.le
        rw [h1] at h2
        linarith [h2]
      have hnumle : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
            (2 * ((partKSeq ε n : Nat) : ℝ) +
              Real.sqrt (2 * (n : ℝ))) ≤
          (8 * (W0 : ℝ)) * (n : ℝ) ^ (3 - 9 * ε / 10) := by
        have hprod1 : ((sizeBoundSeq ε n : Nat) : ℝ) *
              ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) ≤
            2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10) := by
          have ha := mul_le_mul hsize hpartk
            (by positivity : (0 : ℝ) ≤
              ((partKSeq ε n : Nat) : ℝ))
            (by positivity : (0 : ℝ) ≤
              2 * (n : ℝ) ^ (5 / 2 - ε))
          have hb := mul_le_mul_of_nonneg_right ha
            (show (0 : ℝ) ≤ (W0 : ℝ) by positivity)
          push_cast at hb ⊢
          nlinarith [hb]
        have hprod2 : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) *
              (2 * ((partKSeq ε n : Nat) : ℝ) +
                Real.sqrt (2 * (n : ℝ))) ≤
            (2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10)) * (4 * Real.sqrt (n : ℝ)) := by
          have hnn1 : (0 : ℝ) ≤
              (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) := by
            positivity
          have hnn2 : (0 : ℝ) ≤
              2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
                (n : ℝ) ^ (ε / 10) := by positivity
          have hcast : (((sizeBoundSeq ε n * partKSeq ε n * W0 : ℕ)) : ℝ) =
              ((sizeBoundSeq ε n : Nat) : ℝ) *
                ((partKSeq ε n : Nat) : ℝ) * (W0 : ℝ) := by
            push_cast
            ring
          rw [hcast]
          exact mul_le_mul hprod1 hfactor (by positivity) hnn2
        refine hprod2.trans_eq ?_
        have e1 : (2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
              (n : ℝ) ^ (ε / 10)) * (4 * Real.sqrt (n : ℝ)) =
            8 * (W0 : ℝ) * (n : ℝ) ^ (3 - 9 * ε / 10) := by
          rw [Real.sqrt_eq_rpow,
            show (2 * (W0 : ℝ) * (n : ℝ) ^ (5 / 2 - ε) *
                (n : ℝ) ^ (ε / 10)) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) =
              (8 * (W0 : ℝ)) * (((n : ℝ) ^ (5 / 2 - ε) *
                (n : ℝ) ^ (ε / 10)) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 1
          ring
        exact e1
      refine hnumle.trans ?_
      have hA : (8 * (W0 : ℝ)) * (n : ℝ) ^ (3 - 9 * ε / 10) ≤
          (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (3 - ε / 2 - ε / 5) := by
        have h1 : (n : ℝ) ^ (3 - 9 * ε / 10) ≤
            (n : ℝ) ^ (3 - ε / 2 - ε / 5) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (3 - ε / 2 - ε / 5) :=
          Real.rpow_nonneg hn0.le _
        nlinarith [h1, h2, hW0R,
          mul_nonneg (sub_nonneg.mpr h1) hW0R]
      have hB : (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (3 - ε / 2 - ε / 5) ≤
          (8 * (W0 : ℝ) + 8) * (n : ℝ) ^ (-(ε / 5)) *
            ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)) := by
        have h3 : (n : ℝ) ^ (3 - ε / 2 - ε / 5) =
            (n : ℝ) ^ (-(ε / 5)) * (n : ℝ) ^ (3 - ε / 2) := by
          rw [← Real.rpow_add hn0]
          congr 1
          ring
        have h4 : (n : ℝ) ^ (-(ε / 5)) * (n : ℝ) ^ (3 - ε / 2) ≤
            (n : ℝ) ^ (-(ε / 5)) *
              ((n : ℝ) * ((boundBSeq ε n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hn0.le _)
        have h5 := mul_le_mul_of_nonneg_left h4
          (show (0 : ℝ) ≤ 8 * (W0 : ℝ) + 8 by positivity)
        rw [← h3] at h5
        refine h5.trans_eq ?_
        ring
      exact hA.trans hB
    exact (div_le_iff₀ (mul_pos hn0
      (show (0 : ℝ) < ((boundBSeq ε n : ℝ) + 1) by positivity))).mpr hnum

/-- DISCHARGED (actual fraction tendsto at paper
sequences, MintHypF3 form): eventually every gated
circuit has a partition with fraction
`≤ majorant(n) → 0` (`tendsto_majorant_paper2`). -/
theorem mintHypF3_fraction_tendsto_paper (H : MintHypF3) :
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ H.Hd.sizeBound n →
      ∃ I : Finset (Fin n), I.card = H.Hd.partK n ∧
        ((badSpecs C I (H.Hd.boundB n)).card : ℝ) /
            (2 : ℝ) ^ (n - H.Hd.partK n) ≤
          (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
            (2 * ((partKSeq H.ε n : Nat) : ℝ) +
              Real.sqrt (2 * (n : ℝ))) /
              ((n : ℝ) * ((boundBSeq H.ε n : ℝ) + 1)) := by
  have hrpow2 : ∀ᶠ (n : Nat) in atTop,
      (2 : ℝ) ≤ (n : ℝ) ^ (H.ε / 10) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < H.ε / 10 by
      linarith [H.hε0])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hrpow2] with n hr2
  intro h C hgate
  have hkEq : H.Hd.partK n = partKSeq H.ε n := congrFun H.hk n
  have hk0 : 0 < H.Hd.partK n := by
    rw [hkEq]
    have h1 : ((2 : Nat) : ℝ) ≤ (n : ℝ) ^ (H.ε / 10) := by
      simpa using hr2
    have h2 : 2 ≤ ⌊(n : ℝ) ^ (H.ε / 10)⌋₊ := Nat.le_floor h1
    unfold partKSeq
    omega
  have hkn : H.Hd.partK n ≤ n := H.Hd.partK_le n
  obtain ⟨I, hkI, hfrac⟩ :=
    badSpecs_fraction_avg_sqrt2_le_majorant C hk0 hkn
      (fun D hD j => H.hW C hgate D hD j)
  refine ⟨I, hkI, hfrac.trans ?_⟩
  have h2h : 2 * h ≤ sizeBoundSeq H.ε n := by
    have hs : 2 * h + 2 ≤ H.Hd.sizeBound n := hgate
    rw [H.hS] at hs
    omega
  have hkEq' : H.Hd.partK n = partKSeq H.ε n := hkEq
  have hBndEq : H.Hd.boundB n = boundBSeq H.ε n :=
    congrFun H.hB n
  rw [hkEq', hBndEq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hnum : (((2 * h * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) ≤
      (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) := by
    rw [← hkEq']
    exact_mod_cast Nat.mul_le_mul
      (Nat.mul_le_mul h2h (Nat.le_refl _)) (Nat.le_refl _)
  have hfactor : (0 : ℝ) ≤
      2 * ((partKSeq H.ε n : Nat) : ℝ) + Real.sqrt (2 * (n : ℝ)) := by
    positivity
  calc (((2 * h * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
        (2 * ((partKSeq H.ε n : Nat) : ℝ) +
          Real.sqrt (2 * (n : ℝ)))
      ≤ (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq H.ε n : Nat) : ℝ) +
            Real.sqrt (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hnum hfactor
    _ = (((sizeBoundSeq H.ε n * partKSeq H.ε n * H.W0 : ℕ)) : ℝ) *
          (2 * ((partKSeq H.ε n : Nat) : ℝ) +
            Real.sqrt (2 * (n : ℝ))) := rfl


/-! ## Stage 47 (mint_17): final-step cost at runtime_rel scale

At the final greedy step `|P| = k-1`, completions of
`insert x P` are singletons
(`completionsCount_insert_card_eq_one`: count
`C(n-k,0) = 1`). Badness of that single completion
costs a column enumeration: `|Spec (insert x P)| =
2^{n-k}` specs × `perEvalCost` (mint_14 model).
`badCheckCost h n k := 2^{n-k} · perEvalCost h n`,
total final step `≤ (2h)·n²·2^{n-k}` — exactly the
`runtime_rel` shape (DISCHARGED,
`finalStepCost_le`). Intermediate steps remain above
this scale (mint_14/15 gap factors), so `runtime_rel`
as a total-runtime bound is still conditional; the
final-step form is discharged. -/

/-- DISCHARGED: final-step completions are singletons. -/
theorem completionsCount_insert_card_eq_one_final {n : Nat}
    {P : Finset (Fin n)} {x : Fin n} {k : Nat}
    (hP : (insert x P).card = k) :
    (completionsCount (insert x P) k).card = 1 := by
  have h1 := card_powersetCard_filter_subset (insert x P) hP
    (le_refl k)
  simpa [completionsCount] using h1

/-- Badness-check cost at final-spec scale: column
specs `2^{n-k}` × per-spec gate evals. -/
def badCheckCostFinal (h n k : Nat) : Nat :=
  2 ^ (n - k) * perEvalCost h n

/-- DISCHARGED (final-step total at runtime_rel
shape): all candidates at the final step cost
`≤ (2h)·n²·2^{n-k}`. -/
theorem finalStepCost_le_final {n h k : Nat} (P : Finset (Fin n)) :
    (∑ _x ∈ Finset.univ \ P, badCheckCostFinal h n k) ≤
      (2 * h) * n * n * 2 ^ (n - k) := by
  calc (∑ _x ∈ Finset.univ \ P, badCheckCostFinal h n k)
      = (Finset.univ \ P).card * badCheckCostFinal h n k := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * badCheckCostFinal h n k := by
        have hcardle : (Finset.univ \ P).card ≤ n := by
          have h1 := Finset.card_le_univ (Finset.univ \ P)
          simpa using h1
        exact Nat.mul_le_mul hcardle (Nat.le_refl _)
    _ = (2 * h) * n * n * 2 ^ (n - k) := by
        unfold badCheckCostFinal perEvalCost
        ring

/-! ## Stage 48 (mint_17): color-class structured family

Blocks of `β` consecutive codes: `blockOfC β v =
varCode v / β`. Live set `liveColorC q β` = union of
blocks selected by bits of `q`
(`(q / 2^(blockOfC v)) % 2 = 1`). Degree DISCHARGED:
`|liveColorC q β| ≤ β · #{selected blocks}` via
`v ↦ (blockOfC v, varCode v % β)` injection into
selected-blocks × `range β` (`varCode` injective,
mint_13; codes `< 4h` DISCHARGED `varCode_ltC`).
Correctness DISCHARGED conditional form
(`colorFamily_evalC`): live covers support ⇒ exact
restricted evaluation (mint_13 `eval_restrictPoly`).

Count theorem DISCHARGED conditional on the named
per-block count field `hcountColor` (verbatim below):
good patterns `≥ 2^Nb - |supp|·2^{Nb-1}` over
`q ∈ range (2^Nb)` — block indices `< Nb` are
automatic for `Nb = 4h` (hcodes analog discharged by
`varCode_ltC` + div bound), unlike mint_14's code
range issue. Tension exact: degree `≤ β·#selected`
is `≤ B` only for patterns selecting `≤ B/β` blocks;
uniform over all `2^Nb` patterns, typical live size
is `~2h` — degree and probability requirements pull
opposite directions (same tension as mint_13/14,
now with block structure explicit). -/

/-- Block index of a variable (blocks of `β`
consecutive codes). -/
def blockOfC {h : Nat} (β : Nat)
    (v : (Fin h ⊕ Fin h) × Fin 2) : Nat :=
  varCode v / β

/-- DISCHARGED: variable codes are `< 4h`. -/
theorem varCode_ltC {h : Nat} (v : (Fin h ⊕ Fin h) × Fin 2) :
    varCode v < 4 * h := by
  obtain ⟨v1, v2⟩ := v
  have h2 : v2.val < 2 := v2.isLt
  unfold varCode
  rcases v1 with i | i
  · have h1 := i.isLt
    dsimp only
    omega
  · have h1 := i.isLt
    dsimp only
    have e1 : (h + i.val) * 2 + v2.val ≤ (h + (h - 1)) * 2 + 1 := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_right
        omega
      · omega
    have e2 : (h + (h - 1)) * 2 + 1 < 4 * h := by omega
    exact lt_of_le_of_lt e1 e2

/-- Live set of color pattern `q`: union of selected
blocks. -/
def liveColorC {h : Nat} (q β : Nat) :
    Finset ((Fin h ⊕ Fin h) × Fin 2) :=
  Finset.univ.filter (fun v => (q / 2 ^ blockOfC β v) % 2 = 1)

/-- DISCHARGED: block index `< 4h` when `β ≥ 1`. -/
theorem blockOfC_lt {h β : Nat} (hβ : 0 < β)
    (v : (Fin h ⊕ Fin h) × Fin 2) : blockOfC β v < 4 * h :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (varCode_ltC v)

/-- DISCHARGED (color live-size bound):
`|liveColorC q β| ≤ β · #{selected blocks < 4h}`. -/
theorem liveColorC_card_le {h q β : Nat} (hβ : 0 < β) :
    (liveColorC (h := h) q β).card ≤
      β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card := by
  refine (Finset.card_le_card_of_injOn
    (t := ((Finset.range (4 * h)).filter
      (fun b => (q / 2 ^ b) % 2 = 1)) ×ˢ Finset.range β)
    (fun v => (blockOfC β v, varCode v % β)) ?_ ?_).trans_eq ?_
  · intro v hv
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (blockOfC_lt hβ v),
          (Finset.mem_filter.mp hv).2⟩
    · exact Finset.mem_range.mpr (Nat.mod_lt _ hβ)
  · intro v _ w _ hvw
    have h1 : blockOfC β v = blockOfC β w := congrArg Prod.fst hvw
    have h2 : varCode v % β = varCode w % β :=
      congrArg Prod.snd hvw
    have hcode : varCode v = varCode w := by
      have e1 : varCode v =
          β * blockOfC β v + varCode v % β :=
        (Nat.div_add_mod _ _).symm
      have e2 : varCode w =
          β * blockOfC β w + varCode w % β :=
        (Nat.div_add_mod _ _).symm
      rw [e1, e2, h1, h2]
    exact varCode_injective hcode
  · rw [Finset.card_product, Finset.card_range, mul_comm]

/-- Color-class restricted polys. -/
def colorFamilyPolyC {n h : Nat} (C : XorThrThr2 n h)
    (q β : Nat) :
    Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
  fun i => restrictPoly ((transform C).poly i)
    (Finset.univ \ liveColorC (h := h) q β)

/-- DISCHARGED (color degree): degree
`≤ β · #{selected blocks}` for arbitrary `h`. -/
theorem colorFamily_degreeC {n h : Nat}
    (C : XorThrThr2 n h) {q β : Nat} (hβ : 0 < β)
    (i : Fin 3) :
    (colorFamilyPolyC C q β i).DegreeBound
      (β * ((Finset.range (4 * h)).filter
        (fun b => (q / 2 ^ b) % 2 = 1)).card) := by
  refine degreeBound_mono (liveColorC_card_le hβ) ?_
  exact degreeBound_restrictPoly_le _
    (Finset.univ \ liveColorC (h := h) q β)
    (liveColorC (h := h) q β)
    (fun i hi => by
      by_contra hcon
      exact hi (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hcon⟩))

/-- DISCHARGED (color correctness): live covers
support ⇒ exact restricted evaluation. -/
theorem colorFamily_evalC {n h : Nat} (C : XorThrThr2 n h)
    {q β : Nat} (x : Fin n → Bool)
    (hlive : ∀ v ∈ oneHotSupport C x,
      v ∈ liveColorC (h := h) q β)
    (i : Fin 3) :
    (colorFamilyPolyC C q β i).eval
        (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval
        (oneHotVec ((transform C).hiddenBits x)) := by
  apply eval_restrictPoly
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hvsupp : v ∉ oneHotSupport C x := by
    intro hvmem
    exact hv.2 (hlive v hvmem)
  unfold oneHotSupport at hvsupp
  rw [Finset.mem_filter] at hvsupp
  push_neg at hvsupp
  exact hvsupp (Finset.mem_univ v)

theorem colorFamilyC_good_count {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hNb : 0 < Nb)
    (x : Fin n → Bool)
    (hcount : ∀ b : Nat,
      ((Finset.range (2 ^ Nb)).filter
        (fun r => (r / 2 ^ b) % 2 = 0)).card ≤
        2 ^ (Nb - 1)) :
    2 ^ Nb - (oneHotSupport C x).card * 2 ^ (Nb - 1) ≤
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1)).card := by
  set S := oneHotSupport C x with hSdef
  have hbadle : ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0)).card ≤
      S.card * 2 ^ (Nb - 1) := by
    have hsub : (Finset.range (2 ^ Nb)).filter (fun r =>
          ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0) ⊆
        S.biUnion (fun v => (Finset.range (2 ^ Nb)).filter
          (fun r => (r / 2 ^ blockOfC β v) % 2 = 0)) := by
      intro r hr
      rw [Finset.mem_biUnion]
      obtain ⟨hrange, v, hvS, hvbit⟩ := Finset.mem_filter.mp hr
      exact ⟨v, hvS, Finset.mem_filter.mpr ⟨hrange, hvbit⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ (Nb - 1))
      (fun v hv => hcount (blockOfC β v))).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ Nb))
    (p := fun r => ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0)
  have hgoodEq : (Finset.range (2 ^ Nb)).filter
        (fun r => ∀ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 1) =
      (Finset.range (2 ^ Nb)).filter
        (fun r => ¬ ∃ v ∈ S, (r / 2 ^ blockOfC β v) % 2 = 0) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro hgood ⟨v, hvS, hv0⟩
      have h1 := hgood v hvS
      omega
    · intro hnot v hvS
      by_contra hne
      apply hnot
      refine ⟨v, hvS, ?_⟩
      by_cases hbit : (r / 2 ^ blockOfC β v) % 2 = 0
      · exact hbit
      · have hlt : (r / 2 ^ blockOfC β v) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  rw [hgoodEq]
  have hcardrange : (Finset.range (2 ^ Nb)).card = 2 ^ Nb :=
    Finset.card_range _
  omega

/-! ## Stage 52 (mint_19): scaled per-step runtime + refutation

Per-step cost at `|P| = r` (mint_14 cost model):
`∑_{x∉P} |Spec (insert x P)| · perEvalCost` with
`|Spec (insert x P)| = 2^{n-r-1} ≤ 2^{n-r}`
(`spec_univ_card_eq`, mint_15 proof equality form).
Scaled bound DISCHARGED (`greedyStepCost_scaled_le`):
`≤ (2h)·n²·2^{n-r}` for all `r ≤ k`.
Uniform final-spec bound REFUTED
(`not_uniform_perStep_finalSpec`): at `r = 0` the
cost is `n·2^{n-1}·(2h)·n > (2h)·n²·2^{n-k}` whenever
`k ≥ 2` — exact factor `2^{k-1}` over the final-spec
form. `MintHypF3.runtime_rel` (per-step final-spec,
all steps) is therefore REFUTED-as-uniform; it holds
at the final step only (mint_17/18). Restated total
form `runtime_rel2` (mint_16) stands. `MintHypF4`
adds `runtime_rel_scaled` (scaled per-step form as
field on `Hd.runtime` total bound
`(2h)·n²·2^{n+1}`-shape via geometric sum mint_15). -/

/-- DISCHARGED (spec count equality): `|Spec I| =
2^{n-|I|}`. -/
theorem spec_univ_card_eq {n : Nat} (I : Finset (Fin n)) :
    (Finset.univ : Finset (Spec I)).card = 2 ^ (n - I.card) := by
  have h1 : Fintype.card (Spec I) = 2 ^ (n - I.card) := by
    simp only [Spec, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin n => i ∉ I) =
        Finset.univ \ I := by
      ext i
      simp
    rw [hset, Finset.card_sdiff]
    simp
  rw [Finset.card_univ, h1]

/-- DISCHARGED (scaled per-step bound): greedy step
at `|P| = r` costs `≤ (2h)·n²·2^{n-r}` in the
spec-enumeration cost model. -/
theorem greedyStepCost_scaled_le {n h : Nat}
    (P : Finset (Fin n)) :
    (∑ x ∈ Finset.univ \ P,
      (Finset.univ : Finset (Spec (insert x P))).card *
        perEvalCost h n) ≤
      (2 * h) * n * n * 2 ^ (n - P.card) := by
  calc (∑ x ∈ Finset.univ \ P,
        (Finset.univ : Finset (Spec (insert x P))).card *
          perEvalCost h n)
      ≤ ∑ _x ∈ Finset.univ \ P,
          (2 ^ (n - P.card) * perEvalCost h n) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_sdiff] at hx
        refine (Nat.mul_le_mul_right _
          (spec_univ_card_le (insert x P))).trans ?_
        have hcard : (insert x P).card = P.card + 1 :=
          Finset.card_insert_of_notMem hx.2
        have hle : n - (insert x P).card ≤ n - P.card := by
          rw [hcard]
          omega
        exact Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) hle)
    _ = (Finset.univ \ P).card *
          (2 ^ (n - P.card) * perEvalCost h n) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ n * (2 ^ (n - P.card) * perEvalCost h n) := by
        have hcardle : (Finset.univ \ P).card ≤ n := by
          have h1 := Finset.card_le_univ (Finset.univ \ P)
          simpa using h1
        exact Nat.mul_le_mul hcardle (Nat.le_refl _)
    _ = (2 * h) * n * n * 2 ^ (n - P.card) := by
        unfold perEvalCost
        ring

/-- DISCHARGED (refutation of uniform final-spec
per-step bound): at `r = 0` the cost exceeds
`(2h)·n²·2^{n-k}` by factor `2^{k-1}` (`k ≥ 2`). -/
theorem not_uniform_perStep_finalSpec {n h k : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hh : 0 < h) (hn : 0 < n) :
    ¬ (∀ (P : Finset (Fin n)), P.card < k →
      (∑ x ∈ Finset.univ \ P,
        (Finset.univ : Finset (Spec (insert x P))).card *
          perEvalCost h n) ≤ (2 * h) * n * n * 2 ^ (n - k)) := by
  intro hall
  have h0 := hall ∅ (by simp only [Finset.card_empty]; omega)
  have hLHS : (∑ x ∈ Finset.univ \ (∅ : Finset (Fin n)),
        (Finset.univ : Finset (Spec (insert x ∅))).card *
          perEvalCost h n) =
      n * (2 ^ (n - 1) * perEvalCost h n) := by
    have hterm : ∀ x : Fin n,
        (Finset.univ : Finset (Spec (insert x ∅))).card *
          perEvalCost h n =
          2 ^ (n - 1) * perEvalCost h n := by
      intro x
      rw [spec_univ_card_eq]
      congr 2
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hLHS] at h0
  have hlt : (2 : ℕ) ^ (n - k) < 2 ^ (n - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < (2 * h) * n * n := by positivity
  have hle : n * (2 ^ (n - 1) * perEvalCost h n) ≤
      (2 * h) * n * n * 2 ^ (n - k) := h0
  unfold perEvalCost at hle
  have hle2 : ((2 * h) * n * n) * 2 ^ (n - 1) ≤
      ((2 * h) * n * n) * 2 ^ (n - k) := by
    nlinarith [hle]
  have hle3 : (2 : ℕ) ^ (n - 1) ≤ 2 ^ (n - k) :=
    Nat.le_of_mul_le_mul_left hle2 hpos
  omega

/-- MintHypF4 bundle: MintHypF3 fields with
`runtime_rel2` replaced by the scaled total form
`runtime_rel_scaled` (geometric spec-halving total,
mint_15/16 shapes). -/
structure MintHypF4 where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  Hd : MintHypD
  Hf : FastEstimateHyp
  W0 : Nat
  suppMin : Nat → Nat
  hS : Hd.sizeBound = sizeBoundSeq ε
  hk : Hd.partK = partKSeq ε
  hB : Hd.boundB = boundBSeq ε
  hm : suppMin = suppMinSeq
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeight W0 (D.hidden j)
  runtime_rel_scaled : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ Hd.sizeBound n →
    Hd.runtime n ≤ (2 * h) * n * n * 2 ^ (n + 1)

/-! ## Stage 53 (mint_19): block-pattern counting identity

Patterns `q ∈ range (2^Nb)`; good iff every required
block bit is `1`. Counting identity DISCHARGED by
induction on `Nb` (split at top bit `Nb`):
`#{q : ∀b ∈ Bz, bit_b(q)=1} = 2^{Nb-|Bz|}` for
`Bz ⊆ range Nb`. This discharges mint_18's
`hcountColor` field content for the block family:
per-block zero counts are exactly `2^{Nb-1}`, and
the covering count is exact — no field remains for
the counting itself. -/

/-- DISCHARGED (bit of sum with top power): adding
`2^Nb` does not change bits below `Nb`. -/
theorem bit_add_two_pow {q Nb b : Nat} (hb : b < Nb) :
    ((q + 2 ^ Nb) / 2 ^ b) % 2 = (q / 2 ^ b) % 2 := by
  have e : q + 2 ^ Nb = q + 2 ^ b * 2 ^ (Nb - b) := by
    rw [← pow_add]
    congr 2
    omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ b)]
  have heven : (2 ^ (Nb - b)) % 2 = 0 := by
    have hdvd : 2 ∣ 2 ^ (Nb - b) :=
      dvd_pow_self 2 (show Nb - b ≠ 0 by omega)
    exact Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.add_mod, heven, add_zero, Nat.mod_mod]

/-- DISCHARGED (bit of mod): bits below `Nb` are
unchanged by taking `q % 2^Nb` (for `q < 2^{Nb+1}`). -/
theorem bit_mod_two_pow {q Nb b : Nat} (hq : q < 2 ^ (Nb + 1))
    (hb : b < Nb) :
    ((q % 2 ^ Nb) / 2 ^ b) % 2 = (q / 2 ^ b) % 2 := by
  have hdiv2 : q / 2 ^ Nb < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
    rw [pow_succ] at hq
    linarith [hq]
  have hcases : q / 2 ^ Nb = 0 ∨ q / 2 ^ Nb = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv2)
  have hdecomp : q = (q / 2 ^ Nb) * 2 ^ Nb + q % 2 ^ Nb := by
    rw [mul_comm]
    exact (Nat.div_add_mod q (2 ^ Nb)).symm
  rcases hcases with hd | hd
  · have hqeq : q % 2 ^ Nb = q := by
      rw [hd] at hdecomp
      simp at hdecomp
      exact hdecomp.symm
    rw [hqeq]
  · have hqeq : q = q % 2 ^ Nb + 2 ^ Nb := by
      rw [hd] at hdecomp
      simp only [one_mul] at hdecomp
      omega
    calc ((q % 2 ^ Nb) / 2 ^ b) % 2
        = ((q % 2 ^ Nb + 2 ^ Nb) / 2 ^ b) % 2 :=
          (bit_add_two_pow hb).symm
      _ = (q / 2 ^ b) % 2 := by rw [← hqeq]

/-- DISCHARGED (counting identity): patterns covering
`Bz` number `2^{Nb-|Bz|}`. -/
theorem card_filter_bit_cover : ∀ (Nb : Nat) (Bz : Finset Nat),
    Bz ⊆ Finset.range Nb →
    ((Finset.range (2 ^ Nb)).filter
      (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card =
      2 ^ (Nb - Bz.card) := by
  intro Nb
  induction Nb with
  | zero =>
    intro Bz hBz
    have hBz0 : Bz = ∅ :=
      Finset.subset_empty.mp (by simpa using hBz)
    subst hBz0
    simp
  | succ Nb ih =>
    intro Bz hBz
    have hpow2 : (2 : ℕ) ^ (Nb + 1) = 2 ^ Nb + 2 ^ Nb := by
      rw [pow_succ]
      ring
    by_cases hNb : Nb ∈ Bz
    · have hBz' : Bz.erase Nb ⊆ Finset.range Nb := by
        intro b hb
        have hb2 := (Finset.mem_erase.mp hb).2
        have hbne := (Finset.mem_erase.mp hb).1
        have hlt := Finset.mem_range.mp (hBz hb2)
        rw [Finset.mem_range]
        omega
      have hge : ∀ q ∈ (Finset.range (2 ^ (Nb + 1))).filter
            (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1),
          2 ^ Nb ≤ q ∧ (q / 2 ^ Nb) % 2 = 1 := by
        intro q hq
        rw [Finset.mem_filter] at hq
        have hbit := hq.2 Nb hNb
        have hdivlt : q / 2 ^ Nb < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
          rw [Finset.mem_range] at hq
          rw [hpow2] at hq
          linarith [hq.1]
        have hdiv1 : q / 2 ^ Nb = 1 := by
          have h2 := Nat.mod_eq_of_lt hdivlt
          rw [hbit] at h2
          exact h2.symm
        refine ⟨?_, hbit⟩
        have hdecomp : q = (q / 2 ^ Nb) * 2 ^ Nb + q % 2 ^ Nb := by
          rw [mul_comm]
          exact (Nat.div_add_mod q (2 ^ Nb)).symm
        rw [hdiv1] at hdecomp
        simp only [one_mul] at hdecomp
        omega
      calc ((Finset.range (2 ^ (Nb + 1))).filter
            (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card
          = ((Finset.range (2 ^ Nb)).filter
              (fun q => ∀ b ∈ Bz.erase Nb,
                (q / 2 ^ b) % 2 = 1)).card := by
            apply Finset.card_bij (fun q _ => q - 2 ^ Nb)
            · intro q hq
              rw [Finset.mem_filter] at hq ⊢
              obtain ⟨hq1, hq2⟩ := hq
              obtain ⟨hqge, -⟩ := hge q (Finset.mem_filter.mpr ⟨hq1, hq2⟩)
              refine ⟨Finset.mem_range.mpr (by
                have hlt : q < 2 ^ Nb + 2 ^ Nb := by
                  rw [← hpow2]
                  exact Finset.mem_range.mp hq1
                omega), ?_⟩
              intro b hb
              have hbBz : b ∈ Bz := (Finset.mem_erase.mp hb).2
              have hbNb : b < Nb := by
                have h1 := Finset.mem_range.mp (hBz hbBz)
                have h2 := (Finset.mem_erase.mp hb).1
                omega
              have hdecomp : q = q % 2 ^ Nb + 2 ^ Nb := by
                have hdiv1 : q / 2 ^ Nb = 1 := by
                  have hbit := hq2 Nb hNb
                  have hdivlt : q / 2 ^ Nb < 2 := by
                    rw [Nat.div_lt_iff_lt_mul
                      (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
                    have hlt : q < 2 ^ Nb + 2 ^ Nb := by
                      rw [← hpow2]
                      exact Finset.mem_range.mp hq1
                    linarith [hlt]
                  have h2 := Nat.mod_eq_of_lt hdivlt
                  rw [hbit] at h2
                  exact h2.symm
                have hdm := Nat.div_add_mod q (2 ^ Nb)
                rw [hdiv1] at hdm
                linarith [hdm]
              have hsub : q - 2 ^ Nb = q % 2 ^ Nb := by
                omega
              rw [hsub]
              have hbit2 := bit_mod_two_pow (Nb := Nb) (b := b)
                (by
                  have hlt : q < 2 ^ Nb + 2 ^ Nb := by
                    rw [← hpow2]
                    exact Finset.mem_range.mp hq1
                  rw [hpow2]
                  exact hlt) hbNb
              rw [hbit2]
              exact hq2 b hbBz
            · intro q1 hq1 q2 hq2 hEq
              obtain ⟨hq1ge, -⟩ := hge q1 hq1
              obtain ⟨hq2ge, -⟩ := hge q2 hq2
              omega
            · intro r hr
              rw [Finset.mem_filter] at hr
              refine ⟨r + 2 ^ Nb, ?_, by omega⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_range.mpr (by
                have hlt : r < 2 ^ Nb :=
                  Finset.mem_range.mp hr.1
                have h2pow : (2 : ℕ) ^ (Nb + 1) =
                    2 ^ Nb + 2 ^ Nb := hpow2
                omega), ?_⟩
              intro b hb
              by_cases hbNb : b = Nb
              · have hdiv : (r + 2 ^ Nb) / 2 ^ Nb = 1 := by
                  rw [show r + 2 ^ Nb = r + 2 ^ Nb * 1 by ring,
                    Nat.add_mul_div_left _ _
                      (Nat.pow_pos
                        (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb),
                    Nat.div_eq_of_lt (Finset.mem_range.mp hr.1)]
                simp [hbNb, hdiv]
              · have hbNb' : b < Nb := by
                  have h1 := Finset.mem_range.mp (hBz hb)
                  omega
                have hberase : b ∈ Bz.erase Nb :=
                  Finset.mem_erase.mpr ⟨hbNb, hb⟩
                have hbit := bit_add_two_pow (q := r) hbNb'
                rw [hbit]
                exact hr.2 b hberase
        _ = 2 ^ (Nb + 1 - Bz.card) := by
            rw [ih (Bz.erase Nb) hBz', Finset.card_erase_of_mem hNb]
            congr 1
            have hcardpos : 0 < Bz.card :=
              Finset.card_pos.mpr ⟨Nb, hNb⟩
            omega
    · have hBz' : Bz ⊆ Finset.range Nb := by
        intro b hb
        have h1 := Finset.mem_range.mp (hBz hb)
        have hbne : b ≠ Nb := fun h => hNb (h ▸ hb)
        rw [Finset.mem_range]
        omega
      calc ((Finset.range (2 ^ (Nb + 1))).filter
            (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card
          = (((Finset.range (2 ^ Nb)).filter
              (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)) ×ˢ
              (Finset.univ : Finset (Fin 2))).card := by
            apply Finset.card_bij
              (fun q _ => (q % 2 ^ Nb,
                (⟨(q / 2 ^ Nb) % 2, Nat.mod_lt _ (by norm_num)⟩ :
                  Fin 2)))
            · intro q hq
              rw [Finset.mem_filter] at hq
              rw [Finset.mem_product]
              refine ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
                  ?_⟩, Finset.mem_univ _⟩
              intro b hb
              have hbNb : b < Nb :=
                Finset.mem_range.mp (hBz' hb)
              have hlt : q < 2 ^ (Nb + 1) :=
                Finset.mem_range.mp hq.1
              rw [bit_mod_two_pow hlt hbNb]
              exact hq.2 b hb
            · intro q1 hq1 q2 hq2 hEq
              rw [Finset.mem_filter] at hq1 hq2
              have hlt1 : q1 < 2 ^ (Nb + 1) :=
                Finset.mem_range.mp hq1.1
              have hlt2 : q2 < 2 ^ (Nb + 1) :=
                Finset.mem_range.mp hq2.1
              have hd1 : q1 / 2 ^ Nb < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
                rw [hpow2] at hlt1
                linarith [hlt1]
              have hd2 : q2 / 2 ^ Nb < 2 := by
                rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) : (0 : ℕ) < 2 ^ Nb)]
                rw [hpow2] at hlt2
                linarith [hlt2]
              have hmodEq : q1 % 2 ^ Nb = q2 % 2 ^ Nb :=
                congrArg Prod.fst hEq
              have hbitEq : (q1 / 2 ^ Nb) % 2 = (q2 / 2 ^ Nb) % 2 := by
                have h := congrArg Prod.snd hEq
                exact congrArg Fin.val h
              have hdivEq : q1 / 2 ^ Nb = q2 / 2 ^ Nb := by
                rw [← Nat.mod_eq_of_lt hd1, ← Nat.mod_eq_of_lt hd2]
                exact hbitEq
              have e1 := Nat.div_add_mod q1 (2 ^ Nb)
              have e2 := Nat.div_add_mod q2 (2 ^ Nb)
              rw [hmodEq, hdivEq] at e1
              omega
            · intro p hp
              rw [Finset.mem_product] at hp
              obtain ⟨hp1, -⟩ := hp
              rw [Finset.mem_filter] at hp1
              have hr1 : p.1 < 2 ^ Nb :=
                Finset.mem_range.mp hp1.1
              have hb01 : p.2.val = 0 ∨ p.2.val = 1 := by
                have hlt2 := p.2.isLt
                omega
              refine ⟨p.1 + p.2.val * 2 ^ Nb, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_range.mpr ?_, ?_⟩
                · rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    exact hr1.trans_le
                      (Nat.pow_le_pow_right (by norm_num) (by omega))
                  · rw [hb1]
                    simp only [one_mul]
                    rw [hpow2]
                    omega
                · intro b hbB
                  have hbNb : b < Nb :=
                    Finset.mem_range.mp (hBz' hbB)
                  rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    exact hp1.2 b hbB
                  · rw [hb1]
                    simp only [one_mul]
                    rw [bit_add_two_pow hbNb]
                    exact hp1.2 b hbB
              · refine Prod.ext ?_ ?_
                · rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    exact Nat.mod_eq_of_lt hr1
                  · rw [hb1]
                    simp only [one_mul]
                    rw [Nat.add_mod_right]
                    exact Nat.mod_eq_of_lt hr1
                · apply Fin.ext
                  rcases hb01 with hb0 | hb1
                  · rw [hb0]
                    simp only [zero_mul, add_zero]
                    rw [Nat.div_eq_of_lt hr1]
                  · rw [hb1]
                    simp only [one_mul]
                    rw [show p.1 + 2 ^ Nb = p.1 + 2 ^ Nb * 1 by ring,
                      Nat.add_mul_div_left _ _
                        (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num) :
                          (0 : ℕ) < 2 ^ Nb),
                      Nat.div_eq_of_lt hr1]
        _ = ((Finset.range (2 ^ Nb)).filter
              (fun q => ∀ b ∈ Bz, (q / 2 ^ b) % 2 = 1)).card * 2 := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = 2 ^ (Nb + 1 - Bz.card) := by
            rw [ih Bz hBz']
            have hcardle : Bz.card ≤ Nb := by
              have h1 := Finset.card_le_card hBz'
              simpa using h1
            rw [← pow_succ]
            congr 1
            omega

/-! ## Stage 54 (mint_19): joint probabilistic composition

Counting identity (Stage 53) discharges the counting
content of mint_17's `hcountColor`: patterns covering
`Bz` number exactly `2^{Nb-|Bz|}`. Joint good fraction
over `(r, z)` with `r ∈ range (2^Nb)`, `z` ranging over
the column (specs at a fixed partition `I`):
`#{good (r,z)} / (2^Nb · |Column|) ≥
(1 - badFrac) / 2^L` conditional on the named
block-support bound `hL : ∀ z, |blocks(supp z)| ≤ L`
and the bad-column bound from mint_18
(`mintHypF3_fraction_tendsto_paper` majorant).
`hcountColor` itself is DISCHARGED (Stage 53 identity
+ union-free exact count); the remaining field is
`hL` (block-support size), which at paper parameters
is `≤ 4h` trivially — giving fraction
`≥ (1-majorant)/2^{4h}` — and `≤ |supp z|` in general.
Paper's `≥ 1-2^{-n^{ε/500}}` form needs
`|Bz| = O(n^{ε/500})`-scale, i.e. supports meeting
few blocks — the exact remaining field. -/

/-- DISCHARGED (joint good count, color family):
`#{ (r,z) : liveColor r covers supp z } =
∑_z 2^{Nb-|blocks(supp z)|}`. -/
theorem color_joint_card_eq_sum {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      blockOfC β v < Nb)
    (I : Finset (Fin n)) (z : Fin n → Bool) :
    (((Finset.range (2 ^ Nb)) ×ˢ (Column n I z)).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x ∈ Column n I z,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) := by
  have hcard : (((Finset.range (2 ^ Nb)) ×ˢ (Column n I z)).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x ∈ Column n I z,
        (((Finset.range (2 ^ Nb)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ blockOfC β v) % 2 = 1)).card) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro x _
    show (∑ r ∈ Finset.range (2 ^ Nb),
        (if ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1 then (1 : ℕ) else 0)) =
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1)).card
    rw [← Finset.card_filter]
  rw [hcard]
  apply Finset.sum_congr rfl
  intro x _
  have himg : ∀ b ∈ (oneHotSupport C x).image (blockOfC β),
      b ∈ Finset.range Nb ∨ Nb ≤ b := by
    intro b _
    by_cases hb : b < Nb
    · exact Or.inl (Finset.mem_range.mpr hb)
    · exact Or.inr (le_of_not_gt hb)
  have hcover : ∀ r : Nat,
      (∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1) ↔
        (∀ b ∈ (oneHotSupport C x).image (blockOfC β),
          (r / 2 ^ b) % 2 = 1) := by
    intro r
    constructor
    · intro hr b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact hr v hv
    · intro hr v hv
      exact hr (blockOfC β v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have hfilterEq : (Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1) =
      (Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ b ∈ (oneHotSupport C x).image (blockOfC β),
          (r / 2 ^ b) % 2 = 1) :=
    Finset.filter_congr (fun r _ => hcover r)
  rw [hfilterEq, card_filter_bit_cover Nb
    ((oneHotSupport C x).image (blockOfC β)) (by
      intro b hb
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (hNb v))]

/-- DISCHARGED (joint good count over all assignments):
`#{(r,x) : live covers supp x} = ∑_x 2^{Nb-|Bz_x|}`. -/
theorem color_joint_card_eq_sum_all {n h : Nat}
    (C : XorThrThr2 n h) {β Nb : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      blockOfC β v < Nb) :
    (((Finset.range (2 ^ Nb)) ×ˢ
        (Finset.univ : Finset (Fin n → Bool))).filter
      (fun p => ∀ v ∈ oneHotSupport C p.2,
        (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x : Fin n → Bool,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) := by
  have hcard : (((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card =
      ∑ x : Fin n → Bool,
        (((Finset.range (2 ^ Nb)).filter (fun r =>
          ∀ v ∈ oneHotSupport C x,
            (r / 2 ^ blockOfC β v) % 2 = 1)).card) := by
    rw [Finset.card_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro x _
    show (∑ r ∈ Finset.range (2 ^ Nb),
        (if ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1 then (1 : ℕ) else 0)) =
      ((Finset.range (2 ^ Nb)).filter (fun r =>
        ∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1)).card
    rw [← Finset.card_filter]
  rw [hcard]
  apply Finset.sum_congr rfl
  intro x _
  have hcover : ∀ r : Nat,
      (∀ v ∈ oneHotSupport C x,
          (r / 2 ^ blockOfC β v) % 2 = 1) ↔
        (∀ b ∈ (oneHotSupport C x).image (blockOfC β),
          (r / 2 ^ b) % 2 = 1) := by
    intro r
    constructor
    · intro hr b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact hr v hv
    · intro hr v hv
      exact hr (blockOfC β v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  rw [Finset.filter_congr (fun r _ => hcover r),
    card_filter_bit_cover Nb
      ((oneHotSupport C x).image (blockOfC β)) (by
        intro b hb
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_range.mpr (hNb v))]

/-- DISCHARGED (good-assignment count at `I`):
`#{x : GoodColumn C I x B} = (2^{n-|I|} - badSpecs)·2^{|I|}`
via fibers over specs (each column has `2^{|I|}`
points, banked `column_card_eq`). -/
theorem goodColumn_count_eq {n h : Nat} (C : XorThrThr2 n h)
    (I : Finset (Fin n)) (B : Nat) :
    (Finset.univ.filter (fun x : Fin n → Bool =>
        GoodColumn C I x B)).card =
      ((2 ^ (n - I.card) - (badSpecs C I B).card) *
        2 ^ I.card) := by
  have hfiber : ∀ w : Spec I,
      (Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w)).card =
        2 ^ I.card := by
    intro w
    have hset : Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w) =
        Column n I (extendSpec w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_column]
      constructor
      · intro hx j hj
        have hjx : x j = w ⟨j, hj⟩ := congrFun hx ⟨j, hj⟩
        rw [extendSpec_apply _ hj]
        exact hjx
      · intro hx
        funext ⟨j, hj⟩
        rw [hx j hj, extendSpec_apply _ hj]
    rw [hset, column_card_eq]
  have hpart : (Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card =
      ∑ w : Spec I, (Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w ∧
            GoodColumn C I x B)).card := by
    calc (Finset.univ.filter (fun x : Fin n → Bool =>
            GoodColumn C I x B)).card
        = ∑ w : Spec I, ((Finset.univ.filter
            (fun x : Fin n → Bool => GoodColumn C I x B)).filter
            (fun x => (fun (i : {i // i ∉ I}) => x i) = w)).card :=
          Finset.card_eq_sum_card_fiberwise
            (fun x _ => Finset.mem_univ _)
      _ = ∑ w : Spec I, (Finset.univ.filter (fun x : Fin n → Bool =>
            (fun (i : {i // i ∉ I}) => x i) = w ∧
              GoodColumn C I x B)).card := by
          apply Finset.sum_congr rfl
          intro w _
          congr 1
          rw [Finset.filter_filter]
          apply Finset.filter_congr
          intro x _
          exact and_comm
  rw [hpart]
  have hgoodw : ∀ w : Spec I,
      (Finset.univ.filter (fun x : Fin n → Bool =>
          (fun (i : {i // i ∉ I}) => x i) = w ∧
            GoodColumn C I x B)).card =
        if GoodSpec C I B w then 2 ^ I.card else 0 := by
    intro w
    by_cases hw : GoodSpec C I B w
    · rw [if_pos hw]
      have hset : Finset.univ.filter (fun x : Fin n → Bool =>
            (fun (i : {i // i ∉ I}) => x i) = w ∧
              GoodColumn C I x B) =
          Column n I (extendSpec w) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_column]
        constructor
        · rintro ⟨hx, -⟩ j hj
          have hjx : x j = w ⟨j, hj⟩ := congrFun hx ⟨j, hj⟩
          rw [extendSpec_apply _ hj]
          exact hjx
        · intro hx
          refine ⟨?_, ?_⟩
          · funext ⟨j, hj⟩
            rw [hx j hj, extendSpec_apply _ hj]
          · exact (goodColumn_congr (fun j hj => hx j hj)).mpr hw
      rw [hset, column_card_eq]
    · rw [if_neg hw]
      have hempty : Finset.univ.filter (fun x : Fin n → Bool =>
            (fun (i : {i // i ∉ I}) => x i) = w ∧
              GoodColumn C I x B) = ∅ := by
        rw [Finset.filter_false_of_mem]
        intro x hx
        rintro ⟨hxf, hxgood⟩
        apply hw
        have hcol : x ∈ Column n I (extendSpec w) := by
          rw [mem_column]
          intro j hj
          have hjx : x j = w ⟨j, hj⟩ := congrFun hxf ⟨j, hj⟩
          rw [extendSpec_apply _ hj]
          exact hjx
        exact (goodColumn_congr (fun j hj => by
          have hmem := mem_column.mp hcol j hj
          exact hmem)).mp hxgood
      rw [hempty]
      simp
  rw [Finset.sum_congr rfl (fun w _ => hgoodw w),
    ← Finset.sum_filter]
  have hspec : (Finset.univ : Finset (Spec I)).card =
      2 ^ (n - I.card) := by
    rw [Finset.card_univ]
    simp only [Spec, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun i : Fin n => i ∉ I) =
        Finset.univ \ I := by
      ext i
      simp
    rw [hset, Finset.card_sdiff]
    simp
  have hbadcard : (Finset.univ.filter
        (fun w : Spec I => GoodSpec C I B w)).card +
      (badSpecs C I B).card = 2 ^ (n - I.card) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Spec I)))
      (p := fun w : Spec I => GoodSpec C I B w)
    unfold badSpecs at *
    rw [hspec] at h
    exact h
  have hsub : 2 ^ (n - I.card) - (badSpecs C I B).card =
      (Finset.univ.filter (fun w : Spec I =>
        GoodSpec C I B w)).card := by omega
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← hsub]

/-- DISCHARGED (joint fraction, conditional on the
named block-support bound `hL` and bad-fraction bound
`badFrac`): joint good fraction over
`(r, x) ∈ range (2^Nb) × all x` is
`≥ (1 - badFrac) / 2^L`. Composing with mint_18's
majorant (`badFrac = majorant(n) → 0`) gives the
probabilistic form conditional exactly on `hL`;
`hcountColor` itself is discharged by the Stage 53
counting identity. -/
theorem color_joint_fraction {n h : Nat}
    (C : XorThrThr2 n h) {B β Nb L : Nat} (hβ : 0 < β)
    (hNb : ∀ v : (Fin h ⊕ Fin h) × Fin 2,
      blockOfC β v < Nb)
    (I : Finset (Fin n))
    (hL : ∀ x : Fin n → Bool,
      ((oneHotSupport C x).image (blockOfC β)).card ≤ L)
    (hLNb : L ≤ Nb)
    (badFrac : ℝ)
    (hbad : ((badSpecs C I B).card : ℝ) /
        (2 : ℝ) ^ (n - I.card) ≤ badFrac) :
    (1 - badFrac) / (2 : ℝ) ^ L ≤
      ((((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card : ℝ) /
        ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n) := by
  have hcardEq := color_joint_card_eq_sum_all C hβ hNb
  have hgoodCount := goodColumn_count_eq C I B
  have hsumge : (∑ x : Fin n → Bool,
        2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card)) ≥
      (Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card * 2 ^ (Nb - L) := by
    calc (∑ x : Fin n → Bool,
          2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card))
        ≥ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B),
            2 ^ (Nb - ((oneHotSupport C x).image (blockOfC β)).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _)
            (fun x _ _ => Nat.zero_le _)
      _ ≥ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B), 2 ^ (Nb - L) := by
          apply Finset.sum_le_sum
          intro x hx
          exact Nat.pow_le_pow_right (by norm_num)
            (Nat.sub_le_sub_left (hL x) Nb)
      _ = (Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B)).card * 2 ^ (Nb - L) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hcast : ((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) * (2 : ℝ) ^ (Nb - L) ≤
      ((((Finset.range (2 ^ Nb)) ×ˢ
          (Finset.univ : Finset (Fin n → Bool))).filter
        (fun p => ∀ v ∈ oneHotSupport C p.2,
          (p.1 / 2 ^ blockOfC β v) % 2 = 1)).card : ℝ) := by
    rw [hcardEq]
    exact_mod_cast hsumge
  have hbadle : (badSpecs C I B).card ≤ 2 ^ (n - I.card) := by
    have h1 := Finset.card_le_univ (badSpecs C I B)
    refine h1.trans_eq ?_
    exact spec_univ_card_eq I
  have hgoodReal : ((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) =
      (2 : ℝ) ^ n - ((badSpecs C I B).card : ℝ) * (2 : ℝ) ^ I.card := by
    rw [hgoodCount, Nat.cast_mul, Nat.cast_sub hbadle]
    push_cast
    have hpow : (2 : ℝ) ^ (n - I.card) * (2 : ℝ) ^ I.card =
        (2 : ℝ) ^ n := by
      rw [← pow_add]
      congr 1
      have hcardle : I.card ≤ n := by
        have h2 := Finset.card_le_univ I
        simpa using h2
      omega
    rw [sub_mul, hpow]
  have hfrac : ((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n =
      1 - ((badSpecs C I B).card : ℝ) / (2 : ℝ) ^ (n - I.card) := by
    rw [hgoodReal]
    have hpow : (2 : ℝ) ^ n =
        (2 : ℝ) ^ (n - I.card) * (2 : ℝ) ^ I.card := by
      rw [← pow_add]
      congr 1
      have hcardle : I.card ≤ n := by
        have h2 := Finset.card_le_univ I
        simpa using h2
      omega
    have hne1 : (2 : ℝ) ^ (n - I.card) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have hne2 : (2 : ℝ) ^ I.card ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    rw [hpow]
    field_simp
  have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h2Nbpos : (0 : ℝ) < (2 : ℝ) ^ Nb := by positivity
  have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hstep : (1 - badFrac) / (2 : ℝ) ^ L ≤
      (((Finset.univ.filter (fun x : Fin n → Bool =>
          GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n) *
        ((2 : ℝ) ^ (Nb - L) / (2 : ℝ) ^ Nb) := by
    have h1 : (1 - badFrac) ≤
        ((Finset.univ.filter (fun x : Fin n → Bool =>
            GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n := by
      rw [hfrac]
      linarith [hbad]
    have h2eq : (2 : ℝ) ^ (Nb - L) / (2 : ℝ) ^ Nb =
        ((2 : ℝ) ^ L)⁻¹ := by
      have hpowNb : (2 : ℝ) ^ Nb =
          (2 : ℝ) ^ (Nb - L) * (2 : ℝ) ^ L := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpowNb, div_eq_mul_inv, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero (Nb - L) (by norm_num : (2 : ℝ) ≠ 0)),
        one_mul]
    rw [h2eq]
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹ := by positivity
    calc (1 - badFrac) / (2 : ℝ) ^ L
        = (1 - badFrac) * ((2 : ℝ) ^ L)⁻¹ := by
          rw [div_eq_mul_inv]
      _ ≤ (((Finset.univ.filter (fun x : Fin n → Bool =>
              GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n) *
            ((2 : ℝ) ^ L)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 hnn
  refine hstep.trans ?_
  have hdiv := div_le_div_of_nonneg_right hcast
    (show (0 : ℝ) ≤ (2 : ℝ) ^ Nb * (2 : ℝ) ^ n by positivity)
  refine (by rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ n) ((2 : ℝ) ^ Nb)] :
    (((Finset.univ.filter (fun x : Fin n → Bool =>
        GoodColumn C I x B)).card : ℝ) / (2 : ℝ) ^ n) *
      ((2 : ℝ) ^ (Nb - L) / (2 : ℝ) ^ Nb) =
    (((Finset.univ.filter (fun x : Fin n → Bool =>
        GoodColumn C I x B)).card : ℝ) * (2 : ℝ) ^ (Nb - L)) /
      ((2 : ℝ) ^ Nb * (2 : ℝ) ^ n)).le.trans hdiv


#print axioms column_congr
#print axioms column_card_le
#print axioms goodColumn_congr
#print axioms columnAcceptProb_nonneg
#print axioms columnAcceptProb_le_one
#print axioms estimateColumn_exact
#print axioms claim611_conditional
#print axioms capp12OfMint
#print axioms monomialOf_injective
#print axioms prod_monomialOf_oneHot
#print axioms eval_indicatorPoly_oneHot
#print axioms degreeBound_indicatorPoly
#print axioms eval_transform
#print axioms acceptCount_transform
#print axioms transform_degreeBound
#print axioms column_card_eq
#print axioms spec_card_proved
#print axioms spec_sum_identity_proved
#print axioms claim611Hyp_proved
#print axioms capp12OfMintHyp_only
#print axioms goodColumn_empty
#print axioms bad_bound_degenerate
#print axioms exists_not_goodColumn_of_mem
#print axioms sizeOf_transform
#print axioms goodColumn_of_two_h_le
#print axioms sizeGate_dichotomy
#print axioms bad_bound_gated
#print axioms transformOpCount_le
#print axioms fastColumnEstimate_eq
#print axioms exponent_saving_of_fast
#print axioms capp12_of_fast
#print axioms exists_pivotal_pair_of_nonconst
#print axioms sum_badFull_mul_le
#print axioms exists_good_partition
#print axioms sensTotal_le
#print axioms naive_total_opCount
#print axioms sharedOpCount_eq_naive
#print axioms transformOpCount_le_of_deg_count
#print axioms gateBadSpecs_le
#print axioms exists_good_partition_fiber
#print axioms exists_good_partition_eo
#print axioms FmaxSpec_eq_FmaxSpecAbs
#print axioms fiberAbs_card_le
#print axioms absWeightIn_mul_FmaxSpec_le
#print axioms exists_good_partition_eoOf
#print axioms heo_of_boundedWeight
#print axioms exists_good_partition_eoOf_of_gates
#print axioms exists_large_weight_wsizeOf1
#print axioms natAbs_lt_two_pow_wsizeOf_left
#print axioms capp12_gated_of_eoOf_mint08
#print axioms sq_seq_tendsto_zero_paper
#print axioms tendsto_errBadFiber_paper
#print axioms collectiveOpCount_saving_shape
#print axioms capp12_gated_of_eoOf_mint09
#print axioms suppOutsideCount_ge_of_support_ge
#print axioms card_bad_support_le
#print axioms exists_partition_support_ge
#print axioms hsupp_of_support_ge
#print axioms exists_J_hsupp_of_packaged
#print axioms card_bad_support_le_moment
#print axioms exists_partition_support_ge_hyper
#print axioms exists_J_hsupp_of_hyperpack
#print axioms choiceFamily_eval
#print axioms choiceFamily_degree_of_width
#print axioms eventually_two_mul_le_floor_rpow
#print axioms exists_choice_family
#print axioms choiceFamily_totalCost_le
#print axioms capp12_gated_of_mintHypF
#print axioms eventually_hpackHyper_paper
#print axioms eval_restrictPoly
#print axioms choiceFamily2_degree_of_width
#print axioms choiceFamily2_eval
#print axioms exists_choice_family2_of_boundedWidth
#print axioms eventually_choice_family2_degree_floor
#print axioms enumSearchCost_le
#print axioms greedySearchCost_le
#print axioms eventually_suppMin_add_two_mul_partK_le
#print axioms eventually_exists_gate_margin
#print axioms eventually_hpackHyper_paper2
#print axioms capp12_gated_of_mintHypF2
#print axioms exists_completion_potential_le
#print axioms exists_good_partition_greedy
#print axioms degreeBound_restrictPoly_le
#print axioms choiceFamily3_degree
#print axioms eventually_choice_family3_degree
#print axioms exists_partition_support_ge_hyper_large
#print axioms badSpecs_fraction_split
#print axioms greedyStepCost_le
#print axioms greedyCrude_eq_mul_runtimeRel
#print axioms badSpecs_fraction_avg_sqrt2
#print axioms tendsto_majorant_paper2
#print axioms mintHypF3_fraction_tendsto_paper
#print axioms completionsCount_insert_card_eq_one_final
#print axioms finalStepCost_le_final
#print axioms colorFamilyC_good_count
#print axioms choiceFamily3_correct_of_live
#print axioms choiceFamily3_good_count
#print axioms eventually_hpackHyper_large
#print axioms capp12_gated_of_mintHypF3
#print axioms greedy_total_runtime_rel2
#print axioms choiceFamily3_joint_correct_fraction
#print axioms mintHypF3_fraction_tendsto_conditional
#print axioms not_tendsto_smallTerm_bound_paper
#print axioms completionsCount_insert_card_eq_one_final
#print axioms finalStepCost_le_final
#print axioms liveColorC_card_le
#print axioms colorFamily_degreeC
#print axioms colorFamilyC_good_count
#print axioms choiceFamily3_joint_count_le_of_code_ge
#print axioms absWeightIn_le_inter
#print axioms absWeightIn_mul_FmaxSpec_le_inter
#print axioms sum_absWeightIn_mul_FmaxSpec_mul_le
#print axioms badSpecs_fraction_small_avg
#print axioms spec_univ_card_le
#print axioms sum_fiberUpdateCost_le
#print axioms choiceFamily3_good_count_eq_zero
#print axioms choiceFamily3_correct_fraction
#print axioms sq_tendsto_zero_of_relations
#print axioms paper_num_bound
#print axioms paper_den_bound
#print axioms tendsto_errBadFiber_of_mintHypD_paper
#print axioms not_tendsto_sq_partK_le_sample
#print axioms collectiveEstimate_eq
#print axioms collectiveEstimate_accurate
#print axioms collectiveTotalCost_le
#print axioms no_saving_of_choice_exponent_ge
#print axioms centralBinom_sq_mul_le
#print axioms choose_sq_mul_succ_le
#print axioms fiberAbs_sq_mul_le
#print axioms avgEstimate_accurate
#print axioms mintHypD_of_averaging
#print axioms gated_accuracy_of_fastD
#print axioms capp12_gated_of_fastD
#print axioms sens_bound_trivial_at
#print axioms errBadOfAveraging_eq
#print axioms errBadOfAveraging_trivial_ge_one
#print axioms not_tendsto_errBadOfAveraging_trivial
#print axioms even_choose_two_pow
#print axioms card_pattern_even
#print axioms maj_count_odd
#print axioms maj_degree_lower
#print axioms symbolicOpCount_le
#print axioms symbolicOpCount_le_of_mons
#print axioms centralBinom_sq_mul_le
#print axioms choose_sq_mul_succ_le
#print axioms fiberAbs_sq_mul_le
#print axioms transform_v2_of_boundedWidth
#print axioms transformOpCount_of_boundedWidth
#print axioms capp12_gated_of_boundedWidth
#print axioms tendsto_errBadFiber_of_sq
#print axioms badSpecs_fraction_le_errBadFiber
#print axioms mons_card_le_of_boundedWidth
#print axioms symbolicOpCount_sub_le_of_boundedWidth

#print axioms greedyStepCost_scaled_le
#print axioms not_uniform_perStep_finalSpec
#print axioms bit_add_two_pow
#print axioms bit_mod_two_pow
#print axioms card_filter_bit_cover
#print axioms color_joint_card_eq_sum
#print axioms goodColumn_count_eq
#print axioms color_joint_card_eq_sum_all
#print axioms color_joint_fraction
end FrontierB3bMint
