import FrontierB3bShadow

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

#print axioms column_congr
#print axioms column_card_le
#print axioms goodColumn_congr
#print axioms columnAcceptProb_nonneg
#print axioms columnAcceptProb_le_one
#print axioms estimateColumn_exact
#print axioms claim611_conditional
#print axioms capp12OfMint

end FrontierB3bMint
