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
fragment's "C-good" predicate). -/
def GoodColumn {n h : Nat} (C : XorThrThr2 n h) (I : Finset (Fin n))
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

#print axioms column_congr
#print axioms column_card_le
#print axioms goodColumn_congr

end FrontierB3bMint
