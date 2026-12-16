import Mathlib.Tactic

/-!
# TwoCurrencies - THE TWO-CURRENCIES PRINCIPLE AT TOY SCALE: A COST IS A PAIR
[bits, actions], COMPOSITIONS ADD PER COORDINATE, AND A TOY WORLD WHERE THE
SCALAR SUM GIVES THE WRONG VERDICT WHILE THE PAIR GIVES THE RIGHT ONE

THE ONE QUESTION: can the principle "a composition costs in two currencies, and
they do not add" be made a theorem rather than a slogan - a monoid of cost
pairs with per-coordinate composition, the honest class of single-figure
readings (monotone scalarizations) shown to be UNFAITHFUL to the two coordinate
orders at once, the Pareto order shown to be a genuine partial order with
incomparable elements, and a toy world where the scalarized verdict is WRONG
and the pair's verdict is RIGHT?

FIG 12 (quoted): "A composition costs in two currencies, and they do not add.
Bits price the description. Actions price finding out whether it holds...
Summing them into one figure is the error this names, not the fix for it."

WHAT THIS FILE IS: a fully finite, self-contained toy. Every carrier is `Nat`,
every order is decidable, every claim is a closed decidable proposition
(`decide`) or a short arithmetic proof (`omega`). Nothing is asymptotic; there
is no paper layer and nothing is consumed.

WHAT IS PROVED (exactly what the file contains).
- THE COST MONOID: `Cost = Nat × Nat` [bits, actions]; `costAdd` adds PER
  COORDINATE; associativity, commutativity, both identities; the coordinate
  projections of a composite; strict monotonicity per coordinate; and
  monotonicity of `costAdd` in the Pareto order (each argument, and both).
- SCALARIZATION: the honest class `IsScalarization s := s` is monotone in the
  Pareto order - which is exactly monotone in both coordinates. The class is
  non-empty (the sum, the max, a lexicographic order are members). The sum is
  STRICTLY monotone on strict Pareto dominance: it is not a strawman.
- THE SEPARATION: no function at all - hence no scalarization - is strictly
  faithful to BOTH coordinate orders (`no_faithful_scalarization`). On the
  pair `(2,0)` [many bits, no actions] vs `(0,1)` [no bits, one action], every
  scalarization either TIES the Pareto-incomparable pair or INVERTS one of the
  two orders on it (`scalarization_ties_or_inverts`).
- THE PARETO ORDER: reflexive, transitive, antisymmetric - a partial order -
  and provably not total: `(2,0)` and `(0,1)` are incomparable.
- THE TOY WORLD: the task "find the first `true` in a bit string". The scan is
  a short program with a COUNTED action cost (a real recursion over the
  string); the table is a long description with one action. Under a step
  budget the table is feasible and the scan is not, while the SUM ranks the
  scan strictly cheaper - the scalar verdict is wrong. Under a description
  budget the verdicts mirror, and the sum happens to agree there: the pair
  carries both worlds, no single figure is right in both.

WHAT IS NOT PROVED (named, never claimed): nothing here is a claim about P vs
NP, SAT, circuits, or hardness in the real world. The toy's bit counts are
STIPULATED description lengths (the action counts of the scan are computed by
an actual recursion; the bit counts are bookkeeping for the description of a
procedure, declared outright). The general lesson - a scalarization is a
quotient of the cost monoid and quotients lose the incomparabilities - is
proved only at the finite scale below.

THE HONEST SCOPE: the pair is the object; a scalar is a decision procedure
over it, and a decision procedure is not the cost. Every hypothesis here is a
FILTER on the receipts, never a claim about the world. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace TwoCurrencies

/-! ### 0. THE COST PAIR AND ITS COORDINATE-WISE ALGEBRA -/

/-- A cost: the pair `(bits, actions)`. Bits price the DESCRIPTION, actions
price finding out whether it HOLDS. The pair is the object - there is no
single figure in it. -/
abbrev Cost : Type := Nat × Nat

/-- The bits coordinate (the description's price). -/
def bits (c : Cost) : Nat := c.1

/-- The actions coordinate (the price of finding out). -/
def actions (c : Cost) : Nat := c.2

/-- Composition of costs: PER-COORDINATE addition. The one operation the
principle allows - never a scalar sum. -/
def costAdd (c d : Cost) : Cost := (c.1 + d.1, c.2 + d.2)

/-- The empty cost: nothing to describe, nothing to check. -/
def costZero : Cost := (0, 0)

/-- Composition is associative. -/
theorem costAdd_assoc (a b c : Cost) :
    costAdd (costAdd a b) c = costAdd a (costAdd b c) :=
  Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

/-- Composition is commutative. -/
theorem costAdd_comm (a b : Cost) : costAdd a b = costAdd b a :=
  Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)

/-- The empty cost is a right identity. -/
theorem costAdd_zero (a : Cost) : costAdd a costZero = a := by
  cases a with
  | mk x y => rfl

/-- The empty cost is a left identity. -/
theorem zero_costAdd (a : Cost) : costAdd costZero a = a := by
  cases a with
  | mk x y => exact Prod.ext (Nat.zero_add x) (Nat.zero_add y)

/-- The bits coordinate of a composite: the bits add. -/
theorem costAdd_bits (a b : Cost) : (costAdd a b).1 = a.1 + b.1 := rfl

/-- The actions coordinate of a composite: the actions add. -/
theorem costAdd_actions (a b : Cost) : (costAdd a b).2 = a.2 + b.2 := rfl

/-- Strict monotonicity of composition in the BITS coordinate. -/
theorem costAdd_strict_bits {a c : Cost} (b : Cost) (h : a.1 < c.1) :
    (costAdd a b).1 < (costAdd c b).1 :=
  Nat.add_lt_add_right h b.1

/-- Strict monotonicity of composition in the ACTIONS coordinate. -/
theorem costAdd_strict_actions (b : Cost) {a c : Cost} (h : a.2 < c.2) :
    (costAdd b a).2 < (costAdd b c).2 :=
  Nat.add_lt_add_left h b.2

/-- The Pareto (dominance) order on costs: both coordinates at most. -/
def costLe (c d : Cost) : Prop := c.1 ≤ d.1 ∧ c.2 ≤ d.2

/-- The Pareto order is reflexive. -/
theorem costLe_refl (c : Cost) : costLe c c := ⟨le_rfl, le_rfl⟩

/-- The Pareto order is transitive. -/
theorem costLe_trans {a b c : Cost} (hab : costLe a b) (hbc : costLe b c) :
    costLe a c := ⟨le_trans hab.1 hbc.1, le_trans hab.2 hbc.2⟩

/-- The Pareto order is antisymmetric. -/
theorem costLe_antisymm {a b : Cost} (hab : costLe a b) (hba : costLe b a) :
    a = b :=
  Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hab.2 hba.2)

/-- **MONOTONICITY, LEFT ARGUMENT:** composition preserves the Pareto order. -/
theorem costAdd_mono_left {a c : Cost} (b : Cost) (h : costLe a c) :
    costLe (costAdd a b) (costAdd c b) :=
  ⟨Nat.add_le_add_right h.1 b.1, Nat.add_le_add_right h.2 b.2⟩

/-- **MONOTONICITY, RIGHT ARGUMENT:** composition preserves the Pareto order. -/
theorem costAdd_mono_right (b : Cost) {a c : Cost} (h : costLe a c) :
    costLe (costAdd b a) (costAdd b c) :=
  ⟨Nat.add_le_add_left h.1 b.1, Nat.add_le_add_left h.2 b.2⟩

/-- **MONOTONICITY, BOTH ARGUMENTS:** the composition is monotone. -/
theorem costAdd_mono {a b c d : Cost} (hac : costLe a c) (hbd : costLe b d) :
    costLe (costAdd a b) (costAdd c d) :=
  ⟨Nat.add_le_add hac.1 hbd.1, Nat.add_le_add hac.2 hbd.2⟩

/-! ### 1. SCALARIZATION (the honest class of "summing into one figure") -/

/-- A scalarization: ANY function collapsing the pair into one figure that is
monotone in the Pareto order - equivalently, weakly monotone in both
coordinates. This is the honest class: it contains the sum, the max, and every
lexicographic order, and it excludes nothing that a reasonable "one figure"
would want.
-/
def IsScalarization (s : Cost → Nat) : Prop :=
  ∀ c d : Cost, costLe c d → s c ≤ s d

/-- The sum scalarization: both currencies paid into one figure. -/
def sumCost (c : Cost) : Nat := c.1 + c.2

/-- The sum is a scalarization. -/
theorem sumCost_isScalarization : IsScalarization sumCost :=
  fun _ _ h => Nat.add_le_add h.1 h.2

/-- The max is a scalarization. -/
theorem maxCost_isScalarization :
    IsScalarization (fun c : Cost => max c.1 c.2) := by
  intro c d h
  obtain ⟨h1, h2⟩ := h
  show max c.1 c.2 ≤ max d.1 d.2
  exact Nat.max_le.mpr
    ⟨le_trans h1 (Nat.le_max_left _ _), le_trans h2 (Nat.le_max_right _ _)⟩

/-- A lexicographic scalarization (bits first, at a toy weight large enough for
the toy actions). -/
def lexCost (c : Cost) : Nat := c.1 * 1000 + c.2

/-- The lexicographic order is a scalarization. -/
theorem lexCost_isScalarization : IsScalarization lexCost :=
  fun _ _ h => Nat.add_le_add (Nat.mul_le_mul_right _ h.1) h.2

/-- The class is NON-EMPTY. -/
theorem isScalarization_nonempty : ∃ s : Cost → Nat, IsScalarization s :=
  ⟨sumCost, sumCost_isScalarization⟩

/-- **THE SUM RESPECTS STRICT PARETO DOMINANCE** (it is not a strawman): a
strictly dominant cost is strictly cheaper by the sum.
-/
theorem sumCost_strict_mono {c d : Cost} (h : costLe c d) (hne : c ≠ d) :
    sumCost c < sumCost d := by
  obtain ⟨h1, h2⟩ := h
  show c.1 + c.2 < d.1 + d.2
  refine lt_of_le_of_ne (Nat.add_le_add h1 h2) ?_
  intro hEq
  apply hne
  have h1' : d.1 ≤ c.1 := by
    have h : d.1 + d.2 ≤ c.1 + d.2 := by
      rw [← hEq]
      exact Nat.add_le_add_left h2 c.1
    exact Nat.le_of_add_le_add_right h
  have h2' : d.2 ≤ c.2 := by
    have h : d.1 + d.2 ≤ d.1 + c.2 := by
      rw [← hEq]
      exact Nat.add_le_add_right h1 c.2
    exact Nat.le_of_add_le_add_left h
  exact Prod.ext (le_antisymm h1 h1') (le_antisymm h2 h2')

/-! ### 2. THE SEPARATION (no one figure is faithful to both currencies) -/

/-- A cost expensive to DESCRIBE and free to CHECK. -/
def manyBits : Cost := (2, 0)

/-- A cost cheap to DESCRIBE and expensive to CHECK. -/
def manyActions : Cost := (0, 1)

/-- The two are Pareto-incomparable: neither dominates. -/
theorem incomparable_pair :
    ¬ costLe manyBits manyActions ∧ ¬ costLe manyActions manyBits := by
  constructor
  · intro h
    exact absurd h.1 (by decide)
  · intro h
    exact absurd h.2 (by decide)

/-- Strict faithfulness to BOTH coordinate orders: a coordinate that is
strictly worse must be ranked strictly worse, whatever the other coordinate.
-/
def FaithfulBoth (s : Cost → Nat) : Prop :=
  (∀ c d : Cost, c.1 < d.1 → s c < s d) ∧
  (∀ c d : Cost, c.2 < d.2 → s c < s d)

/-- **THE CORE IMPOSSIBILITY:** no function is faithful to both coordinate
orders - if `c` is better in bits and `d` better in actions, faithfulness
demands `s c < s d` and `s d < s c` at once.
-/
theorem faithful_eliminates_incomparable (s : Cost → Nat) (h : FaithfulBoth s)
    {c d : Cost} (h1 : c.1 < d.1) (h2 : d.2 < c.2) : False := by
  obtain ⟨hb, ha⟩ := h
  exact (lt_asymm (hb _ _ h1)) (ha _ _ h2)

/-- **THE SEPARATION:** no function at all - hence no scalarization - is
strictly faithful to both orders. This is the two-currencies principle as a
theorem: the pair's two orders cannot be embedded into one figure.
-/
theorem no_faithful_scalarization (s : Cost → Nat) : ¬ FaithfulBoth s := by
  intro h
  exact faithful_eliminates_incomparable s h
    (by decide : manyActions.1 < manyBits.1)
    (by decide : manyBits.2 < manyActions.2)

/-- `s` inverts a coordinate order on the pair `manyBits`/`manyActions`: it
ranks the cost that is worse in one coordinate strictly BETTER.
-/
def InvertsOneOrder (s : Cost → Nat) : Prop :=
  (manyActions.1 < manyBits.1 ∧ s manyActions < s manyBits) ∨
  (manyBits.2 < manyActions.2 ∧ s manyBits < s manyActions)

/-- **THE DILEMMA:** every scalarization either TIES the Pareto-incomparable
pair (is constant on it) or INVERTS one of the two coordinate orders on it.
There is no third option - the trichotomy of `Nat`.
-/
theorem scalarization_ties_or_inverts (s : Cost → Nat) :
    s manyBits = s manyActions ∨ InvertsOneOrder s := by
  rcases Nat.lt_trichotomy (s manyBits) (s manyActions) with h | h | h
  · exact Or.inr (Or.inr ⟨by decide, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨by decide, h⟩)

/-! ### 3. THE PARETO READING (a partial order, with incomparable elements) -/

/-- **THE PARETO ORDER IS A PARTIAL ORDER** on the toy carrier (the three
proofs are general). -/
theorem costLe_partialOrder :
    (∀ c : Cost, costLe c c) ∧
    (∀ a b c : Cost, costLe a b → costLe b c → costLe a c) ∧
    (∀ a b : Cost, costLe a b → costLe b a → a = b) :=
  ⟨costLe_refl, fun _ _ _ => costLe_trans, fun _ _ => costLe_antisymm⟩

/-- **THE ORDER IS NOT TOTAL:** the pair `(2,0)`, `(0,1)` witnesses it - the
partial order has genuinely incomparable elements, which is exactly where the
two currencies live.
-/
theorem not_total : ¬ ∀ c d : Cost, costLe c d ∨ costLe d c := by
  intro h
  rcases h manyBits manyActions with h' | h'
  · exact incomparable_pair.1 h'
  · exact incomparable_pair.2 h'

/-! ### 4. THE TOY WORLD (the capstone: the pair decides, the sum does not)

The task: find the first `true` in a bit string of length 8. Two procedures:
the SCAN (a short program that walks the string - many actions, counted by a
real recursion) and the TABLE (the answers written out - a long description,
one action). The world has a resource budget and its verdict is whether a
procedure fits it. The bit counts are STIPULATED description lengths; the
scan's action count is COMPUTED.
-/

/-- The toy task: a bit string whose only `true` is at the end. -/
def target : List Bool :=
  [false, false, false, false, false, false, false, true]

/-- The scan's ACTION count, an actual recursion: one step per entry examined,
plus the final step that reads the hit. -/
def scanSteps : List Bool → Nat
  | [] => 1
  | b :: rest => 1 + (if b then 0 else scanSteps rest)

/-- On the target the scan takes exactly 8 actions. -/
theorem scanSteps_target : scanSteps target = 8 := by decide

/-- The table's ACTION count: one lookup. -/
def tableSteps : Nat := 1

/-- The scan's description length (a loop and a test). -/
def scanBits : Nat := 2

/-- The table's description length: the eight answers written out. -/
def tableBits : Nat := 10

/-- The scan's cost. -/
def costScan : Cost := (scanBits, scanSteps target)

/-- The table's cost. -/
def costTable : Cost := (tableBits, tableSteps)

/-- The scan's cost is `(2, 8)`. -/
theorem costScan_eq : costScan = (2, 8) := by decide

/-- The table's cost is `(10, 1)`. -/
theorem costTable_eq : costTable = (10, 1) := by decide

/-- The world's step budget. -/
def stepBudget : Nat := 4

/-- The world's VERDICT under the step budget: feasible iff the ACTION count
fits. Bits are free here; actions are the currency this world spends. -/
def feasible (c : Cost) : Bool := decide (c.2 ≤ stepBudget)

/-- The scan does not fit the step budget. -/
theorem scan_infeasible : feasible costScan = false := by decide

/-- The table fits the step budget. -/
theorem table_feasible : feasible costTable = true := by decide

/-- The sum ranks the scan strictly cheaper: `10 < 11`. -/
theorem sum_prefers_scan : sumCost costScan < sumCost costTable := by decide

/-- **THE CAPSTONE:** the sum prefers the scan, but the scan does not finish
and the table does. The scalar verdict is WRONG; the pair's action coordinate
is RIGHT.
-/
theorem sum_gets_it_wrong :
    sumCost costScan < sumCost costTable ∧
    feasible costScan = false ∧ feasible costTable = true :=
  ⟨sum_prefers_scan, scan_infeasible, table_feasible⟩

/-- The pair reads BOTH currencies and they disagree: the scan is cheaper in
bits, the table in actions. -/
theorem pair_disagrees :
    costScan.1 < costTable.1 ∧ costTable.2 < costScan.2 := by
  decide

/-- The world's verdict is monotone in the ACTION coordinate: fewer actions is
never worse. This is why the action coordinate is the deciding one here.
-/
theorem feasible_mono_actions {c d : Cost} (h : c.2 ≤ d.2) (hd : feasible d = true) :
    feasible c = true := by
  unfold feasible stepBudget at hd ⊢
  exact decide_eq_true (le_trans h (of_decide_eq_true hd))

/-- **THE PAIR DECIDES:** the table is feasible, the scan is not, and the pair
exhibits exactly why - fewer actions. -/
theorem pair_decides :
    feasible costTable = true ∧ feasible costScan = false ∧
    costTable.2 < costScan.2 :=
  ⟨table_feasible, scan_infeasible, by decide⟩

/-- **MONOTONICITY ALONE DOES NOT PRESERVE THE VERDICT:** some scalarization
(the sum) is monotone in both coordinates yet ranks the infeasible procedure
first. -/
theorem scalarization_can_get_it_wrong :
    ∃ s : Cost → Nat, IsScalarization s ∧ s costScan < s costTable :=
  ⟨sumCost, sumCost_isScalarization, sum_prefers_scan⟩

/-- The MIRROR world: a DESCRIPTION budget instead of a step budget. -/
def bitBudget : Nat := 5

/-- Feasible iff the BIT count fits. -/
def fitsBits (c : Cost) : Bool := decide (c.1 ≤ bitBudget)

/-- In the mirror world the scan fits. -/
theorem mirror_scan_feasible : fitsBits costScan = true := by decide

/-- In the mirror world the table does not. -/
theorem mirror_table_infeasible : fitsBits costTable = false := by decide

/-- **THE MIRROR:** in the description-budget world the sum's preference is the
RIGHT one. Same costs, different world, opposite verdict - the pair carries
both worlds; the sum is right in one and wrong in the other.
-/
theorem mirror_sum_agrees :
    sumCost costScan < sumCost costTable ∧
    fitsBits costScan = true ∧ fitsBits costTable = false :=
  ⟨sum_prefers_scan, mirror_scan_feasible, mirror_table_infeasible⟩

/-- **NO SCALARIZATION SEES BOTH WORLDS:** no `s` ranks the table below the
scan (as the step-budget world demands) and also the scan below the table (as
the description-budget world demands) - the two worlds impose opposite orders
on the same pair.
-/
theorem no_scalarization_for_both_worlds (s : Cost → Nat) :
    ¬ (s costTable < s costScan ∧ s costScan < s costTable) :=
  fun h => (lt_asymm h.1) h.2

/-! ### 5. THE NAMED GAPS (remarks - never claimed)

(a) THE BIT COUNTS: the description lengths `scanBits` and `tableBits` are
    STIPULATED bookkeeping - how many bits the program text takes. The scan's
    ACTION count is computed by a real recursion; its bit count is not.
(b) THE GENERAL LESSON: the toy proves `no_faithful_scalarization` and the
    partial order's incomparability - a scalarization is a QUOTIENT of the
    cost monoid, and quotients lose exactly the incomparabilities. Whether a
    given world's verdict is a scalarization or a coordinate is a property of
    the WORLD (the two worlds above answer differently), not of the costs.
(c) THE HARDNESS READING: in the step-budget world the verdict lives in the
    ACTION currency, not the bits - the corridor's invariant's toy instance.
    This is a toy; nothing here claims P = NP, P != NP, or hardness of any
    real problem.
(d) THE TWO-GRADE DISCIPLINE: the formal grade stays open; the toy certifies
    the SHAPE of the principle, never the world's real cost function.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited) -/

#print axioms costAdd_assoc
#print axioms costAdd_comm
#print axioms costAdd_zero
#print axioms zero_costAdd
#print axioms costAdd_bits
#print axioms costAdd_actions
#print axioms costAdd_strict_bits
#print axioms costAdd_strict_actions
#print axioms costLe_refl
#print axioms costLe_trans
#print axioms costLe_antisymm
#print axioms costAdd_mono_left
#print axioms costAdd_mono_right
#print axioms costAdd_mono
#print axioms sumCost_isScalarization
#print axioms maxCost_isScalarization
#print axioms lexCost_isScalarization
#print axioms isScalarization_nonempty
#print axioms sumCost_strict_mono
#print axioms incomparable_pair
#print axioms faithful_eliminates_incomparable
#print axioms no_faithful_scalarization
#print axioms scalarization_ties_or_inverts
#print axioms costLe_partialOrder
#print axioms not_total
#print axioms scanSteps_target
#print axioms costScan_eq
#print axioms costTable_eq
#print axioms scan_infeasible
#print axioms table_feasible
#print axioms sum_prefers_scan
#print axioms sum_gets_it_wrong
#print axioms pair_disagrees
#print axioms feasible_mono_actions
#print axioms pair_decides
#print axioms scalarization_can_get_it_wrong
#print axioms mirror_scan_feasible
#print axioms mirror_table_infeasible
#print axioms mirror_sum_agrees
#print axioms no_scalarization_for_both_worlds

#check @Cost
#check @costAdd
#check @costZero
#check @costLe
#check @IsScalarization
#check @FaithfulBoth
#check @InvertsOneOrder
#check @sumCost

end TwoCurrencies
