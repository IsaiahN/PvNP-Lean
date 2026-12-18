import Mathlib.Tactic

/-!
# TwoCurrencyToy2 — THE TWO-CURRENCY PRICE GRAMMAR AT TOY SCALE

ONE TARGET: a price is TWO currencies that are NEVER SUMMED.
  * `bits`    prices the DESCRIPTION (how much to write down).
  * `actions` prices the CHECK     (how much to find out whether it holds).
Composition adds PER CURRENCY. No operation of the grammar forms a single
figure. The load-bearing fact is proved: NO function `Price -> Nat` (hence no
scalarization, sum / max / lex included) is strictly faithful to BOTH
coordinate orders at once (Fig 12 :125-130: "summing them into one figure is
the error").

This is a TOY. It certifies the SHAPE of the grammar at finite scale. It is a
landing, NOT a general-grade priced-actions receipt (R1/R2/R3 stay open). No
P/NP claim, no circuit bound, no collapse. The two grades are never merged.

THE COST OF THE CLAIM: every carrier is `Nat`, every order is decidable, every
closed claim is `by decide` or a short arithmetic proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000

namespace TwoCurrencyToy2

/-! ### 0. The two currencies, kept apart -/

/-- A price: two SEPARATE currencies. `bits` prices the DESCRIPTION;
    `actions` prices the CHECK. The two are never summed — there is no single
    figure in a `Price`. -/
structure Price where
  bits : Nat
  actions : Nat
  deriving DecidableEq, Repr

/-- The description currency (bits). -/
def descr (p : Price) : Nat := p.bits

/-- The check currency (actions). -/
def check (p : Price) : Nat := p.actions

/-- Composition of prices: PER-CURRENCY addition. This is the one operation
    the grammar allows — never a scalar sum. -/
def compose (p q : Price) : Price :=
  ⟨p.bits + q.bits, p.actions + q.actions⟩

/-- The empty price: nothing to describe, nothing to check. -/
def zero : Price := ⟨0, 0⟩

theorem compose_assoc (a b c : Price) :
    compose (compose a b) c = compose a (compose b c) := by
  cases a <;> cases b <;> cases c <;> simp [compose, Nat.add_assoc]

theorem compose_comm (a b : Price) : compose a b = compose b a := by
  cases a <;> cases b <;> simp [compose, Nat.add_comm]

theorem compose_zero (a : Price) : compose a zero = a := by
  cases a <;> simp [compose, zero]

theorem zero_compose (a : Price) : compose zero a = a := by
  cases a <;> simp [compose, zero]

/-- Strict monotonicity of composition in the BITS (description) currency. -/
theorem compose_strict_bits {a c : Price} (b : Price) (h : a.bits < c.bits) :
    (compose a b).bits < (compose c b).bits :=
  Nat.add_lt_add_right h b.bits

/-- Strict monotonicity of composition in the ACTIONS (check) currency. -/
theorem compose_strict_actions {a c : Price} (b : Price) (h : a.actions < c.actions) :
    (compose b a).actions < (compose b c).actions :=
  Nat.add_lt_add_left h b.actions

/-! ### 1. The Pareto order: a genuine partial order with incomparable prices -/

/-- Pareto order on prices: at most in BOTH currencies. -/
def pLe (p q : Price) : Prop := p.bits ≤ q.bits ∧ p.actions ≤ q.actions

theorem pLe_refl (p : Price) : pLe p p := ⟨le_rfl, le_rfl⟩

theorem pLe_trans {a b c : Price} (hab : pLe a b) (hbc : pLe b c) : pLe a c :=
  ⟨Nat.le_trans hab.1 hbc.1, Nat.le_trans hab.2 hbc.2⟩

theorem pLe_antisymm {a b : Price} (hab : pLe a b) (hba : pLe b a) : a = b := by
  rcases a with ⟨abits, aacts⟩
  rcases b with ⟨bbits, bacts⟩
  simp [pLe] at hab hba ⊢
  exact ⟨Nat.le_antisymm hab.1 hba.1, Nat.le_antisymm hab.2 hba.2⟩

/-- Composition preserves the Pareto order. -/
theorem compose_mono {a b c d : Price} (hac : pLe a c) (hbd : pLe b d) :
    pLe (compose a b) (compose c d) :=
  ⟨Nat.add_le_add hac.1 hbd.1, Nat.add_le_add hac.2 hbd.2⟩

/-- A price expensive to DESCRIBE and free to CHECK. -/
def manyBits : Price := ⟨2, 0⟩

/-- A price cheap to DESCRIBE and expensive to CHECK. -/
def manyActions : Price := ⟨0, 1⟩

/-- The two are Pareto-incomparable: neither dominates. This is where the two
    currencies live — no single figure may order this pair. -/
theorem incomparable :
    ¬ pLe manyBits manyActions ∧ ¬ pLe manyActions manyBits := by
  norm_num [pLe, manyBits, manyActions]

theorem pLe_partialOrder :
    (∀ p : Price, pLe p p) ∧
    (∀ a b c : Price, pLe a b → pLe b c → pLe a c) ∧
    (∀ a b : Price, pLe a b → pLe b a → a = b) :=
  ⟨pLe_refl, fun _ _ _ => pLe_trans, fun _ _ => pLe_antisymm⟩

theorem pLe_not_total : ¬ ∀ a b : Price, pLe a b ∨ pLe b a := by
  intro h
  rcases h manyBits manyActions with h' | h'
  · exact incomparable.1 h'
  · exact incomparable.2 h'

/-! ### 2. The load-bearing fact: NO faithful scalarization -/

/-- Strict faithfulness to BOTH currencies: a price strictly worse in one
    currency must rank strictly worse, whatever the other currency says. -/
def FaithfulBoth (s : Price → Nat) : Prop :=
  (∀ p q : Price, p.bits < q.bits → s p < s q) ∧
  (∀ p q : Price, p.actions < q.actions → s p < s q)

/-- The impossible configuration: if `c` is better in bits and `d` better in
    actions, faithfulness demands `s c < s d` AND `s d < s c` at once. -/
theorem faithful_eliminates_incomparable (s : Price → Nat) (h : FaithfulBoth s)
    {c d : Price} (hbits : c.bits < d.bits) (hacts : d.actions < c.actions) : False := by
  obtain ⟨hb, ha⟩ := h
  exact (lt_asymm (hb c d hbits)) (ha d c hacts)

/-- **THE SEPARATION:** no function at all — hence no scalarization — is
    strictly faithful to both currencies. The two coordinate orders cannot be
    embedded into one figure. -/
theorem no_faithful_scalarization (s : Price → Nat) : ¬ FaithfulBoth s := by
  intro h
  exact faithful_eliminates_incomparable s h
    (by decide : manyActions.bits < manyBits.bits)
    (by decide : manyBits.actions < manyActions.actions)

/-! ### 3. Scalarizations exist, and one can still get the verdict wrong -/

/-- A scalarization: any function monotone in the Pareto order (equivalently,
    weakly monotone in both currencies). This is the honest class: it contains
    the sum, max, and lexicographic readings. -/
def IsScalarization (s : Price → Nat) : Prop :=
  ∀ p q : Price, pLe p q → s p ≤ s q

/-- The sum: the forbidden single figure (both currencies paid into one). -/
def sumPrice (p : Price) : Nat := p.bits + p.actions

theorem sumPrice_isScalarization : IsScalarization sumPrice :=
  fun _ _ h => Nat.add_le_add h.1 h.2

theorem isScalarization_nonempty : ∃ s : Price → Nat, IsScalarization s :=
  ⟨sumPrice, sumPrice_isScalarization⟩

/-- The sum RESPECTS strict Pareto dominance — it is not a strawman. -/
theorem sumPrice_strict_mono {p q : Price} (h : pLe p q) (hne : p ≠ q) :
    sumPrice p < sumPrice q := by
  obtain ⟨h1, h2⟩ := h
  show p.bits + p.actions < q.bits + q.actions
  refine lt_of_le_of_ne (Nat.add_le_add h1 h2) ?_
  intro hEq
  apply hne
  have h1' : q.bits ≤ p.bits := by
    have hz : q.bits + q.actions ≤ p.bits + q.actions := by
      rw [← hEq]
      exact Nat.add_le_add_left h2 p.bits
    exact Nat.le_of_add_le_add_right hz
  have h2' : q.actions ≤ p.actions := by
    have hz : q.bits + q.actions ≤ q.bits + p.actions := by
      rw [← hEq]
      exact Nat.add_le_add_right h1 p.actions
    exact Nat.le_of_add_le_add_left hz
  rcases p with ⟨pbits, pacts⟩
  rcases q with ⟨qbits, qacts⟩
  simp [pLe] at h1 h2 h1' h2' ⊢
  exact ⟨Nat.le_antisymm h1 h1', Nat.le_antisymm h2 h2'⟩

/-! ### 4. Toy world: the pair decides, the sum does not -/

/-- The scan: short description (2 bits), many check actions (8). -/
def scan : Price := ⟨2, 8⟩

/-- The table: long description (10 bits), one check action. -/
def table : Price := ⟨10, 1⟩

/-- A step (action) budget. -/
def stepBudget : Nat := 4

/-- Feasibility in the action-currency world: only the CHECK count is spent. -/
def feasible (p : Price) : Bool := decide (p.actions ≤ stepBudget)

theorem scan_infeasible : feasible scan = false := by decide
theorem table_feasible : feasible table = true := by decide

/-- The sum prefers the scan (`10 < 11`) — the scalar verdict. -/
theorem sum_prefers_scan : sumPrice scan < sumPrice table := by decide

/-- **CAPSTONE:** the sum prefers the scan, but the scan does not finish and
    the table does. The scalar verdict is WRONG; the CHECK currency is right. -/
theorem sum_gets_it_wrong :
    sumPrice scan < sumPrice table ∧
    feasible scan = false ∧ feasible table = true :=
  ⟨sum_prefers_scan, scan_infeasible, table_feasible⟩

/-- The two currencies disagree on the pair: scan cheaper in bits, table in
    actions. That disagreement is exactly what a single figure erases. -/
theorem pair_disagrees : scan.bits < table.bits ∧ table.actions < scan.actions := by
  decide

/-- A scalarization can be monotone in both currencies and still rank the
    infeasible procedure first. -/
theorem scalarization_can_get_it_wrong :
    ∃ s : Price → Nat, IsScalarization s ∧ s scan < s table :=
  ⟨sumPrice, sumPrice_isScalarization, sum_prefers_scan⟩

/-- The MIRROR world: a DESCRIPTION budget, where the scan fits and the table
    does not. Same prices, opposite verdict — the pair carries both worlds, no
    single figure is right in both. -/
def bitBudget : Nat := 5
def fitsBits (p : Price) : Bool := decide (p.bits ≤ bitBudget)

theorem mirror_scan_feasible : fitsBits scan = true := by decide
theorem mirror_table_infeasible : fitsBits table = false := by decide

theorem mirror_sum_agrees :
    sumPrice scan < sumPrice table ∧
    fitsBits scan = true ∧ fitsBits table = false :=
  ⟨sum_prefers_scan, mirror_scan_feasible, mirror_table_infeasible⟩

/-- No single figure ranks table-below-scan (action world) AND scan-below-table
    (description world) on the same pair. -/
theorem no_scalarization_for_both_worlds (s : Price → Nat) :
    ¬ (s table < s scan ∧ s scan < s table) :=
  fun h => (lt_asymm h.1) h.2

/-! ### 5. Named gaps — never claimed -/

/-
(a) The bit counts of `scan` and `table` are STIPULATED description lengths;
    the action count is here a literal constant, not a computed recursion.
    This is a TOY of the grammar, not a measurement of any real system.
(b) The general lesson (a scalarization is a quotient of the price monoid and
    quotients lose incomparabilities) is proved only at this finite scale.
(c) NOTHING here claims P = NP, P != NP, a circuit bound, or hardness of any
    real problem. The route ceiling is intact.
(d) This receipt is a LANDING graded TOY. It is NOT the standing open object
    "priced actions" (R1/R2/R3). Two grades never merged.
-/

/-! ### The axiom audit -/

#print axioms compose_assoc
#print axioms compose_comm
#print axioms compose_zero
#print axioms zero_compose
#print axioms compose_strict_bits
#print axioms compose_strict_actions
#print axioms pLe_refl
#print axioms pLe_trans
#print axioms pLe_antisymm
#print axioms compose_mono
#print axioms incomparable
#print axioms pLe_partialOrder
#print axioms pLe_not_total
#print axioms faithful_eliminates_incomparable
#print axioms no_faithful_scalarization
#print axioms sumPrice_isScalarization
#print axioms isScalarization_nonempty
#print axioms sumPrice_strict_mono
#print axioms scan_infeasible
#print axioms table_feasible
#print axioms sum_prefers_scan
#print axioms sum_gets_it_wrong
#print axioms pair_disagrees
#print axioms scalarization_can_get_it_wrong
#print axioms mirror_sum_agrees
#print axioms no_scalarization_for_both_worlds

#check @Price
#check @compose
#check @pLe
#check @FaithfulBoth
#check @no_faithful_scalarization

end TwoCurrencyToy2
