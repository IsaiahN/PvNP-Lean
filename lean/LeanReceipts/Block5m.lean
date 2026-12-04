import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5f
import LeanReceipts.Block5g
import Mathlib.Tactic

/-!
# B5M / S3 — THE BUDGET'S BITE: the BUDGETED depth-4 class, formalized

S3-D1 (Block5g) banked the honest surprise: the UNBUDGETED depth-4 class is
functionally contained in S2 (`d4GateEval_eq_midEvalR` — every D4 gate is a
flat gate; the containment consumes NO inner budget). This file formalizes the
BITE of `d4InnerBudget` — the frontier's first composition lever. It is a NEW
file: nothing existing is touched.

## §A. THE BUDGETED CLASS (stated)

`Bud4 b G` = the per-gate budget predicate (`richSize G.inner ≤ b`);
`BudgetedD4 b c` = the Ac0D4 circuits whose EVERY gate's inner is budgeted ≤ b
(= the carried fragment `d4InnerBudget c b`, definitionally — `budgetedD4_iff`);
`D4B b` = the same per-gate class as a subtype, with the eval INHERITED from
the plain D4 gate's (`d4bEval`, `d4bEvalCirc_eq`).

## §B. THE BITE'S HONEST CONTENT (what is proven here)

1. THE DESCRIPTION-SAVING INSTANCE (§2): at the toy scale w = 2, the XOR
   function has a budgeted-D4 description costing richSize 2 (the OR of the two
   composed disjuncts) while its flat truth-table description costs 2^2 = 4
   rows: `description_saving_exists` — `2 < 4`, the counts differ, on ALL
   inputs the same function.
2. THE BUDGET'S RESTRICTION INSTANCES (§3): at the honest corner b = 0 the
   composition affords ONLY the constant-false inner, so every function with a
   TRUE point is out of budget (`budget0_min_form`, `budget0_restricts`,
   `idGate_min_budget` — the 1-wire identity's minimum budgeted inner size is
   > 0).
3. THE HONEST COUNTERWEIGHT (§2b): a MidRich gate is an arbitrary truth table
   — DATA, unbudgeted by `richSize` — so a ONE-gate inner already realizes
   EVERY flat gate's function (`budget1_no_function_restriction`): at ANY
   budget ≥ 1 the budget restricts NOTHING at the per-gate function level.
   The bite is NOT in the function set — exactly the honest reading; the
   bite is in the DESCRIPTION accounting (the counts of §2) and at the b = 0
   corner (§3).
4. THE TRANSPORT'S HONEST DIRECTION (§4): the budgeted resistance clause
   `ResistsD4B` is IMPLIED by the S2 resistance (`resistsD4B_of_resistsRich`,
   through the banked budget-free containment) — the resistance over the
   smaller class is the weaker claim. Two exact strength datums bank the
   reading: at b ≥ 1 the budgeted clause is EXACTLY the unbudgeted one
   (`resistsD4B_iff_resistsD4`), and at b = 0 it collapses to the
   certificate's ON-point existence (`resistsD4B_zero_iff`). The budget's
   value at the resistance level is the RECEIPT COMPACTNESS (the compact D4
   descriptions per receipt, §2's saving instance), never a stronger claim.

## §C. THE HONESTY

NO P vs NP claim and NO P != NP claim anywhere. Every definition is a FILTER
on the receipts, never a claim about SAT or circuits. The two-ledger
accounting (richSize gates x table rows) is the composed-measure session's
deliverable and is NOT claimed here.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5M

open B5G

/-! ### 0. THE RANGE HELPERS (the local-position machinery's base) -/

/-- `(List.range n).Nodup` — the local-position wire list is duplicate-free
(proved here by the append induction; the self-contained base for the
single-gate inner's `hnodup`). -/
theorem nodup_range_self : ∀ n : Nat, (List.range n).Nodup := by
  intro n
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ]
    show (List.range n ++ [n]).Pairwise fun x y => (x : Nat) ≠ y
    rw [List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton (fun x y : Nat => x ≠ y) n, ?_⟩
    intro x hx y hy hxy
    have h1 : x < n := List.mem_range.mp hx
    have h2 : y = n := List.mem_singleton.mp hy
    omega

/-- **THE PROJECTION-PATTERN LEMMA (PROVEN):** the pattern index of the
PROJECTED input over the local positions `[0 .. k-1]` IS the pattern index
over the gate's own wires — the local gate's table lookup lands on exactly
the row the flat form would consult. -/
theorem patIdx_range_projIn (ws : List Nat) (a : List Bool) :
    patIdx (List.range ws.length) (projIn ws a) = patIdx ws a := by
  have hRlt : patIdx ws a < 2 ^ (List.range ws.length).length := by
    rw [List.length_range]
    exact patIdx_lt ws a
  have hbitsR : ∀ j : Nat, j < (List.range ws.length).length →
      rowBit (List.range ws.length).length (patIdx ws a) j
        = (projIn ws a).getD (atIdx (List.range ws.length) j) false := by
    intro j hj
    rw [List.length_range] at hj ⊢
    rw [atIdx_range ws.length j hj]
    show decide ((patIdx ws a / 2 ^ (ws.length - 1 - j)) % 2 = 1)
        = (projIn ws a).getD j false
    rw [projIn_getD ws a j hj, patIdx_bit ws a j hj]
    cases hb : a.getD (atIdx ws j) false <;> rfl
  exact patIdx_eq_of_bits (List.range ws.length) (projIn ws a) (patIdx ws a)
    hRlt hbitsR

/-! ### 1. THE BUDGETED CLASS (the class + the inherited eval) -/

/-- **THE PER-GATE BUDGET PREDICATE:** a D4 gate is `b`-budgeted when its
inner depth-3 circuit has at most `b` rich gates — the gate-level fragment
whose gate-list lift IS Block5g's carried `d4InnerBudget c b`. -/
def Bud4 (b : Nat) (G : D4Gate) : Prop := richSize G.inner ≤ b

/-- **THE BUDGETED DEPTH-4 CLASS:** the `Ac0D4` circuits whose EVERY gate's
inner is budgeted ≤ `b` — the budgeted composition, the frontier's first
lever's bite class. -/
def BudgetedD4 (b : Nat) (c : Ac0D4) : Prop := ∀ G ∈ c.gates, richSize G.inner ≤ b

/-- **THE PIN (PROVEN, definitional):** the budgeted class is EXACTLY the
carried budget fragment `d4InnerBudget c b` — no more, no less. -/
theorem budgetedD4_iff_d4InnerBudget (b : Nat) (c : Ac0D4) :
    BudgetedD4 b c ↔ d4InnerBudget c b := Iff.rfl

/-- Budget monotonicity: a `b`-budgeted circuit is `b'`-budgeted for `b ≤ b'`
(the fragment is downward-closed in the budget, as a filter must be). -/
theorem budgetedD4_monotone {b b' : Nat} {c : Ac0D4} (hbb : b ≤ b')
    (h : BudgetedD4 b c) : BudgetedD4 b' c :=
  fun G hG => Nat.le_trans (h G hG) hbb

/-- **THE BUDGETED GATE, AS A TYPE** (the `{G : D4Gate // richSize G.inner ≤ b}`
shape): the per-gate budgeted class as a subtype. -/
def D4B (b : Nat) : Type := {G : D4Gate // richSize G.inner ≤ b}

/-- **THE BUDGETED GATE'S EVAL (inherited):** a budgeted gate evaluates by
the PLAIN D4 gate's eval on its value — the class carries Block5g's eval
unchanged. -/
def d4bEval (b : Nat) (G : D4B b) (a : List Bool) : Bool := d4GateEval G.val a

/-- The inheritance, as an identity. -/
theorem d4bEval_eq (b : Nat) (G : D4B b) (a : List Bool) :
    d4bEval b G a = d4GateEval G.val a := rfl

/-- The budgeted OR-circuit over a list of budgeted gates (the packed
`Ac0D4`). -/
def d4bCirc (b : Nat) (gs : List (D4B b)) : Ac0D4 := Ac0D4.mk (gs.map Subtype.val)

/-- The budgeted OR-circuit's eval — the OR over the budgeted gates'
inherited evals. -/
def d4bEvalCirc (b : Nat) (gs : List (D4B b)) (a : List Bool) : Bool :=
  gs.any (fun G => d4GateEval G.val a)

/-- **THE BUDGETED CIRCUIT'S EVAL IS INHERITED (PROVEN):** the budgeted OR's
eval IS `Ac0D4`'s eval on the packed circuit — the class statement carries
Block5g's evaluation unchanged. -/
theorem d4bEvalCirc_eq (b : Nat) (gs : List (D4B b)) (a : List Bool) :
    d4bEvalCirc b gs a = evalD4 (d4bCirc b gs) a := by
  show gs.any (fun G => d4GateEval G.val a)
      = (gs.map Subtype.val).any (fun G => d4GateEval G a)
  rw [any_map Subtype.val (fun G => d4GateEval G a) gs]
  rfl

/-- The packed circuit IS budgeted — the class statement for the subtype
form. -/
theorem budgetedD4_d4bCirc (b : Nat) (gs : List (D4B b)) :
    BudgetedD4 b (d4bCirc b gs) := by
  intro G hG
  obtain ⟨G', hG', hge⟩ := List.mem_map.mp hG
  rw [← hge]
  exact G'.property

/-! ### 2. THE DESCRIPTION-SAVING INSTANCE (the XOR at w = 2, count units) -/

/-- The two composed disjuncts of XOR over the local positions `[0, 1]`:
`a₀ ∧ ¬a₁` and `¬a₀ ∧ a₁`, each as ONE rich middle gate (a 4-row table on
the 2-wire support). -/
def xorT1 : MidRich := MidRich.mk [0, 1] [false, false, true, false] (by decide) (by simp)
def xorT2 : MidRich := MidRich.mk [0, 1] [false, true, false, false] (by decide) (by simp)

/-- The flat XOR gate: the FULL `2^2 = 4`-row truth table (the flat
description of the same function on the same support). -/
def xorFlat : MidRich := MidRich.mk [0, 1] [false, true, true, false] (by decide) (by simp)

theorem xorT1_wires : xorT1.wires = [0, 1] := rfl
theorem xorT1_tt : xorT1.tt = [false, false, true, false] := rfl
theorem xorT2_wires : xorT2.wires = [0, 1] := rfl
theorem xorT2_tt : xorT2.tt = [false, true, false, false] := rfl
theorem xorFlat_wires : xorFlat.wires = [0, 1] := rfl
theorem xorFlat_tt : xorFlat.tt = [false, true, true, false] := rfl

/-- The pattern index on a 2-position support: `2·b₀ + b₁` — the row the
flat form consults (MSB-first over the list order). -/
theorem patIdx_pair (x : List Bool) :
    patIdx [0, 1] x
      = (if x.getD 0 false then 2 else 0) + (if x.getD 1 false then 1 else 0) := by
  show ((if x.getD 0 false then 1 else 0) * 2 ^ 1
      + ((if x.getD 1 false then 1 else 0) * 2 ^ 0 + 0))
    = (if x.getD 0 false then 2 else 0) + (if x.getD 1 false then 1 else 0)
  cases h0 : x.getD 0 false <;> cases h1 : x.getD 1 false <;> rfl

/-- The first disjunct's eval: `a₀ ∧ ¬a₁`. -/
theorem xorT1_eval (x : List Bool) :
    midEvalR xorT1 x = (x.getD 0 false && !x.getD 1 false) := by
  show xorT1.tt.getD (patIdx [0, 1] x) false = (x.getD 0 false && !x.getD 1 false)
  rw [xorT1_tt, patIdx_pair]
  cases h0 : x.getD 0 false <;> cases h1 : x.getD 1 false <;> rfl

/-- The second disjunct's eval: `¬a₀ ∧ a₁`. -/
theorem xorT2_eval (x : List Bool) :
    midEvalR xorT2 x = (!x.getD 0 false && x.getD 1 false) := by
  show xorT2.tt.getD (patIdx [0, 1] x) false = (!x.getD 0 false && x.getD 1 false)
  rw [xorT2_tt, patIdx_pair]
  cases h0 : x.getD 0 false <;> cases h1 : x.getD 1 false <;> rfl

/-- The flat XOR's eval: `a₀ != a₁` (the 4-row table lookup). -/
theorem xorFlat_eval (x : List Bool) :
    midEvalR xorFlat x = (x.getD 0 false != x.getD 1 false) := by
  show xorFlat.tt.getD (patIdx [0, 1] x) false = (x.getD 0 false != x.getD 1 false)
  rw [xorFlat_tt, patIdx_pair]
  cases h0 : x.getD 0 false <;> cases h1 : x.getD 1 false <;> rfl

/-- The composed inner: the OR of the two disjuncts — richSize 2. -/
def xorInner : Ac0Rich := Ac0Rich.mk [xorT1, xorT2]
theorem xorInner_gates : xorInner.gates = [xorT1, xorT2] := rfl

theorem xorD4_hinner : ∀ g ∈ xorInner.gates, ∀ i ∈ g.wires, i < [0, 1].length := by
  intro g hg i hi
  rw [xorInner_gates] at hg
  rcases List.mem_cons.mp hg with h0 | h3
  · subst h0
    rw [xorT1_wires] at hi
    rcases List.mem_cons.mp hi with h1 | h2
    · subst h1
      decide
    · rw [List.mem_singleton] at h2
      subst h2
      decide
  · rw [List.mem_singleton] at h3
    subst h3
    rw [xorT2_wires] at hi
    rcases List.mem_cons.mp hi with h4 | h5
    · subst h4
      decide
    · rw [List.mem_singleton] at h5
      subst h5
      decide

/-- **THE COMPOSED XOR GATE AT DEPTH 4**: support `[0, 1]`, inner = the
2-disjunct composed form — the budgeted description of XOR. -/
def xorD4 : D4Gate := D4Gate.mk [0, 1] xorInner xorD4_hinner (by simp)

/-- **THE COMPOSED-FORM EVAL IDENTITY (PROVEN, on ALL inputs):** the
budgeted-D4 XOR description computes EXACTLY the flat XOR table's function. -/
theorem xorD4_eval (a : List Bool) :
    d4GateEval xorD4 a = midEvalR xorFlat a := by
  show evalRich xorInner (projIn [0, 1] a) = midEvalR xorFlat a
  have h1 : evalRich xorInner (projIn [0, 1] a)
      = (midEvalR xorT1 (projIn [0, 1] a)
          || (midEvalR xorT2 (projIn [0, 1] a) || false)) := rfl
  have p0 : (projIn [0, 1] a).getD 0 false = a.getD 0 false := rfl
  have p1 : (projIn [0, 1] a).getD 1 false = a.getD 1 false := rfl
  rw [h1, xorT1_eval, xorT2_eval, xorFlat_eval, p0, p1]
  cases ha : a.getD 0 false <;> cases hb : a.getD 1 false <;> rfl

/-- The composed form's inner size: **2 rich gates**. -/
theorem xorD4_inner_size : richSize xorD4.inner = 2 := rfl

/-- The flat form's table size: **2^2 = 4 rows**. -/
theorem xorFlat_tt_size : xorFlat.tt.length = 4 := rfl

/-- **THE DESCRIPTION-SAVING INSTANCE (PROVEN, the task's (2a) at the toy
scale):** there is a D4 gate and a flat MidRich gate computing THE SAME
function on ALL inputs whose budgeted-D4 description costs richSize 2 inner
gates while the flat description costs a `2^2 = 4`-row truth table: **2 < 4**
— the counts differ, the description compression is real.

THE HONEST UNITS NOTE: the two counts are in DIFFERENT units (rich gates vs
table rows); the saving is real at the count measure with the composed form
fixed. The two-ledger accounting (richSize x table rows) is the
composed-measure session's deliverable and is NOT claimed here. -/
theorem description_saving_exists :
    ∃ (G : D4Gate) (f : MidRich),
      (∀ a : List Bool, d4GateEval G a = midEvalR f a) ∧ richSize G.inner < f.tt.length :=
  ⟨xorD4, xorFlat, xorD4_eval, by show (2 : Nat) < 4; decide⟩

/-! ### 2b. THE HONEST COUNTERWEIGHT — the budget ≥ 1 restricts NO function

A MidRich gate is an arbitrary truth table — DATA, unbudgeted by `richSize`
(the gate-count measure prices gates, not table entries) — so a ONE-gate
inner already realizes EVERY flat gate's function: the budget-1 D4 gate
class's function set is the FULL flat-gate function set. The naive premise
"the 1-gate inners compute only the leaf functions/aliases" is FALSE for
this encoding — banked here as the exact negation. This is why the bite is
NOT in the function set (the honest reading the task itself reached) and
why the restriction instance lives at the b = 0 corner (§3). -/

/-- The LOCAL gate carrying a flat gate's table over the local positions
`0 .. k-1` — the `hinner` completeness for the single-gate inner (the
projection-pattern lemma makes the lookup land on the flat form's row). -/
def localGate (f : MidRich) : MidRich :=
  MidRich.mk (List.range f.wires.length) f.tt
    (by rw [List.length_range]; exact f.hlen)
    (nodup_range_self f.wires.length)

theorem localGate_wires (f : MidRich) :
    (localGate f).wires = List.range f.wires.length := rfl
theorem localGate_tt (f : MidRich) : (localGate f).tt = f.tt := rfl

/-- The single-gate inner (richSize 1). -/
def bud1InnerF (f : MidRich) : Ac0Rich := Ac0Rich.mk [localGate f]
theorem bud1InnerF_gates (f : MidRich) : (bud1InnerF f).gates = [localGate f] := rfl

theorem bud1InnerF_hinner (f : MidRich) :
    ∀ g ∈ (bud1InnerF f).gates, ∀ i ∈ g.wires, i < f.wires.length := by
  intro g hg i hi
  rw [bud1InnerF_gates] at hg
  rcases List.mem_cons.mp hg with h0 | h1
  · subst h0
    rw [localGate_wires, List.mem_range] at hi
    exact hi
  · exact absurd h1 (by simp)

/-- **THE BUDGET-1 GATE CARRYING A FLAT GATE'S FUNCTION**: same outer wires
(the flat gate's own support), the inner is ONE local gate with the flat
gate's own table. -/
def bud1GateF (f : MidRich) : D4Gate :=
  D4Gate.mk f.wires (bud1InnerF f) (bud1InnerF_hinner f) f.hnodup

theorem bud1GateF_wires (f : MidRich) : (bud1GateF f).wires = f.wires := rfl
theorem bud1GateF_budget (f : MidRich) : richSize (bud1GateF f).inner = 1 := rfl

/-- **THE BUDGET-1 EVAL IDENTITY (PROVEN, on ALL inputs):** the budget-1
gate computes EXACTLY the flat gate's function — the budget ≥ 1 affords the
full table as data. -/
theorem bud1GateF_eval (f : MidRich) (a : List Bool) :
    d4GateEval (bud1GateF f) a = midEvalR f a := by
  show evalRich (bud1InnerF f) (projIn f.wires a) = midEvalR f a
  show (bud1InnerF f).gates.any (fun g => midEvalR g (projIn f.wires a))
      = midEvalR f a
  rw [bud1InnerF_gates, any_singleton]
  show (localGate f).tt.getD (patIdx (localGate f).wires (projIn f.wires a)) false
      = f.tt.getD (patIdx f.wires a) false
  rw [localGate_tt, localGate_wires, patIdx_range_projIn]

/-- **THE HONEST COUNTERWEIGHT (PROVEN):** EVERY flat gate's function is a
budget-1 D4 gate's function — at ANY budget ≥ 1 the budget restricts NOTHING
at the per-gate function level. -/
theorem budget1_no_function_restriction (f : MidRich) :
    ∃ G : D4Gate, richSize G.inner ≤ 1 ∧ ∀ a : List Bool, d4GateEval G a = midEvalR f a :=
  ⟨bud1GateF f, by rw [bud1GateF_budget], bud1GateF_eval f⟩

/-- The budget-1 mirror of a D4 gate: same outer wires, the inner is ONE
local gate carrying the gate's own truth table (`mirrorGate`'s table). -/
def bud1Gate (G : D4Gate) : D4Gate := bud1GateF (mirrorGate G)

theorem bud1Gate_budget (G : D4Gate) : richSize (bud1Gate G).inner = 1 :=
  bud1GateF_budget (mirrorGate G)

theorem bud1Gate_wires (G : D4Gate) : (bud1Gate G).wires = G.wires :=
  bud1GateF_wires (mirrorGate G)

/-- The budget-1 mirror computes the SAME function as the original gate, on
ALL inputs (through the banked per-gate containment). -/
theorem bud1Gate_eval (G : D4Gate) (a : List Bool) :
    d4GateEval (bud1Gate G) a = d4GateEval G a :=
  (bud1GateF_eval (mirrorGate G) a).trans (d4GateEval_eq_midEvalR G a).symm

/-! ### 3. THE RESTRICTION INSTANCES (the honest bite at the b = 0 corner) -/

/-- A rich circuit of richSize 0 is the empty OR: constant FALSE on every
input. -/
theorem evalRich_zero (c : Ac0Rich) (h0 : richSize c = 0) (x : List Bool) :
    evalRich c x = false := by
  cases c with
  | mk gs =>
    show gs.any (fun g => midEvalR g x) = false
    cases gs with
    | nil => rfl
    | cons g gs' =>
      exfalso
      have h0' : (g :: gs').length = 0 := h0
      simp only [List.length_cons] at h0'
      omega

/-- The constant-false budget-0 gate (the ONLY inner the budget 0 affords). -/
def falseGate : D4Gate :=
  D4Gate.mk [] (Ac0Rich.mk [])
    (by intro g hg i hi
        have hg' : g ∈ ([] : List MidRich) := hg
        simp at hg')
    (by exact List.Pairwise.nil)

theorem falseGate_budget : richSize falseGate.inner = 0 := rfl
theorem falseGate_wires : falseGate.wires = [] := rfl
theorem falseGate_eval (a : List Bool) : d4GateEval falseGate a = false := rfl

/-- **THE BUDGET-0 RESTRICTION, MIN-FORM (PROVEN):** any flat gate with a
TRUE point needs inner richSize ≥ 1 — at budget 0 the composition affords
ONLY the constant-false inner, so every non-trivial function is OUT of
budget: for every D4 gate computing `f` on ALL inputs, the minimum budgeted
inner size is `> 0`. -/
theorem budget0_min_form (f : MidRich) (hne : ∃ a : List Bool, midEvalR f a = true)
    (G : D4Gate) (h : ∀ a : List Bool, d4GateEval G a = midEvalR f a) :
    1 ≤ richSize G.inner := by
  by_contra hle
  have hzero : richSize G.inner = 0 := by omega
  obtain ⟨a, ha⟩ := hne
  have h2 : d4GateEval G a = true := by rw [h, ha]
  have h3 : evalRich G.inner (projIn G.wires a) = true := by
    show d4GateEval G a = true
    exact h2
  rw [evalRich_zero G.inner hzero (projIn G.wires a)] at h3
  exact Bool.noConfusion h3

/-- The 1-wire identity flat gate (the restriction instance's function:
the table `2` rows — the smallest non-constant table). -/
def idGate : MidRich := MidRich.mk [0] [false, true] (by decide) (by simp)
theorem idGate_tt : idGate.tt = [false, true] := rfl

theorem idGate_eval_true : midEvalR idGate [true] = true := by decide

/-- **THE RESTRICTION INSTANCE (PROVEN, the task's (2b) at the honest corner):
** there is a function (the 1-wire identity) and a budget corner (b = 0) such
that NO gate inside the budget computes the function — the identity's
minimum budgeted inner size is `> 0 = b`. The exact negation of
`budget1_no_function_restriction` at the corner: the budget DOES bite at 0. -/
theorem budget0_restricts :
    ∃ (f : MidRich) (b : Nat), b = 0 ∧
      ∀ (G : D4Gate), richSize G.inner ≤ b →
        ∃ a : List Bool, d4GateEval G a ≠ midEvalR f a :=
  ⟨idGate, 0, rfl, by
    intro G hG
    have hzero : richSize G.inner = 0 := Nat.le_antisymm hG (Nat.zero_le _)
    refine ⟨[true], ?_⟩
    rw [idGate_eval_true]
    show evalRich G.inner (projIn G.wires [true]) ≠ true
    rw [evalRich_zero G.inner hzero (projIn G.wires [true])]
    exact fun h => Bool.noConfusion h⟩

/-- The min-form instance: the identity's minimum budgeted inner size is
≥ 1 — formally the task's `<f's min inner size> > b` at (w = 1, b = 0). -/
theorem idGate_min_budget (G : D4Gate)
    (h : ∀ a : List Bool, d4GateEval G a = midEvalR idGate a) :
    1 ≤ richSize G.inner :=
  budget0_min_form idGate ⟨[true], idGate_eval_true⟩ G h

/-! ### 4. THE TRANSPORT (the honest direction) -/

/-- **THE BUDGETED RESISTANCE CLAUSE** (the D4 clause over the budgeted
class): every BUDGETED D4 circuit of d4Size `s` with inner budget `b`,
support ≤ `w`, reading only wires `< n`, errs on SOME certificate point.
(The composed-receipt form; the support/width fragments enter exactly as in
`ResistsD4` — the transport needs them.) -/
def ResistsD4B (cert : List (List Bool)) (s b w n : Nat) : Prop :=
  ∀ c : Ac0D4, BudgetedD4 b c → d4Size c = s → d4SupportW c w → d4Width n c →
    ∃ a ∈ cert, evalD4 c a ≠ satOfBits a

/-- **THE WEAKENING (PROVEN):** the unbudgeted clause implies the budgeted
one — the budgeted class is a SUBSET of the D4 class, so the resistance over
the subset is IMPLIED (a WEAKER claim: fewer circuits to resist). -/
theorem resistsD4B_of_resistsD4 (cert : List (List Bool)) (s b w n : Nat)
    (h : ResistsD4 cert s b w n) : ResistsD4B cert s b w n := by
  intro c hbud hs hsup hwidth
  exact h c hs hbud hsup hwidth

/-- **THE TRANSPORT (PROVEN, the honest direction):** the S2 resistance
implies the budgeted D4 resistance at the same `(s, w, n)`, for EVERY budget
`b` — through the banked budget-free containment
`resistsD4_of_resistsRich` (the mirror consumes NO inner budget). THE
HONEST READING: the budgeted resistance is the S2 resistance's RESTRICTION —
trivially implied, never stronger; the budget's value at the resistance
level is the RECEIPT COMPACTNESS (the compact D4 descriptions per receipt,
§2's saving instance), never a stronger claim. -/
theorem resistsD4B_of_resistsRich (cert : List (List Bool)) (s b w n : Nat)
    (h : ResistsRich cert s w n) : ResistsD4B cert s b w n :=
  resistsD4B_of_resistsD4 cert s b w n (resistsD4_of_resistsRich cert s b w n h)

/-- **THE BANKED INSTANTIATION:** A5's S2 receipt (`a5_rich_resists`)
transports to the budgeted D4 clause at EVERY budget — the compact receipts
are available from the same S2 receipt, no new census needed. -/
theorem a5_resistsD4B (b : Nat) : ResistsD4B A5 1 b 1 8 :=
  resistsD4B_of_resistsRich A5 1 b 1 8 a5_rich_resists

/-! #### The exact strength datums (what the budget does and does not do to
the resistance clause's strength) -/

/-- The gate-map congruence: a per-gate eval identity lifts to circuits. -/
theorem evalD4_map_congr (f : D4Gate → D4Gate) : ∀ (gs : List D4Gate) (a : List Bool),
    (∀ G ∈ gs, d4GateEval (f G) a = d4GateEval G a) →
    (gs.map f).any (fun G => d4GateEval G a) = gs.any (fun G => d4GateEval G a) := by
  intro gs
  induction gs with
  | nil => intro a _; rfl
  | cons G gs' ih =>
    intro a h
    show (d4GateEval (f G) a || (gs'.map f).any (fun x => d4GateEval x a))
        = (d4GateEval G a || gs'.any (fun x => d4GateEval x a))
    rw [h G (by simp),
      ih a (fun GG hGG => h GG (by rw [List.mem_cons]; exact Or.inr hGG))]

/-- The bud1-mirror circuit computes EXACTLY the original circuit's eval. -/
theorem evalD4_bud1_eq (c : Ac0D4) (a : List Bool) :
    evalD4 (Ac0D4.mk (c.gates.map bud1Gate)) a = evalD4 c a := by
  cases c with
  | mk gs =>
    show (gs.map bud1Gate).any (fun G => d4GateEval G a)
        = gs.any (fun G => d4GateEval G a)
    exact evalD4_map_congr bud1Gate gs a (fun G hG => bud1Gate_eval G a)

theorem d4Size_map_bud1 (c : Ac0D4) :
    d4Size (Ac0D4.mk (c.gates.map bud1Gate)) = d4Size c := by
  cases c with
  | mk gs =>
    show (gs.map bud1Gate).length = gs.length
    rw [List.length_map]

theorem d4SupportW_map_bud1 (c : Ac0D4) (w : Nat) (h : d4SupportW c w) :
    d4SupportW (Ac0D4.mk (c.gates.map bud1Gate)) w := by
  cases c with
  | mk gs =>
    intro G' hG'
    obtain ⟨G, hG, hge⟩ := List.mem_map.mp hG'
    rw [← hge, bud1Gate_wires]
    exact h G hG

theorem d4Width_map_bud1 (c : Ac0D4) (n : Nat) (h : d4Width n c) :
    d4Width n (Ac0D4.mk (c.gates.map bud1Gate)) := by
  cases c with
  | mk gs =>
    intro G' hG' i hi
    obtain ⟨G, hG, hge⟩ := List.mem_map.mp hG'
    rw [← hge, bud1Gate_wires] at hi
    exact h G hG i hi

/-- **THE B≥1 EQUIVALENCE (PROVEN — the honest datum):** at any budget ≥ 1
the budgeted resistance clause is EXACTLY the unbudgeted one — every D4
gate's function is a budget-1 gate's function (`bud1Gate`), so the subset
restriction restricts nothing functionally. THE BITE'S RECEIPT-LEVEL
READING: the budget bites in the DESCRIPTION accounting (§2–§3), never in
the function set, and (for b ≥ 1) never in the resistance clause's strength. -/
theorem resistsD4B_iff_resistsD4 (cert : List (List Bool)) (s b w n : Nat)
    (hb1 : 1 ≤ b) : ResistsD4B cert s b w n ↔ ResistsD4 cert s b w n := by
  constructor
  · intro hres c hs hbud hsup hwidth
    have hBud : BudgetedD4 b (Ac0D4.mk (c.gates.map bud1Gate)) := by
      intro G' hG'
      obtain ⟨G, hG, hge⟩ := List.mem_map.mp hG'
      rw [← hge, bud1Gate_budget]
      exact hb1
    have hSize : d4Size (Ac0D4.mk (c.gates.map bud1Gate)) = s := by
      rw [d4Size_map_bud1]
      exact hs
    obtain ⟨a, ha, hne⟩ := hres (Ac0D4.mk (c.gates.map bud1Gate)) hBud hSize
      (d4SupportW_map_bud1 c w hsup) (d4Width_map_bud1 c n hwidth)
    refine ⟨a, ha, ?_⟩
    rw [← evalD4_bud1_eq c a]
    exact hne
  · intro h
    exact resistsD4B_of_resistsD4 cert s b w n h

/-- Every budget-0 budgeted D4 circuit computes the constant FALSE — the
b = 0 corner's collapse. -/
theorem evalD4_constFalse_of_budget0 (c : Ac0D4) (hb : BudgetedD4 0 c) (a : List Bool) :
    evalD4 c a = false := by
  cases c with
  | mk gs =>
    show gs.any (fun G => d4GateEval G a) = false
    induction gs with
    | nil => rfl
    | cons G gs' ih =>
      show (d4GateEval G a || gs'.any (fun x => d4GateEval x a)) = false
      have hG : richSize G.inner = 0 := Nat.le_antisymm (hb G List.mem_cons_self)
        (Nat.zero_le _)
      have htail : gs'.any (fun x => d4GateEval x a) = false := by
        show evalD4 (Ac0D4.mk gs') a = false
        exact ih (fun x hx => hb x (by
          show x ∈ G :: gs'
          rw [List.mem_cons]
          exact Or.inr hx))
      rw [show d4GateEval G a = evalRich G.inner (projIn G.wires a) from rfl,
        evalRich_zero G.inner hG, htail]
      rfl

theorem evalD4_replicate_falseGate (s : Nat) (a : List Bool) :
    evalD4 (Ac0D4.mk (List.replicate s falseGate)) a = false := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show (d4GateEval falseGate a
        || evalD4 (Ac0D4.mk (List.replicate s falseGate)) a) = false
    rw [falseGate_eval, ih]
    rfl

theorem d4SupportW_replicate_falseGate (s : Nat) :
    d4SupportW (Ac0D4.mk (List.replicate s falseGate)) 0 := by
  intro G hG
  have hG' : G ∈ List.replicate s falseGate := hG
  rw [List.mem_replicate] at hG'
  obtain ⟨_, hge⟩ := hG'
  rw [hge, falseGate_wires]
  exact Nat.zero_le _

theorem d4Width_replicate_falseGate (s n : Nat) :
    d4Width n (Ac0D4.mk (List.replicate s falseGate)) := by
  intro G hG i hi
  have hG' : G ∈ List.replicate s falseGate := hG
  rw [List.mem_replicate] at hG'
  obtain ⟨_, hge⟩ := hG'
  rw [hge, falseGate_wires] at hi
  exact absurd hi (by simp)

/-- **THE B=0 RECEIPT COLLAPSE (PROVEN):** at budget 0 the budgeted
resistance clause at s ≥ 1 says EXACTLY that the certificate carries a TRUE
point — the budgeted resistance is genuinely weaker at b = 0 (and exactly as
strong at b ≥ 1, by `resistsD4B_iff_resistsD4`). Together: the budget's bite
at the resistance level is the RECEIPT COMPACTNESS (§2's saving instance),
never a stronger claim. -/
theorem resistsD4B_zero_iff (cert : List (List Bool)) (s n : Nat) (hs : 1 ≤ s) :
    ResistsD4B cert s 0 0 n ↔ ∃ a ∈ cert, satOfBits a = true := by
  constructor
  · intro hres
    have hBud : BudgetedD4 0 (Ac0D4.mk (List.replicate s falseGate)) := by
      intro G hG
      have hG' : G ∈ List.replicate s falseGate := hG
      rw [List.mem_replicate] at hG'
      obtain ⟨_, hge⟩ := hG'
      rw [hge, falseGate_budget]
    have hSize : d4Size (Ac0D4.mk (List.replicate s falseGate)) = s := by
      show (List.replicate s falseGate).length = s
      rw [List.length_replicate]
    obtain ⟨a, ha, hne⟩ := hres (Ac0D4.mk (List.replicate s falseGate)) hBud hSize
      (d4SupportW_replicate_falseGate s) (d4Width_replicate_falseGate s n)
    refine ⟨a, ha, ?_⟩
    cases hs2 : satOfBits a
    · rw [evalD4_replicate_falseGate] at hne
      rw [hs2] at hne
      exact absurd rfl hne
    · rfl
  · intro hon c hbud hs hsup hwidth
    obtain ⟨a₀, ha₀, hlab⟩ := hon
    refine ⟨a₀, ha₀, ?_⟩
    rw [hlab]
    rw [evalD4_constFalse_of_budget0 c hbud a₀]
    exact fun h => Bool.noConfusion h

/-! ### 5. THE HONESTY LEDGER (what closed, what the bite formally IS) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- the budgeted class (`Bud4`, `BudgetedD4`, `D4B`) with the pin
  `budgetedD4_iff_d4InnerBudget` (definitional: the class IS the carried
  fragment), the monotonicity, and the INHERITED eval (`d4bEval`,
  `d4bEvalCirc_eq`, `budgetedD4_d4bCirc`);
- the projection-pattern lemma `patIdx_range_projIn` (the local-position
  gate's table lookup lands on the flat form's row) with the self-contained
  `nodup_range_self`;
- the DESCRIPTION-SAVING INSTANCE (`description_saving_exists`, §2): the
  XOR at w = 2 — one budgeted-D4 description at richSize 2 vs the flat
  4-row table, SAME function on ALL inputs, `2 < 4`; sizes pinned
  (`xorD4_inner_size`, `xorFlat_tt_size`);
- the honest counterweight (`budget1_no_function_restriction`, §2b): the
  budget-1 gate class realizes EVERY flat gate's function — the budget ≥ 1
  restricts NOTHING at the function level (the tables are data);
- the restriction instances (§3): `evalRich_zero`,
  `budget0_min_form` (any TRUE-pointed function needs inner ≥ 1),
  `budget0_restricts` (the identity is out of budget at b = 0),
  `idGate_min_budget` (the min-form at (w = 1, b = 0));
- the transport's honest direction (§4): `ResistsD4B` stated;
  `resistsD4B_of_resistsD4` (the weakening — the resistance over the smaller
  class is implied); `resistsD4B_of_resistsRich` (the S2 receipt implies the
  budgeted clause, for EVERY b, through the banked budget-free containment)
  with the banked instantiation `a5_resistsD4B`; the exact strength datums
  `resistsD4B_iff_resistsD4` (b ≥ 1: exactly as strong) and
  `resistsD4B_zero_iff` (b = 0: collapses to the ON-point existence).

**WHAT THE BITE FORMALLY IS:** the budgeted composition's bite is NOT in the
function set (the counterweight proves the budget ≥ 1 realizes every flat
function) and NOT in the resistance clause's strength (b ≥ 1: equivalent;
b = 0: weaker). The bite is (i) the DESCRIPTION-SAVING instances (compact
D4 descriptions per function — the receipt compactness the composed-size
measure consumes) and (ii) the b = 0 corner's real restriction. The
two-ledger accounting (richSize gates x table rows) is the composed-measure
session's deliverable, NOT claimed here.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
definition above is a FILTER on the receipts, never a claim about SAT or
circuits. A rung that fails is a banked negative.
-/

end B5M
