import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5p
import LeanReceipts.Block5u
import Mathlib.Tactic

/-!
# B5V / S3-D4 (G1) — THE FUNCTION IDENTITY: the class-exact upgrade of the
schema form

The SelDag ∀-discharge's WATSON breakdown
(record/data/seldag_all_breakdown.json) ranked the pieces by value-per-session
and named G1 the highest: the U-CLASS axis is a FORMALIZATION gap, not a data
gap — the function identity is derivable from Block5h's banked receipts, and
the empirical cross-check already read 0 mismatches (1200 sampled syntactic
DAGs WITH refs and dead gates; 300 lift checks; the lifted members →
exactly-(s+1)-gate DAGs by dead-leaf padding). This session banks the
derivation as PROOF. THE DELIVERABLE: the schema form's window hypotheses
upgrade from hypothesis-form to CLASS-EXACT — the misclassification datum
supplied at the census's own level (the OR-functions over ≤(s+1) leaves)
transports to the DAG class's emitted members, per window. NO P vs NP CLAIM
ANYWHERE.

## §A. THE FUNCTION IDENTITY (`dag_function_identity`)

The banked encoding (`DagGate = leaf (g : MidRich) | ref (j)`) is PURE-ALIAS:
a `ref` gate's value IS the referenced gate's value (`dagGateVal_ref`), and
the banked `hwf` makes every ref point STRICTLY EARLIER, so the values
resolve left-to-right (`dagLookup_coherent`). The identity:

  `evalDag c a = orEvalR (reachLeafList c) a`

— the DAG circuit's function (the top OR over the designated outs) equals the
FLAT OR over the REACHABLE leaf gates' MidRich evals. Two halves:

- (⇒) every out's resolved value is carried by some leaf its ref-chain FLOWS
  to (`dagValOf_flow` — the resolution-chain induction on
  `dagLookup_coherent`'s structure), and a flow target of a REACHABLE out is
  itself REACHABLE (`flow_reach` — `ReachDag`'s inductive `step` constructor
  along the chain): the unreachable gates — and the ref-gates themselves,
  which are pure wires, not leaves — contribute NOTHING to the top;
- (⇐) a reachable leaf's TRUE eval reaches the top (the banked
  `reachDag_sound`).

## §B. THE PADDING CLOSURE (`padding_closure`)

Every OR-function over at most (s+1) MidRich leaves lifts to an
exactly-(s+1)-gate DAG by dead-leaf padding: the leaves become the first |L|
gates (each a designated output, hence REACHABLE), the remaining s+1-|L|
gates are dead constant-false leaves (the banked `cutEx_false`),
unreferenced and not outputs — hence UNREACHABLE (`padding_closure`'s fourth
conjunct) and inert. The construction preserves the function and pads the
size: `dagSize (padDag L s) = s + 1` and `∀ a, evalDag (padDag L s) a =
orEvalR L a`. THE TWO CLOSURE DIRECTIONS TOGETHER: the cert-correct
size-(s+1) DAG functions ARE EXACTLY the ≤(s+1)-leaf OR-functions correct on
cert (`dag_fn_class_exact` — the breakdown's "EXACTLY", both directions
kernel-checked).

## §C. THE CLASS-EXACT UPGRADE (`misclass_class_exact`)

The corrected census's OR-function-level datum (`OrFnDatum` — the
misclassification SUPPLIED at s ≥ 2 at the OR-function class: every
≤(s+1)-leaf OR-function that classifies the window's cert correctly errs at
the entering point) transports to the DAG class's emitted members (the
cert-correct size-(s+1) DAG circuits — `SelDagOne`'s internal quantifier):

  `misclass_class_exact : OrFnDatum s cert p → dagSize c = s + 1 →
     defeatsDag cert c → evalDag c p ≠ satOfBits p`

— the transport IS the function identity's application (the DAG member's
function = the OR-function's function, the identity at the cert's points and
at p), and `selDagOne_class_exact` packages it as the one-clause obligation's
class-exact form. THE SCOPE: the upgrade is PER-WINDOW CLASS-EXACT (the
schema form's standing — §E's window theorems), never the uniform claim; the
repaired-pair generality (`misclassDag`) is NOT claimed (the one clause and
the repaired-pair clause differ exactly as B5U banked).

## §D. THE HONESTY

The identity's statement's form matches the encoding's semantics exactly (the
pure-alias structure: a ref IS its target's value, a leaf IS its MidRich
eval, the top IS the outs' OR). The 0-mismatch empirical validation's role:
the CONFIDENCE datum — the formal proof is the bank, and this file IS that
proof (zero sorries; every lemma kernel-checked). The class-exact upgrade's
scope: the sampled windows, per-window (§E); NO uniform claim is made
anywhere. Every definition below is a FILTER on the receipts and the rows,
never a claim about SAT or circuits. There is NO P = NP claim and NO P != NP
claim of any kind here or downstream. NO P vs NP claim anywhere.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5V

open B5H B5P B5Q2 B5U

/-! ### 0. Small helpers -/

/-- Bool equality from agreement on `= true` (the both-true-iff packaging the
identity's two halves consume). -/
theorem bool_eq_of_true_iff {b1 b2 : Bool} (h : b1 = true ↔ b2 = true) :
    b1 = b2 := by
  cases b1 <;> cases b2 <;> simp_all

/-- The Inhabited anchor for the total reader `atIdx` on `List MidRich` (the
banked constant-false leaf as the default — never read past a guard). -/
instance : Inhabited MidRich := ⟨cutEx_false⟩

/-- A member's index: `g ∈ l` lands at some `j < l.length` under the total
reader (the backward-any direction's bridge). -/
theorem exists_atIdx_of_mem {α : Type} [Inhabited α] : ∀ (l : List α) (g : α),
    g ∈ l → ∃ j, j < l.length ∧ atIdx l j = g := by
  intro l
  induction l with
  | nil => intro g hg; simp at hg
  | cons x xs ih =>
    intro g hg
    rcases List.mem_cons.mp hg with hgx | hg'
    · rw [hgx]
      exact ⟨0, by show 0 < xs.length + 1; omega, rfl⟩
    · obtain ⟨j, hj, hje⟩ := ih g hg'
      refine ⟨j + 1, ?_, ?_⟩
      · show j + 1 < xs.length + 1
        exact Nat.succ_lt_succ hj
      · show atIdx xs j = g
        exact hje

/-- The range-indexed OR over a list's total-reader evals IS the list's OR
(the padding's eval bridge). -/
theorem any_atIdx_range (L : List MidRich) (a : List Bool) :
    (List.range L.length).any (fun j => midEvalR (atIdx L j) a)
      = L.any (fun g => midEvalR g a) := by
  apply bool_eq_of_true_iff
  constructor
  · intro h
    obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp h
    have hjlt : j < L.length := List.mem_range.mp hj
    exact List.any_eq_true.mpr ⟨atIdx L j, atIdx_mem L j hjlt, hp⟩
  · intro h
    obtain ⟨g, hg, hp⟩ := List.any_eq_true.mp h
    obtain ⟨j, hj, hje⟩ := exists_atIdx_of_mem L g hg
    refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    rw [hje]
    exact hp

/-! ### 1. THE RESOLUTION-CHAIN FLOW (the identity's engine) -/

/-- **THE FLOW RELATION**: gate `i`'s resolved value flows to gate `k` — a
(possibly zero-length) chain of ref-edges, strictly decreasing (`j < i` at
every step, the banked `hwf`'s direction). -/
inductive FlowL (gs : List DagGate) : Nat → Nat → Prop
  | base (i : Nat) : FlowL gs i i
  | step (i j k : Nat) : j < i → atIdx gs i = DagGate.ref j → FlowL gs j k →
      FlowL gs i k

/-- A flow's target stays in bounds (the chain strictly decreases). -/
theorem flow_lt (gs : List DagGate) : ∀ (i k : Nat), FlowL gs i k →
    i < gs.length → k < gs.length := by
  intro i k h
  induction h with
  | base i => intro hb; exact hb
  | step i j k hj _ _ ih => intro hb; exact ih (by omega)

/-- Flow composes with reachability: a flow target of a REACHABLE gate is
REACHABLE (the chain's edges are exactly `ReachL.step`'s consumption edges). -/
theorem flow_reach (gs : List DagGate) (outs : List Nat) : ∀ (i k : Nat),
    FlowL gs i k → i < gs.length → ReachL gs outs i → ReachL gs outs k := by
  intro i k h
  induction h with
  | base i => intro _ hR; exact hR
  | step i j k hj href _ ih =>
    intro hb hR
    exact ih (by omega) (ReachL.step i j hj hb href hR)

/-- **THE GATE-VALUE FLOW LEMMA (the resolution-chain induction):** a gate's
resolved TRUE value is carried by some leaf its ref-chain flows to — the
induction on the bound `N` rides `hwf` (refs point strictly earlier) and the
banked `dagLookup_coherent` (the full lookup resolves each gate exactly). -/
theorem dagValOf_flow (a : List Bool) (gs : List DagGate) (hwf : DagWf gs) :
    ∀ (N i : Nat), i < N → i < gs.length → dagValOf a gs i = true →
      ∃ k, FlowL gs i k ∧ ∃ g, atIdx gs k = DagGate.leaf g ∧ midEvalR g a = true := by
  intro N
  induction N with
  | zero => intro i h0 _ _; exact absurd h0 (Nat.not_lt_zero i)
  | succ N ih =>
    intro i hilt hiln hval
    cases hG : atIdx gs i with
    | leaf g =>
      refine ⟨i, FlowL.base i, g, hG, ?_⟩
      have hv : dagGateVal (atIdx gs i) a (dagLookup a gs 0 (fun _ => false)) = true := hval
      rw [hG, dagGateVal_leaf] at hv
      exact hv
    | ref j =>
      have hjlt : j < i := hwf i hiln j hG
      have hjb : j < gs.length := by omega
      have hco : dagLookup a gs 0 (fun _ => false) j = dagValOf a gs j :=
        dagLookup_coherent a gs hwf j hjb
      have hv : dagGateVal (atIdx gs i) a (dagLookup a gs 0 (fun _ => false)) = true := hval
      rw [hG, dagGateVal_ref, hco] at hv
      obtain ⟨k, hflow, g, hkG, hke⟩ := ih j (by omega) hjb hv
      exact ⟨k, FlowL.step i j k hjlt hG hflow, g, hkG, hke⟩

/-! ### 2. THE REACHABLE-LEAF LIST AND THE FUNCTION IDENTITY -/

/-- One collector step: the gate at index `i` contributes its MidRich iff it
is a leaf AND computed-reachable (a `ref` is a pure wire — never a leaf). -/
def reachSnoc (c : Ac0Dag) (i : Nat) (tail : List MidRich) : List MidRich :=
  match atIdx c.gates i with
  | DagGate.leaf g => cond (decide (i ∈ reachSetDag c)) (g :: tail) tail
  | DagGate.ref _ => tail

theorem reachSnoc_leaf_true (c : Ac0Dag) (i : Nat) (g : MidRich) (tail : List MidRich)
    (hG : atIdx c.gates i = DagGate.leaf g) (hd : decide (i ∈ reachSetDag c) = true) :
    reachSnoc c i tail = g :: tail := by
  show (match atIdx c.gates i with
        | DagGate.leaf g' => cond (decide (i ∈ reachSetDag c)) (g' :: tail) tail
        | DagGate.ref _ => tail) = g :: tail
  simp only [hG, hd, cond_true_eq]

theorem reachSnoc_leaf_false (c : Ac0Dag) (i : Nat) (g : MidRich) (tail : List MidRich)
    (hG : atIdx c.gates i = DagGate.leaf g) (hd : decide (i ∈ reachSetDag c) = false) :
    reachSnoc c i tail = tail := by
  show (match atIdx c.gates i with
        | DagGate.leaf g' => cond (decide (i ∈ reachSetDag c)) (g' :: tail) tail
        | DagGate.ref _ => tail) = tail
  simp only [hG, hd, cond_false_eq]

theorem reachSnoc_ref (c : Ac0Dag) (i : Nat) (j : Nat) (tail : List MidRich)
    (hG : atIdx c.gates i = DagGate.ref j) : reachSnoc c i tail = tail := by
  show (match atIdx c.gates i with
        | DagGate.leaf g' => cond (decide (i ∈ reachSetDag c)) (g' :: tail) tail
        | DagGate.ref _ => tail) = tail
  simp only [hG]

/-- The collector over an index list (the fold form — the length induction
rides the index list, never the gates). -/
def reachLeafAux (c : Ac0Dag) : List Nat → List MidRich
  | [] => []
  | i :: is => reachSnoc c i (reachLeafAux c is)

/-- **THE REACHABLE-LEAF LIST**: the MidRich gates of `c` at the indices that
are BOTH computed-reachable AND leaves — the flat OR's disjuncts, in gate
order. -/
def reachLeafList (c : Ac0Dag) : List MidRich :=
  reachLeafAux c (List.range c.gates.length)

/-- The OR-evaluation of a MidRich list (the flat OR). -/
def orEvalR (L : List MidRich) (a : List Bool) : Bool :=
  L.any (fun g => midEvalR g a)

theorem reachSnoc_length (c : Ac0Dag) (i : Nat) (tail : List MidRich) :
    (reachSnoc c i tail).length ≤ tail.length + 1 := by
  cases hG : atIdx c.gates i with
  | leaf g' =>
    cases hd : decide (i ∈ reachSetDag c) with
    | true => rw [reachSnoc_leaf_true c i g' tail hG hd]; exact Nat.le_refl _
    | false => rw [reachSnoc_leaf_false c i g' tail hG hd]; exact Nat.le_succ _
  | ref j => rw [reachSnoc_ref c i j tail hG]; exact Nat.le_succ _

theorem reachLeafAux_length (c : Ac0Dag) :
    ∀ l : List Nat, (reachLeafAux c l).length ≤ l.length := by
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have h1 := reachSnoc_length c i (reachLeafAux c is)
    exact h1.trans (Nat.succ_le_succ ih)

/-- **THE REACHABLE-LEAF COUNT BOUND**: the reachable leaves number at most
the gate count — every size-(s+1) DAG computes a ≤(s+1)-leaf OR-function
(the closure's first direction). -/
theorem reachLeafList_length (c : Ac0Dag) :
    (reachLeafList c).length ≤ c.gates.length := by
  have h1 := reachLeafAux_length c (List.range c.gates.length)
  calc (reachLeafList c).length
      = (reachLeafAux c (List.range c.gates.length)).length := rfl
    _ ≤ (List.range c.gates.length).length := h1
    _ = c.gates.length := List.length_range

/-- The collector's membership, extraction form: a MidRich in the collected
list sits at a collected index that is reachable and is a leaf. -/
theorem mem_reachLeafAux (c : Ac0Dag) (g : MidRich) :
    ∀ l : List Nat, g ∈ reachLeafAux c l →
      ∃ k, k ∈ l ∧ k ∈ reachSetDag c ∧ atIdx c.gates k = DagGate.leaf g := by
  intro l
  induction l with
  | nil => intro h; simp [reachLeafAux] at h
  | cons i is ih =>
    intro h
    have hu : g ∈ reachSnoc c i (reachLeafAux c is) := h
    cases hG : atIdx c.gates i with
    | leaf g' =>
      cases hd : decide (i ∈ reachSetDag c) with
      | true =>
        rw [reachSnoc_leaf_true c i g' (reachLeafAux c is) hG hd] at hu
        rcases List.mem_cons.mp hu with hgg | hu'
        · rw [hgg]
          exact ⟨i, List.mem_cons.mpr (Or.inl rfl), of_decide_eq_true hd, hG⟩
        · obtain ⟨k, hk, hkR, hkG⟩ := ih hu'
          exact ⟨k, List.mem_cons.mpr (Or.inr hk), hkR, hkG⟩
      | false =>
        rw [reachSnoc_leaf_false c i g' (reachLeafAux c is) hG hd] at hu
        obtain ⟨k, hk, hkR, hkG⟩ := ih hu
        exact ⟨k, List.mem_cons.mpr (Or.inr hk), hkR, hkG⟩
    | ref j =>
      rw [reachSnoc_ref c i j (reachLeafAux c is) hG] at hu
      obtain ⟨k, hk, hkR, hkG⟩ := ih hu
      exact ⟨k, List.mem_cons.mpr (Or.inr hk), hkR, hkG⟩

/-- The collector's membership, introduction form: a reachable leaf's MidRich
is collected. -/
theorem mem_reachLeafAux_intro (c : Ac0Dag) (g : MidRich) :
    ∀ (l : List Nat) (k : Nat), k ∈ l → k ∈ reachSetDag c →
      atIdx c.gates k = DagGate.leaf g → g ∈ reachLeafAux c l := by
  intro l
  induction l with
  | nil => intro k hk _ _; simp at hk
  | cons i is ih =>
    intro k hk hkR hG
    show g ∈ reachSnoc c i (reachLeafAux c is)
    rcases List.mem_cons.mp hk with hki | hk'
    · rw [hki] at hkR hG
      rw [reachSnoc_leaf_true c i g (reachLeafAux c is) hG (decide_eq_true hkR)]
      exact List.mem_cons.mpr (Or.inl rfl)
    · cases hGi : atIdx c.gates i with
      | leaf g' =>
        cases hd : decide (i ∈ reachSetDag c) with
        | true =>
          rw [reachSnoc_leaf_true c i g' (reachLeafAux c is) hGi hd]
          exact List.mem_cons.mpr (Or.inr (ih k hk' hkR hG))
        | false =>
          rw [reachSnoc_leaf_false c i g' (reachLeafAux c is) hGi hd]
          exact ih k hk' hkR hG
      | ref j =>
        rw [reachSnoc_ref c i j (reachLeafAux c is) hGi]
        exact ih k hk' hkR hG

/-- The reachable-leaf list's membership, both forms packaged. -/
theorem reachLeafList_mem (c : Ac0Dag) {g : MidRich} (h : g ∈ reachLeafList c) :
    ∃ k, k < c.gates.length ∧ k ∈ reachSetDag c ∧ atIdx c.gates k = DagGate.leaf g := by
  have h' : g ∈ reachLeafAux c (List.range c.gates.length) := h
  obtain ⟨k, hk, hkR, hkG⟩ := mem_reachLeafAux c g (List.range c.gates.length) h'
  exact ⟨k, List.mem_range.mp hk, hkR, hkG⟩

theorem reachLeafList_of_leaf (c : Ac0Dag) (g : MidRich) (k : Nat)
    (hk : k < c.gates.length) (hkR : k ∈ reachSetDag c)
    (hG : atIdx c.gates k = DagGate.leaf g) : g ∈ reachLeafList c :=
  mem_reachLeafAux_intro c g (List.range c.gates.length) k (List.mem_range.mpr hk) hkR hG

/-- **THE FUNCTION IDENTITY (PROVEN — the session's headline, the class-exact
upgrade's engine):** a DAG circuit's function IS the flat OR of its reachable
MidRich leaves' evals — `evalDag c a = orEvalR (reachLeafList c) a` for every
circuit and every input. THE PROOF: (⇐) a reachable leaf's true eval reaches
the top (the banked `reachDag_sound`); (⇒) every out's resolved value is
carried by a leaf its ref-chain flows to (`dagValOf_flow` — the
resolution-chain induction on `dagLookup_coherent`'s structure), and the
flow's target of a reachable out is reachable (`flow_reach` — `ReachDag`'s
inductive form). The unreachable gates and the pure-wire refs contribute
NOTHING. -/
theorem dag_function_identity (c : Ac0Dag) (a : List Bool) :
    evalDag c a = orEvalR (reachLeafList c) a := by
  apply bool_eq_of_true_iff
  constructor
  · intro h
    have h' : c.outs.any (fun j => dagValOf a c.gates j) = true := h
    obtain ⟨o, ho, hov⟩ := List.any_eq_true.mp h'
    have hob : o < c.gates.length := c.houtb o ho
    obtain ⟨k, hflow, g, hkG, hke⟩ :=
      dagValOf_flow a c.gates c.hwf c.gates.length o hob hob hov
    have hRk : ReachDag c k :=
      flow_reach c.gates c.outs o k hflow hob (reachDag_mem_out c o ho)
    have hkR : k ∈ reachSetDag c := (reachSetDag_mem c k).mpr hRk
    have hkl : k < c.gates.length := flow_lt c.gates o k hflow hob
    exact List.any_eq_true.mpr ⟨g, reachLeafList_of_leaf c g k hkl hkR hkG, hke⟩
  · intro h
    have h' : (reachLeafList c).any (fun g => midEvalR g a) = true := h
    obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp h'
    obtain ⟨k, hklt, hkR, hkG⟩ := reachLeafList_mem c hg
    have hv : dagValOf a c.gates k = true := by
      show dagGateVal (atIdx c.gates k) a (dagLookup a c.gates 0 (fun _ => false)) = true
      rw [hkG, dagGateVal_leaf]
      exact hge
    exact reachDag_sound c a k ((reachSetDag_mem c k).mp hkR) hv

/-- The identity's membership form: the circuit fires at `a` iff some
REACHABLE leaf's MidRich eval fires — the reachable-leaf census's exact
reading. -/
theorem dag_function_identity_iff (c : Ac0Dag) (a : List Bool) :
    evalDag c a = true ↔
      ∃ k, ReachDag c k ∧ ∃ g, atIdx c.gates k = DagGate.leaf g ∧ midEvalR g a = true := by
  constructor
  · intro h
    have h' : c.outs.any (fun j => dagValOf a c.gates j) = true := h
    obtain ⟨o, ho, hov⟩ := List.any_eq_true.mp h'
    have hob : o < c.gates.length := c.houtb o ho
    obtain ⟨k, hflow, g, hkG, hke⟩ :=
      dagValOf_flow a c.gates c.hwf c.gates.length o hob hob hov
    exact ⟨k, flow_reach c.gates c.outs o k hflow hob (reachDag_mem_out c o ho),
      g, hkG, hke⟩
  · rintro ⟨k, hRk, g, hkG, hke⟩
    have hv : dagValOf a c.gates k = true := by
      show dagGateVal (atIdx c.gates k) a (dagLookup a c.gates 0 (fun _ => false)) = true
      rw [hkG, dagGateVal_leaf]
      exact hke
    exact reachDag_sound c a k hRk hv

/-! ### 3. THE PADDING CLOSURE (the dead-leaf padding) -/

/-- The dead tail: `k` copies of one gate (the padding's blocks). -/
def padTail (g : DagGate) : Nat → List DagGate
  | 0 => []
  | k + 1 => g :: padTail g k

theorem padTail_length (g : DagGate) : ∀ k : Nat, (padTail g k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    show (g :: padTail g m).length = m + 1
    rw [List.length_cons, ih]

theorem padTail_atIdx (g : DagGate) : ∀ (k j : Nat), j < k → atIdx (padTail g k) j = g := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (by omega)
  | succ m ih =>
    intro j hj
    cases j with
    | zero => rfl
    | succ j' =>
      show atIdx (padTail g m) j' = g
      exact ih j' (by omega)

/-- **THE PADDED GATE LIST**: the leaves of `L` first (each later a
designated output), then `s + 1 - |L|` copies of the banked constant-false
leaf — the DEAD padding (unreferenced, never an output). -/
def padGates (L : List MidRich) (s : Nat) : List DagGate :=
  L.map DagGate.leaf ++ padTail (DagGate.leaf cutEx_false) (s + 1 - L.length)

theorem padGates_length (L : List MidRich) (s : Nat) (hlen : L.length ≤ s + 1) :
    (padGates L s).length = s + 1 := by
  unfold padGates
  rw [List.length_append, List.length_map, padTail_length]
  omega

theorem padGates_atIdx_leaf (L : List MidRich) (s : Nat) (j : Nat) (hj : j < L.length) :
    atIdx (padGates L s) j = DagGate.leaf (atIdx L j) := by
  unfold padGates
  rw [atIdx_append _ _ _ (by rw [List.length_map]; exact hj),
    atIdx_map DagGate.leaf L j hj]

/-- **THE PADDED DAG (the dead-leaf padding's construction):** the leaves of
`L` as the first |L| gates — EACH a designated output, hence reachable —
followed by the dead constant-false leaves. -/
def padDag (L : List MidRich) (s : Nat) (hlen : L.length ≤ s + 1) : Ac0Dag where
  gates := padGates L s
  outs := List.range L.length
  houtb := by
    intro j hj
    have hjr : j < L.length := List.mem_range.mp hj
    rw [padGates_length L s hlen]
    omega
  hwf := by
    intro i hi j hj
    rw [padGates_length L s hlen] at hi
    rcases Nat.lt_or_ge i L.length with hilt | hige
    · rw [padGates_atIdx_leaf L s i hilt] at hj
      exact DagGate.noConfusion hj
    · have hgate : atIdx (padGates L s) i = DagGate.leaf cutEx_false := by
        unfold padGates
        rw [atIdx_append_right _ _ _ (by rw [List.length_map]; exact hige),
          List.length_map, padTail_atIdx]
        omega
      rw [hgate] at hj
      exact DagGate.noConfusion hj

/-- **THE PADDING'S EVALUATION (the padding's soundness, PROVEN):** the
padded DAG computes exactly the OR-function of `L` — the dead leaves are
inert (the outs are the real leaves' indices), the size is padded. -/
theorem padDag_eval (L : List MidRich) (s : Nat) (hlen : L.length ≤ s + 1) (a : List Bool) :
    evalDag (padDag L s hlen) a = orEvalR L a := by
  apply bool_eq_of_true_iff
  constructor
  · intro h
    have h' : (List.range L.length).any (fun j => dagValOf a (padGates L s) j) = true := h
    obtain ⟨j, hj, hjv⟩ := List.any_eq_true.mp h'
    have hjlt : j < L.length := List.mem_range.mp hj
    have hval : midEvalR (atIdx L j) a = true := by
      have hv : dagGateVal (atIdx (padGates L s) j) a
          (dagLookup a (padGates L s) 0 (fun _ => false)) = true := hjv
      rw [padGates_atIdx_leaf L s j hjlt, dagGateVal_leaf] at hv
      exact hv
    exact List.any_eq_true.mpr ⟨atIdx L j, atIdx_mem L j hjlt, hval⟩
  · intro h
    obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp h
    obtain ⟨j, hj, hje⟩ := exists_atIdx_of_mem L g hg
    refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    have hv : dagGateVal (atIdx (padGates L s) j) a
        (dagLookup a (padGates L s) 0 (fun _ => false)) = true := by
      rw [padGates_atIdx_leaf L s j hj, dagGateVal_leaf, hje]
      exact hge
    exact hv

/-- **THE PADDING CLOSURE (PROVEN — the lift direction):** every OR-function
over at most (s+1) MidRich leaves lifts to an exactly-(s+1)-gate DAG by
dead-leaf padding — the function preserved, the size padded, the real leaves
REACHABLE (each an output), the dead leaves UNREACHABLE (unreferenced, not
outputs). -/
theorem padding_closure (L : List MidRich) (s : Nat) (hlen : L.length ≤ s + 1) :
    ∃ c : Ac0Dag, dagSize c = s + 1 ∧ (∀ a, evalDag c a = orEvalR L a) ∧
      (∀ j, j < L.length → ReachDag c j) ∧
      (∀ j, L.length ≤ j → j < c.gates.length → ¬ ReachDag c j) := by
  refine ⟨padDag L s hlen, padGates_length L s hlen, padDag_eval L s hlen, ?_, ?_⟩
  · intro j hj
    exact reachDag_mem_out _ j (List.mem_range.mpr hj)
  · intro j hjL hjlt
    apply reachDag_false_of_dangling (padDag L s hlen) j
    · intro hout
      have h0 : j < L.length := List.mem_range.mp hout
      omega
    · intro i _hji hilt href
      have href' : atIdx (padGates L s) i = DagGate.ref j := href
      have hilt' : i < (padGates L s).length := hilt
      rw [padGates_length L s hlen] at hilt'
      rcases Nat.lt_or_ge i L.length with hil2 | hige
      · rw [padGates_atIdx_leaf L s i hil2] at href'
        exact DagGate.noConfusion href'
      · have hgate : atIdx (padGates L s) i = DagGate.leaf cutEx_false := by
          unfold padGates
          rw [atIdx_append_right _ _ _ (by rw [List.length_map]; exact hige),
            List.length_map, padTail_atIdx]
          omega
        rw [hgate] at href'
        exact DagGate.noConfusion href'

/-! ### 4. THE CLASS-EXACT UPGRADE (the census's OR-function datum transports) -/

/-- **THE OR-FUNCTION DATUM (the corrected census's form at a window):** every
OR-function over at most (s+1) MidRich leaves that classifies the window's
certificate correctly ERRS at the entering point — the misclassification
supplied at the OR-function class, s ≥ 2 per the sampled windows (the
census's own level: the enumerated class's members ARE such OR-functions, per
the identity). The width/support parameters ride the theorems' signatures for
parity with the window (the datum itself is class-independent, as at
S2/S3/B5U). -/
def OrFnDatum (s : Nat) (cert : List (List Bool)) (p : List Bool) : Prop :=
  ∀ L : List MidRich, L.length ≤ s + 1 →
    (∀ a ∈ cert, orEvalR L a = satOfBits a) → orEvalR L p ≠ satOfBits p

/-- The datum's definitional unpacking. -/
theorem orFnDatum_unpack (s : Nat) (cert : List (List Bool)) (p : List Bool) :
    OrFnDatum s cert p ↔ ∀ L : List MidRich, L.length ≤ s + 1 →
      (∀ a ∈ cert, orEvalR L a = satOfBits a) → orEvalR L p ≠ satOfBits p :=
  ⟨fun h => h, fun h => h⟩

/-- The leaf-count bound at the rung (the transport's size leg). -/
theorem reachLeafList_length_le (c : Ac0Dag) (s : Nat) (hsize : dagSize c = s + 1) :
    (reachLeafList c).length ≤ s + 1 := by
  have h1 := reachLeafList_length c
  rw [← hsize]
  exact h1

/-- **THE CLASS-EXACT UPGRADE (PROVEN — the deliverable's transport):** the
corrected census's OR-function datum implies the DAG class's emitted members'
misclassification at p — every cert-correct size-(s+1) DAG circuit errs at
the entering point. THE TRANSPORT IS THE IDENTITY'S APPLICATION: the DAG
member's function IS the OR-function of its reachable leaves
(`dag_function_identity` — at the cert's points and at p), and that
OR-function's leaf list numbers at most the gate count
(`reachLeafList_length_le`). -/
theorem misclass_class_exact (s w n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hor : OrFnDatum s cert p)
    (c : Ac0Dag) (hsize : dagSize c = s + 1) (hcor : defeatsDag cert c) :
    evalDag c p ≠ satOfBits p := by
  have hcor' : ∀ a ∈ cert, orEvalR (reachLeafList c) a = satOfBits a := fun a ha =>
    (dag_function_identity c a).symm.trans (hcor a ha)
  intro hcon
  rw [dag_function_identity c p] at hcon
  exact hor (reachLeafList c) (reachLeafList_length_le c s hsize) hcor' hcon

/-- **THE ONE-CLAUSE OBLIGATION'S CLASS-EXACT FORM (PROVEN):** the OR-function
datum supplies `SelDagOne` outright — the schema form's ∀-over-all-Ac0Dag
reduces to the class-level ∀ (the U-CLASS lift, banked). -/
theorem selDagOne_class_exact (s w n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hor : OrFnDatum s cert p) : SelDagOne s w n cert p := by
  intro c hsize hcor
  exact misclass_class_exact s w n cert p hor c hsize hcor

/-- **THE EXACT CORRESPONDENCE (PROVEN — the breakdown's "EXACTLY"):** the
cert-correct size-(s+1) DAG functions ARE EXACTLY the ≤(s+1)-leaf
OR-functions correct on cert, at the err-existence level — both directions
closed (⇒ the identity + the leaf-count bound; ⇐ the padding closure). -/
theorem dag_fn_class_exact (s : Nat) (cert : List (List Bool)) (p : List Bool) :
    (∃ c : Ac0Dag, dagSize c = s + 1 ∧ defeatsDag cert c ∧ evalDag c p ≠ satOfBits p) ↔
    (∃ L : List MidRich, L.length ≤ s + 1 ∧
      (∀ a ∈ cert, orEvalR L a = satOfBits a) ∧ orEvalR L p ≠ satOfBits p) := by
  constructor
  · rintro ⟨c, hsize, hcor, hERR⟩
    refine ⟨reachLeafList c, reachLeafList_length_le c s hsize, ?_, ?_⟩
    · intro a ha
      exact (dag_function_identity c a).symm.trans (hcor a ha)
    · intro hcon
      rw [← dag_function_identity c p] at hcon
      exact hERR hcon
  · rintro ⟨L, hlen, hcor, hERR⟩
    obtain ⟨c, hsize, hfun, _, _⟩ := padding_closure L s hlen
    refine ⟨c, hsize, ?_, ?_⟩
    · intro a ha
      exact (hfun a).trans (hcor a ha)
    · intro hcon
      rw [hfun p] at hcon
      exact hERR hcon

/-! ### 5. THE CLASS-EXACT WINDOWS (the sampled windows' upgrade, per-window) -/

/-- **THE WINDOW (n=6, s=2), CLASS-EXACT:** the window's invariant plus the
OR-function datum at the computed entering point 110000 yield the extended
cert's invariant at rung 3 — the datum now at the census's own class level
(the ≤3-leaf OR-functions), no longer the DAG-encoding's hypothesis-form. -/
theorem window_6_2_class_exact (hinv : CertInvDag 2 2 6 cert6) (hor : OrFnDatum 2 cert6 p6) :
    CertInvDag 3 2 6 (cert6 ++ [p6]) :=
  trackInvDag_window_6_2 hinv (selDagOne_class_exact 2 2 6 cert6 p6 hor)

/-- **THE WINDOW (n=6, s=3), CLASS-EXACT:** the same five-point cert at rung
3 plus the OR-function datum at 110000 yield the extended cert's invariant at
rung 4. -/
theorem window_6_3_class_exact (hinv : CertInvDag 3 2 6 cert6) (hor : OrFnDatum 3 cert6 p6) :
    CertInvDag 4 2 6 (cert6 ++ [p6]) :=
  trackInvDag_window_6_3 hinv (selDagOne_class_exact 3 2 6 cert6 p6 hor)

/-- **THE WINDOW (n=8, s=2), CLASS-EXACT (the FULL reading; the primary
pair-class cell EMPTY — vacuous under F-A3, never a supply datum, as B5U
banked):** the window's invariant plus the OR-function datum at 10101001
yield the extended cert's invariant at rung 3. -/
theorem window_8_2_class_exact (hinv : CertInvDag 2 2 8 cert8s2)
    (hor : OrFnDatum 2 cert8s2 p8) :
    CertInvDag 3 2 8 (cert8s2 ++ [p8]) :=
  trackInvDag_window_8_2_full hinv (selDagOne_class_exact 2 2 8 cert8s2 p8 hor)

/-- **THE WINDOW (n=8, s=3), CLASS-EXACT:** the window's invariant plus the
OR-function datum at 10101001 yield the extended cert's invariant at rung 4. -/
theorem window_8_3_class_exact (hinv : CertInvDag 3 2 8 cert8s3)
    (hor : OrFnDatum 3 cert8s3 p8) :
    CertInvDag 4 2 8 (cert8s3 ++ [p8]) :=
  trackInvDag_window_8_3 hinv (selDagOne_class_exact 3 2 8 cert8s3 p8 hor)

/-- **THE WINDOW (n=8, s=1, w=1), CLASS-EXACT (the census-prefix reading):**
the A5 window's invariant plus the w=1 OR-function datum at the entering
candidate 10100000 close the rung-1 step — the track's own class's datum, at
the class-exact level (the s=1 wall's class-dependence stands as B5U banked
it: the census's w≤2 class at s=1 is the NAMED absence, never glossed). -/
theorem window_8_1_w1_class_exact (hinv : CertInvDag 1 1 8 a5Prefix)
    (hor : OrFnDatum 1 a5Prefix pA5) :
    CertInvDag 2 1 8 (a5Prefix ++ [pA5]) :=
  trackInvDag_window_8_1_w1 hinv (selDagOne_class_exact 1 1 8 a5Prefix pA5 hor)

/-- **THE WINDOW (n=8, s=1, w=1), CLASS-EXACT (the four-excl-p reading):** the
same datum against the second cert reading — both readings agree, as at every
sampled rung. -/
theorem window_8_1_w1_exclP_class_exact (hinv : CertInvDag 1 1 8 a5ExclP)
    (hor : OrFnDatum 1 a5ExclP pA5) :
    CertInvDag 2 1 8 (a5ExclP ++ [pA5]) :=
  trackInvDag_window_8_1_w1_exclP hinv (selDagOne_class_exact 1 1 8 a5ExclP pA5 hor)

/-- **THE SAMPLED WINDOWS' CLASS-EXACT DISCHARGE (PROVEN — the schema form
upgraded, packaged):** the four emitted census windows' step closures from the
OR-function data — the per-window class-exact banking, the conjunction mirror
of B5U's `trackInvDag_windows_discharge`. -/
theorem windows_class_exact_discharge
    (h62 : CertInvDag 2 2 6 cert6) (hor62 : OrFnDatum 2 cert6 p6)
    (h63 : CertInvDag 3 2 6 cert6) (hor63 : OrFnDatum 3 cert6 p6)
    (h82 : CertInvDag 2 2 8 cert8s2) (hor82 : OrFnDatum 2 cert8s2 p8)
    (h83 : CertInvDag 3 2 8 cert8s3) (hor83 : OrFnDatum 3 cert8s3 p8) :
    CertInvDag 3 2 6 (cert6 ++ [p6]) ∧
    CertInvDag 4 2 6 (cert6 ++ [p6]) ∧
    CertInvDag 3 2 8 (cert8s2 ++ [p8]) ∧
    CertInvDag 4 2 8 (cert8s3 ++ [p8]) :=
  ⟨window_6_2_class_exact h62 hor62, window_6_3_class_exact h63 hor63,
    window_8_2_class_exact h82 hor82, window_8_3_class_exact h83 hor83⟩

/-! ### 6. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE FUNCTION IDENTITY (`dag_function_identity`, + the membership form
  `dag_function_identity_iff`): a DAG circuit's function = the flat OR of its
  REACHABLE MidRich leaves' evals — `evalDag c a = orEvalR (reachLeafList c)
  a`, for EVERY Ac0Dag and EVERY input point. The engine: the flow relation
  `FlowL` (the ref-chains, strictly decreasing), the gate-value flow lemma
  `dagValOf_flow` (the resolution-chain induction on `dagLookup_coherent`'s
  structure), `flow_reach` (the chain's edges are `ReachDag`'s step
  constructors), and the banked `reachDag_sound` for the converse half;
- THE CLOSURE DIRECTIONS: the reachable-leaf count bound
  (`reachLeafList_length` — every size-(s+1) DAG computes a ≤(s+1)-leaf
  OR-function) and THE PADDING CLOSURE (`padding_closure` — every
  ≤(s+1)-leaf OR-function lifts to an exactly-(s+1)-gate DAG by dead-leaf
  padding: the function preserved `padDag_eval`, the size padded
  `padGates_length`, the real leaves reachable, the dead leaves UNREACHABLE);
- THE CLASS-EXACT UPGRADE (`misclass_class_exact`, `selDagOne_class_exact`,
  and the EXACT correspondence `dag_fn_class_exact`): the corrected census's
  OR-function datum transports to the DAG class's emitted members —
  `SelDagOne`'s internal ∀-over-all-Ac0Dag reduces to the class-level ∀ over
  the ≤(s+1)-leaf OR-functions; the cert-correct size-(s+1) DAG functions and
  the cert-correct ≤(s+1)-leaf OR-functions coincide EXACTLY at the
  err-existence level (both directions kernel-checked);
- THE CLASS-EXACT WINDOWS (§E, per-window): the six sampled windows' step
  closures re-banked with the datum at the OR-function class — (6,2) and
  (6,3) at 110000; (8,2) at 10101001 (the FULL reading; the primary
  pair-class cell EMPTY — vacuous under F-A3, never a supply datum); (8,3) at
  10101001; the A5 w=1 rung-1 step at 10100000 in BOTH cert readings — plus
  the packaged conjunction `windows_class_exact_discharge`.

**THE UPGRADE'S SCOPE (named, never glossed):** the upgrade is PER-WINDOW
CLASS-EXACT — the schema form's hypotheses now live at the census's own class
level (the OR-functions over ≤(s+1) leaves), so what remains data-side is the
finite enumerated class list ↔ the quantified datum, kernel-checkable in
principle. The 0-mismatch empirical cross-check's role: the CONFIDENCE datum
— the formal proof is the bank, and this file is that proof. NOT banked
here: the UNIFORM ∀-discharge (U_CERT's cert-shape universal and U_PARAM's
depth question stand exactly as the breakdown priced them; the s=1 wall at
the census's w≤2 class remains the NAMED class-dependent absence — F-A2/F-A4,
never glossed as supplied); the repaired-pair generality (`misclassDag` —
strictly stronger than the one clause, never consumed by the step, per B5U's
F3 finding); NO uniform claim is made anywhere.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
definition, theorem and datum above is a FILTER on the receipts and the rows,
never a claim about SAT or circuits. A window that fails is a banked
negative; a vacuous cell is banked VACUOUS, never as a datum.
-/

end B5V
