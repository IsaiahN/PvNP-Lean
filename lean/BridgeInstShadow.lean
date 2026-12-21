import SlotIIAtom

/-!
# Bridge instantiation shadow (loop_bridgeinst_01, then _02 appended)

INVENTED concrete instantiation of slot (ii) fields with Bool circuits.
This file is shadow/design grade: it fills `SlotData`/`OracleSlot` fields
concretely over circuits, and names the fields it does NOT fill. No claim
about P vs NP, and no circuit lower bound. Conditional skeletons are
labelled CONDITIONAL/INVENTED-SKELETON.

## Datatype choice (pinned sources actually opened)

Opened in pinned `lean/.lake/packages/FormalPapers/PaperLib/`:
`Computability/Circuit/Defs/Basic.lean` (`BooleanCircuit.Wire/Gate/Circuit`,
straight-line De Morgan gates `compl/inf/sup`, `Circuit.eval` over a general
Boolean algebra, no oracle gate and no query/step accounting),
`Computability/Circuit/Formula.lean` (`BooleanCircuit.Formula.eval`,
`Formula.toCircuit`), `Computability/Circuit/Barrington.lean`
(`BooleanCircuit.ModCircuit`, `InACC0`, `parity_in_acc0`),
`Computability/Circuit/ACC0TorusDegree.lean`
(`exists_polylog_torusDegree_of_mem_ACC0`). No `CircuitSAT` algorithm or
Williams transfer theorem was found in the opened Circuit folder (hits for
`ACC0` are the Barrington/torus items above; `CircuitSAT|Williams` none).
Mathlib `Computability/` contains no circuit datatype file (filename census).

Choice: REUSE REJECTED for the slot dynamics, INVENT a tree circuit `Circ`
here, because the slot needs oracle gates counted during evaluation
(`costO` by recursion on evaluation) and a lazy branch gate; the pinned
`BooleanCircuit.Circuit` has neither. The invented `Circ`/`evalC` accounting
(value, queries, steps) is aligned with the sister room's local stand-in in
`lean/BridgeSpectraShadow.lean` (read-only; its B-size/B-steps/B-consumed
verdicts are cited in the record, not imported), so verdicts port if the
accounting matches. The pinned `InACC0` is cited only as the ACC0-grade
analogue class; no ACC0 instance is built here.

## Objects

* Algorithm `Alg := Circ × Nat`: a circuit and a Nat assignment code.
  Assignments decode by `assign code i = Nat.testBit code i`. The slot
  input `x` is thus a Nat code; the circuit itself is the code object.
* Evaluation `evalC O a c = (value, queries, steps)`: AND/OR/NOT/oracleOf
  always evaluate subcircuits; `iteC` is lazy (only the taken branch);
  each `oracleLeaf`/`oracleOf` evaluation counts one query.
* Bits coordinate (INVENTED, frozen-empty beta, P-N4* analogue at circuit
  grade): `bridgeBeta p = steps of the empty-oracle evaluation of p`.
  Actions coordinate: queries under the actual oracle `O`.
  `oracleCostBridge O p = (bridgeBeta p, queries O p)`, total by
  construction (structural recursion).
* `QbBridge` (INVENTED algorithmic-method shape): false exactly at
  `(0, 1)` and `(3, 6)`; labelled here only as: `(3, 6)` is the
  consumed-beta gap point (empty queries `≤` empty steps, so `(3, 6)`
  is empty-unattainable while oracle-attainable, section 5b), and
  `(0, 1)` is the cheap boundary violator `f`. The "beats brute force
  `2^n`" reading is recorded as the Williams skeleton in section 7
  (CONDITIONAL), not as a property of `QbBridge`.

## Field table (status at end of loop_bridgeinst_01; _02 appends prove (c))

SlotData fields over `Alg = Circ × Nat`:
- `Alg`, `cost`: CONCRETE (`costEmpty`, section 4).
- `Qb`: CONCRETE definition (`QbBridge`, finite false-set).
- `f`, `hf_notQ`, `hf_cheap`, `hf_nonzero`: CONCRETE (`f = (0, 1)`).
- `universalProof`: CONCRETE here (section 4, kernel): empty costs have
  `bits ≥ 1` and `queries ≤ steps`, so neither false point is attained.
- `two_algs`, `cost_nonconstant`: CONCRETE (kernel, section 4).
OracleSlot fields:
- `costO`, `costO_empty`: CONCRETE (sections 4 and 6).
- `costA`, `costA_bool`: CONCRETE (loop_bridgeinst_02, section 6;
  clamped `{0,1,2}` algebraic evaluator `AevalC`, bool-embed lemma).
BarrierFree fields:
- `boundedViolators`: CONCRETE (section 4, `N = 10`).
- `breakRel`, `breakAlg`: CONCRETE (loop_bridgeinst_02, section 6;
  gap point `(3, 6)` at `branchCirc`, Bool and value-2 algebraic).
TM/TMBeta grade (`TMCodeSlot`/`TMBetaSlot`, SlotIIAtom sections 12/36):
- `tm_consistent` / `tm_consistent_beta`: NO-CONCRETE-CONTENT at this
  grade. `tmCost` is the `OCode` evaluator at a fuel/beta; our cost is
  circuit evaluation steps/queries. A coding `Circ → OCode` preserving
  value/steps/queries would be needed; named `GAP_CIRCUIT_TM_GROUNDING`.
  The instantiation is therefore claimed only at SlotData/OracleSlot/
  BarrierFree grade.
- Boolean-circuit class strength (all `Circ`, unquantified size/depth):
  NO-CONCRETE-CONTENT for ACC0/P-poly restriction; the Williams
  implication is a labelled CONDITIONAL skeleton (section 7), with the
  transfer as a named hypothesis, not a theorem instance.

Size-beta obstruction (proved section 5): with bits := `circSize` instead
of the frozen empty steps, every oracle cost pair is empty-attained
(`size spectrum`), so no `Qb` with a universal proof admits a breaking
witness there. This is why the bits coordinate above is the consumed
(empty-run) steps, not raw size.
-/

namespace BridgeInstShadow

open SlotIIAtom

/-! ## 1. Circuit datatype and evaluation (INVENTED, section 0 choice) -/

inductive Circ where
  | constF : Circ
  | constT : Circ
  | input (i : Nat) : Circ
  | oracleLeaf (k : Nat) : Circ
  | notC (c : Circ) : Circ
  | andC (a b : Circ) : Circ
  | orC (a b : Circ) : Circ
  | oracleOf (c : Circ) : Circ
  | iteC (cond a b : Circ) : Circ
  deriving DecidableEq, Repr

/-- Assignment from a Nat code: bit `i` of the code. -/
def assign (code : Nat) (i : Nat) : Bool := Nat.testBit code i

/-- Structural evaluator: (value, queries, steps). Deterministic by
construction (a plain function); `evalC_det` below records this shape. -/
def evalC (O a : Nat → Bool) : Circ → Bool × Nat × Nat
  | .constF => (false, 0, 1)
  | .constT => (true, 0, 1)
  | .input i => (a i, 0, 1)
  | .oracleLeaf k => (O k, 1, 1)
  | .notC c =>
    let r := evalC O a c
    (!r.1, r.2.1, r.2.2 + 1)
  | .andC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 && r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .orC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 || r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .oracleOf c =>
    let r := evalC O a c
    (O (if r.1 then 1 else 0), r.2.1 + 1, r.2.2 + 1)
  | .iteC cond x y =>
    let r := evalC O a cond
    let r2 := if r.1 then evalC O a x else evalC O a y
    (r2.1, r.2.1 + r2.2.1, r.2.2 + r2.2.2 + 1)

theorem evalC_det (O a : Nat → Bool) (c : Circ) :
    evalC O a c = evalC O a c := rfl

/-- Node count (size measure). -/
def circSize : Circ → Nat
  | .constF => 1
  | .constT => 1
  | .input _ => 1
  | .oracleLeaf _ => 1
  | .notC c => 1 + circSize c
  | .andC a b => 1 + circSize a + circSize b
  | .orC a b => 1 + circSize a + circSize b
  | .oracleOf c => 1 + circSize c
  | .iteC cond a b => 1 + circSize cond + circSize a + circSize b

theorem circSize_pos : ∀ c, 1 ≤ circSize c := by
  intro c
  cases c <;> simp only [circSize] <;> omega

theorem steps_pos (O a : Nat → Bool) : ∀ c, 1 ≤ (evalC O a c).2.2 := by
  intro c
  induction c with
  | constF => simp [evalC]
  | constT => simp [evalC]
  | input i => simp [evalC]
  | oracleLeaf k => simp [evalC]
  | notC c ih => simp only [evalC]; omega
  | andC x y ihx ihy => simp only [evalC]; omega
  | orC x y ihx ihy => simp only [evalC]; omega
  | oracleOf c ih => simp only [evalC]; omega
  | iteC cond x y ihc ihx ihy =>
    simp only [evalC]
    cases (evalC O a cond).1 <;> simp

theorem queries_le_steps (O a : Nat → Bool) :
    ∀ c, (evalC O a c).2.1 ≤ (evalC O a c).2.2 := by
  intro c
  induction c with
  | constF => simp [evalC]
  | constT => simp [evalC]
  | input i => simp [evalC]
  | oracleLeaf k => simp [evalC]
  | notC c ih => simp only [evalC]; omega
  | andC x y ihx ihy => simp only [evalC]; omega
  | orC x y ihx ihy => simp only [evalC]; omega
  | oracleOf c ih => simp only [evalC]; omega
  | iteC cond x y ihc ihx ihy =>
    simp only [evalC]
    cases (evalC O a cond).1 <;> simp <;> omega

theorem queries_le_size (O a : Nat → Bool) :
    ∀ c, (evalC O a c).2.1 ≤ circSize c := by
  intro c
  induction c with
  | constF => simp [evalC, circSize]
  | constT => simp [evalC, circSize]
  | input i => simp [evalC, circSize]
  | oracleLeaf k => simp [evalC, circSize]
  | notC c ih => simp only [evalC, circSize]; omega
  | andC x y ihx ihy => simp only [evalC, circSize]; omega
  | orC x y ihx ihy => simp only [evalC, circSize]; omega
  | oracleOf c ih => simp only [evalC, circSize]; omega
  | iteC cond x y ihc ihx ihy =>
    simp only [evalC, circSize]
    cases (evalC O a cond).1 <;> simp <;> omega

theorem steps_le_size (O a : Nat → Bool) :
    ∀ c, (evalC O a c).2.2 ≤ circSize c := by
  intro c
  induction c with
  | constF => simp [evalC, circSize]
  | constT => simp [evalC, circSize]
  | input i => simp [evalC, circSize]
  | oracleLeaf _ => simp [evalC, circSize]
  | notC c ih => simp only [evalC, circSize]; omega
  | andC x y ihx ihy => simp only [evalC, circSize]; omega
  | orC x y ihx ihy => simp only [evalC, circSize]; omega
  | oracleOf c ih => simp only [evalC, circSize]; omega
  | iteC cond x y ihc ihx ihy =>
    simp only [evalC, circSize]
    cases (evalC O a cond).1 <;> simp <;> omega

/-! ## 2. CircuitSAT and the brute-force checker (trivial bound `2^n`) -/

/-- Input indices occurring in a circuit. -/
def inputs : Circ → List Nat
  | .constF => []
  | .constT => []
  | .input i => [i]
  | .oracleLeaf _ => []
  | .notC c => inputs c
  | .andC a b => inputs a ++ inputs b
  | .orC a b => inputs a ++ inputs b
  | .oracleOf c => inputs c
  | .iteC cond a b => inputs cond ++ inputs a ++ inputs b

def maxInput (c : Circ) : Nat := (inputs c).foldr Nat.max 0

theorem le_maxInput_of_mem {l : List Nat} {i : Nat} (h : i ∈ l) :
    i ≤ l.foldr Nat.max 0 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons, List.foldr_cons] at h ⊢
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

theorem mem_inputs_le_maxInput {c : Circ} {i : Nat} (h : i ∈ inputs c) :
    i ≤ maxInput c := le_maxInput_of_mem h

/-- Evaluation depends only on the assignment at occurring inputs. -/
theorem evalC_congr_inputs (O : Nat → Bool) :
    ∀ (c : Circ) (a b : Nat → Bool),
      (∀ i ∈ inputs c, a i = b i) → evalC O a c = evalC O b c := by
  intro c
  induction c with
  | constF => intro a b _; rfl
  | constT => intro a b _; rfl
  | input i =>
    intro a b h
    have hi : a i = b i := h i (by simp [inputs])
    simp [evalC, hi]
  | oracleLeaf k => intro a b _; rfl
  | notC c ih =>
    intro a b h
    have hc := ih a b h
    simp only [evalC, hc]
  | andC x y ihx ihy =>
    intro a b h
    have hx : ∀ i ∈ inputs x, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    have hy : ∀ i ∈ inputs y, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    simp only [evalC, ihx a b hx, ihy a b hy]
  | orC x y ihx ihy =>
    intro a b h
    have hx : ∀ i ∈ inputs x, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    have hy : ∀ i ∈ inputs y, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    simp only [evalC, ihx a b hx, ihy a b hy]
  | oracleOf c ih =>
    intro a b h
    have hc := ih a b h
    simp only [evalC, hc]
  | iteC cond x y ihc ihx ihy =>
    intro a b h
    have hcond : ∀ i ∈ inputs cond, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    have hx : ∀ i ∈ inputs x, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    have hy : ∀ i ∈ inputs y, a i = b i :=
      fun i hi => h i (by simp [inputs, hi])
    have hc := ihc a b hcond
    simp only [evalC, hc]
    cases (evalC O b cond).1 <;> simp [ihx a b hx, ihy a b hy]

/-- Circuit satisfiability at the empty oracle, over all assignments. -/
def CircSAT (c : Circ) : Prop :=
  ∃ a : Nat → Bool, (evalC (fun _ => false) a c).1 = true

/-- Finite assignment `Fin (maxInput c + 1) → Bool` extended by `false`. -/
def bruteAssign (c : Circ) (f : Fin (maxInput c + 1) → Bool) : Nat → Bool :=
  fun i => if h : i < maxInput c + 1 then f ⟨i, h⟩ else false

/-- Brute-force checker over the `2^(maxInput c + 1)` assignments: the
trivial bound the Williams skeleton (section 7) compares against. -/
def satBool (c : Circ) : Bool :=
  decide (∃ f : Fin (maxInput c + 1) → Bool,
    (evalC (fun _ => false) (bruteAssign c f) c).1 = true)

theorem satBool_sound {c : Circ} (h : satBool c = true) : CircSAT c := by
  obtain ⟨f, hf⟩ := of_decide_eq_true h
  exact ⟨bruteAssign c f, hf⟩

theorem satBool_complete {c : Circ} (h : CircSAT c) : satBool c = true := by
  obtain ⟨a, ha⟩ := h
  rw [satBool, decide_eq_true_eq]
  refine ⟨fun j => a j.1, ?_⟩
  have hagree : ∀ i ∈ inputs c, bruteAssign c (fun j => a j.1) i = a i := by
    intro i hi
    have hlt : i < maxInput c + 1 := Nat.lt_succ_of_le (mem_inputs_le_maxInput hi)
    simp [bruteAssign, hlt]
  have heq := evalC_congr_inputs (fun _ => false) c _ a hagree
  rw [heq]; exact ha

theorem circSAT_iff_satBool (c : Circ) : CircSAT c ↔ satBool c = true :=
  ⟨satBool_complete, satBool_sound⟩

/-! ## 3. Oracle chains (size-beta spectrum, section 5) -/

/-- `oracleOf` chain on an oracle leaf: size `n + 1`, queries `n + 1`. -/
def oChain : Nat → Circ
  | 0 => .oracleLeaf 0
  | n + 1 => .oracleOf (oChain n)

theorem oChain_size : ∀ n, circSize (oChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [oChain, circSize, ih]; omega

theorem oChain_queries (O a : Nat → Bool) :
    ∀ n, (evalC O a (oChain n)).2.1 = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [oChain, evalC, ih]

/-- `oracleOf` chain on `constF`: size `n + 1`, queries `n`. -/
def oChainF : Nat → Circ
  | 0 => .constF
  | n + 1 => .oracleOf (oChainF n)

theorem oChainF_size : ∀ n, circSize (oChainF n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [oChainF, circSize, ih]; omega

theorem oChainF_queries (O a : Nat → Bool) :
    ∀ n, (evalC O a (oChainF n)).2.1 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [oChainF, evalC, ih]

/-- NOT padding: size `+ n`, queries unchanged. -/
def padNot : Nat → Circ → Circ
  | 0, c => c
  | n + 1, c => .notC (padNot n c)

theorem padNot_size : ∀ n c, circSize (padNot n c) = n + circSize c := by
  intro n
  induction n with
  | zero => intro c; simp [padNot]
  | succ n ih => intro c; simp [padNot, circSize, ih c]; omega

theorem padNot_queries (O a : Nat → Bool) :
    ∀ n c, (evalC O a (padNot n c)).2.1 = (evalC O a c).2.1 := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp [padNot, evalC, ih c]

/-- Every pair `(K, q)` with `1 ≤ K` and `q ≤ K` is attained at the empty
oracle by a circuit of size `K` (assignment code `0`). -/
theorem exists_empty_size_queries {K q : Nat} (hK : 1 ≤ K) (hq : q ≤ K) :
    ∃ c : Circ, circSize c = K
      ∧ (evalC (fun _ => false) (assign 0) c).2.1 = q := by
  by_cases h : q = K
  · obtain ⟨n, hn⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    refine ⟨oChain n, ?_, ?_⟩
    · rw [oChain_size]; omega
    · rw [oChain_queries]; omega
  · refine ⟨padNot (K - (q + 1)) (oChainF q), ?_, ?_⟩
    · rw [padNot_size, oChainF_size]; omega
    · rw [padNot_queries, oChainF_queries]

/-! ## 4. Costs, `QbBridge`, and the concrete SlotData fields -/

/-- Slot algorithm type: circuit paired with an assignment code. -/
abbrev Alg := Circ × Nat

/-- Frozen-empty beta (INVENTED): empty-run steps of `p`. -/
def bridgeBeta (p : Alg) : Nat :=
  (evalC (fun _ => false) (assign p.2) p.1).2.2

/-- Boolean-oracle cost at the index level (CONCRETE, total):
`(empty steps, queries under O)`. -/
def oracleCostBridge (O : Nat → Bool) (p : Alg) : Cost :=
  (bridgeBeta p, (evalC O (assign p.2) p.1).2.1)

/-- Empty-oracle cost (the SlotData `cost` field value). -/
def costEmpty (p : Alg) : Cost := oracleCostBridge (fun _ => false) p

/-- INVENTED `Qb`: false exactly at `(0, 1)` (cheap violator) and
`(3, 6)` (consumed-beta gap point; breaking witnesses in section 6). -/
def QbBridge : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (3, 6))

theorem QbBridge_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h3 : c ≠ (3, 6)) :
    QbBridge c = true := by
  simp [QbBridge, h1, h3]

theorem bridgeBeta_pos (p : Alg) : 1 ≤ bridgeBeta p :=
  steps_pos _ _ _

theorem empty_queries_le_beta (p : Alg) :
    (evalC (fun _ => false) (assign p.2) p.1).2.1 ≤ bridgeBeta p :=
  queries_le_steps _ _ _

/-- Universal proof, CONCRETE: empty costs avoid both false points,
since `bits = steps ≥ 1` kills `(0, 1)` and `queries ≤ steps` kills
`(3, 6)`. -/
theorem universalBridge : ∀ p : Alg, QbBridge (costEmpty p) = true := by
  intro p
  apply QbBridge_true_of_ne
  · intro h
    have := congrArg Prod.fst h
    simp [costEmpty, oracleCostBridge] at this
    have := bridgeBeta_pos p
    omega
  · intro h
    have h2 : (evalC (fun _ => false) (assign p.2) p.1).2.1 = 6 :=
      congrArg Prod.snd h
    have h1 : bridgeBeta p = 3 := congrArg Prod.fst h
    have hle := empty_queries_le_beta p
    have hb : bridgeBeta p
        = (evalC (fun _ => false) (assign p.2) p.1).2.2 := rfl
    omega

/-- Bounded violators, CONCRETE: finite false-set, `N = 10` (the false
points have coordinate sums `1` and `9`, both `< 10`). -/
theorem boundedViolatorsBridge :
    ∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → QbBridge c = true := by
  refine ⟨10, ?_⟩
  intro c hc
  by_cases h1 : c = (0, 1)
  · subst h1; simp [bits, actions] at hc
  · by_cases h3 : c = (3, 6)
    · subst h3; simp [bits, actions] at hc
    · exact QbBridge_true_of_ne h1 h3

theorem two_algsBridge : ∃ A B : Alg, A ≠ B :=
  ⟨(.constF, 0), (.constT, 0), by decide⟩

theorem costEmpty_constF : costEmpty (.constF, 0) = (1, 0) := rfl

theorem costEmpty_oracleLeaf : costEmpty (.oracleLeaf 0, 0) = (1, 1) := rfl

theorem cost_nonconstantBridge :
    ∃ A B : Alg, costEmpty A ≠ costEmpty B :=
  ⟨(.constF, 0), (.oracleLeaf 0, 0), by
    rw [costEmpty_constF, costEmpty_oracleLeaf]; decide⟩

/-- The cheap violator `f = (0, 1)`: kernel fields. -/
theorem f_notQBridge : QbBridge (0, 1) = false := by simp [QbBridge]
theorem f_cheapBridge : bits (0, 1) ≤ 1 ∧ actions (0, 1) ≤ 1 := by
  simp [bits, actions]
theorem f_nonzeroBridge : (0, 1) ≠ (0, 0) := by decide

/-! ## 5. Size-beta obstruction (why bits is consumed steps, not size) -/

/-- Alternative cost with bits := raw circuit size. -/
def sizeCost (O : Nat → Bool) (p : Alg) : Cost :=
  (circSize p.1, (evalC O (assign p.2) p.1).2.1)

theorem sizeCost_fst (O : Nat → Bool) (p : Alg) :
    (sizeCost O p).1 = circSize p.1 := rfl

theorem sizeCost_snd_le_fst (O : Nat → Bool) (p : Alg) :
    (sizeCost O p).2 ≤ (sizeCost O p).1 :=
  queries_le_size _ _ _

/-- Size-beta spectrum is full: every oracle size-cost pair is attained
at the empty oracle (by a possibly different circuit/assignment). -/
theorem sizeCost_empty_attained (O : Nat → Bool) (p : Alg) :
    ∃ p' : Alg, sizeCost (fun _ => false) p' = sizeCost O p := by
  obtain ⟨c, hc1, hc2⟩ := exists_empty_size_queries
    (K := circSize p.1) (q := (evalC O (assign p.2) p.1).2.1)
    (circSize_pos p.1) (sizeCost_snd_le_fst O p)
  refine ⟨(c, 0), ?_⟩
  unfold sizeCost
  rw [hc1, hc2]

/-- No breaking witness at size beta: any `Qb` true on all empty
size-costs is true on every oracle size-cost. Hence `breakRel` (and,
by the same spectrum argument at the Alg-oracle level, the size-beta
analogue) is IMPOSSIBLE for bits := `circSize`; stated here at the
index-oracle level used by `sizeCost`. CONDITIONAL fields that assume
size beta inherit this obstruction. -/
theorem no_break_sizeBeta {Qb : Cost → Bool}
    (huniv : ∀ p : Alg, Qb (sizeCost (fun _ => false) p) = true)
    (O : Nat → Bool) (p : Alg) : Qb (sizeCost O p) = true := by
  obtain ⟨p', hp'⟩ := sizeCost_empty_attained O p
  rw [← hp']
  exact huniv p'

/-! ## 6. (loop_bridgeinst_02) Algebraic evaluator, OracleSlot, breaks -/

/-- Clamp an algebraic answer to `{0, 1, 2}` (AEvalnQ pattern,
SlotIIAtom section 36: `1` stays `1`, `2` stays `2`, else `0`). -/
def clampA (v : Int) : Nat := if v = 1 then 1 else if v = 2 then 2 else 0

theorem clampA_bool (O : Nat → Bool) (n : Nat) :
    clampA (if O n then (1 : Int) else 0) = if O n then 1 else 0 := by
  cases h : O n <;> simp [clampA, h]

/-- Algebraic circuit evaluator mirroring `evalC` accounting, with
Nat values in `{0, 1, 2}`: gates are the Boolean operations on the
`{0, 1}` part, extended by `2` (non-Boolean) as "neither true nor
false" for NOT/AND/OR, and routing `iteC` to the then-branch whenever
the condition value is not `0` (so a `2` routes like `true`; on Bool
inputs this is exactly `evalC`). -/
def AevalC (At : Nat → Int) (a : Nat → Bool) : Circ → Nat × Nat × Nat
  | .constF => (0, 0, 1)
  | .constT => (1, 0, 1)
  | .input i => (if a i then 1 else 0, 0, 1)
  | .oracleLeaf k => (clampA (At k), 1, 1)
  | .notC c =>
    let r := AevalC At a c
    ((if r.1 = 1 then 0 else if r.1 = 0 then 1 else 2), r.2.1, r.2.2 + 1)
  | .andC x y =>
    let r1 := AevalC At a x
    let r2 := AevalC At a y
    ((if r1.1 = 1 ∧ r2.1 = 1 then 1 else if r1.1 = 0 ∨ r2.1 = 0 then 0 else 2),
      r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .orC x y =>
    let r1 := AevalC At a x
    let r2 := AevalC At a y
    ((if r1.1 = 1 ∨ r2.1 = 1 then 1 else if r1.1 = 0 ∧ r2.1 = 0 then 0 else 2),
      r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .oracleOf c =>
    let r := AevalC At a c
    (clampA (At (if r.1 = 1 then 1 else 0)), r.2.1 + 1, r.2.2 + 1)
  | .iteC cond x y =>
    let r := AevalC At a cond
    let r2 := if r.1 = 0 then AevalC At a y else AevalC At a x
    (r2.1, r.2.1 + r2.2.1, r.2.2 + r2.2.2 + 1)

/-- Bool-embed agreement (costA_bool at evaluator grade): value and
both counts of `AevalC` at the Bool-embedded oracle reproduce `evalC`.
Value correspondence is `AevalC` value `= if evalC value then 1 else 0`. -/
theorem AevalC_bool_embed (O : Nat → Bool) (a : Nat → Bool) :
    ∀ c, AevalC (fun n => if O n then (1 : Int) else 0) a c
      = ((if (evalC O a c).1 then 1 else 0), (evalC O a c).2.1,
         (evalC O a c).2.2) := by
  intro c
  induction c with
  | constF => rfl
  | constT => rfl
  | input i => cases a i <;> rfl
  | oracleLeaf k => cases h : O k <;> simp [AevalC, evalC, h, clampA]
  | notC c ih =>
    rw [show AevalC (fun n => if O n then (1 : Int) else 0) a (.notC c)
        = ((if (AevalC (fun n => if O n then (1 : Int) else 0) a c).1 = 1 then 0
            else if (AevalC (fun n => if O n then (1 : Int) else 0) a c).1 = 0
              then 1 else 2),
           (AevalC (fun n => if O n then (1 : Int) else 0) a c).2.1,
           (AevalC (fun n => if O n then (1 : Int) else 0) a c).2.2 + 1) from rfl,
      ih]
    cases h : (evalC O a c).1 <;> simp [evalC, h]
  | andC x y ihx ihy =>
    cases hx : (evalC O a x).1 <;> cases hy : (evalC O a y).1
      <;> simp [AevalC, evalC, ihx, ihy, hx, hy]
  | orC x y ihx ihy =>
    cases hx : (evalC O a x).1 <;> cases hy : (evalC O a y).1
      <;> simp [AevalC, evalC, ihx, ihy, hx, hy]
  | oracleOf c ih =>
    cases h : (evalC O a c).1
      <;> simp [AevalC, evalC, ih, h, clampA_bool]
  | iteC cond x y ihc ihx ihy =>
    cases h : (evalC O a cond).1
      <;> simp [AevalC, evalC, ihc, ihx, ihy, h]

/-- Alg-level Boolean oracle cost (OracleSlot `costO`): the query index
`n` is encoded into the second component as `Nat.pair code n`. -/
def costOAlg (O : Alg → Bool) (p : Alg) : Cost :=
  oracleCostBridge (fun n => O (p.1, Nat.pair p.2 n)) p

/-- Alg-level algebraic cost (OracleSlot `costA`), via `AevalC`. -/
def algCostBridge (At : Alg → Int) (p : Alg) : Cost :=
  (bridgeBeta p,
    (AevalC (fun n => At (p.1, Nat.pair p.2 n)) (assign p.2) p.1).2.1)

theorem costOAlg_empty (p : Alg) :
    costOAlg (fun _ => false) p = costEmpty p := rfl

/-- `costA_bool`, CONCRETE: Bool-embedded algebraic access reproduces
Boolean access, from `AevalC_bool_embed` (queries component). -/
theorem algCostBridge_bool (O : Alg → Bool) (p : Alg) :
    algCostBridge (fun a => if O a then (1 : Int) else 0) p
      = costOAlg O p := by
  unfold algCostBridge costOAlg oracleCostBridge
  rw [AevalC_bool_embed]

/-- The gap circuit: lazy branch on oracle bit `0`; empty run takes the
`constF` else-branch (steps `3`, queries `1`), while a true oracle (or
a value-`2` algebraic answer routed to the then-branch) runs
`oChain 4` (5 queries) for a total of `6` queries at frozen beta `3`. -/
def branchCirc : Circ := .iteC (.oracleLeaf 0) (oChain 4) .constF

theorem branchCirc_empty :
    evalC (fun _ => false) (assign 0) branchCirc = (false, 1, 3) := by
  decide

theorem branchCirc_beta : bridgeBeta (branchCirc, 0) = 3 := by
  unfold bridgeBeta
  rw [branchCirc_empty]

theorem branchCirc_true_oracle :
    evalC (fun _ => true) (assign 0) branchCirc = (true, 6, 7) := by
  decide

/-- breakRel, CONCRETE: the always-true Alg-oracle lands `branchCirc`
at the Qb-false cost `(3, 6)`. -/
theorem breakRelBridge :
    ∃ (O : Alg → Bool) (p : Alg), QbBridge (costOAlg O p) = false := by
  refine ⟨fun _ => true, (branchCirc, 0), ?_⟩
  show QbBridge (costOAlg (fun _ => true) (branchCirc, 0)) = false
  unfold costOAlg oracleCostBridge
  rw [branchCirc_beta, branchCirc_true_oracle]
  simp [QbBridge]

/-- Value-`2` algebraic witness oracle at the Alg level: answers `2`
exactly at query index `0` of code `0`, else `0`. -/
def AtTwo : Alg → Int := fun a => if (Nat.unpair a.2).2 = 0 then 2 else 0

theorem AtTwo_agree_empty : AlgAgreement (fun _ => false) AtTwo := by
  intro a ha
  unfold AtTwo at ha ⊢
  by_cases h : (Nat.unpair a.2).2 = 0
  · simp only [h, ↓reduceIte] at ha ⊢; omega
  · simp [h]

theorem branchCirc_Aeval_two :
    AevalC (fun n => AtTwo (branchCirc, Nat.pair 0 n)) (assign 0) branchCirc
      = (2, 6, 7) := by
  decide

/-- breakAlg, CONCRETE: the value-`2` algebraic oracle (agreeing with
the empty Bool oracle on `{0, 1}`-valued points) lands `branchCirc`
at the Qb-false cost `(3, 6)`. -/
theorem breakAlgBridge :
    ∃ (Atild : Alg → Int) (p : Alg),
      AlgAgreement (fun _ => false) Atild
        ∧ QbBridge (algCostBridge Atild p) = false := by
  refine ⟨AtTwo, (branchCirc, 0), AtTwo_agree_empty, ?_⟩
  show QbBridge (algCostBridge AtTwo (branchCirc, 0)) = false
  unfold algCostBridge
  rw [branchCirc_beta, branchCirc_Aeval_two]
  simp [QbBridge]

/-- The bridge `OracleSlot`, fully concrete at SlotData/OracleSlot grade
(TM grade remains NO-CONCRETE-CONTENT, `GAP_CIRCUIT_TM_GROUNDING`). -/
def bridgeOracleSlot : OracleSlot where
  Alg := Alg
  cost := costEmpty
  Qb := QbBridge
  f := (0, 1)
  universalProof := universalBridge
  hf_notQ := f_notQBridge
  hf_cheap := f_cheapBridge
  hf_nonzero := f_nonzeroBridge
  two_algs := two_algsBridge
  cost_nonconstant := cost_nonconstantBridge
  costO := costOAlg
  costA := algCostBridge
  costO_empty := costOAlg_empty
  costA_bool := algCostBridge_bool

/-- Barrier evasion for the bridge slot, CONCRETE. -/
theorem bridgeBarrierFree : BarrierFree bridgeOracleSlot :=
  ⟨breakRelBridge, breakAlgBridge, boundedViolatorsBridge⟩

theorem bridge_not_relativizing :
    ¬ bridgeOracleSlot.Relativizes :=
  bridgeBarrierFree.not_relativizing

theorem bridge_not_algebrizing :
    ¬ bridgeOracleSlot.Algebrizes :=
  bridgeBarrierFree.not_algebrizing

theorem bridge_nonNatural :
    ¬ bridgeOracleSlot.toSlotData.IsNatural :=
  bridgeBarrierFree.nonNatural


/-! ## 7. Williams skeleton (CONDITIONAL/INVENTED-SKELETON, not proved)

Shape only: a runtime function `t` "beats brute force" (`t^2 < 2^(n+1)`,
exponent `< 1` against the trivial bound of section 2) would, via the
algorithmic method, yield an unbounded circuit-size lower-bound shape.
The transfer is a named hypothesis field `WilliamsTransferHyp.transfer`;
no instance of it is claimed, and no ACC0/P-poly instance is built.
Pinned-source status: `InACC0` exists in FormalPapers
(`Computability/Circuit/Barrington.lean`), but no CircuitSAT transfer
theorem was found in the opened pinned Circuit folder; the external
Williams module audit in `papers/loop_slotii_subgaps_watson13b_candidate.md`
section 3 (toolchain v4.33.1 vs project v4.36.0, headline conditional
only) is not re-opened here and not relied on. -/

/-- Fast-CircuitSAT shape (squared runtime below the brute-force bound). -/
def FastSkel (t : Circ → Nat) : Prop :=
  ∀ c, (t c) * (t c) < 2 ^ (maxInput c + 1)

/-- Circuit-size lower-bound shape: agreeing circuits of unbounded size
are forced for some family member at every `N`. Shape only. -/
def LowerShapeSkel : Prop :=
  ∀ N : Nat, ∃ c : Circ, ∀ d : Circ,
    (∀ a : Nat → Bool, (evalC (fun _ => false) a d).1
      = (evalC (fun _ => false) a c).1) → N ≤ circSize d

/-- CONDITIONAL-SKELETON hypothesis: the algorithmic-method transfer.
Named, not inhabited here. -/
structure WilliamsTransferHyp where
  transfer : ∀ t : Circ → Nat, FastSkel t → LowerShapeSkel

/-- Conditional derivation from the named hypothesis only. This is the
skeleton implication; it asserts no actual fast algorithm and no actual
lower bound. -/
theorem williams_conditional (H : WilliamsTransferHyp) (t : Circ → Nat)
    (h : FastSkel t) : LowerShapeSkel :=
  H.transfer t h

#print axioms evalC_det
#print axioms steps_pos
#print axioms queries_le_steps
#print axioms queries_le_size
#print axioms steps_le_size
#print axioms evalC_congr_inputs
#print axioms satBool_sound
#print axioms satBool_complete
#print axioms circSAT_iff_satBool
#print axioms exists_empty_size_queries
#print axioms universalBridge
#print axioms boundedViolatorsBridge
#print axioms cost_nonconstantBridge
#print axioms sizeCost_empty_attained
#print axioms no_break_sizeBeta
#print axioms AevalC_bool_embed
#print axioms algCostBridge_bool
#print axioms branchCirc_empty
#print axioms branchCirc_true_oracle
#print axioms branchCirc_Aeval_two
#print axioms breakRelBridge
#print axioms breakAlgBridge
#print axioms bridgeOracleSlot
#print axioms bridgeBarrierFree
#print axioms williams_conditional

end BridgeInstShadow
