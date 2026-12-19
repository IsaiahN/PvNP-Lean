import Mathlib.Tactic

/-!
# UniformFamilyToy — ROOM GC-1 UNIFORM PARAMETERIZED FAMILY (TOY-SCHEMA)

ONE QUESTION: does a SINGLE fixed process family, parameterized by n, admit,
for every n, a folded graph on which the two disciplines separate, with
bounds b1(n), b2(n) and price functions named BEFORE search?

GRADE: TOY-SCHEMA only. A ∀n theorem over these toy predicates is NOT a
general-grade receipt and NOT slot (ii). The labels P-like / NP-like name two
disciplines on the folded graphs only, never the classes P / NP. The kernel
is the arbiter. NOT FOUND is never ABSENT.

## DEFINITIONS (binding, fixed before results)

- PROCESS FAMILY (one definition for all n): an oracle is `O : Nat → Bool`
  (answer of atom k). The next-atom rule `nextAtom h` reads the LAST answer
  of the history so far: no history → atom 0; last `true` → atom
  `h.length`; last `false` → atom `h.length + 1`. At histories `[true]` /
  `[false]` this is atoms 1 / 2 — exactly the GB-1 order-sensitive second
  query, generalized to every step by the same last-answer rule. The timed
  run `runFrom O k h` appends `O (nextAtom h)` per step; the timed history
  at parameter n is `timedHist n O = runFrom O (timedLen n) []` with
  `timedLen n := n + 2` (so n = 0 recovers the GB-1 two-query run).
  ACTIONS at parameter n := `timedLen n = n + 2` timed queries per run.
- FOLDED GRAPH PER n (same product construction for every n; node = the
  stage/state pair folded as the history list itself: stage = its length,
  state = its bits): nodes are Bool histories of length ≤ `depthCap n`,
  `depthCap n := b2 n = n + 3`; adjacency appends one answer bit
  (`false` or `true`) while the parent length < `depthCap n`. Folding is a
  product re-minting priced in bits (§ price), never flattening; GB-1's
  same-web impossibility for the order-sensitive shape is CITED (Run 1715),
  not re-proved here.
- BOUNDS (named functions of n, stated here before any result):
  `b1 n := timedLen n = n + 2` — anchored to the timed action count of the
  process family (the GB-1 anchor generalized: bound = the family's own
  timed run length), NOT chosen from the witness.
  `b2 n := timedLen n + 1 = n + 3` — the timed length plus the ONE declared
  existential continuation branch of GB-3, generalized as that same +1 for
  every n. The witness family below is then DEFINED from the process
  (timed history of the all-true oracle extended by its continuation
  branch, i.e. the all-true history of length `b2 n`); its depth is
  COMPUTED from the graph (`witness_length`), never used to choose a bound.
- DISCIPLINES on the SAME folded graph per n (one adjacency definition,
  two predicates):
  - P-like (label only): `pLike n t` = some enumerated folded path of at
    most `b1 n` steps ends at t.
  - NP-like (label only): `npLike n t` = some enumerated folded path of at
    most `b2 n` steps passes `cheapCheck (depthCap n)` for t, where
    `cheapCheck` is BOUND-INDEPENDENT: start node, local adjacency
    throughout, endpoint = t — no length clause; certificate length is
    priced separately and never summed with timed actions (Run 1493).
- WITNESS FAMILY (named before results): `witnessNode n :=` the all-true
  history of length `b2 n`. Separation at parameter n is the computed pair
  `pLike n (witnessNode n) = false`, `npLike n (witnessNode n) = true`.

## PRICE PROTOCOL (declared before any number)

- BITS (rank encoding): node ranks are < `2^(n+4)` (there are
  `2^(n+4) - 1` nodes), so `bitsPerNode n := n + 4` (log-sized in the node
  count); an edge is an ordered pair of node codes,
  `bitsPerEdge n := 2 * (n + 4)`;
  `graphBits n := (validNodes n).length * bitsPerNode n
  + edgeCount n * bitsPerEdge n`.
- ACTIONS: `timedLen n = n + 2` timed queries per timed run, every oracle.
- Certificate branch steps (≤ `b2 n`) reported separately. Bits and actions
  per-coordinate, never summed. Exact counts as functions of n are proved:
  nodes `2^(n+4) - 1`, edges `2^(n+4) - 2`, paths of ≤ `b2 n` steps
  `2^(n+4) - 1`; no bare exponential anywhere.

## STRAIN TEST (stated before any verdict)

The CV mapping is ABANDONED, following GB-1: CV edges are
premise-dependency, the order-sensitivity here is execution-step dependence
of the next query on the last answer; no scope transfers to CI/CV, and CV
stays UNLANDED. Toy P-like/NP-like labels transfer no scope to P vs NP.

WHAT IS PROVED: the process family and graph as decidable data for all n;
timed-history length `n + 2` for every oracle; every timed endpoint folds
into the graph at parameter n and is accepted by both disciplines; the
exact per-n census (over valid nodes, agreement iff length ≤ `b1 n`); the
∀n separation at the named witness family by induction; exact price
functions above and the Run 1495 envelope bound shape per n.

NAMED GAPS: the +1 continuation branch is a declared existential branch
(GB-3 shape), not a timed query of the process; ∀n here ranges over toy
predicates only; nothing asymptotic about real machines, no P/NP claim,
route ceiling intact.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace UniformFamilyToy

abbrev Node := List Bool

/-! ### 0. Bounds and price functions (named before results) -/

def timedLen (n : Nat) : Nat := n + 2

def b1 (n : Nat) : Nat := timedLen n

def b2 (n : Nat) : Nat := timedLen n + 1

def depthCap (n : Nat) : Nat := b2 n

def bitsPerNode (n : Nat) : Nat := n + 4

def bitsPerEdge (n : Nat) : Nat := 2 * (n + 4)

/-! ### 1. The process family (one definition for all n) -/

def nextAtom (h : List Bool) : Nat :=
  match h.getLast? with
  | none => 0
  | some true => h.length
  | some false => h.length + 1

def runFrom (O : Nat → Bool) : Nat → List Bool → List Bool
  | 0, h => h
  | k + 1, h => runFrom O k (h ++ [O (nextAtom h)])

def timedHist (n : Nat) (O : Nat → Bool) : List Bool :=
  runFrom O (timedLen n) []

theorem nextAtom_sensitive_singleton : nextAtom [true] ≠ nextAtom [false] := by
  decide

theorem nextAtom_true_singleton : nextAtom [true] = 1 := by decide

theorem nextAtom_false_singleton : nextAtom [false] = 2 := by decide

theorem runFrom_length : ∀ (k : Nat) (O : Nat → Bool) (h : List Bool),
    (runFrom O k h).length = h.length + k := by
  intro k
  induction k with
  | zero => intro O h; simp [runFrom]
  | succ k ih =>
    intro O h
    simp only [runFrom]
    rw [ih]
    simp [List.length_append]
    omega

theorem timedHist_length : ∀ (n : Nat) (O : Nat → Bool),
    (timedHist n O).length = timedLen n := by
  intro n O
  simp [timedHist, runFrom_length]

theorem timedHist_zero_form : ∀ O : Nat → Bool,
    timedHist 0 O = [O 0, if O 0 then O 1 else O 2] := by
  intro O
  cases h0 : O 0 <;> simp [timedHist, timedLen, runFrom, nextAtom, h0]

/-! ### 2. The folded graph per n (same product construction for all n) -/

def startNode : Node := []

def children (D : Nat) (h : Node) : List Node :=
  if h.length < D then [h ++ [false], h ++ [true]] else []

def adj (D : Nat) (a b : Node) : Bool :=
  (children D a).any (fun c => decide (c = b))

def validNodesOfLen : Nat → List Node
  | 0 => [[]]
  | k + 1 => (validNodesOfLen k).flatMap (fun h => [h ++ [false], h ++ [true]])

def validNodesUpTo : Nat → List Node
  | 0 => [[]]
  | k + 1 => validNodesUpTo k ++ validNodesOfLen (k + 1)

def validNodes (n : Nat) : List Node := validNodesUpTo (depthCap n)

def edgeCount (n : Nat) : Nat :=
  ((validNodes n).map (fun h => (children (depthCap n) h).length)).sum

def graphBits (n : Nat) : Nat :=
  (validNodes n).length * bitsPerNode n + edgeCount n * bitsPerEdge n

theorem children_length : ∀ (D : Nat) (h : Node),
    (children D h).length = if h.length < D then 2 else 0 := by
  intro D h
  by_cases hlt : h.length < D <;> simp [children, hlt]

theorem adj_of_append : ∀ (D : Nat) (h : Node) (b : Bool),
    h.length < D → adj D h (h ++ [b]) = true := by
  intro D h b hlt
  cases b <;> simp [adj, children, hlt]

theorem adj_length_succ : ∀ (D : Nat) (a b : Node),
    adj D a b = true → b.length = a.length + 1 := by
  intro D a b hadj
  obtain ⟨c, hc, hcb⟩ := List.any_eq_true.mp hadj
  have hcb' : c = b := of_decide_eq_true hcb
  subst hcb'
  by_cases hlt : a.length < D
  · simp [children, hlt] at hc
    rcases hc with rfl | rfl <;> simp
  · simp [children, hlt] at hc

theorem adj_of_mem_children : ∀ (D : Nat) (a c : Node),
    c ∈ children D a → adj D a c = true := by
  intro D a c hc
  exact List.any_eq_true.mpr ⟨c, hc, by simp⟩

/-! ### 3. Paths, the cheap check, and the two disciplines -/

def pathsOfLen (D : Nat) : Nat → List (List Node)
  | 0 => [[startNode]]
  | k + 1 =>
    (pathsOfLen D k).flatMap (fun p =>
      match p.getLast? with
      | some last => (children D last).map (fun c => p ++ [c])
      | none => [])

def pathsUpTo (D B : Nat) : List (List Node) :=
  (List.range (B + 1)).flatMap (pathsOfLen D)

def pathAdjOk (D : Nat) : List Node → Bool
  | [] => true
  | [_] => true
  | a :: b :: r => adj D a b && pathAdjOk D (b :: r)

def cheapCheck (D : Nat) (p : List Node) (t : Node) : Bool :=
  pathAdjOk D p && decide (p.head? = some startNode) &&
    decide (p.getLast? = some t)

def pLike (n : Nat) (t : Node) : Bool :=
  (pathsUpTo (depthCap n) (b1 n)).any (fun p => decide (p.getLast? = some t))

def npLike (n : Nat) (t : Node) : Bool :=
  (pathsUpTo (depthCap n) (b2 n)).any (fun p => cheapCheck (depthCap n) p t)

def witnessNode (n : Nat) : Node := List.replicate (b2 n) true

def pathNodeIncidences (n : Nat) : Nat :=
  ((pathsUpTo (depthCap n) (b2 n)).map List.length).sum

theorem cheapCheck_adjOk : ∀ (D : Nat) (p : List Node) (t : Node),
    cheapCheck D p t = true → pathAdjOk D p = true := by
  intro D p t h
  simp [cheapCheck] at h
  exact h.1.1

theorem cheapCheck_head : ∀ (D : Nat) (p : List Node) (t : Node),
    cheapCheck D p t = true → p.head? = some startNode := by
  intro D p t h
  simp [cheapCheck] at h
  exact h.1.2

theorem cheapCheck_getLast : ∀ (D : Nat) (p : List Node) (t : Node),
    cheapCheck D p t = true → p.getLast? = some t := by
  intro D p t h
  simp [cheapCheck] at h
  exact h.2

theorem pathAdjOk_append_singleton : ∀ (D : Nat) (q : List Node) (last c : Node),
    pathAdjOk D q = true → q.getLast? = some last →
    adj D last c = true → pathAdjOk D (q ++ [c]) = true := by
  intro D q
  induction q with
  | nil =>
    intro last c _ hlast _
    simp at hlast
  | cons a t ih =>
    intro last c hpath hlast hadj
    cases t with
    | nil =>
      have hlast' : a = last := by
        have h1 : ([a] : List Node).getLast? = some last := hlast
        simp at h1
        exact h1
      subst hlast'
      show adj D a c && pathAdjOk D [c] = true
      simp [pathAdjOk, hadj]
    | cons b r =>
      have hpath' : adj D a b && pathAdjOk D (b :: r) = true := hpath
      have hab : adj D a b = true := by
        simp at hpath'
        exact hpath'.1
      have hrest : pathAdjOk D (b :: r) = true := by
        simp at hpath'
        exact hpath'.2
      have ih' := ih last c hrest hlast hadj
      show adj D a b && pathAdjOk D ((b :: r) ++ [c]) = true
      simpa [hab] using ih'

theorem pathsOfLen_spec : ∀ (D k : Nat) (p : List Node),
    p ∈ pathsOfLen D k →
      p.length = k + 1 ∧ p.head? = some startNode ∧
      pathAdjOk D p = true ∧
      (∀ last, p.getLast? = some last → last.length = k) := by
  intro D k
  induction k with
  | zero =>
    intro p hp
    simp [pathsOfLen] at hp
    subst hp
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro last hlast
    simp [startNode] at hlast
    subst hlast
    rfl
  | succ k ih =>
    intro p hp
    simp only [pathsOfLen, List.mem_flatMap] at hp
    obtain ⟨q, hq, hp'⟩ := hp
    obtain ⟨hqlen, hqhead, hqadj, hqlastlen⟩ := ih q hq
    cases hgl : q.getLast? with
    | none =>
      simp [hgl] at hp'
    | some last =>
      simp [hgl, List.mem_map] at hp'
      obtain ⟨c, hc, rfl⟩ := hp'
      have hadj : adj D last c = true := adj_of_mem_children D last c hc
      have hclen : c.length = last.length + 1 := adj_length_succ D last c hadj
      have hlastlen : last.length = k := hqlastlen last hgl
      have hlast_ext : (q ++ [c]).getLast? = some c := by simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [List.length_append, hqlen]
      · cases q with
        | nil => exact absurd hqlen.symm (Nat.succ_ne_zero _)
        | cons a t => simp at hqhead ⊢; exact hqhead
      · exact pathAdjOk_append_singleton D q last c hqadj hgl hadj
      · intro last' hlast'
        rw [hlast_ext] at hlast'
        have : last' = c := by
          have h1 : some last' = some c := hlast'.symm
          exact Option.some.inj h1
        subst this
        rw [hclen, hlastlen]

theorem mem_pathsOfLen_succ_of_child : ∀ (D k : Nat) (p : List Node) (last c : Node),
    p ∈ pathsOfLen D k → p.getLast? = some last →
    c ∈ children D last → p ++ [c] ∈ pathsOfLen D (k + 1) := by
  intro D k p last c hp hgl hc
  show p ++ [c] ∈ pathsOfLen D (k + 1)
  simp only [pathsOfLen, List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  rw [hgl]
  exact List.mem_map.mpr ⟨c, hc, rfl⟩

theorem pathsUpTo_spec : ∀ (D B : Nat) (p : List Node),
    p ∈ pathsUpTo D B → ∃ k, k ≤ B ∧ p ∈ pathsOfLen D k := by
  intro D B p hp
  simp only [pathsUpTo, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨k, hk, hp'⟩ := hp
  exact ⟨k, by omega, hp'⟩

theorem mem_pathsUpTo_of_le : ∀ (D B k : Nat) (p : List Node),
    k ≤ B → p ∈ pathsOfLen D k → p ∈ pathsUpTo D B := by
  intro D B k p hk hp
  simp only [pathsUpTo, List.mem_flatMap, List.mem_range]
  exact ⟨k, by omega, hp⟩

theorem head_append_of_ne_nil : ∀ (q : List Node) (c : Node),
    q ≠ [] → (q ++ [c]).head? = q.head? := by
  intro q c hq
  cases q with
  | nil => exact absurd rfl hq
  | cons a t => simp

theorem exists_snoc : ∀ h : Node, h ≠ [] → ∃ init b, h = init ++ [b] := by
  intro h
  induction h with
  | nil =>
    intro hne
    exact absurd rfl hne
  | cons a t ih =>
    intro _
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      obtain ⟨init, c, hc⟩ := ih (by simp)
      exact ⟨a :: init, c, by simp [hc]⟩

theorem exists_pathTo_aux : ∀ (D k : Nat) (h : Node),
    h.length = k → k ≤ D →
    ∃ p, p ∈ pathsOfLen D k ∧ cheapCheck D p h ∧ p.length = k + 1 := by
  intro D k
  induction k with
  | zero =>
    intro h hh _
    have hh0 : h = [] := by
      cases h with
      | nil => rfl
      | cons a t => exact absurd hh (Nat.succ_ne_zero _)
    subst hh0
    exact ⟨[startNode], by simp [pathsOfLen],
      by simp [cheapCheck, pathAdjOk, startNode], rfl⟩
  | succ k ih =>
    intro h hh hk
    have hne : h ≠ [] := by
      intro he
      subst he
      exact absurd hh.symm (Nat.succ_ne_zero _)
    obtain ⟨init, b, rfl⟩ := exists_snoc h hne
    have hinitlen : init.length = k := by
      have hh' : init.length + 1 = k + 1 := by
        simpa using hh
      omega
    obtain ⟨p, hp, hcheap, hplen⟩ := ih init hinitlen (by omega)
    have hlt : init.length < D := by omega
    have hchild : (init ++ [b]) ∈ children D init := by
      cases b <;> simp [children, hlt]
    have hgl := cheapCheck_getLast D p init hcheap
    have hadjok := cheapCheck_adjOk D p init hcheap
    have hhead := cheapCheck_head D p init hcheap
    have hadj := adj_of_mem_children D init (init ++ [b]) hchild
    refine ⟨p ++ [init ++ [b]],
      mem_pathsOfLen_succ_of_child D k p init (init ++ [b]) hp hgl hchild,
      ?_, ?_⟩
    · have hok := pathAdjOk_append_singleton D p init (init ++ [b]) hadjok hgl hadj
      have hne_p : p ≠ [] := by
        intro he
        subst he
        exact absurd hplen.symm (Nat.succ_ne_zero _)
      have hhead' : (p ++ [init ++ [b]]).head? = some startNode := by
        rw [head_append_of_ne_nil p (init ++ [b]) hne_p]
        exact hhead
      have hlast' : (p ++ [init ++ [b]]).getLast? = some (init ++ [b]) := by
        simp
      simp [cheapCheck, hok, hhead', hlast']
    · simp [hplen]

theorem exists_pathTo : ∀ (D : Nat) (h : Node),
    h.length ≤ D →
    ∃ p, p ∈ pathsOfLen D h.length ∧ cheapCheck D p h ∧
      p.length = h.length + 1 := by
  intro D h hh
  exact exists_pathTo_aux D h.length h rfl hh

/-! ### 4. Exact counts (nodes, edges, paths) as functions of the parameters -/

theorem map_eq_of_forall_mem : ∀ {α β : Type} (l : List α) (f g : α → β),
    (∀ x ∈ l, f x = g x) → l.map f = l.map g := by
  intro α β l f g hfg
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : f a = g a := hfg a (by simp)
    have ht : t.map f = t.map g := ih (fun x hx => hfg x (by simp [hx]))
    simp [ha, ht]

theorem sum_map_const_nat : ∀ {α : Type} (l : List α) (m : Nat),
    (l.map (fun _ => m)).sum = l.length * m := by
  intro α l m
  induction l with
  | nil => simp
  | cons a t ih => simp [Nat.succ_mul]; omega

theorem validNodesOfLen_length : ∀ k, (validNodesOfLen k).length = 2 ^ k := by
  intro k
  induction k with
  | zero => simp [validNodesOfLen]
  | succ k ih =>
    have hlen : (validNodesOfLen (k + 1)).length =
        ((validNodesOfLen k).map (fun _ => 2)).sum := by
      simp [validNodesOfLen, List.length_flatMap]
    rw [hlen, sum_map_const_nat, ih, pow_succ]

theorem validNodesOfLen_mem_iff : ∀ (k : Nat) (h : Node),
    h ∈ validNodesOfLen k ↔ h.length = k := by
  intro k
  induction k with
  | zero =>
    intro h
    simp [validNodesOfLen]
  | succ k ih =>
    intro h
    constructor
    · intro hm
      simp only [validNodesOfLen, List.mem_flatMap] at hm
      obtain ⟨init, hinit, hm2⟩ := hm
      have hinitlen : init.length = k := (ih init).mp hinit
      simp at hm2
      rcases hm2 with rfl | rfl <;> simp [hinitlen]
    · intro hlen
      have hne : h ≠ [] := by
        intro he
        subst he
        exact absurd hlen.symm (Nat.succ_ne_zero _)
      obtain ⟨init, b, rfl⟩ := exists_snoc h hne
      have hinitlen : init.length = k := by
        have hh' : init.length + 1 = k + 1 := by simpa using hlen
        omega
      simp only [validNodesOfLen, List.mem_flatMap]
      refine ⟨init, (ih init).mpr hinitlen, ?_⟩
      cases b <;> simp

theorem validNodesUpTo_mem_iff : ∀ (D : Nat) (h : Node),
    h ∈ validNodesUpTo D ↔ h.length ≤ D := by
  intro D
  induction D with
  | zero =>
    intro h
    simp [validNodesUpTo]
  | succ D ih =>
    intro h
    simp only [validNodesUpTo, List.mem_append]
    constructor
    · intro hm
      rcases hm with hm | hm
      · have := (ih h).mp hm
        omega
      · have := (validNodesOfLen_mem_iff (D + 1) h).mp hm
        omega
    · intro hlen
      by_cases hle : h.length ≤ D
      · exact Or.inl ((ih h).mpr hle)
      · have heq : h.length = D + 1 := by omega
        exact Or.inr ((validNodesOfLen_mem_iff (D + 1) h).mpr heq)

theorem validNodesUpTo_length : ∀ D, (validNodesUpTo D).length = 2 ^ (D + 1) - 1 := by
  intro D
  induction D with
  | zero => simp [validNodesUpTo]
  | succ D ih =>
    have hpos : 0 < (2 : Nat) ^ (D + 1) := pow_pos (by decide) (D + 1)
    have hpow : (2 : Nat) ^ (D + 1 + 1) = 2 * 2 ^ (D + 1) := by
      rw [pow_succ]; ring
    simp only [validNodesUpTo, List.length_append, ih, validNodesOfLen_length]
    omega

theorem sum_children_validNodesOfLen : ∀ (k C : Nat),
    ((validNodesOfLen k).map (fun h => (children C h).length)).sum =
      if k < C then 2 ^ (k + 1) else 0 := by
  intro k C
  have hmap : (validNodesOfLen k).map (fun h => (children C h).length) =
      (validNodesOfLen k).map (fun _ => if k < C then 2 else 0) := by
    apply map_eq_of_forall_mem
    intro h hh
    rw [children_length, (validNodesOfLen_mem_iff k h).mp hh]
  rw [hmap, sum_map_const_nat, validNodesOfLen_length]
  split_ifs with hlt
  · simp [pow_succ]
  · simp

theorem sum_children_validNodesUpTo : ∀ (D C : Nat),
    ((validNodesUpTo D).map (fun h => (children C h).length)).sum =
      2 ^ (min C (D + 1) + 1) - 2 := by
  intro D
  induction D with
  | zero =>
    intro C
    cases C with
    | zero => decide
    | succ k =>
      have hmin : min (k + 1) (0 + 1) = 1 := min_eq_right (by omega)
      rw [hmin]
      show (children (k + 1) []).length = 2 ^ (1 + 1) - 2
      rw [children_length]
      simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceIte]
      decide
  | succ D ih =>
    intro C
    have hsplit : ((validNodesUpTo (D + 1)).map
        (fun h => (children C h).length)).sum =
        ((validNodesUpTo D).map (fun h => (children C h).length)).sum +
        ((validNodesOfLen (D + 1)).map (fun h => (children C h).length)).sum := by
      simp [validNodesUpTo, List.map_append, List.sum_append]
    rw [hsplit, ih C, sum_children_validNodesOfLen]
    by_cases hlt : D + 1 < C
    · rw [if_pos hlt, min_eq_right (by omega : D + 1 ≤ C),
        min_eq_right (by omega : D + 1 + 1 ≤ C)]
      have hpos : 0 < (2 : Nat) ^ (D + 1 + 1) := pow_pos (by decide) (D + 1 + 1)
      have hpow : (2 : Nat) ^ (D + 1 + 1 + 1) = 2 * 2 ^ (D + 1 + 1) := by
        rw [pow_succ]; ring
      omega
    · rw [if_neg hlt, min_eq_left (by omega : C ≤ D + 1),
        min_eq_left (by omega : C ≤ D + 1 + 1)]
      simp

theorem validNodes_length : ∀ n, (validNodes n).length = 2 ^ (n + 4) - 1 := by
  intro n
  have h := validNodesUpTo_length (depthCap n)
  simpa [validNodes, depthCap, b2, timedLen] using h

theorem edgeCount_formula : ∀ n, edgeCount n = 2 ^ (n + 4) - 2 := by
  intro n
  have h := sum_children_validNodesUpTo (depthCap n) (depthCap n)
  have hmin : min (depthCap n) (depthCap n + 1) = depthCap n :=
    min_eq_left (Nat.le_succ _)
  rw [hmin] at h
  simpa [edgeCount, validNodes, depthCap, b2, timedLen] using h

theorem graphBits_formula : ∀ n, graphBits n =
    (2 ^ (n + 4) - 1) * (n + 4) + (2 ^ (n + 4) - 2) * (2 * (n + 4)) := by
  intro n
  simp only [graphBits, bitsPerNode, bitsPerEdge, validNodes_length,
    edgeCount_formula]

theorem getLast_exists_of_ne_nil : ∀ q : List Node, q ≠ [] →
    ∃ last, q.getLast? = some last := by
  intro q hq
  exact ⟨q.getLast hq, List.getLast?_eq_some_getLast hq⟩

theorem pathsOfLen_length_of_le : ∀ (D k : Nat), k ≤ D →
    (pathsOfLen D k).length = 2 ^ k := by
  intro D k
  induction k with
  | zero => intro _; simp [pathsOfLen]
  | succ k ih =>
    intro hk
    have hkD : k < D := by omega
    have hlen : (pathsOfLen D (k + 1)).length =
        ((pathsOfLen D k).map (fun _ => 2)).sum := by
      simp only [pathsOfLen, List.length_flatMap]
      apply congrArg List.sum
      apply map_eq_of_forall_mem
      intro p hp
      obtain ⟨hlent, _, _, hlastlen⟩ := pathsOfLen_spec D k p hp
      have hne : p ≠ [] := by
        intro he
        subst he
        exact absurd hlent.symm (Nat.succ_ne_zero _)
      obtain ⟨last, hgl⟩ := getLast_exists_of_ne_nil p hne
      rw [hgl]
      show ((children D last).map (fun c => p ++ [c])).length = 2
      rw [List.length_map, children_length, hlastlen last hgl]
      simp [hkD]
    rw [hlen, sum_map_const_nat, ih (by omega), pow_succ]

theorem pathsUpTo_length_of_le : ∀ (D B : Nat), B ≤ D →
    (pathsUpTo D B).length = 2 ^ (B + 1) - 1 := by
  intro D B
  induction B with
  | zero =>
    intro _
    simp [pathsUpTo, pathsOfLen]
  | succ B ih =>
    intro hB
    have hpos : 0 < (2 : Nat) ^ (B + 1) := pow_pos (by decide) (B + 1)
    have hpow : (2 : Nat) ^ (B + 1 + 1) = 2 * 2 ^ (B + 1) := by
      rw [pow_succ]; ring
    have hlen : (pathsUpTo D (B + 1)).length =
        (pathsUpTo D B).length + (pathsOfLen D (B + 1)).length := by
      simp [pathsUpTo, List.range_succ]
      omega
    rw [hlen, ih (by omega), pathsOfLen_length_of_le D (B + 1) hB]
    omega

theorem sum_lengths_le : ∀ (l : List (List Node)) (M : Nat),
    (∀ p ∈ l, p.length ≤ M) → (l.map List.length).sum ≤ l.length * M := by
  intro l M
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hle
    have ha : a.length ≤ M := hle a (by simp)
    have ht := ih (fun p hp => hle p (by simp [hp]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmul : (t.length + 1) * M = t.length * M + M := by ring
    omega

theorem pathNodeIncidences_bound : ∀ n,
    pathNodeIncidences n ≤
      (pathsUpTo (depthCap n) (b2 n)).length * (b2 n + 1) := by
  intro n
  apply sum_lengths_le
  intro p hp
  obtain ⟨k, hk, hpk⟩ := pathsUpTo_spec (depthCap n) (b2 n) p hp
  have hspec := pathsOfLen_spec (depthCap n) k p hpk
  omega

/-! ### 5. The two disciplines per n: exact census and timed agreement -/

theorem b1_le_depthCap : ∀ n, b1 n ≤ depthCap n := by
  intro n
  unfold b1 depthCap b2 timedLen
  omega

theorem pLike_iff_length_le : ∀ (n : Nat) (h : Node),
    h ∈ validNodes n → (pLike n h = true ↔ h.length ≤ b1 n) := by
  intro n h _
  constructor
  · intro hp
    have hp' : ((pathsUpTo (depthCap n) (b1 n)).any
        (fun p => decide (p.getLast? = some h))) = true := hp
    obtain ⟨p, hpup, hpend⟩ := List.any_eq_true.mp hp'
    have hpend' : p.getLast? = some h := of_decide_eq_true hpend
    obtain ⟨k, hk, hpk⟩ := pathsUpTo_spec (depthCap n) (b1 n) p hpup
    have hspec := pathsOfLen_spec (depthCap n) k p hpk
    have hlen : h.length = k := hspec.2.2.2 h hpend'
    omega
  · intro hlen
    have hleD : h.length ≤ depthCap n := by
      have hb := b1_le_depthCap n
      omega
    obtain ⟨p, hp, hcheap, _⟩ := exists_pathTo (depthCap n) h hleD
    have hpup := mem_pathsUpTo_of_le (depthCap n) (b1 n) h.length p hlen hp
    exact List.any_eq_true.mpr ⟨p, hpup,
      by simp [cheapCheck_getLast (depthCap n) p h hcheap]⟩

theorem npLike_all_valid : ∀ (n : Nat) (h : Node),
    h ∈ validNodes n → npLike n h = true := by
  intro n h hm
  have hleD : h.length ≤ depthCap n :=
    (validNodesUpTo_mem_iff (depthCap n) h).mp hm
  obtain ⟨p, hp, hcheap, _⟩ := exists_pathTo (depthCap n) h hleD
  have hpup : p ∈ pathsUpTo (depthCap n) (b2 n) :=
    mem_pathsUpTo_of_le (depthCap n) (b2 n) h.length p hleD hp
  exact List.any_eq_true.mpr ⟨p, hpup, hcheap⟩

theorem disciplines_agree_iff : ∀ (n : Nat) (h : Node),
    h ∈ validNodes n → (pLike n h = npLike n h ↔ h.length ≤ b1 n) := by
  intro n h hm
  constructor
  · intro heq
    have hnp := npLike_all_valid n h hm
    rw [hnp] at heq
    exact (pLike_iff_length_le n h hm).mp heq
  · intro hlen
    have hp : pLike n h = true := (pLike_iff_length_le n h hm).mpr hlen
    have hn : npLike n h = true := npLike_all_valid n h hm
    rw [hp, hn]

theorem timedHist_valid : ∀ (n : Nat) (O : Nat → Bool),
    timedHist n O ∈ validNodes n := by
  intro n O
  apply (validNodesUpTo_mem_iff (depthCap n) _).mpr
  rw [timedHist_length]
  exact b1_le_depthCap n

theorem timed_agree : ∀ (n : Nat) (O : Nat → Bool),
    pLike n (timedHist n O) = true ∧ npLike n (timedHist n O) = true := by
  intro n O
  have hm := timedHist_valid n O
  refine ⟨?_, npLike_all_valid n _ hm⟩
  apply (pLike_iff_length_le n _ hm).mpr
  rw [timedHist_length]
  exact le_refl _

theorem timed_fold_exists : ∀ (n : Nat) (O : Nat → Bool),
    ∃ p, p ∈ pathsOfLen (depthCap n) (b1 n) ∧
      cheapCheck (depthCap n) p (timedHist n O) ∧
      p.length = b1 n + 1 := by
  intro n O
  have hlen := timedHist_length n O
  have hleD : (timedHist n O).length ≤ depthCap n := by
    rw [hlen]
    exact b1_le_depthCap n
  obtain ⟨p, hp, hcheap, hplen⟩ := exists_pathTo (depthCap n) (timedHist n O) hleD
  refine ⟨p, ?_, hcheap, ?_⟩
  · rw [hlen] at hp
    exact hp
  · rw [hplen, hlen]
    rfl

/-! ### 6. The uniform separation at the named witness family -/

theorem witness_length : ∀ n, (witnessNode n).length = b2 n := by
  intro n
  simp [witnessNode]

theorem witness_valid : ∀ n, witnessNode n ∈ validNodes n := by
  intro n
  apply (validNodesUpTo_mem_iff (depthCap n) _).mpr
  rw [witness_length]
  exact le_refl _

theorem uniform_separation : ∀ n,
    pLike n (witnessNode n) = false ∧ npLike n (witnessNode n) = true ∧
    pLike n (witnessNode n) ≠ npLike n (witnessNode n) := by
  intro n
  have hwv := witness_valid n
  have hnp : npLike n (witnessNode n) = true := npLike_all_valid n _ hwv
  have hb : b2 n = b1 n + 1 := rfl
  have hnot : ¬ pLike n (witnessNode n) = true := by
    intro hp
    have hle := (pLike_iff_length_le n _ hwv).mp hp
    rw [witness_length, hb] at hle
    omega
  have hpf : pLike n (witnessNode n) = false := by simpa using hnot
  refine ⟨hpf, hnp, ?_⟩
  rw [hpf, hnp]
  simp

theorem pathNodeIncidences_bound_formula : ∀ n,
    pathNodeIncidences n ≤ (2 ^ (n + 4) - 1) * (n + 4) := by
  intro n
  have h1 := pathNodeIncidences_bound n
  have h2 := pathsUpTo_length_of_le (depthCap n) (b2 n) (le_refl _)
  rw [h2] at h1
  simpa [depthCap, b2, timedLen] using h1

theorem pathsUpTo_b2_length : ∀ n,
    (pathsUpTo (depthCap n) (b2 n)).length = 2 ^ (n + 4) - 1 := by
  intro n
  have h := pathsUpTo_length_of_le (depthCap n) (b2 n) (le_refl _)
  simpa [depthCap, b2, timedLen] using h

/-! ### 7. Capstone (TOY-SCHEMA grade stamped) -/

theorem uniformFamilyReceipt :
    (∀ n, pLike n (witnessNode n) = false ∧
      npLike n (witnessNode n) = true ∧
      pLike n (witnessNode n) ≠ npLike n (witnessNode n)) ∧
    (∀ (n : Nat) (h : Node), h ∈ validNodes n →
      (pLike n h = npLike n h ↔ h.length ≤ b1 n)) ∧
    (∀ (n : Nat) (O : Nat → Bool),
      (timedHist n O).length = b1 n ∧
      ∃ p, p ∈ pathsOfLen (depthCap n) (b1 n) ∧
        cheapCheck (depthCap n) p (timedHist n O) ∧
        p.length = b1 n + 1) ∧
    (∀ n, (validNodes n).length = 2 ^ (n + 4) - 1 ∧
      edgeCount n = 2 ^ (n + 4) - 2 ∧
      graphBits n = (2 ^ (n + 4) - 1) * (n + 4) +
        (2 ^ (n + 4) - 2) * (2 * (n + 4)) ∧
      (pathsUpTo (depthCap n) (b2 n)).length = 2 ^ (n + 4) - 1 ∧
      pathNodeIncidences n ≤ (2 ^ (n + 4) - 1) * (n + 4)) :=
  ⟨uniform_separation, disciplines_agree_iff,
    fun n O => ⟨timedHist_length n O, timed_fold_exists n O⟩,
    fun n => ⟨validNodes_length n, edgeCount_formula n, graphBits_formula n,
      pathsUpTo_b2_length n, pathNodeIncidences_bound_formula n⟩⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; [propext] is the corridor-clean grade) -/

#print axioms nextAtom_sensitive_singleton
#print axioms nextAtom_true_singleton
#print axioms nextAtom_false_singleton
#print axioms runFrom_length
#print axioms timedHist_length
#print axioms timedHist_zero_form
#print axioms children_length
#print axioms adj_of_append
#print axioms adj_length_succ
#print axioms adj_of_mem_children
#print axioms cheapCheck_adjOk
#print axioms cheapCheck_head
#print axioms cheapCheck_getLast
#print axioms pathAdjOk_append_singleton
#print axioms pathsOfLen_spec
#print axioms mem_pathsOfLen_succ_of_child
#print axioms pathsUpTo_spec
#print axioms mem_pathsUpTo_of_le
#print axioms head_append_of_ne_nil
#print axioms exists_snoc
#print axioms exists_pathTo_aux
#print axioms exists_pathTo
#print axioms map_eq_of_forall_mem
#print axioms sum_map_const_nat
#print axioms validNodesOfLen_length
#print axioms validNodesOfLen_mem_iff
#print axioms validNodesUpTo_mem_iff
#print axioms validNodesUpTo_length
#print axioms sum_children_validNodesOfLen
#print axioms sum_children_validNodesUpTo
#print axioms validNodes_length
#print axioms edgeCount_formula
#print axioms graphBits_formula
#print axioms getLast_exists_of_ne_nil
#print axioms pathsOfLen_length_of_le
#print axioms pathsUpTo_length_of_le
#print axioms sum_lengths_le
#print axioms pathNodeIncidences_bound
#print axioms b1_le_depthCap
#print axioms pLike_iff_length_le
#print axioms npLike_all_valid
#print axioms disciplines_agree_iff
#print axioms timedHist_valid
#print axioms timed_agree
#print axioms timed_fold_exists
#print axioms witness_length
#print axioms witness_valid
#print axioms uniform_separation
#print axioms pathNodeIncidences_bound_formula
#print axioms pathsUpTo_b2_length
#print axioms uniformFamilyReceipt

#check @uniformFamilyReceipt

end UniformFamilyToy

