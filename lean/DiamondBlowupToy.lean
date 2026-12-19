import Mathlib.Tactic

/-!
# DiamondBlowupToy — ROOM GQ-2 DIAMOND UNFOLDING BLOWUP (TOY-SCHEMA)

ONE QUESTION: is there an explicit family of layered diamond webs whose
web has O(n) nodes while its tree unfolding has 2^n leaves, for every n,
proved in Lean by induction over the named explicit family?

GRADE: TOY-SCHEMA only. A forall-n theorem over these toy predicates is
NOT a general-grade receipt, NOT an NP-hardness result, NOT a circuit or
formula lower bound, and NOT a P-vs-NP claim. Unfolding blowup is not
NP-hardness (an NP certificate is ONE path, poly-checked; Fig 14 :82-85).
A materialized tree is not an NP certificate. The kernel is the arbiter.
NOT FOUND is never ABSENT.

## CENSUS (binding, named here BEFORE any result)

- NODE TYPE: `Node := Nat × Bool`, a pair `(layer, side)`. A web node at
  parameter `n` is a pair whose layer is `0..n` and whose side is
  `false` or `true`.
- LAYERS: `layerNodes k := [(k, false), (k, true)]` — width 2 per layer.
- WEB NODES: `webNodes n := (List.range (n+1)).flatMap layerNodes` —
  layers `0..n`, every side. Exact count (proved below):
  `(webNodes n).length = 2 * n + 2`.
- SUCCESSORS / CHILDREN: `succChildren a := [(a.1 + 1, false),
  (a.1 + 1, true)]` — the two nodes of the next layer (all-to-all: the
  side of `a` imposes no restriction). Inside web `n`:
  `webChildren n a := if a.1 < n then succChildren a else []`.
- EDGE / ADJACENCY: `adj n a b = true` iff `b ∈ webChildren n a`, iff
  `a.1 < n ∧ b.1 = a.1 + 1` (proved below; side of `b` unrestricted).
- WEB EDGES: `interfaceEdges k` is the 4 pairs `layerNodes k ×
  layerNodes (k+1)`; `webEdges n := (List.range n).flatMap
  interfaceEdges` — interfaces `0..n-1`, all-to-all. Exact count
  (proved): `(webEdges n).length = 4 * n`.
- UNFOLDING (full binary tree, not a path list): `UTree` has constructors
  `leaf (v : Node)` and `branch (l r : UTree)`.
  `unfoldFrom 0 a = leaf a`;
  `unfoldFrom (k+1) a = branch (unfoldFrom k (a.1+1, false))
  (unfoldFrom k (a.1+1, true))`.
  The unfolding of web `n` starts at the distinguished start node
  `startNode := (0, false)` with `n` steps:
  `unfoldedTree n := unfoldFrom n startNode`.
  Each branch step chooses one of the 2 next-layer web nodes, exactly
  the `webChildren` successors while the layer is `< n`.
- LEAVES: `leafCount` counts leaf occurrences in the tree (positions,
  with multiplicity — shared web nodes appear once per prefix reaching
  them). `leafNodes t` lists leaf labels with multiplicity.
  Exact counts (proved): `leafCount (unfoldedTree n) = 2 ^ n` and
  `(leafNodes (unfoldedTree n)).length = 2 ^ n`. Every leaf label has
  layer `n` (proved), so the DISTINCT leaf web nodes are only the 2
  nodes of `layerNodes n`, while leaf occurrences number `2 ^ n`.
  The unfolded tree's total node count is `2 ^ (n+1) - 1` (proved).

## PRICE PROTOCOL (declared before any number)

- BITS (declared fixed-width encoding): a web node rank is `< 2*n+2
  <= 2^(n+1)`, so `bitsPerNode n := n + 1`; an edge is an ordered pair
  of node codes, `bitsPerEdge n := 2 * (n + 1)`;
  `webBits n := (webNodes n).length * bitsPerNode n
  + (webEdges n).length * bitsPerEdge n`
  `= (2*n+2)*(n+1) + (4*n) * (2*(n+1))` (proved formula below).
- ACTIONS: none priced here — the web and its unfolding are static
  objects; no timed run is modelled. Bits only, never summed with any
  action currency (there is none in this toy).

## OUTCOMES NAMED BEFORE SEARCH

- (a) UNFOLDING-BLOWUP-PROVED-TOY-SCHEMA — forall-n kernel theorem over
  the named family: nodes `2*n+2`, edges `4*n`, leaves `2^n`.
- (b) UNFOLDING-BLOWUP-REFUTED — counting fails on the named family.
- (c) UNFOLDING-BLOWUP-NOT-BUILT — priced obstruction receipts.
0 sorryAx target; any admitted gap would be (c) honesty for that claim.

WHAT IS PROVED: the web, adjacency, edges and unfolding as decidable
data for all n; exact node/edge/leaf/tree counts by induction; every
unfolding child step from a layer-`< n` node is a web edge; every leaf
label lies in the top layer (2 distinct web nodes) while leaf
occurrences number `2^n`; non-vacuity at n = 0, 2.
NAMED GAPS: the start node `(0, false)` is distinguished by declaration
(the symmetric start `(0, true)` gives the same counts by the same
proof shape; the all-starts path count is `2^(n+1)`, document-grade
note only). Nothing here is about P, NP, circuits, formulas, or
hardness. Route ceiling intact: explicit-model counting only.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace DiamondBlowupToy

abbrev Node := Nat × Bool

def startNode : Node := (0, false)

def bitsPerNode (n : Nat) : Nat := n + 1

def bitsPerEdge (n : Nat) : Nat := 2 * (n + 1)

/-! ### 1. Layers and web nodes (the census objects) -/

def layerNodes (k : Nat) : List Node := [(k, false), (k, true)]

def webNodes (n : Nat) : List Node :=
  (List.range (n + 1)).flatMap layerNodes

def succChildren (a : Node) : List Node :=
  [(a.1 + 1, false), (a.1 + 1, true)]

def webChildren (n : Nat) (a : Node) : List Node :=
  if a.1 < n then succChildren a else []

def adj (n : Nat) (a b : Node) : Bool :=
  (webChildren n a).any (fun c => decide (c = b))

def interfaceEdges (k : Nat) : List (Node × Node) :=
  (layerNodes k).flatMap (fun a => (layerNodes (k + 1)).map (fun b => (a, b)))

def webEdges (n : Nat) : List (Node × Node) :=
  (List.range n).flatMap interfaceEdges

def webBits (n : Nat) : Nat :=
  (webNodes n).length * bitsPerNode n + (webEdges n).length * bitsPerEdge n

/-! ### 2. The unfolding: a full binary tree of path prefixes -/

inductive UTree where
  | leaf (v : Node) : UTree
  | branch (l r : UTree) : UTree

def unfoldFrom : Nat → Node → UTree
  | 0, a => UTree.leaf a
  | k + 1, a =>
      UTree.branch (unfoldFrom k (a.1 + 1, false))
        (unfoldFrom k (a.1 + 1, true))

def unfoldedTree (n : Nat) : UTree := unfoldFrom n startNode

def leafCount : UTree → Nat
  | UTree.leaf _ => 1
  | UTree.branch l r => leafCount l + leafCount r

def treeNodeCount : UTree → Nat
  | UTree.leaf _ => 1
  | UTree.branch l r => 1 + treeNodeCount l + treeNodeCount r

def leafNodes : UTree → List Node
  | UTree.leaf v => [v]
  | UTree.branch l r => leafNodes l ++ leafNodes r

def unfoldedLeafNodes (n : Nat) : List Node := leafNodes (unfoldedTree n)

/-! ### 3. Layer membership and the exact web node count -/

theorem layerNodes_length : ∀ k, (layerNodes k).length = 2 := by
  intro k
  simp [layerNodes]

theorem layerNodes_mem_iff : ∀ (k : Nat) (x : Node),
    x ∈ layerNodes k ↔ x.1 = k := by
  intro k x
  obtain ⟨l, b⟩ := x
  cases b <;> simp [layerNodes]

theorem succChildren_length : ∀ a, (succChildren a).length = 2 := by
  intro a
  simp [succChildren]

theorem succChildren_mem_iff : ∀ (a x : Node),
    x ∈ succChildren a ↔ x.1 = a.1 + 1 := by
  intro a x
  obtain ⟨la, ba⟩ := a
  obtain ⟨l, b⟩ := x
  cases b <;> simp [succChildren, eq_comm]

theorem webNodes_mem_iff : ∀ (n : Nat) (x : Node),
    x ∈ webNodes n ↔ x.1 ≤ n := by
  intro n x
  constructor
  · intro hx
    simp only [webNodes, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    have := (layerNodes_mem_iff k x).mp hkx
    omega
  · intro hx
    simp only [webNodes, List.mem_flatMap, List.mem_range]
    exact ⟨x.1, by omega, (layerNodes_mem_iff x.1 x).mpr rfl⟩

theorem webNodes_succ : ∀ n,
    webNodes (n + 1) = webNodes n ++ layerNodes (n + 1) := by
  intro n
  simp [webNodes, List.range_succ]

theorem webNodes_length : ∀ n, (webNodes n).length = 2 * n + 2 := by
  intro n
  induction n with
  | zero => simp [webNodes, layerNodes]
  | succ n ih =>
    rw [webNodes_succ, List.length_append, ih, layerNodes_length]
    omega

theorem startNode_mem_web : ∀ n, startNode ∈ webNodes n := by
  intro n
  exact (webNodes_mem_iff n startNode).mpr (Nat.zero_le n)

theorem topLayer_mem_web : ∀ n b, (n, b) ∈ webNodes n := by
  intro n b
  exact (webNodes_mem_iff n (n, b)).mpr (le_refl n)

/-! ### 4. Children, adjacency, and the exact edge count -/

theorem webChildren_of_lt : ∀ (n : Nat) (a : Node), a.1 < n →
    webChildren n a = succChildren a := by
  intro n a h
  simp [webChildren, h]

theorem webChildren_of_not_lt : ∀ (n : Nat) (a : Node), ¬ a.1 < n →
    webChildren n a = [] := by
  intro n a h
  simp [webChildren, h]

theorem webChildren_length_le : ∀ (n : Nat) (a : Node),
    (webChildren n a).length ≤ 2 := by
  intro n a
  by_cases h : a.1 < n
  · rw [webChildren_of_lt n a h, succChildren_length]
  · rw [webChildren_of_not_lt n a h]
    simp

theorem adj_of_mem_succChildren : ∀ (n : Nat) (a b : Node),
    a.1 < n → b ∈ succChildren a → adj n a b = true := by
  intro n a b hlt hb
  exact List.any_eq_true.mpr
    ⟨b, by rw [webChildren_of_lt n a hlt]; exact hb, by simp⟩

theorem adj_iff : ∀ (n : Nat) (a b : Node),
    adj n a b = true ↔ a.1 < n ∧ b.1 = a.1 + 1 := by
  intro n a b
  constructor
  · intro h
    obtain ⟨c, hc, hcb⟩ := List.any_eq_true.mp h
    have hcb' : c = b := of_decide_eq_true hcb
    subst hcb'
    by_cases hlt : a.1 < n
    · refine ⟨hlt, ?_⟩
      rw [webChildren_of_lt n a hlt] at hc
      exact (succChildren_mem_iff a c).mp hc
    · rw [webChildren_of_not_lt n a hlt] at hc
      simp at hc
  · intro h
    obtain ⟨hlt, hlayer⟩ := h
    apply adj_of_mem_succChildren n a b hlt
    exact (succChildren_mem_iff a b).mpr hlayer

theorem unfold_child_adj : ∀ (n : Nat) (a : Node), a.1 < n →
    adj n a (a.1 + 1, false) = true ∧ adj n a (a.1 + 1, true) = true := by
  intro n a hlt
  constructor
  · apply adj_of_mem_succChildren n a _ hlt
    simp [succChildren]
  · apply adj_of_mem_succChildren n a _ hlt
    simp [succChildren]

theorem interfaceEdges_length : ∀ k, (interfaceEdges k).length = 4 := by
  intro k
  simp [interfaceEdges, layerNodes]

theorem interfaceEdges_mem_iff : ∀ (k : Nat) (e : Node × Node),
    e ∈ interfaceEdges k ↔ e.1.1 = k ∧ e.2.1 = k + 1 := by
  intro k e
  obtain ⟨a, b⟩ := e
  constructor
  · intro h
    simp only [interfaceEdges, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a', ha', b', hb', hab⟩ := h
    have ha1 : a'.1 = k := (layerNodes_mem_iff k a').mp ha'
    have hb1 : b'.1 = k + 1 := (layerNodes_mem_iff (k + 1) b').mp hb'
    have h1 : a' = a := by
      have hh : (a', b') = (a, b) := hab
      exact congrArg Prod.fst hh
    have h2 : b' = b := by
      have hh : (a', b') = (a, b) := hab
      exact congrArg Prod.snd hh
    subst h1
    subst h2
    exact ⟨ha1, hb1⟩
  · intro h
    obtain ⟨h1, h2⟩ := h
    simp only [interfaceEdges, List.mem_flatMap, List.mem_map]
    exact ⟨a, (layerNodes_mem_iff k a).mpr h1,
      b, (layerNodes_mem_iff (k + 1) b).mpr h2, rfl⟩

theorem webEdges_succ : ∀ n,
    webEdges (n + 1) = webEdges n ++ interfaceEdges n := by
  intro n
  simp [webEdges, List.range_succ]

theorem webEdges_length : ∀ n, (webEdges n).length = 4 * n := by
  intro n
  induction n with
  | zero => simp [webEdges]
  | succ n ih =>
    rw [webEdges_succ, List.length_append, ih, interfaceEdges_length]
    omega

theorem webEdges_mem_iff : ∀ (n : Nat) (e : Node × Node),
    e ∈ webEdges n ↔ e.1.1 < n ∧ e.2.1 = e.1.1 + 1 := by
  intro n e
  obtain ⟨a, b⟩ := e
  constructor
  · intro h
    simp only [webEdges, List.mem_flatMap, List.mem_range] at h
    obtain ⟨k, hk, hke⟩ := h
    have := (interfaceEdges_mem_iff k (a, b)).mp hke
    exact ⟨by omega, by omega⟩
  · intro h
    obtain ⟨hlt, hlayer⟩ := h
    simp only [webEdges, List.mem_flatMap, List.mem_range]
    exact ⟨a.1, hlt, (interfaceEdges_mem_iff a.1 (a, b)).mpr ⟨rfl, hlayer⟩⟩

theorem webEdges_in_web : ∀ (n : Nat) (a b : Node),
    (a, b) ∈ webEdges n → a ∈ webNodes n ∧ b ∈ webNodes n := by
  intro n a b h
  have hh := (webEdges_mem_iff n (a, b)).mp h
  have hlt : a.1 < n := hh.1
  have hlayer : b.1 = a.1 + 1 := hh.2
  constructor
  · exact (webNodes_mem_iff n a).mpr (by omega)
  · exact (webNodes_mem_iff n b).mpr (by omega)

theorem webBits_formula : ∀ n, webBits n =
    (2 * n + 2) * (n + 1) + (4 * n) * (2 * (n + 1)) := by
  intro n
  simp only [webBits, bitsPerNode, bitsPerEdge,
    webNodes_length, webEdges_length]

/-! ### 5. The unfolding counts: leaves 2^k, tree nodes 2^(k+1) - 1 -/

theorem leafCount_unfoldFrom : ∀ (k : Nat) (a : Node),
    leafCount (unfoldFrom k a) = 2 ^ k := by
  intro k
  induction k with
  | zero => intro a; simp [unfoldFrom, leafCount]
  | succ k ih =>
    intro a
    simp only [unfoldFrom, leafCount, ih (a.1 + 1, false),
      ih (a.1 + 1, true), pow_succ]
    ring

theorem treeNodeCount_unfoldFrom : ∀ (k : Nat) (a : Node),
    treeNodeCount (unfoldFrom k a) = 2 ^ (k + 1) - 1 := by
  intro k
  induction k with
  | zero => intro a; simp [unfoldFrom, treeNodeCount]
  | succ k ih =>
    intro a
    have hpos : 0 < (2 : Nat) ^ (k + 1) := pow_pos (by decide) (k + 1)
    have hpow : (2 : Nat) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    simp only [unfoldFrom, treeNodeCount, ih (a.1 + 1, false),
      ih (a.1 + 1, true)]
    omega

theorem leafNodes_length : ∀ t : UTree,
    (leafNodes t).length = leafCount t := by
  intro t
  induction t with
  | leaf v => rfl
  | branch l r ihl ihr =>
    simp [leafNodes, leafCount, List.length_append, ihl, ihr]

theorem leafNodes_unfoldFrom_length : ∀ (k : Nat) (a : Node),
    (leafNodes (unfoldFrom k a)).length = 2 ^ k := by
  intro k a
  rw [leafNodes_length, leafCount_unfoldFrom]

theorem leafNodes_unfoldFrom_layer : ∀ (k : Nat) (a x : Node),
    x ∈ leafNodes (unfoldFrom k a) → x.1 = a.1 + k := by
  intro k
  induction k with
  | zero =>
    intro a x hx
    simp [unfoldFrom, leafNodes] at hx
    subst hx
    simp
  | succ k ih =>
    intro a x hx
    simp only [unfoldFrom, leafNodes, List.mem_append] at hx
    rcases hx with hx | hx
    · have h := ih (a.1 + 1, false) x hx
      omega
    · have h := ih (a.1 + 1, true) x hx
      omega

theorem unfolded_leaf_layer : ∀ (n : Nat) (x : Node),
    x ∈ unfoldedLeafNodes n → x.1 = n := by
  intro n x hx
  have h := leafNodes_unfoldFrom_layer n startNode x hx
  simpa [startNode] using h

theorem unfolded_leaf_mem_web : ∀ (n : Nat) (x : Node),
    x ∈ unfoldedLeafNodes n → x ∈ webNodes n := by
  intro n x hx
  exact (webNodes_mem_iff n x).mpr (by rw [unfolded_leaf_layer n x hx])

theorem unfolded_leaf_mem_topLayer : ∀ (n : Nat) (x : Node),
    x ∈ unfoldedLeafNodes n → x ∈ layerNodes n := by
  intro n x hx
  exact (layerNodes_mem_iff n x).mpr (unfolded_leaf_layer n x hx)

/-! ### 6. The blowup receipt (TOY-SCHEMA grade stamped) -/

theorem unfolded_leaves_count : ∀ n,
    leafCount (unfoldedTree n) = 2 ^ n ∧
    (unfoldedLeafNodes n).length = 2 ^ n ∧
    treeNodeCount (unfoldedTree n) = 2 ^ (n + 1) - 1 := by
  intro n
  refine ⟨leafCount_unfoldFrom n startNode, ?_,
    treeNodeCount_unfoldFrom n startNode⟩
  exact leafNodes_unfoldFrom_length n startNode

theorem web_counts : ∀ n,
    (webNodes n).length = 2 * n + 2 ∧ (webEdges n).length = 4 * n := by
  intro n
  exact ⟨webNodes_length n, webEdges_length n⟩

theorem diamondBlowupReceipt : ∀ n,
    (webNodes n).length = 2 * n + 2 ∧
    (webEdges n).length = 4 * n ∧
    leafCount (unfoldedTree n) = 2 ^ n ∧
    (unfoldedLeafNodes n).length = 2 ^ n ∧
    treeNodeCount (unfoldedTree n) = 2 ^ (n + 1) - 1 ∧
    webBits n = (2 * n + 2) * (n + 1) + (4 * n) * (2 * (n + 1)) ∧
    (∀ x ∈ unfoldedLeafNodes n, x ∈ layerNodes n) := by
  intro n
  obtain ⟨h1, h2, h3⟩ := unfolded_leaves_count n
  exact ⟨webNodes_length n, webEdges_length n, h1, h2, h3,
    webBits_formula n,
    fun x hx => unfolded_leaf_mem_topLayer n x hx⟩

/-! ### 7. Non-vacuity spot checks (computed, not chosen) -/

theorem example_n0 : (webNodes 0).length = 2 ∧
    leafCount (unfoldedTree 0) = 1 ∧ treeNodeCount (unfoldedTree 0) = 1 := by
  exact ⟨webNodes_length 0, leafCount_unfoldFrom 0 startNode,
    treeNodeCount_unfoldFrom 0 startNode⟩

theorem example_n2 : (webNodes 2).length = 6 ∧ (webEdges 2).length = 8 ∧
    leafCount (unfoldedTree 2) = 4 ∧
    treeNodeCount (unfoldedTree 2) = 7 := by
  exact ⟨webNodes_length 2, webEdges_length 2,
    leafCount_unfoldFrom 2 startNode,
    treeNodeCount_unfoldFrom 2 startNode⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target) -/

#print axioms layerNodes_length
#print axioms layerNodes_mem_iff
#print axioms succChildren_length
#print axioms succChildren_mem_iff
#print axioms webNodes_mem_iff
#print axioms webNodes_succ
#print axioms webNodes_length
#print axioms startNode_mem_web
#print axioms topLayer_mem_web
#print axioms webChildren_of_lt
#print axioms webChildren_of_not_lt
#print axioms webChildren_length_le
#print axioms adj_of_mem_succChildren
#print axioms adj_iff
#print axioms unfold_child_adj
#print axioms interfaceEdges_length
#print axioms interfaceEdges_mem_iff
#print axioms webEdges_succ
#print axioms webEdges_length
#print axioms webEdges_mem_iff
#print axioms webEdges_in_web
#print axioms webBits_formula
#print axioms leafCount_unfoldFrom
#print axioms treeNodeCount_unfoldFrom
#print axioms leafNodes_length
#print axioms leafNodes_unfoldFrom_length
#print axioms leafNodes_unfoldFrom_layer
#print axioms unfolded_leaf_layer
#print axioms unfolded_leaf_mem_web
#print axioms unfolded_leaf_mem_topLayer
#print axioms unfolded_leaves_count
#print axioms web_counts
#print axioms diamondBlowupReceipt
#print axioms example_n0
#print axioms example_n2

#check @diamondBlowupReceipt

end DiamondBlowupToy
