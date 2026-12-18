import Mathlib.Tactic

/-!
# FoldBoundsToy — ROOM GB-3 FOLDING CREATES THE OBJECT, BOUNDS CREATE THE FAMILIES (TOY)

ONE QUESTION: on ONE folded static graph (state folded into nodes, priced in
bits), do the two imposed disciplines — length-bounded path reachability
(P-like, label only) and existential-branch + cheap-check acceptance
(NP-like, label only) — separate at an explicit finite witness?

GRADE: TOY / finite. This file certifies the SHAPE of the mechanism at finite
scale. It fills NO slot, crosses NO grade, and claims NOTHING about the
complexity classes P or NP. The toy labels P-like / NP-like name two
disciplines imposed on the folded graph ONLY. Two grades never merged.
The kernel is the arbiter.

## DEFINITIONS (binding, fixed before the build)

- FOLDING = the product construction `W × S`, here `Node := Fin 4 × Fin 8`:
  the first coordinate is the web stage/depth (the number of answers folded
  in, 0..3), the second is the strategy state code (the history bits,
  3 bits). Folding is RE-MINTING a different web, priced in bits under the
  declared encoding below, NEVER counted as flattening.
- FLATTENING (GB-1 sense, CITED not re-proved): a static representation of
  the SAME web preserving the verdict. Room GB-1 (Run 1715, outcome (a)
  FLATTENING-SCOPE-COMMUTING(TOY)) proved that the order-sensitive timed
  run does not flatten same-web. That impossibility is cited here for the
  order-sensitive part; it is NOT re-proved in this file.
- FAMILY = a bound + a quantifier discipline imposed on the ONE folded
  graph:
  - P-like discipline (label only): length-bounded path reachability,
    `pLike t := reachLE 2 t`, where the bound 2 is the GB-1 timed adaptive
    query count (every GB-1 timed history has length 2).
  - NP-like discipline (label only): existential-branch + cheap-check
    acceptance, `npLike t := ∃ p ∈ pathsUpTo 3, cheapCheck p t`, where the
    certificate is a branch path of at most 3 steps and `cheapCheck`
    verifies, locally and cheaply, start = start node, every consecutive
    pair adjacent in the folded graph, endpoint = t, and length ≤ 4 nodes.
- The folded graph is the answer-branch tree of history prefixes of length
  ≤ 3: depth 0: `[]`; depth 1: `[b]`; depth 2: `[b₁,b₂]` (the GB-1 timed
  histories); depth 3: `[b₁,b₂,b₃]` (one declared existential continuation
  branch appended to a timed history). Valid nodes are exactly the 15
  prefixes; `valid n` is `code < 2^depth`. Edges append one answer bit.

## PRICE PROTOCOL (declared before any number)

- BITS = description length of the folded graph under the declared
  encoding: 2 bits for the depth coordinate (`Fin 4`) + 3 bits for the
  state code (`Fin 8`) = 5 bits per node; 10 bits per directed edge (an
  ordered pair of node codes); `graphBits := 15 * 5 + 14 * 10 = 215` with
  the exact counts proved in-file (`validNodes_count`, `edge_count`).
  Exact bound named: 15 valid nodes / 32 product codes, 14 edges — no
  unqualified exponential anywhere.
- ACTIONS = the timed adaptive query count (2 per GB-1 timed history).
  Certificate branch steps (≤ 3) are NOT timed queries and are reported
  separately, never summed with actions (Run 1493 grammar).
- Run 1495 envelope bound (`|envelope| ≤ path count × per-path bound`) is
  checked on the toy counts (`envelope_bound_1495shape`).

## STRAIN TEST (stated before any verdict)

The toy P-like / NP-like names are labels for the two disciplines ONLY,
not the complexity classes P / NP; no scope is transferred to P vs NP.
The bound 2 is anchored to the GB-1 timed action count, not derived as
optimal; the separation is therefore a shape statement about bound +
quantifier discipline on one folded object, localized by census to
depth-3 targets — never a hardness claim.

WHAT IS PROVED (exactly what the file contains): the folded graph as
decidable data over `Fin 4 × Fin 8` (15 valid nodes, 14 edges); every
GB-1 timed history (all 8 oracles of the enumerated class) maps into a
folded path of length 2 steps ending at its history node (fold
correctness, by `decide` over the enumerated class); both discipline
verdict functions on the SAME folded graph; the explicit witness
(depth-3 node `(3,3)`, history `[false,true,true]`) with `pLike = false`
and `npLike = true` computed by `decide`; the exact census over all 15
valid targets — the disciplines agree exactly at depth ≤ 2 (7 targets)
and disagree exactly at depth 3 (8 targets) — so coincidence on the whole
finite class (outcome (b)) is refuted on this enumerated class by the
same computation; the price counts and the 1495-shape bound arithmetic.

NAMED GAPS (never claimed): (a) the depth-3 continuation is a declared
existential branch of the folded graph, not a GB-1 timed run (GB-1 timed
runs stop at depth 2); (b) the enumerated class is 15 valid targets and
8 oracles — finite only, never ABSENT in general (Fig 8 :39); (c) nothing
asymptotic, nothing about real reductions or machines, no P/NP claim,
route ceiling intact.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

namespace FoldBoundsToy

/-! ### 0. The folded graph: product construction `W × S = Fin 4 × Fin 8` -/

/-- A folded node: (stage/depth in `Fin 4`, state code in `Fin 8`). The
    product `W × S` with the history state folded into the node. -/
abbrev Node := Fin 4 × Fin 8

/-- `Fin 4` from a Nat, modulo 4 (total; correct on the values used). -/
def mkDepth (d : Nat) : Fin 4 := ⟨d % 4, by omega⟩

/-- `Fin 8` from a Nat, modulo 8 (total; correct on the values used). -/
def mkCode (c : Nat) : Fin 8 := ⟨c % 8, by omega⟩

/-- The start node: empty history `[]` (depth 0, code 0). -/
def startNode : Node := (0, 0)

/-- A product code is a VALID folded node iff `code < 2^depth`: exactly the
    history prefixes (1 + 2 + 4 + 8 = 15 of them). -/
def valid (n : Node) : Bool := n.2.val < 2 ^ n.1.val

/-- The depth (number of folded answers) of a node. -/
def depth (n : Node) : Nat := n.1.val

/-- Bool answer as a bit value. -/
def bitVal (b : Bool) : Nat := if b then 1 else 0

/-- Children in the folded graph: append one answer bit (`false`, then
    `true`), when the node is valid and depth < 3. Decidable data. -/
def children (n : Node) : List Node :=
  if valid n = true ∧ n.1.val < 3 then
    [(mkDepth (n.1.val + 1), mkCode (2 * n.2.val)),
     (mkDepth (n.1.val + 1), mkCode (2 * n.2.val + 1))]
  else
    []

/-- Adjacency in the folded graph, as a Bool over `Fin 4 × Fin 8`
    (list-based, via decidable node equality). -/
def adj (a b : Node) : Bool := (children a).any (fun c => decide (c = b))

/-- All 32 product codes. -/
def allNodes : List Node :=
  (List.finRange 4).flatMap (fun d => (List.finRange 8).map (fun c => (d, c)))

/-- The 15 valid folded nodes (history prefixes of length ≤ 3). -/
def validNodes : List Node := allNodes.filter valid

/-- Number of directed edges of the folded graph. -/
def edgeCount : Nat := (validNodes.map (fun n => (children n).length)).sum

/-- BITS under the declared encoding: 5 bits per node (2 depth + 3 code),
    10 bits per directed edge (ordered pair of node codes). -/
def bitsPerNode : Nat := 5

def bitsPerEdge : Nat := 10

/-- BITS of the whole folded graph: `15 * 5 + 14 * 10`. -/
def graphBits : Nat := validNodes.length * bitsPerNode + edgeCount * bitsPerEdge

/-- Every product code occurs in `allNodes`. -/
theorem mem_allNodes : ∀ n : Node, n ∈ allNodes := by
  intro n
  simp only [allNodes, List.mem_flatMap, List.mem_map, List.mem_finRange]
  exact ⟨n.1, trivial, n.2, trivial, rfl⟩

/-- A valid node is a member of the enumerated valid-node list. -/
theorem valid_mem : ∀ n : Node, valid n = true → n ∈ validNodes := by
  intro n hn
  simp only [validNodes, List.mem_filter]
  exact ⟨mem_allNodes n, hn⟩

/-! ### 1. Paths in the folded graph (enumerated, list-based) -/

/-- All folded paths of exactly `n` steps from the start node. -/
def pathsOfLen : Nat → List (List Node)
  | 0 => [[startNode]]
  | n + 1 =>
    (pathsOfLen n).flatMap (fun p =>
      match p.getLast? with
      | some last => (children last).map (fun c => p ++ [c])
      | none => [])

/-- All folded paths of at most `B` steps from the start node. -/
def pathsUpTo (B : Nat) : List (List Node) :=
  (List.range (B + 1)).flatMap pathsOfLen

/-- Local adjacency check of a path (consecutive pairs adjacent). -/
def pathAdjOk (p : List Node) : Bool :=
  (p.zip p.tail).all (fun pr => adj pr.1 pr.2)

/-- THE CHEAP CHECK (NP-like discipline): a branch certificate `p` for
    target `t` is accepted iff it starts at the start node, is locally
    adjacent throughout, ends at `t`, and has at most 4 nodes (≤ 3 steps).
    Every clause is a cheap local check on the certificate. -/
def cheapCheck (p : List Node) (t : Node) : Bool :=
  pathAdjOk p && decide (p.head? = some startNode) &&
    decide (p.getLast? = some t) && decide (p.length ≤ 4)

/-- P-like discipline verdict (LABEL ONLY): length-bounded path
    reachability with bound 2 — the GB-1 timed adaptive query count. -/
def pLike (t : Node) : Bool :=
  (pathsUpTo 2).any (fun p => decide (p.getLast? = some t))

/-- NP-like discipline verdict (LABEL ONLY): existential branch (some
    path of ≤ 3 steps) plus cheap-check acceptance, on the SAME graph. -/
def npLike (t : Node) : Bool :=
  (pathsUpTo 3).any (fun p => cheapCheck p t)

/-- Total path-node incidences over all enumerated paths (the envelope
    numerator for the 1495-shape bound). -/
def pathNodeIncidences : Nat := ((pathsUpTo 3).map List.length).sum

/-! ### 2. The timed histories (GB-1 shape, self-contained; impossibility CITED) -/

/-- The finite oracle class: all 8 oracles `Fin 3 → Bool`, as an explicit list. -/
def oracleList : List (Fin 3 → Bool) :=
  [ ![false, false, false], ![false, false, true],
    ![false, true, false], ![false, true, true],
    ![true, false, false], ![true, false, true],
    ![true, true, false], ![true, true, true] ]

/-- The GB-1 order-sensitive timed history of an oracle (length 2):
    first answer `O 0`, then `O 1` if true else `O 2`. This is the timed
    run shape only; GB-1's same-web non-flattening theorem for it is
    CITED (Run 1715), not re-proved here. -/
def timedHist (O : Fin 3 → Bool) : List Bool :=
  [O 0, if O 0 then O 1 else O 2]

/-- Folded node of a depth-1 history `[a]`. -/
def node1 (a : Bool) : Node := (mkDepth 1, mkCode (bitVal a))

/-- Folded node of a depth-2 history `[a, b]`. -/
def node2 (a b : Bool) : Node :=
  (mkDepth 2, mkCode (2 * bitVal a + bitVal b))

/-- Folded node of a depth-3 history `[a, b, c]`. -/
def node3 (a b c : Bool) : Node :=
  (mkDepth 3, mkCode (4 * bitVal a + 2 * bitVal b + bitVal c))

/-- The folded path of a timed history: start → depth-1 node → depth-2
    node encoding `[O 0, second answer]`. -/
def foldPath (O : Fin 3 → Bool) : List Node :=
  [startNode, node1 (O 0), node2 (O 0) (if O 0 then O 1 else O 2)]

/-! ### 3. Fold correctness: timed histories map into folded paths -/

/-- The enumerated fold-correctness check, as a Bool over the oracle
    list (list-based `decide`, per the SelectionToy discipline). -/
theorem fold_correct_enum :
    oracleList.all (fun O => decide (
      pathAdjOk (foldPath O) = true ∧
      (foldPath O).head? = some startNode ∧
      (foldPath O).getLast? =
        some (node2 (O 0) (if O 0 then O 1 else O 2)) ∧
      (foldPath O).length = 3 ∧
      valid (node2 (O 0) (if O 0 then O 1 else O 2)) = true)) = true := by
  decide

/-- **FOLD CORRECTNESS:** for every oracle in the enumerated class, the
    folded path of its timed history starts at the start node, is locally
    adjacent throughout, ends at the node encoding the timed history, has
    3 nodes (2 steps), and its endpoint is a valid folded node. -/
theorem fold_correct :
    ∀ O ∈ oracleList,
      pathAdjOk (foldPath O) = true ∧
      (foldPath O).head? = some startNode ∧
      (foldPath O).getLast? =
        some (node2 (O 0) (if O 0 then O 1 else O 2)) ∧
      (foldPath O).length = 3 ∧
      node2 (O 0) (if O 0 then O 1 else O 2) ∈ validNodes := by
  intro O hO
  have h := of_decide_eq_true ((List.all_eq_true.mp fold_correct_enum) O hO)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, valid_mem _ h.2.2.2.2⟩

/-- ACTIONS (timed): every GB-1 timed history asks 2 queries
    (enumerated Bool check, then the ∀∈ form). -/
theorem timedHist_length_enum :
    oracleList.all (fun O => decide ((timedHist O).length = 2)) = true := by
  decide

theorem timedHist_length : ∀ O ∈ oracleList, (timedHist O).length = 2 := by
  intro O hO
  exact of_decide_eq_true ((List.all_eq_true.mp timedHist_length_enum) O hO)

/-- Every timed-history endpoint is accepted by BOTH disciplines
    (they agree on the timed fragment, depth ≤ 2). -/
theorem timed_endpoints_agree_enum :
    oracleList.all (fun O => decide (
      pLike (node2 (O 0) (if O 0 then O 1 else O 2)) = true ∧
      npLike (node2 (O 0) (if O 0 then O 1 else O 2)) = true)) = true := by
  decide

theorem timed_endpoints_agree :
    ∀ O ∈ oracleList,
      pLike (node2 (O 0) (if O 0 then O 1 else O 2)) = true ∧
      npLike (node2 (O 0) (if O 0 then O 1 else O 2)) = true := by
  intro O hO
  exact of_decide_eq_true ((List.all_eq_true.mp timed_endpoints_agree_enum) O hO)

/-! ### 4. The separation witness -/

/-- THE WITNESS TARGET: the depth-3 node `(3, 3)`, history
    `[false, true, true]` — one existential continuation branch beyond
    the timed histories. -/
def witnessNode : Node := (3, 3)

/-- The witness branch path: `[] → [false] → [false,true] → [false,true,true]`. -/
def witnessPath : List Node := [(0, 0), (1, 0), (2, 1), (3, 3)]

theorem witness_is_node3 : witnessNode = node3 false true true := by decide

theorem witness_valid : witnessNode ∈ validNodes :=
  valid_mem witnessNode (by decide)

theorem witness_depth : depth witnessNode = 3 := by decide

/-- **WITNESS, P-LIKE VERDICT:** no path of ≤ 2 steps reaches the witness. -/
theorem witness_pLike_false : pLike witnessNode = false := by decide

/-- **WITNESS, NP-LIKE VERDICT:** the exhibited branch passes the cheap
    check, so existential-branch + cheap-check acceptance holds. -/
theorem witness_npLike_true : npLike witnessNode = true := by decide

/-- The exhibited witness path itself passes the cheap check. -/
theorem witness_path_cheap : cheapCheck witnessPath witnessNode = true := by decide

/-- **SEPARATION AT THE WITNESS:** the two disciplines disagree on the
    ONE folded graph at this explicit finite instance. -/
theorem witness_separation : pLike witnessNode ≠ npLike witnessNode := by decide

/-! ### 5. Whole-class census: coincidence checked honestly (outcome (b) test) -/

/-- The enumerated class: all 15 valid targets. -/
def disagreeList : List Node :=
  validNodes.filter (fun t => pLike t != npLike t)

/-- The enumerated census check, as a Bool over the valid-node list. -/
theorem disciplines_agree_enum :
    validNodes.all
      (fun t => decide (pLike t = npLike t ↔ depth t ≤ 2)) = true := by
  decide

/-- **EXACT SEPARATION CENSUS:** on the whole enumerated class the
    disciplines agree IFF the target has depth ≤ 2. Separation is exactly
    the depth-3 targets — no averaging, no hidden case. -/
theorem disciplines_agree_iff_depth_le2 :
    ∀ t ∈ validNodes, (pLike t = npLike t ↔ depth t ≤ 2) := by
  intro t ht
  exact of_decide_eq_true ((List.all_eq_true.mp disciplines_agree_enum) t ht)

/-- NP-like acceptance holds at every valid target (the folded tree
    reaches every prefix within 3 steps and the cheap check passes). -/
theorem npLike_all_valid_enum : validNodes.all npLike = true := by decide

theorem npLike_all_valid : ∀ t ∈ validNodes, npLike t = true := by
  intro t ht
  exact (List.all_eq_true.mp npLike_all_valid_enum) t ht

/-- **SEPARATION EXISTS** on the enumerated class (the named witness). -/
theorem separation_exists :
    ∃ t ∈ validNodes, pLike t ≠ npLike t :=
  ⟨witnessNode, witness_valid, witness_separation⟩

/-- **COINCIDENCE REFUTED on the enumerated class:** the disciplines do
    NOT agree on every valid target, so outcome (b)
    FOLD-BOUND-SEPARATION-REFUTED(TOY) does not fire for this toy class
    (reverser: the depth-3 witnesses, counted below). -/
theorem no_coincidence_all :
    ¬ ∀ t ∈ validNodes, pLike t = npLike t := by
  intro h
  exact witness_separation (h witnessNode witness_valid)

theorem disagreeList_count : disagreeList.length = 8 := by decide

theorem validNodes_count : validNodes.length = 15 := by decide

theorem allNodes_count : allNodes.length = 32 := by decide

theorem oracleList_count : oracleList.length = 8 := by decide

/-! ### 6. Prices (per-coordinate, unsummed) and the 1495 bound arithmetic -/

/-- BITS (declared encoding): 15 nodes × 5 bits + 14 edges × 10 bits
    = 215 bits for the folded graph. Exact counts, no unqualified
    exponential. -/
theorem graph_bits_value :
    validNodes.length = 15 ∧ edgeCount = 14 ∧ graphBits = 215 ∧
    bitsPerNode = 5 ∧ bitsPerEdge = 10 := by decide

/-- Path counts: 7 paths of ≤ 2 steps (the P-like bound), 15 paths of
    ≤ 3 steps (the NP-like certificate bound). -/
theorem path_counts :
    (pathsUpTo 2).length = 7 ∧ (pathsUpTo 3).length = 15 ∧
    (pathsOfLen 3).length = 8 := by decide

/-- The Run 1495 envelope bound in toy counts: total path-node
    incidences (49) ≤ path count (15) × per-path bound (4 nodes). -/
theorem envelope_bound_1495shape :
    pathNodeIncidences = 49 ∧ (pathsUpTo 3).length = 15 ∧
    pathNodeIncidences ≤ (pathsUpTo 3).length * 4 := by decide

/-- Reproduction of the 1495 envelope expectation on the folded counts,
    as a standalone inequality with the exact bound named:
    15 valid nodes ≤ 15 paths × 4-node per-path bound = 60. -/
theorem envelope_nodes_le_1495shape :
    validNodes.length ≤ (pathsUpTo 3).length * 4 := by decide

/-! ### 7. Capstone (TOY grade stamped) -/

theorem foldBoundsToyReceipt :
    (∀ O ∈ oracleList,
      pathAdjOk (foldPath O) = true ∧
      (foldPath O).getLast? =
        some (node2 (O 0) (if O 0 then O 1 else O 2)) ∧
      (foldPath O).length = 3) ∧
    pLike witnessNode = false ∧ npLike witnessNode = true ∧
    pLike witnessNode ≠ npLike witnessNode ∧
    (∀ t ∈ validNodes, (pLike t = npLike t ↔ depth t ≤ 2)) ∧
    validNodes.length = 15 ∧ edgeCount = 14 ∧ graphBits = 215 ∧
    pathNodeIncidences ≤ (pathsUpTo 3).length * 4 :=
  ⟨fun O hO => ⟨(fold_correct O hO).1, (fold_correct O hO).2.2.1,
      (fold_correct O hO).2.2.2.1⟩,
   witness_pLike_false, witness_npLike_true, witness_separation,
   disciplines_agree_iff_depth_le2, validNodes_count,
   (graph_bits_value).2.1, (graph_bits_value).2.2.1,
   (envelope_bound_1495shape).2.2⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; [propext] is the corridor-clean grade) -/

#print axioms mem_allNodes
#print axioms valid_mem
#print axioms fold_correct_enum
#print axioms fold_correct
#print axioms timedHist_length_enum
#print axioms timedHist_length
#print axioms timed_endpoints_agree_enum
#print axioms timed_endpoints_agree
#print axioms witness_is_node3
#print axioms witness_valid
#print axioms witness_depth
#print axioms witness_pLike_false
#print axioms witness_npLike_true
#print axioms witness_path_cheap
#print axioms witness_separation
#print axioms disciplines_agree_enum
#print axioms disciplines_agree_iff_depth_le2
#print axioms npLike_all_valid_enum
#print axioms npLike_all_valid
#print axioms separation_exists
#print axioms no_coincidence_all
#print axioms disagreeList_count
#print axioms validNodes_count
#print axioms allNodes_count
#print axioms oracleList_count
#print axioms graph_bits_value
#print axioms path_counts
#print axioms envelope_bound_1495shape
#print axioms envelope_nodes_le_1495shape
#print axioms foldBoundsToyReceipt

#check @foldBoundsToyReceipt

end FoldBoundsToy
