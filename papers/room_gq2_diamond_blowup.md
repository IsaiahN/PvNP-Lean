# ROOM GQ-2 — diamond unfolding blowup (tree-reading blowup at toy-schema grade): TOY build → UNFOLDING-BLOWUP-PROVED-TOY-SCHEMA

**Said first:** a TOY-SCHEMA counting mechanism is not a hardness result. On the named layered diamond web (width 2 per layer, all-to-all between consecutive layers, layers `0..n`), the web has exactly `2*n + 2` nodes and `4*n` edges, while its tree unfolding from the distinguished start node `(0, false)` has exactly `2^n` leaf occurrences and `2^(n+1) - 1` tree nodes — for every `n`, proved by induction in Lean. Unfolding blowup != NP-hardness (an NP certificate is ONE root-to-leaf path, poly-checked — Fig 14 :82-85). A materialized tree is not an NP certificate. Nothing here is a circuit/formula lower bound, a P-vs-NP separation, or a claim about the classes P or NP. The kernel is the arbiter.

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no circuit/formula lower bound attempted or banked (ROUTE CEILING — explicit-model counting only); no collapse proof; the two grades (TOY-SCHEMA kernel / DOCUMENT-GRADE ensemble; reading / kernel) are NEVER merged; every conditional premise stays formally open; NOT FOUND / NOT SEARCHED are never ABSENT (Fig 8 :39); this file writes ONLY its own artifact plus `lean/DiamondBlowupToy.lean` (+ its `.olean`); it appends to no record and commits nothing; scratch under `C:/Users/Admin/Documents/PvNP-thread/gq2/` only.

Registration source note: the verbatim GQ-2 registration in §1 is from `papers/room_registrations.md` (ROOM GQ-2, lines 2370–2380), the registering document. The corridor rules read for this pass are `OWF_WORKING_METHOD.md` Rule 10 scoped (line 145: dependency forcing ≠ supplying; structural exhibition = supplying at its grade), Rule 11 (line 144: room gates are Tether criteria), and the axis principle (line 146: highest is axis-relative; name the axis).

---

## 1. FIVE-LINE HEADER (verbatim from `papers/room_registrations.md`, ROOM GQ-2)

- DECIDES: ONE Lean build on ONE precise claim inside the flat-map model (Fig 14 :61-88 one web, two instruments): there is an explicit family of webs (layered diamond graphs, width 2 per layer, all-to-all between consecutive layers, named in-room before search) whose DAG/path representation has O(n) nodes while its tree unfolding (full binary tree of paths/leaves) has 2^n leaves — representation blowup under the tree reading, for every n. Outcomes named BEFORE search: (a) UNFOLDING-BLOWUP-PROVED-TOY-SCHEMA - kernel-checked forall-n theorem over the named explicit family (node count and leaf/path count exact, axiom profile named, TOY-SCHEMA stamp); (b) UNFOLDING-BLOWUP-REFUTED - counting fails on the named family (checked counterexample); (c) UNFOLDING-BLOWUP-NOT-BUILT - priced obstruction receipts. Gates: G1 distinct (representation-counting closure vs GQ-1 candidate-queue closure and GC-1 discipline separation); G2 outcomes differ (proved family unlocks ensemble/most analysis at document grade / refuted kills the naive blowup claim / not-built prices the formalization); G3 distinct (no banked toy re-run; GC-1 counted discipline verdicts, this counts unfolding size); G4 shadow stated (unfolding blowup != NP-hardness and != circuit lower bound; tree materialization is not the NP certificate, Fig 14 :82-85 verifier poly on one branch). FENCES: route ceiling (explicit-model counting only; NO circuit/formula lower bound for Boolean functions attempted or banked); TOY-SCHEMA never general NP claim; two grades never merged; NOT FOUND never ABSENT; no P/NP claim; main session independently recompiles + hash-verifies before PAID. HONEST CEILING before search: one of three stamps at toy-schema grade. The "most representations" ensemble question is document-grade analysis inside the artifact (named ensemble + expectation/counting argument), never kernel-claimed.
- HOURS: low-medium (Nat-recursion counting; GC-1 precedent form).
- PRIOR CASE: GC-1 1724 toy-schema forall-n form, GB-1 1715 flattening scope, GB-3 1718 discipline counts, GO 1773 transform price collation, Fig 14 :61-88/:154-155.
- ANALOGUE: unfolding a folded fan into every crease: linear cardboard, exponential shadows [actors / currency / anchor = web family / node-vs-leaf counts / tree reading].
- LIMIT: lean/ build discipline; scratch under C:/Users/Admin/Documents/PvNP-thread/ only; no claim.
- Closure searched: diamond unfolding counts alone.
- Atom hoped for: forall-n blowup receipt at toy-schema grade, never a general NP theorem.
- Artifact: `papers/room_gq2_diamond_blowup.md` (+ lean/DiamondBlowupToy.lean).
- Status at registration = REGISTERED / OPEN / UNBANKED.

---

## 2. HONEST CEILING — the three outcome stamps, named BEFORE results

Declared before any theorem is reported, so that whichever branch fires is the expected shape of the landing and none is retro-fitted:

- **(a) UNFOLDING-BLOWUP-PROVED-TOY-SCHEMA** — kernel-checked ∀n theorem over the named explicit family: exact node count and exact leaf/path count, axiom profile named, TOY-SCHEMA stamp on every claim.
- **(b) UNFOLDING-BLOWUP-REFUTED** — counting fails on the named family (checked statement).
- **(c) UNFOLDING-BLOWUP-NOT-BUILT** — priced obstruction, logs; any admitted gap for a claim is (c) honesty for that claim.

**A ≠ B check (Rule 11 / gate G2).** The three outcomes lead to three different next moves (§11: width generalization unlocked / naive claim killed / formalization priced), so the A = B guard does not trigger and the build runs. Distinct closure (gate G1): representation-counting, vs GQ-1's candidate-queue closure and GC-1's discipline-separation closure. Fifth-failure distinctness (gate G3): GC-1 counted discipline verdicts on folded graphs; this room counts unfolding size of a shared-node web — no banked toy re-run. Shadow (gate G4): stated in §4 (blowup != hardness; materialized tree != NP certificate).

**Definitions (binding; the census, named here BEFORE any result).** NODE TYPE `Node := Nat × Bool` — a pair `(layer, side)`. LAYERS `layerNodes k := [(k, false), (k, true)]` — width 2 per layer. WEB NODES `webNodes n := (List.range (n+1)).flatMap layerNodes` — layers `0..n`, both sides; exact count `2*n + 2` (to be proved). SUCCESSORS `succChildren a := [(a.1+1, false), (a.1+1, true)]` — both next-layer nodes, all-to-all (the side of `a` restricts nothing); inside web `n`, `webChildren n a := if a.1 < n then succChildren a else []`. EDGE/ADJACENCY `adj n a b = true` iff `b ∈ webChildren n a` iff `a.1 < n ∧ b.1 = a.1 + 1` (side of `b` unrestricted, to be proved). WEB EDGES `interfaceEdges k` = the 4 pairs `layerNodes k × layerNodes (k+1)`; `webEdges n := (List.range n).flatMap interfaceEdges` — interfaces `0..n-1`, all-to-all; exact count `4*n` (to be proved). UNFOLDING (full binary tree — the kernel-cleanest of the two offered forms; no path-list recursion is used): `UTree` with constructors `leaf (v : Node)` and `branch (l r : UTree)`; `unfoldFrom 0 a = leaf a`; `unfoldFrom (k+1) a = branch (unfoldFrom k (a.1+1, false)) (unfoldFrom k (a.1+1, true))`; `unfoldedTree n := unfoldFrom n startNode` with the distinguished `startNode := (0, false)` declared here, before results. LEAF COUNT `leafCount` counts leaf OCCURRENCES (tree positions, with multiplicity — a shared web node appears once per prefix reaching it); `leafNodes t` lists leaf labels with multiplicity. Exact targets stated here: `leafCount (unfoldedTree n) = 2^n`, `(leafNodes (unfoldedTree n)).length = 2^n`, `treeNodeCount (unfoldedTree n) = 2^(n+1) - 1`, and every leaf label has layer `n` — so the DISTINCT leaf web nodes are only the 2 nodes of `layerNodes n`, while leaf occurrences number `2^n`. PRICE PROTOCOL (stated before results): declared fixed-width encoding, `bitsPerNode n := n + 1` (node ranks `< 2*n+2 ≤ 2^(n+1)`), `bitsPerEdge n := 2*(n+1)`, `webBits n := (webNodes n).length * bitsPerNode n + (webEdges n).length * bitsPerEdge n`; no actions currency is modelled (static objects), so nothing is summed across currencies.

**Rule 10 scoped classification (declared before results).** If branch (a) fires, its stamp is **SUPPLIED-AT-GRADE(TOY-SCHEMA)**: a genuine structural exhibition (explicit family + kernel-checked induction with definitions matched) is supplying at its grade and must not be denied that status for being "forced" — but it is supplied at TOY-SCHEMA grade only, never at general grade. The Fig 14 two-readings dependence motivates the family; it does not supply the counts (dependency-forced necessity ≠ possession). No DEP-FORCED edge is upgraded anywhere in this room.

**Axis principle (declared before results).** Every "blowup" claim below names its axis: the READING axis (web read under the tree instrument vs read as shared nodes) at TOY-SCHEMA quantifier strength (∀n over the toy family). No unqualified "highest"/"hardest" claim is made; on the complexity axis this room says nothing at all.

---

## 3. QUESTION — the residual in effect terms

Does the tree reading of the named diamond web actually blow up, at every `n`, by the exact counts — or does the naive `O(n)`-vs-`2^n` shape fail somewhere? Posed per object, never averaged:

- **Web:** for every n, how many nodes and edges does the named sharing web have?
- **Edges:** is every unfolding branch step a web edge (all-to-all), and are the web edges exactly the consecutive-layer pairs?
- **Unfolding:** for every n, how many leaf occurrences and total tree nodes does the unfolding from `startNode` have?
- **Leaf labels:** which web nodes do the leaves land on — shared labels with multiplicity, or distinct nodes?
- **Price:** what does each representation cost in bits under the declared encoding, per coordinate?

---

## 4. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 14 :61-88** —
  "61 The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes. / 62 ONE WEB, TWO INSTRUMENTS, TWO PROJECTIONS / 63 THE WEB / 64 one discrete node space; one budget; / 65 one canonical check. No order, no / 66 single path through it: a web. / 67 No canonical order. No single path. / 68 The readings project it; none of them / 69 is it. (the mapping is a web, not a tree) / 70 THE PATH - the function-arrangement's projection / 71 a function on the nodes, one successor, / 72 carrying a well-founded ranking. The / 73 budget spends along the ranking. / 74 forced gradient; no branching; the / 75 potential contracts toward the sink. / 76 the discarded branching re-enters / 77 as the un-ranked remainder. / 78 the forced reading / 79 THE TREE - the relation-arrangement's projection / 80 a relation on the nodes, many / 81 successors, acceptance existential / 82 over the branches. The verifier is / 83 canonical; the search is not. / 84 relational branching; existential over / 85 the branches; the verifier smooth, poly. / 86 the branching reading / 87 The difference lives in the reading, not in the nodes: the two projections are the same web, / 88 and the complementarity is the instruments' independence."
- **Fig 14 :154-155** — "154 the class inherits the cost-open status of the only banked structure-acting operator: negation joins nothing, and what a unary / 155 operator costs is open. (Fig 12 :136-137.) A reading-transform is that class's central case: it changes the bond, not the operands."
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."

**Strain tests.**

- **Fig 14 :61-88 governs this room's quantity directly** (one web, path reading vs tree reading) and is not stretched: the web here is one discrete node space read two ways — as shared nodes (the `webNodes` list, each node once) and under the tree instrument (each shared node duplicated once per reaching prefix). The path projection (one successor) is the single root-to-leaf branch; the tree projection (many successors, existential acceptance) is `unfoldFrom`.
- **Blowup != NP-hardness (mandatory strain; gate G4 shadow).** Fig 14 :82-85 ("acceptance existential over the branches. The verifier is canonical; the search is not. … the verifier smooth, poly") governs the opposite quantity from the one counted here: an NP-style acceptance needs ONE branch (one path), checked locally/poly — it never materializes the whole tree. This room counts what materializing EVERY branch costs at toy scale. Exponential materialization of all branches therefore says nothing about the difficulty of finding or checking one branch, and nothing about P vs NP in either direction. The two counts (all leaf occurrences vs one certificate path) are kept as separate rows in §6–§7 and never summed or identified.
- **Materialized tree != NP certificate (mandatory strain; gate G4 shadow).** A certificate at this toy scale would be one root-to-leaf node sequence (length `n+1` labels); the materialized `unfoldedTree n` is the enumeration of all such sequences under sharing-duplication. Enumerating candidates is the budget/filter object (Fig 9 :60), never the witness: the verdicts here are the kernel induction theorems, and the counts price the enumeration. No certificate claim is made for the tree, and no search-hardness claim is made for the path.
- **Fig 14 :154-155 governs the cost class of this transform** (web → its tree reading changes the bond — sharing — not the operands — the node labels): the general cost of a reading-transform stays cost-open (Fig 12 :136-137, via Fig 14). This room measures ONE named transform on ONE named family at TOY-SCHEMA grade; it does not close, bound, or price the general class, and GO's collation (§5) is cited for exactly that open status.
- **Fig 6 :21 governs what unfolding may claim to add:** composing inside the web's closure duplicates occurrences of the same node labels; it adds no atom (no new node label, layer, or side appears in any leaf — §7). The tree is a re-reading of the same web, priced in bits below — never a mint of new atoms, and never flattening in GB-1's sense (§5).
- **Fig 9 :60 governs the filter/witness split:** the node/edge/leaf lists are the budget/filter objects; the kernel theorems (`webNodes_length`, `leafCount_unfoldFrom`, `diamondBlowupReceipt`) are the witnesses. No count alone hands down a verdict.
- **Fig 8 :39 governs every negative:** branches (b)/(c) did not fire, but had they, NOT FOUND would never have been ABSENT; every claim is scoped to the named toy family.
- **Fig 2 :40 governs evidential weight only** (one-pool cap below).

**One pool, not two witnesses.** The web definition, adjacency, edge list, unfolding, leaf/tree counts, and price counts all draw on one pool (the same layer/side labels; the same successor pair). Their agreement is internal structure (Fig 2 :40), one witness, not independent corroboration; external corroboration is only the banked rows in §5, cited not re-run — and those rows share the corridor pool, so they corroborate form and scope, never the counts.

---

## 5. WORLD — banked rows (cited, NOT re-run)

- **GC-1, Run 1724** (`papers/room_gc1_uniform_family.md`, `lean/UniformFamilyToy.lean`, OLEAN `6A2B5D82A7507C8C`, 51 audited theorems, 0 `Classical.choice`, 0 `sorryAx`): one fixed process family, bounds as functions of n, ∀n separation by induction — the toy-schema ∀n discipline and audit style this build follows (imports first, `#print axioms` at file bottom, TOY-SCHEMA stamped in every claim, list/Nat-recursion bases, no Finset/Fintype choice taints). **Cited for form only, not re-proved**: GC-1 counted discipline verdicts (pLike/npLike agreement iff length ≤ b1) on folded history trees; it counted no unfolding of a shared-node web, and this room re-runs none of its theorems.
- **GB-1, Run 1715** (`papers/room_gb1_selection_flattening.md`, `lean/SelectionToy.lean`, OLEAN `03A2AD4108DB66C5`, 22 audited theorems, 0 `Classical.choice`, 0 `sorryAx`): same-web flattening holds exactly on the commuting fragment; folding state into product nodes is RE-MINTING a different web, priced in bits, never counted as flattening. **Cited for what this blowup is NOT**: the present unfolding is neither GB-1 flattening (it changes the representation, duplicating shared nodes per prefix) nor a GB-1 discipline verdict (no commuting/order-sensitive strategies, no verdict predicates here); it is a representation-size count under the tree reading. GB-1's scope (discipline verdicts) is not re-run or extended.
- **GB-3, Run 1718** (`papers/room_gb3_fold_bounds.md`, `lean/FoldBoundsToy.lean`, OLEAN `EFD8D2C6070145BA`, 30 audited theorems, 0 `Classical.choice`, 0 `sorryAx`): on one folded graph, bound-2 reachability vs ≤3-certificate separate at depth-3 targets. Cited as the discipline-count precedent GC-1 uniformized; not re-run here (no disciplines are defined in `DiamondBlowupToy.lean`).
- **GO, Run 1773** (`papers/room_go_reading_transform_prices.md`, collation, no new builds): banked reading-transform prices collated per-coordinate; the reading-transform cost class stays cost-open at general grade (Fig 14 :154-155). This room adds one measured toy-schema row of its own (§7) and does not re-collate, re-price, or close the class.
- **Two currencies, Run 1493** (`lean/TwoCurrencies.lean`): no scalarization faithful to both coordinates; bits/actions per-coordinate, never summed. This room's price grammar is that row applied (bits only here; no actions modelled).
- **Route ceiling:** no circuit/formula lower bound attempted or banked, anywhere in this room (explicit-model counting only).

World corroborates only; a conflict would send us back to the census, never flip a figure verdict. No banked row above is re-screened as reach for GQ-2's counting question.

---

## 6. PER-OBJECT CENSUS (actor / currency / anchor; per object, never averaged)

The family formalization is named first, before any result (binding §2):

| object | actor | currency | anchor | status |
|---|---|---|---|---|
| web nodes `webNodes n` (layers `0..n`, width 2) | the sharing web | bits (declared encoding, §7) | `2*n + 2` nodes | held (TOY-SCHEMA) — `webNodes_length`, `webNodes_mem_iff` |
| web edges `webEdges n` (all-to-all interfaces) | the sharing web | bits | `4*n` edges, exactly consecutive-layer pairs | held (TOY-SCHEMA) — `webEdges_length`, `webEdges_mem_iff`, `adj_iff` |
| one branch step of the unfolding | the tree reading | — | successor pair = web successors at layer `< n` | held (TOY-SCHEMA) — `unfold_child_adj`, `succChildren_length` |
| unfolded tree `unfoldedTree n` | the tree reading | bits (`2^(n+1)-1` occurrences × `n+1`) | full binary tree, depth `n`, from `(0,false)` | held (TOY-SCHEMA) — `treeNodeCount_unfoldFrom` |
| leaf occurrences `leafCount` / `leafNodes` | the tree reading | bits | `2^n` occurrences with multiplicity | held (TOY-SCHEMA) — `leafCount_unfoldFrom`, `leafNodes_unfoldFrom_length` |
| leaf labels (distinct web nodes) | the sharing web | — | ⊆ top layer `layerNodes n` (2 labels) | held (TOY-SCHEMA) — `unfolded_leaf_layer`, `unfolded_leaf_mem_topLayer` |
| one root-to-leaf path (the certificate-shaped row) | either reading | bits (document row, §7) | `n+1` node labels, one branch | fenced — never identified with the tree (§4 strains) |
| ensemble `E_{n,p}` (§8) | the measurer | probability (document only) | expected paths `(2p)^n` | DOCUMENT-GRADE — never kernel-claimed, never merged |

Partition: web nodes, web edges, tree nodes, leaf occurrences, distinct leaf labels, and the one-path row are separate rows; no averaging into "the representation (mostly) blows up," and no identification of leaf occurrences with distinct leaf nodes.

---

## 7. BUILD + PER-CASE DISPOSITION + PRICE TABLE (unsummed)

**Price protocol:** as declared in §2 before results (bitsPerNode `n+1`, bitsPerEdge `2*(n+1)`; no actions modelled).

**Build:** `lean/DiamondBlowupToy.lean` (single file, exact imports: `import Mathlib.Tactic` only — corridor-only, no other imports, no justification needed; `#print axioms` audit at file bottom, TOY-SCHEMA stamped in header prose and in every claim below). Compiled by this pass in `PvNP-Lean/lean`:

- `lake env lean -o DiamondBlowupToy.olean DiamondBlowupToy.lean` → **EXITCODE 0**; a second compile within this pass reproduced the identical hash. The main session still independently recompiles + hash-verifies before any PAID stamp (per registration fences).
- **OLEAN size 573,368 bytes; SHA256-16 `7FC93C415C287DC3`** (full SHA256 `7FC93C415C287DC3894BB3BD9F7538E33602EBD3686959D44CD25C67FDDC02AF`).
- **Axiom audit (35 audited theorems, all at file bottom):** 12 × `[propext]` only (`layerNodes_length`, `layerNodes_mem_iff`, `succChildren_length`, `succChildren_mem_iff`, `webNodes_succ`, `webChildren_of_lt`, `webChildren_of_not_lt`, `webChildren_length_le`, `webEdges_succ`, `leafCount_unfoldFrom`, `leafNodes_length`, `leafNodes_unfoldFrom_length`), 23 × `[propext, Quot.sound]` (`webNodes_mem_iff`, `webNodes_length`, `startNode_mem_web`, `topLayer_mem_web`, `adj_of_mem_succChildren`, `adj_iff`, `unfold_child_adj`, `interfaceEdges_length`, `interfaceEdges_mem_iff`, `webEdges_length`, `webEdges_mem_iff`, `webEdges_in_web`, `webBits_formula`, `treeNodeCount_unfoldFrom`, `leafNodes_unfoldFrom_layer`, `unfolded_leaf_layer`, `unfolded_leaf_mem_web`, `unfolded_leaf_mem_topLayer`, `unfolded_leaves_count`, `web_counts`, `diamondBlowupReceipt`, `example_n0`, `example_n2`); **0 `Classical.choice`, 0 `sorryAx`** — the corridor-clean grade (list/Nat-recursion/tree-induction bases; no Finset/Fintype/`decide`-over-types carriers anywhere in the file). Build-process note: first compile failed on two local errors (a substituted identifier in `adj_iff`, unreduced pair projections fed to `omega` in `webEdges_in_web`); both were repaired in place and the recompiled audit above is the landed one — the failed draft is scratch history, not reach and not a (c) receipt, since no claim depended on it.

**Dispositions (every claim TOY-SCHEMA).**

- **Web nodes — O(n) with exact form: HELD.** `webNodes_length : ∀ n, (webNodes n).length = 2*n + 2` (TOY-SCHEMA; induction via `webNodes_succ` + `layerNodes_length`); `webNodes_mem_iff : x ∈ webNodes n ↔ x.1 ≤ n` (TOY-SCHEMA). The `O(n)` reading is a document gloss on this exact equality — Lean proves the equality, not a Big-O statement.
- **Web edges — all-to-all, exactly consecutive layers: HELD.** `webEdges_length : ∀ n, (webEdges n).length = 4*n` (TOY-SCHEMA; `interfaceEdges_length` = 4 per interface); `webEdges_mem_iff : (a,b) ∈ webEdges n ↔ a.1 < n ∧ b.1 = a.1 + 1` (TOY-SCHEMA); `adj_iff` (TOY-SCHEMA); `webEdges_in_web` (TOY-SCHEMA).
- **Unfolding steps are web edges: HELD.** `unfold_child_adj : ∀ n a, a.1 < n → adj n a (a.1+1, false) ∧ adj n a (a.1+1, true)` (TOY-SCHEMA) — each tree branch step from a layer-`< n` node chooses exactly the two web successors, no restriction by side (all-to-all).
- **Leaf occurrences — `2^n`: HELD.** `leafCount_unfoldFrom : ∀ k a, leafCount (unfoldFrom k a) = 2^k` (TOY-SCHEMA; induction on k generalizing the start node a); `leafNodes_unfoldFrom_length` (TOY-SCHEMA); specialized at `startNode`: `unfolded_leaves_count` (TOY-SCHEMA).
- **Tree total nodes — `2^(n+1) - 1`: HELD.** `treeNodeCount_unfoldFrom` (TOY-SCHEMA).
- **Leaf labels — only the 2 top-layer web nodes, with multiplicity: HELD.** `leafNodes_unfoldFrom_layer : x.1 = a.1 + k` (TOY-SCHEMA); `unfolded_leaf_layer`, `unfolded_leaf_mem_topLayer : x ∈ unfoldedLeafNodes n → x ∈ layerNodes n` (TOY-SCHEMA). So the `2^n` leaves are occurrences over 2 distinct labels — the sharing the tree reading discards (Fig 14 :61, :87) is exactly this duplication, counted, not asserted.
- **Capstone: HELD.** `diamondBlowupReceipt : ∀ n, (webNodes n).length = 2*n+2 ∧ (webEdges n).length = 4*n ∧ leafCount (unfoldedTree n) = 2^n ∧ (unfoldedLeafNodes n).length = 2^n ∧ treeNodeCount (unfoldedTree n) = 2^(n+1)-1 ∧ webBits n = (2*n+2)*(n+1) + (4*n)*(2*(n+1)) ∧ ∀ x ∈ unfoldedLeafNodes n, x ∈ layerNodes n` (TOY-SCHEMA).
- **Non-vacuity: HELD.** `example_n0` (2 web nodes, 1 leaf, 1 tree node) and `example_n2` (6 web nodes, 8 edges, 4 leaves, 7 tree nodes) (TOY-SCHEMA) — computed from the same theorems, not chosen.

**Price table (per-coordinate; bits only — no actions currency is modelled, so nothing is summed across currencies; Run 1493 grammar).**

| object at n | bits (declared encoding) | actions |
|---|---|---|
| web (`2*n+2` nodes, `4*n` edges) | `(2*n+2)*(n+1) + (4*n)*(2*(n+1)) = (n+1)*(10*n+2)` — kernel formula `webBits_formula`, simplification is document arithmetic | — (static object; no timed run modelled) |
| unfolded tree (`2^(n+1)-1` tree nodes) | `(2^(n+1)-1)*(n+1)` — DOCUMENT arithmetic: kernel tree count × declared `bitsPerNode` | — |
| leaf occurrence list (`2^n` labels) | `2^n * (n+1)` — DOCUMENT arithmetic, same derivation | — |
| one root-to-leaf path (`n+1` labels) | `(n+1)*(n+1)` — DOCUMENT-GRADE fence row only (Fig 14 :82-85: the verifier checks ONE branch; this row is not a kernel theorem and not an NP claim) | — |

At n = 0: web 2 bits, tree 1 bit, leaves 1. At n = 2: web 66 bits, tree 21 bits, leaves 12 bits (document arithmetic on the kernel counts).

**VERDICT: (a) UNFOLDING-BLOWUP-PROVED-TOY-SCHEMA — stamp SUPPLIED-AT-GRADE(TOY-SCHEMA) per Rule 10 scoped (§2).** The exact forms `2*n+2` (web nodes) against `2^n` (leaf occurrences) and `2^(n+1)-1` (tree nodes) separate as functions of n for every n, with the duplication localized exactly to leaf/trunk occurrences over shared labels. Branches (b) and (c) did not fire: the counting did not fail at any n (not b, by `diamondBlowupReceipt`); the build landed EXIT 0 with clean audit (not c). NOT FOUND is never ABSENT (Fig 8 :39): every claim is scoped to the named toy family, TOY-SCHEMA grade; ∀n over toy predicates is NOT a general-grade receipt, NOT slot (ii) evidence, NOT an NP-hardness or circuit/formula lower bound, and NOT a P/NP claim. The distinguished start `(0, false)` is by declaration (§2); the symmetric start gives the same ∀n shape by the same proof (all-starts path count `2^(n+1)` is a document note only, not kernel-claimed).

---

## 8. ENSEMBLE — DOCUMENT-GRADE (never kernel-claimed, never merged with §7)

**Stamp: DOCUMENT-GRADE analysis.** Nothing in this section is in `DiamondBlowupToy.lean`, and no theorem in §7 is about any ensemble. The two grades are kept apart exactly as in the price table's document rows.

**The one explicit ensemble `E_{n,p}`.** Fix the node skeleton of §2 (layers `0..n`, width 2, `2*n+2` nodes always present). The 4 possible edges of each interface `k = 0..n-1` are present independently with probability `p ∈ (0,1)` (independent Bernoulli edges; `p` a fixed rational in the open interval). Support: all `2^(4*n)` edge subsets, each with positive probability. For a drawn web `W`, let `N(W)` = number of complete directed paths from `startNode (0,false)` to layer `n` (equivalently, leaf occurrences of `W`'s tree unfolding from `startNode`). The endpoint `p = 1` is the degenerate singleton ensemble {all-to-all web} — exactly the kernel family of §7, at DOCUMENT grade here.

**Exact expectation by linearity (document computation).** A choice sequence `s ∈ {false,true}^n` names one candidate path (side at each layer `1..n`); its `n` edges lie in distinct interfaces, so `Pr[s present] = p^n`. Summing the `2^n` indicators by linearity of expectation:
`E[N] = 2^n * p^n = (2p)^n` — exact, for every n and every p. (Same linearity per depth prefix gives expected unfolded-tree nodes `Σ_{d=0}^{n} (2p)^d`, document only.)

**What "most" can mean here — three readings, kept apart:**

1. **Every-member (universal over the support).** True only at `p = 1`, where the ensemble is a singleton and `N = 2^n` for the sole member (§7, kernel grade there; document grade here). For any `p < 1` the empty edge set is in the support (probability `(1-p)^(4n) > 0`) with `N = 0` — so no `p < 1` ensemble has every-member blowup.
2. **Expectation.** `E[N] = (2p)^n` exactly: exponential iff `p > 1/2`, `= 1` at `p = 1/2`, decaying iff `p < 1/2`. An expectation is not a typical member: at `p > 1/2` this room does NOT claim that most members blow up — that needs a second-moment/concentration computation, named here as OWED (document grade), not performed and not kernel-claimed.
3. **Typical / high-probability ("most" as probability → 1).** At `p < 1/2`, Markov's inequality on the document computation gives `Pr[N ≥ 1] ≤ E[N] = (2p)^n → 0`: most members (with probability → 1) have `N = 0` — the opposite of blowup. At `p = 1/2` (uniform over the `2^(4n)` subsets), exactly one member is all-to-all: the maximal-blowup members are a fraction `2^(-4n)` of the support — "most" is maximally false there. At `p > 1/2` the typical-member reading is the owed concentration cell above.

So "most representations blow up" is precise only ensemble-relatively: it is true every-member at the degenerate endpoint `p = 1`, false typically for `p < 1/2`, and undecided-in-this-room (expectation high, typicality owed) for `p > 1/2`. No reading of "most" here transfers to §7's ∀n toy-schema theorem, and §7's theorem asserts nothing about any `p < 1` member.

**Fences (repeated for this section).** Unfolding blowup != NP-hardness: `N(W)` counts materialized branches; an NP certificate is one path, poly-checked (Fig 14 :82-85) — high `E[N]` would not make finding/checking one path hard. != circuit/formula lower bound: this is explicit-model counting on a named skeleton (route ceiling). != P-vs-NP separation: no class claim at any p.

---

## 9. SIX-QUESTION AUDIT

1. **Start:** the question "does the tree reading of the named diamond web blow up exactly, for every n?" → now exact ∀n forms (`2*n+2` / `4*n` / `2^n` / `2^(n+1)-1`) with duplication localized to occurrences over 2 distinct leaf labels; residual moved from the counting claim to the ensemble-typicality cell (§8, `p > 1/2` concentration OWED, document grade).
2. **Traction:** six figure lines quoted verbatim before verdicts (§4); GB-1/GC-1/GB-3/GO rows cited (§5); one file built and compiled EXIT 0 twice, hash-identical; two first-draft local errors isolated and repaired in place (§7 build note).
3. **Open:** typical-member blowup at `p > 1/2` (second-moment/concentration, document grade, §8); width-`w` generalization (next piece, branch a, §11); anything at general grade (not searched, never ABSENT).
4. **Aggregate (unbundled):** web nodes `2*n+2` ∀n; web edges `4*n` ∀n; unfolding steps = web successors ∀n; leaf occurrences `2^n` ∀n; tree nodes `2^(n+1)-1` ∀n; leaf labels ⊆ 2 top-layer nodes ∀n; web bits exact formula ∀n; ensemble expectation `(2p)^n` (document); no averaging into "blows up (mostly)."
5. **Statuses:** MUST-REMAIN-TRUE — Fig 14 :61-88 one-web/two-projections split, Fig 14 :82-85 verifier-poly-on-one-branch fence, Fig 14 :154-155 cost-open class, Fig 9 :60 filter≠witness, Fig 8 :39, Fig 2 :40 one-pool cap, Fig 6 :21 no-atom-from-composition, GB-1 flattening≠re-mint scope (cited), Run 1493 unsummed grammar, Rule 10 scoped stamp discipline, two-grade fence; POSSIBLY TRUE — `p > 1/2` typical-member blowup (concentration owed); EXCLUDED — (b)/(c) stamps for this build, any NP-hardness/circuit/P-vs-NP scope transfer, any general reading-transform price, any claim for `p < 1` members at kernel grade.
6. **Rooms:** none new opened by this pass; NEXT PIECE per branch below is the only pull (GQ-1 watch untouched here).

---

## 10. FIVE-NAMED-FAILURES CHECK

1. **renamed closure** — refused: representation-size counting (this room) is distinguished from GC-1's discipline-verdict counting and GQ-1's candidate queue by closure and by theorem shape (§2 gates G1/G3); the unfolding (duplication per prefix) is distinguished from GB-1 flattening (same-web verdict preservation) and from Run 1495 replay by definition (§4–§5) — neither is the other renamed.
2. **anchor read too narrowly** — refused: the anchor is the exact count pair (web nodes vs leaf occurrences) on the SAME named web, read at full width (every n, both counts, plus edges/tree/distinct-labels rows); the one-path row is named separately (§6) rather than silently accepted as the tree or silently excluded.
3. **inert vocabulary** — refused: "web", "unfolding", "leaf occurrence", "all-to-all", "distinguished start" are each demanded as decidable definitions (`webNodes`, `unfoldFrom`, `leafCount`, `succChildren`, `startNode`) and proved or computed by named theorems, never used decoratively; "most" is refused as vocabulary until §8 gives it three priced readings.
4. **descriptive pricing** — refused: bits are exact functions of n under a declared encoding (`webBits_formula`; document rows labelled as arithmetic, §7); no actions currency is invented to complete a pair, and nothing is summed across currencies (Run 1493); no bare `O(n)`/`2^n` appears without its exact form alongside.
5. **repetition as traction** — refused: this is one build pass on one counting boundary; GB-1/GC-1/GB-3/GO are cited once each with scope (§5), none re-run as reach; the two first-draft errors (§7) were repaired, not banked as results.

---

## 11. NEXT PIECE (per outcome branch)

- **Branch (a) — TAKEN: UNFOLDING-BLOWUP-PROVED-TOY-SCHEMA.** Next single piece: the fixed-width generalization — parameterize the layer width by a FIXED `w ≥ 2` declared before the build (layers `0..n`, `w` sides per layer from `List.range w`, all-to-all interfaces), and prove, as one ∀n theorem family over the same web/unfolding definitions generalized by that fixed `w`, nodes `= w*(n+1)`, edges `= w*w*n`, leaves from a fixed start `= w^n`. That converts this room's width-2 shape into the general width boundary at toy grade — still TOY-SCHEMA, still filling no slot, still no P/NP scope. (The `p > 1/2` concentration cell of §8 stays OWED at document grade; it is not this piece.)
- **Branch (b) — not taken.** Had counting failed on the named family, the next piece would have been the landed negative with its reverser (the checked counterexample n and count, and what definition change would have to occur to restore a blowup). Closed by `diamondBlowupReceipt`; reopening requires a differently declared family named before any new search — not a reinterpretation of this toy.
- **Branch (c) — not taken.** Had the build stalled, the next piece would have been priced obstruction receipts (kernel-checked failures at named steps, DZ precedent). The build landed EXIT 0 with clean audit; the fallback was held ready and unused (the two first-draft errors were local and repaired, §7, not banked as obstructions).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. UNFOLDING BLOWUP != NP-HARDNESS. MATERIALIZED TREE != NP CERTIFICATE. NO CIRCUIT/FORMULA LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM. TWO GRADES NEVER MERGED. TOY-SCHEMA FILLS NO SLOT. NOT FOUND IS NEVER ABSENT. THE KERNEL IS THE ARBITER.
