# ROOM GC-1 — uniform parameterized family (one process family, every n): TOY build → UNIFORM-FAMILY-SEPARATION(TOY-SCHEMA)

**Said first:** a TOY-SCHEMA mechanism is not a general criterion. The landing below is stamped TOY-SCHEMA only: the ∀n theorem ranges over the toy predicates of one declared process family, it is NOT a general-grade receipt and NOT slot (ii), and it crosses no grade. On the folded graph at parameter n (same product construction for every n), the length-bounded discipline (bound `b1(n) = n + 2`, the process family's own timed-run length) and the existential-branch + cheap-check discipline (certificate bound `b2(n) = n + 3`) separate at the named witness family (the all-true history of length `b2(n)`) for every n ≥ N0 = 0 — proved by induction in Lean, not by finite cases. Nothing here is a claim about the classes P or NP, any real reduction, or any machine model. The kernel is the arbiter.

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no circuit lower bound attempted or banked (ROUTE CEILING); no collapse proof; the two grades (TOY-SCHEMA / general; reading / kernel) are NEVER merged; every conditional premise stays formally open; NOT FOUND / NOT SEARCHED are never ABSENT (Fig 8 :39); this file writes ONLY its own artifact plus `lean/UniformFamilyToy.lean` (+ its `.olean`); it appends to no record and commits nothing; scratch under `C:/Users/Admin/Documents/PvNP-thread/` only.

Registration source note: `OWF_WORKING_METHOD.md` was searched for ROOM GC-1 and contains no GC-1 registration entry (it records the GB-1/GB-3 landings at Runs 1715/1718); the verbatim GC-1 registration in §1 is from `papers/room_registrations.md` (ROOM GC-1, lines 1914–1924), the registering document.

---

## 1. FIVE-LINE HEADER (verbatim from `papers/room_registrations.md`, ROOM GC-1)

- DECIDES: WATSON build on ONE question - does a SINGLE fixed process family (parameterized by n, timed adaptive histories defined once for all n) admit, for every n, a folded graph on which the two disciplines separate, with bounds b1(n), b2(n) and price functions named BEFORE search? Outcomes named before search: (a) UNIFORM-FAMILY-SEPARATION(TOY-SCHEMA) - ∀n≥N0 separation theorem over the toy family, bounds/price functions exact, same folded graph per n, checker independent; (b) UNIFORM-FAMILY-REFUTED(TOY-SCHEMA) - disciplines coincide for some/all n in the family by decide/induction; (c) UNIFORM-TOY-NOT-BUILT - finite obstruction receipts. TAUTOLOGY GUARD: process family fixed before bounds chosen; separation must be computed from graph data, not by choosing bound = witness depth per n ad hoc (bounds are named functions of n stated in the artifact header area before results). FENCES: TOY-SCHEMA stamp only - a ∀n theorem over toy predicates is NOT a general-grade receipt and NOT slot (ii); labels P-like/NP-like only; NOT FOUND never ABSENT; no scalarization; no P/NP claim; route ceiling; kernel arbiter; main session independently recompiles + hash-verifies before PAID. HONEST CEILING before search: one of the three stamps above. A = B -> do not run it.
- HOURS: one build pass (parameterized family + room artifact); failures priced.
- PRIOR CASE: GB-3 1718 (two-step separation toy), GB-1 1715, Flattening 1495, Run 1493, route ceiling.
- ANALOGUE: one recipe tested at every batch size instead of one batch [actors / currency / anchor = process family / bits-actions price functions / ∀n separation].
- LIMIT: no P!=NP claim, no circuit bound, no collapse, two grades never merged; TOY-SCHEMA only; lean/ build discipline (imports first, axiom audit bottom, verify by OLEAN); scratch under C:/Users/Admin/Documents/PvNP-thread/ only.
- Registration frame: Artifact = `papers/room_gc1_uniform_family.md` (+ lean/ toy file named in room). Status at registration = REGISTERED / OPEN / UNBANKED.

---

## 2. HONEST CEILING — the three outcome stamps, named BEFORE results

Declared before any theorem is reported, so that whichever branch fires is the expected shape of the landing and none is retro-fitted:

- **(a) UNIFORM-FAMILY-SEPARATION(TOY-SCHEMA)** — one FIXED process family parameterized by n (timed adaptive histories defined once for all n, following the GB-1 order-sensitive shape generalized by depth/oracle-bits); folded graphs per n by the SAME product construction; bounds `b1(n)`, `b2(n)` as named FUNCTIONS OF n stated before results; separation ∀n ≥ N0 (`pLike` false / `npLike` true at the named witness family) proved in Lean by induction.
- **(b) UNIFORM-FAMILY-REFUTED(TOY-SCHEMA)** — the disciplines coincide for all n in the family (proved), a landed negative.
- **(c) UNIFORM-TOY-NOT-BUILT** — finite obstruction receipts (DZ precedent), distinct from NOT FOUND.

**A ≠ B check.** The three outcomes lead to three different next moves (§10: continuation-depth parameterization / landed-negative closure / obstruction-receipts-only), so the A = B guard does not trigger and the build runs. Each branch is checkable against the kernel receipts alone; no branch is renamed semantics for another.

**Definitions (binding).** PROCESS FAMILY (one definition for all n): an oracle is `O : Nat → Bool`; the next-atom rule `nextAtom h` reads the LAST answer of the history so far (no history → atom 0; last `true` → atom `h.length`; last `false` → atom `h.length + 1`). At `[true]` / `[false]` this is atoms 1 / 2 — exactly the GB-1 order-sensitive second query, generalized to every step by the same last-answer rule. The timed run appends `O (nextAtom h)` per step; `timedHist n O` is the run of `timedLen n := n + 2` steps (n = 0 recovers the GB-1 two-query run, `timedHist_zero_form`). FOLDED GRAPH PER n (same product construction for every n; node = history list, stage = its length, state = its bits): histories of length ≤ `depthCap n := b2 n = n + 3`, adjacency appends one answer bit while the parent length < `depthCap n` — RE-MINTING per n, priced in bits (§7), never flattening; GB-1's same-web impossibility for the order-sensitive shape is CITED (Run 1715), not re-proved. BOUNDS (named functions of n, stated here before any result — the tautology guard): `b1 n := timedLen n = n + 2`, anchored to the process family's own timed action count (the GB-1 bound-2 anchor generalized by the family's definition, not chosen from any witness); `b2 n := timedLen n + 1 = n + 3`, the timed length plus the ONE declared existential continuation branch of GB-3, generalized as that same +1 at every n. The witness family is then DEFINED from the graph/process shape — `witnessNode n`, the all-true history of length `b2 n` (the GB-3 continuation shape: all-true length-`b1` prefix plus one further true branch) — and its depth is COMPUTED (`witness_length`), never used to choose a bound. DISCIPLINES on the SAME graph per n (one adjacency/fold definition parameterized by n, two predicates): **P-like** (label only) = `pLike n t`, some enumerated folded path of ≤ `b1 n` steps ends at `t`; **NP-like** (label only) = `npLike n t`, some enumerated folded path of ≤ `b2 n` steps passes `cheapCheck (depthCap n)`, where `cheapCheck` is BOUND-INDEPENDENT (start node, local adjacency throughout, endpoint = t; NO length clause — certificate length is priced separately in steps, never as timed queries). Separation is computed from graph data: every enumerated path's endpoint length equals its step count (`pathsOfLen_spec`), and a path to every valid node exists (`exists_pathTo`) — the verdicts follow from those two computations plus the pre-declared bounds. PRICE PROTOCOL (stated before results, §7): rank encoding, `bitsPerNode n := n + 4`, `bitsPerEdge n := 2 * (n + 4)`; actions `= n + 2` per timed run; both currencies per-coordinate as functions of n, never summed (Run 1493). STRAIN: the P-like/NP-like labels name the two disciplines on these graphs ONLY; the bound functions are anchored to the declared process/branch shape, so the separation shows what those anchored functions do on the same graph at every n — never that the anchors are natural, optimal, or forced, and no scope transfers to P vs NP.

---

## 3. QUESTION — the residual in effect terms

Does the GB-3 separation survive uniformization: one process, one fold construction, bounds as functions of n — separation at every n, or coincidence/refutation somewhere? Posed per n and per node length, never averaged:

- **Process:** for every n and every oracle `O : Nat → Bool`, is the timed history defined by the one rule, and how many timed actions does it take?
- **Fold:** at every n, does every timed endpoint embed as a folded path ending at its history node?
- **Timed fragment:** at the timed endpoints (length `b1(n)`), do the two disciplines agree at every n?
- **Witness family:** at `witnessNode n`, what does each discipline compute — for every n?
- **Whole class per n:** over all valid nodes at parameter n, where exactly do the disciplines agree — agreement iff length ≤ `b1(n)`, or is outcome (b) (coincidence) alive at some n?

---

## 4. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

**Strain tests.** Fig 6 :21 governs the same-web/folded-web boundary and is not stretched: composing inside the timed web cannot add a state atom (GB-1's cited same-web obstruction); the folded graph at each n exists only because folding RE-MINTS a different web, priced in bits — the product construction is named as that re-minting, never counted as flattening, and uniformizing the mint (one construction, all n) adds no atom at any n. Fig 9 :60 governs the filter/witness split: the enumerated path/node lists are the budget/filter object; the kernel induction theorems (path spec, both verdict characterizations, the ∀n separation) are the witnesses — no count alone hands down a verdict, and the price functions report the budget in their own currencies. Fig 8 :39 governs the epistemic status of every negative here: the census is over the toy predicates for all n (a schema statement, §2 fences), never ABSENT in general, and GB-1's cited impossibility keeps GB-1's own scope. Fig 2 :40 governs evidential weight only (see the one-pool cap below).

**CV/premise strain test (explicit, before verdicts; GB-1 precedent).** CV's edges are premise-dependency — a facet's discharge requiring another facet co-present at one stage. Order-sensitivity here is execution-step dependence — the next timed query reading the last answer. **The mapping process-sensitivity → CV/premise edges is ABANDONED**, exactly as in GB-1 (Run 1715): the quantities differ in kind, and identifying them would silently transfer this toy's scope onto CI/CV premise edges. No premise-edge claim is made or needed; CV stays UNLANDED.

**Toy-label strain test (explicit, before verdicts).** "P-like" and "NP-like" are labels for the two disciplines on these graphs ONLY. The quantities here are path-step bounds on binary history trees; the complexity classes are not governed by this census, and no scope is transferred to P vs NP in either direction. The bounds are anchored by declaration (§2) to the process family's timed length and its one continuation branch, so the separation shows what those anchored functions do at every n — it does not show the anchors are natural, optimal, or forced.

**One pool, not two witnesses.** The process definition, both verdict functions, the witness family, the census, and the price counts all draw on one finite pool per n (the same adjacency data; the same history bits). Their agreement on the timed fragment is internal structure (Fig 2 :40), one witness, not independent corroboration at each n; external corroboration is only the banked rows in §5, cited not re-run.

---

## 5. WORLD — banked rows (cited, NOT re-run)

- **GB-3, Run 1718** (`papers/room_gb3_fold_bounds.md`, `lean/FoldBoundsToy.lean`, OLEAN `EFD8D2C6070145BA`, 30 audited theorems, 0 `Classical.choice`, 0 `sorryAx`): on ONE folded graph (15 nodes, 14 edges, 215 bits under its product-coordinate encoding), bound-2 reachability vs ≤3-certificate + cheap-check separate exactly at the depth-3 targets (8 of 15, witness `(3,3)`). **Cited as the n = 0 shape this build uniformizes** (timed depth 2, certificate depth 3 — recovered here at n = 0 with counts 15 nodes / 14 edges / 7+8 split; the bit encoding differs, rank vs product coordinates: 172 vs 215 at n = 0, §7 — a declared-encoding difference, not a discrepancy). GB-3's finite `decide` census is not re-run; its impossibility-adjacent same-web citation is GB-1's, below.
- **GB-1, Run 1715** (`papers/room_gb1_selection_flattening.md`, `lean/SelectionToy.lean`, OLEAN `03A2AD4108DB66C5`, 22 audited theorems, 0 `Classical.choice`, 0 `sorryAx`): commuting toy flattens same-web on all oracles; the order-sensitive toy (`nextS`: atoms 1/2 by first answer) does not flatten same-web. **Cited for the order-sensitive shape and the bound-2 anchor only, not re-proved**: this file replicates the shape self-contained (`nextAtom` at length-1 histories; `timedHist_zero_form` at n = 0) and states no flattening theorem. Outcome (a) FLATTENING-SCOPE-COMMUTING(TOY); CV mapping abandoned there, CV stays UNLANDED, abandoned here again (§4).
- **Flattening, Run 1495** (`lean/Flattening.lean`, 52 audited declarations, 0 `Classical.choice`, 0 `sorryAx`): envelope+replay returns the SAME OUTPUT as the adaptive run for every oracle; envelope arithmetic `|envelope| ≤ path count × per-path bound`. Standing banked theorem about a re-minting-priced operation. Not re-run; only its bound shape is reproduced per n on the toy counts (§7).
- **Two currencies, Run 1493** (`lean/TwoCurrencies.lean`): `cost := Nat × Nat` coordinate-wise, Pareto order not total, NO scalarization faithful to both coordinates, 0 `sorryAx`. This room's price grammar is that row applied: bits and actions as functions of n, per-coordinate, never summed.
- **Route ceiling:** no circuit lower bound attempted or banked, anywhere in this room.

World corroborates only; a conflict would send us back to the census, never flip a figure verdict. No banked row above is re-screened as reach for GC-1's question.

---

## 6. PER-OBJECT CENSUS (actor / currency / anchor; per object, never averaged)

| object | actor | currency | anchor | status |
|---|---|---|---|---|
| process family (`nextAtom`, `runFrom`) | the timed strategy | actions `n + 2` per run | last-answer rule, one definition for all n | held — `timedHist_length`, `timedHist_zero_form`, `nextAtom_sensitive_singleton` |
| folded graph at n | the product construction | bits `(2^(n+4)−1)(n+4) + (2^(n+4)−2)·2(n+4)` | `2^(n+4)−1` nodes / `2^(n+4)−2` edges | held — `validNodes_length`, `edgeCount_formula`, `graphBits_formula` |
| fold of timed endpoints | the folder | actions `n + 2` steps (same timed run, folded) | endpoint = timed history | held — `timed_fold_exists` (∀n, ∀O) |
| `pLike n` (bound `b1(n)`) | the bounded discipline | bound `n + 2` steps | reachability within `b1(n)` | held — `pLike_iff_length_le` |
| `npLike n` + `cheapCheck` | the branch-and-check discipline | certificate ≤ `n + 3` steps (not timed queries) | bound-independent cheap check | held — `npLike_all_valid`, checker extractors |
| witness family `witnessNode n` | the separating family | — | both verdicts computed ∀n | held — `witness_length`, `uniform_separation` |
| class at n (all valid histories) | the census | — | agreement iff length ≤ `b1(n)` | held — `disciplines_agree_iff` |
| price grammar + 1495 bound | the measurer | bits ‖ actions functions of n, unsummed | per-coordinate exact counts | held — §7 table, `pathNodeIncidences_bound_formula` |

Partition: the process, the per-n folded graph, the fold embedding, the two verdicts, the witness family, and the disagreement block (length exactly `b2(n)`) are separate rows; no averaging into "the disciplines (mostly) agree at most n."

---

## 7. BUILD + PER-n DISPOSITION + PRICE FUNCTIONS (unsummed)

**Price protocol (declared in §2, before results).** Rank encoding: node ranks are < `2^(n+4)` (there are `2^(n+4) − 1` nodes), so `bitsPerNode n := n + 4` bits/node (log-sized in the node count); `bitsPerEdge n := 2 * (n + 4)` bits/directed edge (ordered pair of node codes); `graphBits n := (validNodes n).length * bitsPerNode n + edgeCount n * bitsPerEdge n`. No unqualified exponential: every count below is an exact function of n. Actions: timed adaptive query count `n + 2`. Certificate branch steps reported separately, never summed with actions (Run 1493).

**Build:** `lean/UniformFamilyToy.lean` (single file, `import Mathlib.Tactic` first, `#print axioms` audit at file bottom, TOY-SCHEMA stamped in header prose). Compiled by this pass:

- `lake env lean -o UniformFamilyToy.olean UniformFamilyToy.lean` → **EXITCODE 0**; a second compile within this pass reproduced the identical hash. The main session still independently recompiles + hash-verifies before any PAID stamp (per registration fences).
- **OLEAN size 1,102,104 bytes; SHA256-16 `6A2B5D82A7507C8C`** (full SHA256 `6A2B5D82A7507C8CEE19064AC2D5D87608E4E72BC7BDCA4A1E99B5E8E8EF546E`).
- **Axiom audit (51 audited theorems):** 4 axiom-free (`nextAtom_sensitive_singleton`, `nextAtom_true_singleton`, `nextAtom_false_singleton`, `getLast_exists_of_ne_nil`), 11 `[propext]`, 36 `[propext, Quot.sound]`; **0 `Classical.choice`, 0 `sorryAx`** — the corridor-clean grade (list-based formulation, per the Run 1495 Finset lesson). Build-process note: first-draft taints were isolated in scratch (the `positivity` tactic on `0 < 2^n`, and full `simp` on `length [] = k + 1` hypotheses) and removed by term replacements (`pow_pos`, `Nat.succ_ne_zero`, a `simp only` + `decide` zero case); the tainted probes were discarded in scratch, not counted as reach (two `if_pos`/`if_neg` deprecation warnings remain, EXITCODE 0).
- GB-1's order-sensitive same-web impossibility is **cited, not re-proved** (§5): no flattening statement occurs in `UniformFamilyToy.lean`.

**Dispositions.**

- **Process — one rule, every n: HELD.** `timedHist_length : ∀ n O, (timedHist n O).length = n + 2` (via `runFrom_length`, induction on steps); `nextAtom_sensitive_singleton`, `nextAtom_true_singleton = 1`, `nextAtom_false_singleton = 2`; `timedHist_zero_form : timedHist 0 O = [O 0, if O 0 then O 1 else O 2]` (the GB-1 run, recovered at n = 0 by the same definition). The next-atom rule reads the last answer at every step by its definition (`nextAtom`, matching on `getLast?`).
- **Fold — timed endpoints embed at every n: FOLD CORRECT.** `timed_fold_exists : ∀ n O, ∃ p ∈ pathsOfLen (depthCap n) (b1 n), cheapCheck (depthCap n) p (timedHist n O) ∧ p.length = b1 n + 1` (from `exists_pathTo_aux`, induction on history length via the snoc decomposition). The folding is a product re-minting (Fig 6 :21 strain, §4), priced in bits below.
- **Timed fragment — disciplines AGREE at every n.** `timed_agree : ∀ n O, pLike n (timedHist n O) ∧ npLike n (timedHist n O)` — every timed endpoint has length `b1 n`, inside both disciplines.
- **Witness family — disciplines PART at every n.** `witness_length : (witnessNode n).length = b2 n`; `witness_valid`; and the separation theorem **`uniform_separation : ∀ n, pLike n (witnessNode n) = false ∧ npLike n (witnessNode n) = true ∧ pLike n (witnessNode n) ≠ npLike n (witnessNode n)`**, proved by induction-backed characterization: `pLike_iff_length_le` (forward direction uses `pathsOfLen_spec`: an enumerated path's endpoint length equals its step count ≤ `b1 n < b2 n`), `npLike_all_valid` (via `exists_pathTo` and the bound-independent `cheapCheck`). This is ∀n ≥ 0 over the toy predicates by induction — no finite `decide` over n, no per-n bound chosen after the fact (§2 anchors).
- **Whole class per n — separation is EXACTLY length `b2 n`.** `disciplines_agree_iff : ∀ n h ∈ validNodes n, (pLike n h = npLike n h ↔ h.length ≤ b1 n)`. Outcome (b) (coincidence at every n) is thereby refuted at every n by the same computation (reverser: the length-`b2 n` histories, counted below).

**Per-n disposition table (valid histories at parameter n, by length ℓ; counts `2^ℓ` at length ℓ by `validNodesOfLen_length` + `validNodesOfLen_mem_iff`).**

| length ℓ | histories | `pLike n` (bound `n+2`) | `npLike n` (branch + cheap check) | agree? |
|---|---|---|---|---|
| 0..`n+2` (incl. timed endpoints) | `2^(n+3) − 1` | true | true | yes |
| `n+3` (= `b2(n)`, incl. `witnessNode n`) | `2^(n+3)` | false | true | **no — separation block** |
| total | `2^(n+4) − 1` | true ×`2^(n+3)−1`, false ×`2^(n+3)` | true ×`2^(n+4)−1` | agree ×`2^(n+3)−1`, disagree ×`2^(n+3)` |

At n = 0 this reads 7 agree / 8 disagree over 15 nodes — GB-3's census, recovered from the uniform definitions. Kernel-checked per n: the iff above (`disciplines_agree_iff`), `npLike_all_valid`, `uniform_separation`; the per-length split (2^ℓ per level, geometric sums `2^(n+3) − 1` / `2^(n+3)`) is the proved level arithmetic. Reads per object: the bounded discipline accepts exactly the histories of length ≤ the timed length; the branch-and-check discipline accepts every valid history within its certificate bound; the separation block is exactly the one continuation level.

**Price functions (per-coordinate; bits ‖ actions never summed; branch steps separate).**

| object / discipline at n | bits (rank encoding) | actions (timed queries) | bound / certificate steps | 1495 bound check |
|---|---|---|---|---|
| folded graph n (`2^(n+4)−1` nodes, `2^(n+4)−2` edges) | `(2^(n+4)−1)(n+4) + (2^(n+4)−2)·2(n+4)` (`graphBits_formula`) | — (static object) | lengths 0..`n+3` | paths ≤`b2`: `2^(n+4)−1`; incidences ≤`(2^(n+4)−1)(n+4)` ✓ |
| timed histories | — (timed, not a static description) | `n+2` per oracle (`timedHist_length`) | `n+2` steps to timed endpoints | — |
| `pLike n` (bound `b1(n)=n+2`) | graph bits (same graph, shared object — not additive) | — (reachability reads the graph, asks no oracle) | `2^(n+3)−1` admitted paths (`pathsUpTo_length_of_le` at `b1`) | ≤ shared envelope ✓ |
| `npLike n` (bound `b2(n)=n+3`) | graph bits (same graph, shared object) | — (existential certificate, offline; no timed queries) | ≤`n+3` steps; witness uses `n+3`; `2^(n+4)−1` admitted paths (`pathsUpTo_b2_length`) | incidences ≤ paths × `n+4` ✓ (`pathNodeIncidences_bound_formula`) |
| cheap check at witness | — | — | length-free local clauses (start/adjacency/endpoint), actions priced separately | checker independent of bound (§2) |

Exact functions named: nodes `2^(n+4) − 1` (`validNodes_length`), edges `2^(n+4) − 2` (`edgeCount_formula`, via `sum_children_validNodesUpTo`), bits formula (`graphBits_formula`; at n = 0: 172 rank bits vs GB-3's 215 product-coordinate bits — different declared encodings), paths ≤`b2(n)`: `2^(n+4) − 1` (`pathsUpTo_b2_length`), path-node incidences ≤ `(2^(n+4)−1)(n+4)` (`pathNodeIncidences_bound_formula`). The 1495 expectation (`|envelope| ≤ path count × per-path bound`) is **reproduced per n** — and shown to price the enumeration envelope, not to decide any verdict: the verdicts are the kernel theorems, the bound is the budget (Fig 9 :60).

**VERDICT: (a) UNIFORM-FAMILY-SEPARATION(TOY-SCHEMA).** One fixed process family, one fold construction, pre-declared bound functions `b1(n) = n+2`, `b2(n) = n+3`, bound-independent checker: the disciplines separate at the named witness family for every n ≥ 0, and the per-n census localizes disagreement to exactly the length-`b2(n)` histories. Branches (b) and (c) did not fire: the disciplines do not coincide at any n (not b, by `disciplines_agree_iff` + `uniform_separation`); the build landed EXIT 0 with clean audit (not c). NOT FOUND is never ABSENT (Fig 8 :39): every claim is scoped to the toy predicates and the declared anchors — ∀n over toy predicates is NOT a general-grade receipt, NOT slot (ii), no general separation, no P/NP claim, toy labels only.

---

## 8. SIX-QUESTION AUDIT

1. **Start:** the question "does the GB-3 separation uniformize — one process, bounds as functions of n, separation at every n?" → now one process family + one fold construction with a ∀n separation theorem and an exact per-n census; residual localized to exactly the length-`b2(n)` block at each n.
2. **Traction:** four figure lines quoted verbatim before verdicts (§4); GB-3/GB-1/1495/1493 precedents opened and cited (§5); one file built and compiled EXIT 0 twice, hash-identical; `Classical.choice` carriers in first drafts (`positivity`, full-`simp` on length-zero succ hypotheses) isolated in scratch and removed by term replacements.
3. **Open:** the continuation-depth parameterization (fixed k ≥ 1 branches beyond timed length — next piece, branch a); whether a deeper existential continuation with timed meaning changes the census; anything at general grade (not searched, never ABSENT).
4. **Aggregate (unbundled):** process length `n+2` for every oracle at every n; fold embeds every timed endpoint at every n; disciplines agree on lengths ≤ `n+2` (`2^(n+3)−1` histories per n) and part on length `n+3` (`2^(n+3)` per n); NP-like accepts all `2^(n+4)−1` valid histories per n; 1495 envelope bound reproduced per n; bits/actions exact functions of n, unsummed; no averaging into "separates (mostly)."
5. **Statuses:** MUST-REMAIN-TRUE — Fig 6 :21 same-web-vs-folded boundary, Fig 9 :60 filter≠witness, Fig 8 :39, Fig 2 :40 one-pool cap, GB-1 same-web obstruction (cited scope), Run 1495 envelope identity (different operation), Run 1493 unsummed grammar, two-grade fence, TOY-SCHEMA ≠ slot (ii); POSSIBLY TRUE — the fixed-k continuation census (next piece, branch a); EXCLUDED — (b)/(c) stamps for this build, any P/NP scope transfer, any general separation criterion, any claim beyond the toy predicates at any n.
6. **Rooms:** none new opened by this pass; NEXT PIECE per branch below is the only pull (GC-2/GC-3 stand registered separately, untouched here).

---

## 9. FIVE-NAMED-FAILURES CHECK

1. **renamed closure** — refused: folding (product re-minting per n, priced) is distinguished from flattening (same-web, GB-1 cited) by definition and by theorem shape; the two bound FUNCTIONS and the bound-independent checker were fixed in §2 before results, and the census shows agreement on a named fragment and parting on a named block at every n — neither discipline is the other renamed, and no bound was set to a witness depth after seeing it (anchors: timed length, timed length + 1).
2. **anchor read too narrowly** — refused: the anchor is verdict equality per history on the SAME graph at parameter n, read at full width (every valid history, every n, both directions of the iff); certificate steps are named separately from timed actions, not silently accepted as queries.
3. **inert vocabulary** — refused: "process family", "folding", "P-like", "NP-like", "cheap check", "constant-k continuation" are each demanded as decidable/provable definitions (`nextAtom`/`runFrom`, `children`/`pathsOfLen`, `pLike`, `npLike`, `cheapCheck` clauses) and proved or computed by named theorems, never used decoratively; the P-like/NP-like labels are explicitly fenced to the disciplines.
4. **descriptive pricing** — refused: bits and actions are measured as exact FUNCTIONS OF n under a declared encoding (nodes `2^(n+4)−1`, edges `2^(n+4)−2`, `bitsPerNode n = n+4`, actions `n+2`), certificate steps reported separately — never summed into one score (`graphBits_formula`, `timedHist_length`, `pathsUpTo_b2_length`); no scalarization appears anywhere in §7.
5. **repetition as traction** — refused: this is one build pass on one outcome boundary; GB-3's n = 0 census is recovered from the uniform definitions (a check, §7), not re-run as reach, and GB-1's impossibility is cited once with its scope, not re-proved; scratch probes (taint isolation) were discarded for the landed formulations, not counted.

---

## 10. NEXT PIECE (per outcome branch)

- **Branch (a) — TAKEN: UNIFORM-FAMILY-SEPARATION(TOY-SCHEMA).** Next single piece: the fixed-k continuation census — parameterize the existential continuation depth by a FIXED k ≥ 1 declared before the build (`b2_k(n) := timedLen n + k`, `depthCap` from `b2_k`, checker unchanged and still bound-independent) and prove, as one theorem family over the same process/fold definitions, that agreement holds iff length ≤ `b1(n)` and the disagreement block is exactly lengths `b1(n)+1 .. b2_k(n)` (`2^(n+3+k) − 2^(n+3)` histories per n). That converts this room's +1 shape into the general continuation boundary at toy grade — still TOY-SCHEMA, still filling no slot, still no P/NP scope.
- **Branch (b) — not taken.** Had the disciplines coincided at every n, the next piece would have been the landed negative with its reverser (the coincidence theorem ∀n and what would have to change in the declared anchors to break it). Closed by `disciplines_agree_iff` + `uniform_separation`; reopening requires differently declared bound/branch definitions, named before any new search — not a reinterpretation of this toy.
- **Branch (c) — not taken.** Had the build stalled, the next piece would have been DZ-pattern kernel-checked obstruction receipts in scratch-verified form. The build landed EXIT 0 with clean audit; the fallback was held ready and unused (the first drafts' choice taints were isolated and removed in scratch, §7, not banked as obstructions).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM. TWO GRADES NEVER MERGED. TOY-SCHEMA FILLS NO SLOT. NOT FOUND IS NEVER ABSENT. THE KERNEL IS THE ARBITER.
