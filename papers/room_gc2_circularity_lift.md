# ROOM GC-2 — circularity of the lift routes (two-step order vs flat)

**Said first: this dependency map is a filter, not a verdict (Fig 9 :60, quoted verbatim in §4). Schema-level circularity mapped here is NOT a general impossibility theorem (Fig 8 :40-41 scope, §4): no impossibility is stamped anywhere in this document, for any route, for any field, at any grade.** A FORCED-EDGE below means only: in the opened banked sources, a named banked row forces this route's stated mechanism to supply that BO field at general grade for its claimed lift. An INDEPENDENT below means only: the route's schema, read definitionally (and, where cited, run at its declared toy/schema grade), does not invoke that field at general grade. UNTESTED means no opened banked row decides the pair; UNTESTED is never a no-edge and never ABSENT.

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no circuit lower bound attempted or banked (route ceiling); no collapse proof; the two grades (TOY / general; reading / kernel) are never merged; every conditional premise stays formally open; NOT FOUND / NOT SEARCHED are never ABSENT (Fig 8 :39); this file writes ONLY its own artifact; it appends to no record, commits nothing, and builds no kernel term (document/schema pass only); scratch under `C:/Users/Admin/Documents/PvNP-thread/` only (none needed — every row scored is already banked in an opened paper artifact or the record). The kernel is the arbiter.

Registration source note: `OWF_WORKING_METHOD.md` was searched for ROOM GC-2 in this pass and contains no GC-2 entry; the verbatim GC-2 registration in §1 is from `papers/room_registrations.md` (ROOM GC-2, lines 1926–1936), the registering document. GC-1 and GC-3 are likewise REGISTERED / OPEN / UNBANKED there, with no landed artifact in `papers/` at the time of this pass.

---

## 1. FIVE-LINE HEADER (verbatim from `papers/room_registrations.md`, ROOM GC-2)

- DECIDES: WATSON pass on ONE question - is every lift from finite toy separations to general separation circular in the precise sense that it must supply a general-grade field it purports to derive? TASK: formalize the three lift routes (uniform family, limit/descent, import) as dependency claims over the atom's fields (BO 1590 eight fields), and for each route either (i) exhibit the dependency edge to a general-grade field with the forcing banked row, or (ii) prove the route independent of that field at schema level. Dependency graph per ordered pair, never averaged (FB 1701 method); UNTESTED pairs marked, never ABSENT. Special case to decide: limit lift => descent discipline (well-founded strict decrease on violation side, BO corrected typing) - is the edge forced? FENCES: a dependency map is a filter not a verdict (Fig 9 :60); circularity at schema level is not a general impossibility theorem (Fig 8 :40 scope); NOT FOUND/NOT SEARCHED never ABSENT; no P/NP claim; route ceiling; kernel arbiter. HONEST CEILING before search: CIRCULARITY-MAPPED-IN-OPENED-SOURCES with per-edge status forced-edge / independent / UNTESTED; no existence/impossibility beyond the map. A = B -> do not run it.
- HOURS: one document pass over banked rows (medium, priced separately from GC-1 build).
- PRIOR CASE: GB-1 1715, GB-3 1718, FB 1701/1705 (81-pair method), CC 1602 rank, CB 1603 order, 1604 choke, CV 1629, route ceiling.
- ANALOGUE: checking whether every road from the valley to the summit secretly requires the summit pass [actors / currency / anchor = lift routes / dependency edges / general-grade fields].
- LIMIT: no P!=NP claim, no circuit bound, no collapse, two grades never merged; no kernel build (document/schema pass; a Lean schema theorem only if the artifact names it as separate outcome); scratch under C:/Users/Admin/Documents/PvNP-thread/ only.

Registration frame: Artifact = `papers/room_gc2_circularity_lift.md`. Status at registration = REGISTERED / OPEN / UNBANKED. This pass names no Lean schema theorem as an outcome; no kernel build is attempted.

---

## 2. HONEST CEILING — declared before search, held throughout

- **Declared ceiling:** `CIRCULARITY-MAPPED-IN-OPENED-SOURCES` with per-edge status FORCED-EDGE / INDEPENDENT / UNTESTED over the formalized routes in §3; no existence claim, no impossibility claim, no general circularity theorem beyond the map. A forced edge is a priced dependency in the opened bank, never a proof that the field cannot be supplied from an unopened closure (Fig 8 :40-41); an independent edge is a schema reading, never a proof that a general-grade lift needs nothing.
- **One document pass only**, over banked rows (§5), cited with run numbers, not re-run. Unopened sources and unopened route variants are NOT SEARCHED, never ABSENT.
- **A ≠ B check.** **A** = the route × BO-field dependency map (3 routes × 8 fields, plus 6 route→route pairs), formalized in §3 and scored in §6/§8. **B** = every banked row it cites: BO 1590 (typed spec — the field list, not the route map), GB-1 1715 / GB-3 1718 (two single-graph TOY builds — inputs, not a route census), FB 1701/1705 (the 81-pair OWED-row graph — different nodes: OWED rows there, lift routes × fields here; method borrowed, graph not re-run), CC 1602 (backward field prerequisites + rank), CB 1603 (forward field order), CD 1604 (meet-in-the-middle synthesis), CV 1629 (premise-graph simultaneity-vs-temporal discriminator — a different edge set, cited as strain/fence only), GC-1 (OPEN uniform-family build — the future test of the U edges, not this map), GC-3 (OPEN import hunt — the future test of the I edges, not this map). No banked row maps routes to fields as ordered pairs. The four outcomes of the guard differ (a forced cluster named / schema independences named / pairs left UNTESTED for GC-1/GC-3 / the special case decided either way lead to different next pieces, §10), so A ≠ B and the pass runs. Self-pairs (route → itself, field → itself) are NOT RUN under the FB fence and are listed explicitly in §8, never silently dropped.

---

## 3. QUESTION — routes bound as ordinary terms, fields, and the decision rule

Bind the sought-for shape as an ordinary term before scoring any edge (task discipline of every prior room). The residual, in effect terms: *does every lift from a finite toy separation to a general separation have to supply, at general grade, a BO field of the very atom it purports to reach — and if so, which field, forced by which banked row?*

### 3.1 The eight fields (BO 1590, canonical enumeration)

From BO 1590 §2 as corrected in BO §9, enumerated canonically at CC 1602 §4.1 / CA 1601 §9: **`carrier`, `wf`, `capture`, `bond`, `descent`, `check`, `exhibit`, `price`**, over two properties `Q : PPT → Prop` (slot ii, proved universal) and `Q' : Arena.Carrier → Prop` (arena-side, checkable):

```
carrier : Type
wf      : WellFounded (· ≺ ·)
capture : PPT → carrier
bond    : ∀ A, Q'(capture A) → Q A
descent : ∀ a, ¬ Q' a → ∃ b, ¬ Q' b ∧ b ≺ a    -- violation side (BO §9 correction)
check   : ∀ p : ProofOf (∀ A, Q A), Verify p = true
exhibit : ∃ f, ¬ Q f
price   : Nat × Nat (bits, actions), unsummed
```

`capture_sound` and `no_author` are constraints folded into `capture` and `check` (BO §9 declined to type them); `gates` and `provenance/shadow` are cross-cutting, not fields (CC 1602 §4.1 — a spec clarification, kept side by side in §8). Corrected typings that matter below: `descent` is on **¬Q′** (violation side; the §2 draft on Q′ combined with `wf` to an infinite descent whenever Q′ is inhabited), and `check` is at the level of **the universal proof** `ProofOf (∀ A, Q A)`, per-element verification having been corrected out (BO 1590 §9).

### 3.2 The three routes, formalized as dependency claims

- **R-U — uniform family lift.** One fixed process family parameterized by `n`, timed adaptive histories defined once for all `n`; per `n` a folded graph (product construction, bits priced) built by the same construction; two disciplines with bounds `b1(n)`, `b2(n)` and price functions named **before** search; separation computed from graph data, never by choosing bound = witness depth per `n` ad hoc; checker independent (GC-1 registration, ROOM GC-1 in `room_registrations.md`). Claimed lift: the ∀n≥N0 separation theorem over the family, read as a general separation. Chartered grade of the GC-1 build itself: TOY-SCHEMA — its own fence states a ∀n theorem over toy predicates is NOT a general-grade receipt. That fence is an input here, not a verdict borrowed silently.
- **R-L — limit/descent lift.** Finite stages eliminate violations one stage at a time; the claimed lift passes to the limit: no violation remains, hence the universal holds. In its descent form (the form the registration names), each stage step is a violation-side strict decrease, and regress termination is the well-foundedness of that decrease. Other limit mechanisms (compactness, diagonal, ultrafilter limits) are **NOT SEARCHED** in this pass and no status below is claimed for them (§8, identification 4).
- **R-I — import lift.** Describe the residual `R` in effect terms, find a frame whose closure differs and already predicts `R`'s shape, and carry its atom across under the source gate (provenance) and shadow test (explains a gap) (Fig 6 :12-13/:23; Fig 8 :27-31). Claimed lift: the imported general-grade discipline on our object. Two readings of "import" are kept side by side throughout (§8, identification 1): **atom-import** (the imported supply yields the whole BO atom — CD 1604's reading) and **single-field import** (GC-3's reading: one candidate frame assessed per field, gate by gate).

### 3.3 Decision rule (fixed before any pair is scored)

For ordered pair (route → field):

- **FORCED-EDGE** — a banked row (quoted/cited with run number) (a) names the route's mechanism step as that field's operation, or as a typed constituent of the route's output claim, **and** (b) states that step must hold **at general grade** (all-PPT / unbounded / violation-side / unsummed-action grade, as the field's type demands) for the claimed lift. Both halves required.
- **INDEPENDENT** — the route's defining schema, read definitionally, does not invoke that field at general grade, and (where a banked instance at the route's declared grade exists) that instance proceeds without supplying it. Scoped to the schema; never a claim about a completed general-grade atom, whose `Container` type is a conjunction of all eight fields by typing (BO 1590 §2). The conjunction alone forces nothing here: if "the atom needs every field" counted as forcing, all 24 edges would read FORCED trivially and the map would be inert — that averaging is refused (FB method; Fig 1 :28 via §5).
- **UNTESTED** — no opened banked row raises the pair at the required grade, and the schema reading alone does not settle it. UNTESTED ≠ no-edge; NOT FOUND / NOT SEARCHED, never ABSENT; a reverser is named per row.

Per-edge rows, never averaged (FB 1701 method). Identifications between readings are kept side by side (§8), never resolved by majority.

---

## 4. TETHER — verbatim, BEFORE any verdict

Quoted from `watson/FIGURES_TEXT.md` before any pair is scored. The six required lines first.

- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  → governs **filter vs verdict**. This map is a filter: it prices where a general-grade supply *would* have to land; it hands no verdict that any route is circular in general, that any field is supplied, or that any route succeeds. The sentence said first is this line applied.

- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
  → governs the **epistemic status of the negatives**. Every UNTESTED below is "no opened banked row raises this pair" — NOT FOUND in the opened bank, or NOT SEARCHED beyond it — never ABSENT, never a no-edge, never an impossibility.

- **Fig 8 :40-41** — "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is"
  → governs the **scope of the metaframe theorems** (closure idempotence, Gödel II, Tarski, Chaitin — Fig 8 :32-37). They prove the metaframe underivable; they do **not** prove any particular atom far, any particular field unsuppliable, or any particular route circular at general grade. Schema-level circularity in §6 is therefore stamped as a scoped dependency reading only — **no impossibility stamp is issued anywhere in this document** — and "unreachable-at-budget" (more search inside the closure) stays a distinct, live reading of every UNTESTED pair.

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."
  → governs **mint vs import**. Drawing route→field edges composes banked rows inside closure(Γ); it adds no field. A route that mints its separation statement inside the closure (R-U at TOY-SCHEMA grade) thereby supplies no general-grade atom — and, conversely, the line prices what composition here can and cannot do, no more.

- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
  → governs **where a general-grade supply could come from**. It is the forcing half of the one derived route→route edge (L→I, §8): a condition unmet inside the closure moves only on differing-closure contact. It does not, by itself, force any single BO field for any route.

- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
  → the **one-pool cap**. BO/CC/CB/CD/GB-1/GB-3/FB/CV all draw on the corridor's single meta-complexity / finite-model evidence pool; their agreement on, e.g., the Law-1/Law-2 concentration is **one witness**, not many. This caps the map at CIRCULARITY-MAPPED-IN-OPENED-SOURCES: convergence of the banked rows locates the wall, it does not corroborate an impossibility from independent frames.

**Strain tests** (a line governing a different quantity than the one decided forces re-census; none did):

1. Fig 9 :60 applied to "the map decides circularity" — refused; applied to filter-vs-verdict only. No strain.
2. Fig 8 :39 applied to "UNTESTED means impossible / absent" — refused; applied to search-vs-absence status only. No strain.
3. Fig 8 :40-41 applied to "the metaframe theorems make this route's circularity a general theorem" — refused, and this refusal is load-bearing for the whole document: the theorems' scope stops at the metaframe and expressly does not reach any particular atom. No strain.
4. Fig 6 :21 applied to "composition is useless, do not map" — refused; it prices atom-addition, and mapping edges is the deliverable either way. No strain.
5. Fig 6 :23 applied to "contact is sufficient, any two schemas fuse" — refused (CB 1603 §5.3 strain, cited §5); necessary, not sufficient. No strain.
6. Fig 2 :40 applied to "the banked rows are wrong / worthless" — refused; applied to evidential weight only, as the cap above. No strain.

**Triangulation:** Fig 9 (filter/verdict) + Fig 8 (search/scope) + Fig 6 (mint/import) + Fig 2 (one pool) — four low-overlap lines, each governing a quantity actually decided here. No figure names a route, a BO field, or an edge; the bridge to those is the banked rows of §5, recorded as such, never as figure verdicts. Overall: **TRIANGULATED, with the one-pool cap applied.**

---

## 5. WORLD — banked rows cited with run numbers, NOT re-run

Evidence keys W1–W9 are defined once here and referenced per edge in §6. World only corroborates; a conflict would send the census back to §3, never flip a figure verdict. Unopened bodies are NOT SEARCHED, never ABSENT.

- **W1 — BO 1590** (`papers/room_bo_typed_gap.md`, read): the typed `Container`, corrected §9 (descent on ¬Q′; check at universal-proof level; proof-valued descent/bond NOT FOUND, computable descent killed BP 1591, decidable bond Rice-killed BN 1589 — supply statuses, cited not re-run). BO §3 recognizer table: descent recognizer = "well-founded ≺ with a strict-decrease map on ¬Q′ objects". Supply status at general grade: OWED for `bond`/`descent`; the structure is a filter, not a receipt (BO's own ceiling).
- **W2 — CC 1602** (`papers/room_cc_backward_prereqs.md`, read): backward necessary conditions per field (C1–C8) with load-bearing rank **`bond` > `capture` > `check` > `descent` > `price` > `exhibit` > `wf` > `carrier`** (bond rank 1, required by Law 1 and Law 2); minimal prerequisite set M1–M6; per-field unmet conditions — field 5 `descent`: C5a∧C5c∧C5d (violation-preserving decrease on all violating PPT solvers, composing with bond by Law 2 to derive ∀A, Q A); field 2 `wf`: C2c (order on the violation side ¬Q′, else not the contradiction engine); field 8 `price`: C8b∧C8c (action coordinate at general grade unmet); §5: a condition unmet in the banked frames "can only be met by an import from a differing closure" (Fig 6 :23), and every reverser in §6 is an import, none banked. Spec clarification §4.1 (canonical eight; §8 identification 3).
- **W3 — CB 1603** (`papers/room_cb_forward_formation.md`, read): forward construction order **`capture` → `bond` → `descent` → `check`** (capture first because `bond` is typed over `capture A`; "`bond` precedes `descent` because Law 2 composes over the preservation law", §4 read-off); fusion obstruction at Law 1; per-step stall grades. Order is construction order, not temporal (CB §0 frame).
- **W4 — CD 1604** (`papers/room_cd_meet_in_middle.md`, read): the choke sentence — any import must supply **capture⊕bond together** (fusion at Law 1 is the choke point), "with a violation-preserving descent, an unbounded non-producing check, and priced actions"; construction-vs-criticality resolution of the CB/CC order divergence (kept side by side, §8 identification 5); coincidence of the two directions is one evidence pool (Fig 2 :40), not two witnesses.
- **W5 — GB-1 1715** (`papers/room_gb1_selection_flattening.md`, read): TOY same-web record — commuting timed strategy flattens same-web; order-sensitive strategy does not flatten same-web (no static list over the enumerated class carries its history); CV mapping to premise edges explicitly abandoned there (strain test), CV stays UNLANDED. Cited for what a timed/folded toy does and does not supply; TOY grade only.
- **W6 — GB-3 1718** (`papers/room_gb3_fold_bounds.md`, read): TOY single folded graph (`Fin 4 × Fin 8`, 15 valid nodes, 14 edges, 215 bits under declared encoding) — timed histories embed by the product fold (`fold_correct`); bound-2 reachability and existential-branch + cheap-check (`cheapCheck`, a local path check) disagree exactly at the 8 depth-3 targets, witness `(3,3)`; prices per-coordinate, never summed. One graph at one depth — **not** a uniform ∀n family instance; cited as the fold/check/witness *forms* at TOY grade, isomers of the BO fields, never identified with them (§8, identification 2).
- **W7 — FB 1701/1705** (`papers/room_fb_owed_graph.md`, read): the 81-pair method — one row per ordered pair, statuses tested-edge / tested-no-edge / UNTESTED plus NOT RUN (A=A) and NOT RUN (A=B identification), UNTESTED ≠ no-edge, never averaged, counts as bookkeeping only. Method borrowed in §3.3/§6; FB's own graph (OWED rows) is not re-run.
- **W8 — CV 1629** (`papers/room_cv_temporal_discriminator.md`, read): premise-graph simultaneity-vs-temporal discriminator closed UNLANDED, both readings POSSIBLY TRUE; TOY control (Run 1552 FOI: all eight SHAPE slots co-present in one kernel-checked TOY instrument) fixes that co-presence holds at TOY grade and the open question is type-level at general grade. Cited as fence/strain only: CV edges are premise-dependency, these are route-field dependencies; no CV edge is scored here.
- **W9 — Registrations GC-1 / GC-3 + route ceiling** (`room_registrations.md` ROOM GC-1/GC-3, read): GC-1 OPEN (uniform-family TOY-SCHEMA build, outcomes named before search; ∀n toy theorem explicitly NOT a general-grade receipt); GC-3 OPEN (OUTWARD import hunt: per-candidate source gate + shadow test, general grade in the candidate's own terms, toy instances do not count). Route ceiling held throughout: no circuit lower bound, no collapse, no P/NP claim (common rules, `room_registrations.md` lines 1950–1962).

---

## 6. PER-EDGE CENSUS — route/field/anchor, one row per ordered pair, never averaged

Status per §3.3. "Anchor" = the forcing banked row (FORCED) or the schema argument / banked TOY instance (INDEPENDENT) or the reason no banked row decides (UNTESTED), each with its reverser. 24 rows: 3 routes × 8 fields. Tallies at §6.4 are census arithmetic (bookkeeping), not a score.

### 6.1 R-U — uniform family lift

| # | Route → Field | Status | Anchor (banked row / schema argument) | Reverser (what would move this edge) |
|---|---|---|---|---|
| U1 | U → `carrier` | **INDEPENDENT** (schema) | GC-1 schema needs a per-`n` folded graph (carrier per `n`, same construction); a single bounded all-PPT carrier (CC C1c, W2) is nowhere invoked by the ∀`n` statement. TOY instance shape: GB-3 1718 node type `Fin 4 × Fin 8` at one graph (W6). | a banked row forcing one bounded general carrier for the uniform lift |
| U2 | U → `wf` | **INDEPENDENT** (schema) | GC-1 mechanism (outcome a) is ∀`n` over the family by decide/induction over `n`; induction on `n` invokes no well-founded order on violations (BO `wf`, W1). GB-3 census is finite decide with no violation order (W6). | a row showing the ∀`n` step must be violation-side well-founded |
| U3 | U → `capture` | **UNTESTED** | Capture-*form* is definitional (timed histories defined once for all `n` must land in each folded graph; GB-3 `fold_correct` embedding, W6), but no banked row decides whether family fold ⇒ general `capture` (CC C3b∧C3c∧C3d unmet at general PPT, W2). | GC-1 build landing, or a row raising U→capture at grade |
| U4 | U → `bond` | **UNTESTED** | GC-1's tautology guard (separation computed from graph data, bounds named before search) is a bond-*form* across `n`, but no banked row forces the general `bond` (CC M2, W2 — an atom-field requirement, not a uniform-lift row; conjunction trap refused, §3.3) and none proves the ∀`n`⇒general step independent of it. | GC-1 build + a row raising the lift step at grade |
| U5 | U → `descent` | **INDEPENDENT** (schema) | The ∀`n` mechanism is induction/decide over indices (GC-1), not strict decrease on ¬Q′ objects (BO `descent`, W1); GB-3's agreement-iff-depth≤2 census computes without any descent step (W6). | a row forcing violation-side descent for the uniform step |
| U6 | U → `check` | **INDEPENDENT** (schema) | GC-1 requires an independent checker at toy grade; GB-3's `cheapCheck` is a local per-path check — an isomer of BO `check` (universal-proof `Verify`, W1), not that field (§8 identification 2). The schema invokes no `ProofOf (∀ A, Q A)` verification. | a row forcing universal-level check for the uniform lift |
| U7 | U → `exhibit` | **UNTESTED** | Per-`n` separating witnesses are exhibit-*form* (GB-3 witness `(3,3)`, W6); whether the lift needs a general explicitly exhibited PPT violator (CC C7b∧C7c∧C7d, W2) is decided by no banked row. | a row raising U→exhibit at general grade |
| U8 | U → `price` | **UNTESTED** | GC-1 names bounds/price *functions* before search (price-form definitional); whether ∀`n` toy price functions force, or discharge, the general action coordinate (CC C8b∧C8c, W2) is decided by no banked row. Bits/actions never summed either way (Run 1493 grammar via W6). | GC-1 build pricing its functions; a row on the lift step |

### 6.2 R-L — limit/descent lift (descent form; §7 decides the special case in full)

| # | Route → Field | Status | Anchor (banked row / schema argument) | Reverser |
|---|---|---|---|---|
| L1 | L → `carrier` | **UNTESTED** | BO `descent` quantifies over carrier elements (W1 §2), but limit stages over syntax / directly over PPT solvers are a variant no opened banked row raises or excludes; CC C1c (bounded carrier over all captures, W2) is not shown forced by the limit mechanism itself. | a row raising limit-over-carrier vs limit-over-PPT at grade |
| L2 | L → `wf` | **FORCED-EDGE** | BO 1590 §9 correction (W1): descent pairs with `wf` on the violation side — on Q′ it is an infinite descent whenever Q′ is inhabited; the corrected engine is `wf` over ¬Q′. CC 1602 field 2, C2c (W2): the order "must be on the violation side (¬Q′), not on syntax — else it is not the contradiction engine". Limit-as-exhaustion needs exactly that regress termination. | a limit-form statement deriving its universal with no well-founded violation order, banked at the same grade |
| L3 | L → `capture` | **UNTESTED** | The BO-typed form presupposes captured violators (¬Q′(capture A) inside `bond`, W3 order), but a direct-on-PPT descent (`∀ A, ¬Q A → ∃ B, ¬Q B ∧ B ≺ A`) is not opened in the banked rows this pass decides from; no row forces or excludes general `capture` for R-L. | a row deciding captured vs direct descent at general grade |
| L4 | L → `bond` | **FORCED-EDGE** (Law-2 form) | CC 1602 field 5, C5d (W2): descent must compose **with `bond`** to derive `∀ A, Q A` by contradiction (Law 2). CB 1603 §4 read-off (W3): "`bond` precedes `descent` because Law 2 composes over the preservation law". Scoped: compactness/other limit forms NOT SEARCHED (§8 identification 4). | a banked limit derivation of the universal not routed through Law 2's bond composition |
| L5 | L → `descent` | **FORCED-EDGE** | Special case, decided in §7: BO 1590 §2/§9 corrected typing (W1) + CC 1602 C5a∧C5c∧C5d (W2) + CB 1603 step 3 (W3). | a descent-form limit statement with no violation-side strict-decrease step, banked at the same grade |
| L6 | L → `check` | **UNTESTED** | CB order puts `check` after the universal proof is formed (W3 step 4 — atom assembly); no banked row forces the limit *mechanism* itself to supply BO `check` (W1) at general grade. Atom-conjunction forcing refused (§3.3). | a row raising L→check at grade |
| L7 | L → `exhibit` | **UNTESTED** | Stage violators in a limit argument may be hypothetical ∀-instantiations; no banked row forces an explicitly exhibited general PPT `f` (CC C7, W2) from the limit mechanism. | a row raising L→exhibit at grade |
| L8 | L → `price` | **UNTESTED** | Elimination logic invokes no general action-price law; per-stage toy action counts (GB-1 1715 / GB-3 1718, W5/W6) price the toy steps only. CC C8b∧C8c general-grade action coordinate (W2) neither forced nor discharged by R-L in any banked row. | a row pricing limit stages at general grade |

### 6.3 R-I — import lift (atom-import reading; single-field reading side by side in §8)

| # | Route → Field | Status | Anchor (banked row / schema argument) | Reverser |
|---|---|---|---|---|
| I1 | I → `carrier` | **UNTESTED** | Fig 6 import adds one atom (`atoms(Γ) + one`, W5-adjacent Fig 6 :17 via §4's Fig 6 lines) whose type depends on the targeted field; CD's choke sentence (W4) does not name `carrier`, and CC C1c supply by import is exactly GC-3's open question (W9). | GC-3 per-candidate gate table |
| I2 | I → `wf` | **UNTESTED** | CD's sentence names descent (W4) but not the separate `wf` field; no banked row forces a general violation-side `wf` as an import target distinct from the descent edge I5. | a row separating I→wf from I→descent at grade |
| I3 | I → `capture` | **FORCED-EDGE** (atom-import) | CD 1604 (W4): any import must supply **capture⊕bond together** — "their fusion at Law 1 is the choke point"; CC M1 (W2): bounded arena receiving every PPT capture is prerequisite 1 of the atom-import. | GC-3 naming an atom-import supplying Law 1 without general capture |
| I4 | I → `bond` | **FORCED-EDGE** (atom-import) | CD 1604 choke sentence (W4), same clause; CC rank 1 (W2): `bond` required by Law 1 and Law 2, M2 its atom-import form. | as I3 |
| I5 | I → `descent` | **FORCED-EDGE** (atom-import) | CD 1604 (W4): the import must supply "a violation-preserving descent"; CC M3 (W2) / CB step 3 (W3) give its general-grade form (violation-side, all violating PPT). | an atom-import banked without a general descent supply |
| I6 | I → `check` | **FORCED-EDGE** (atom-import) | CD 1604 (W4): "an unbounded non-producing check"; CC M4 = U∧N∧C at general grade (W2). Note: Fig 6's source gate / shadow test (provenance, explains-a-gap) is the import *gate* — an isomer of BO `check`, not the field itself (§8 identification 2); the forcing row is CD's named unbounded non-producing check, not the gate. | an atom-import banked with no unbounded non-producing check |
| I7 | I → `exhibit` | **UNTESTED** | CD's sentence does not name `exhibit`; CC M5 (W2) explicit PPT violator supply by import is unassessed (GC-3 OPEN, W9). | GC-3 gate table, exhibit coordinate |
| I8 | I → `price` | **FORCED-EDGE** (atom-import) | CD 1604 (W4): "priced actions" named in the same choke sentence; CC M6 (W2): action coordinate at general grade, unsummed with bits. | an atom-import banked with actions unpriced at general grade |

### 6.4 Census arithmetic (bookkeeping only, never a score)

Routes × fields (24 edges): **FORCED-EDGE 8** (L2, L4, L5; I3, I4, I5, I6, I8) · **INDEPENDENT 4** (U1, U2, U5, U6 — all schema-scoped, all on R-U) · **UNTESTED 12** (U3, U4, U7, U8; L1, L3, L6, L7, L8; I1, I2, I7). No edge is summed, averaged, or given a degree (FB method, W7); the partition is the deliverable.

---

## 7. SPECIAL CASE — limit lift ⇒ descent field: FORCED, with its row

**Question (registration):** is the edge limit-lift → descent (violation-side well-founded strict decrease, BO corrected typing) forced?

**Bind the descent-form limit claim as a term.** Stages `s = 0, 1, …` each answer or eliminate a violation; the limit claim is: no violation remains, hence `∀ A, Q A`. The elimination engine of such a claim is a map taking a violator to a strictly smaller violator, iterated inside a well-founded order — otherwise "stages eliminate violations" asserts exhaustion with no terminating measure, and the limit step has nothing that excludes an infinite regress of ever-new violators.

**Forcing rows (banked, §5):**

1. **BO 1590 §2 as corrected in §9 (W1).** The field's type is `descent : ∀ a, ¬Q' a → ∃ b, ¬Q' b ∧ b ≺ a` with `wf : WellFounded (· ≺ ·)`. The correction record states the draft's Q′-side descent, combined with `wf`, yields an infinite descent whenever Q′ is inhabited (structure uninhabited); corrected to the violation side, ¬Q′, "which is the actual contradiction engine". Mechanically: the descent step *is* the strict-decrease-on-violators step, and `wf` over the same violators *is* its regress termination (edge L2, §6.2). A descent-form limit either contains both steps at the grade it claims, or its limit assertion is untyped.
2. **CC 1602, field 5 (W2).** Necessary conditions C5a (violation-side strict-decrease map) ∧ C5c (general grade over PPT violations) ∧ C5d (composes with `bond` to derive `∀ A, Q A` by contradiction, Law 2) — the condition **no** opened frame meets, ranked 4th load-bearing. This is the backward reading of the same typing: whatever supplies the limit's universal by exhaustion must supply C5a∧C5c∧C5d at general grade.
3. **CB 1603, step 3 + §4 read-off (W3).** Forward order places the descent engine third, after `capture`/`bond`, with the explicit dependency "`bond` precedes `descent` because Law 2 composes over the preservation law" — the forward reading of the same Law-2 composition (edge L4).

**Decision: FORCED-EDGE** for the descent-form limit lift (L5, with L2 `wf` and L4 `bond` as its Law-2 companions). Two fences, both load-bearing:

- **Forcing ≠ supplying.** The edge says the route must *supply* violation-side descent at general grade to make its claimed step; whether anything does is a separate supply question, banked as: computable form killed (BP 1591, via W1/W2), proof-valued form NOT FOUND in opened sources (BQ 1592, via W1/W2), different-descent mechanisms NOT FOUND (BT 1593, via W2). NOT FOUND is never ABSENT (Fig 8 :39).
- **Scope.** The forcing binds the limit route in the descent form the registration names. Compactness, diagonal, or ultrafilter limit variants are NOT SEARCHED in this pass; if a future room formalizes one, L5's scope must be re-read against it (§8 identification 4, §10). Per Fig 8 :40-41, this scoped forcing is **not** a general impossibility theorem for limit lifts, for descent supply, or for any atom.

This is the one place the map's circularity is sharp in the registration's precise sense: the descent-form limit purports to *derive* the universal (∀A, Q A) by exhausting violations, and its derivation step is typed — at general grade — over exactly the violation-side descent (`wf` + strict decrease, bonded by Law 2) that the derivation was to produce. The circle is schema-level and scoped; nothing stronger is stamped.

---

## 8. DEPENDENCY MATRIX + ROUTE→ROUTE EDGES + IDENTIFICATIONS SIDE BY SIDE

### 8.1 Routes × fields matrix (summary of §6; the per-edge rows above are the record)

| Route ↓ \ Field → | carrier | wf | capture | bond | descent | check | exhibit | price |
|---|---|---|---|---|---|---|---|---|
| **U** uniform family | INDEPENDENT | INDEPENDENT | UNTESTED | UNTESTED | INDEPENDENT | INDEPENDENT | UNTESTED | UNTESTED |
| **L** limit/descent | UNTESTED | **FORCED** | UNTESTED | **FORCED** | **FORCED** | UNTESTED | UNTESTED | UNTESTED |
| **I** import (atom-import reading) | UNTESTED | UNTESTED | **FORCED** | **FORCED** | **FORCED** | **FORCED** | UNTESTED | **FORCED** |

INDEPENDENT = schema-scoped (§3.3); FORCED on R-I = atom-import reading only (identification 1 below).

### 8.2 Route→route dependencies (6 ordered pairs; self-pairs NOT RUN)

| # | Route → Route | Status | Anchor | Reverser |
|---|---|---|---|---|
| R1 | U → L (does uniform need limit/descent?) | **INDEPENDENT** (schema) | GC-1's ∀`n` mechanism is decide/induction over indices (W9); no stage-limit or violation-descent step is invoked by the schema. | a row forcing violation-descent for the ∀`n` step |
| R2 | U → I (does uniform need import?) | **INDEPENDENT** (schema) | GC-1 fixes the family before bounds and computes separation from graph data inside the toy schema (W9); by Fig 6 :21 minting inside the closure runs the schema with no differing-closure import invoked. The separate question — importing across the ∀`n`⇒general grade step — is carried by U3/U4 UNTESTED, not decided here. | a row forcing import for the uniform schema itself |
| R3 | L → U (does limit need uniform family?) | **UNTESTED** | A stage-indexed sequence is definitional in any limit schema, but a GC-1 uniform *separation family* (per-`n` folded graphs + named bound functions) is not shown required by any banked row; no opened row raises this pair. | a row formalizing limit stages as (or independent of) a uniform family at grade |
| R4 | L → I (does limit need import?) | **FORCED-EDGE** (derived, Law-2 form) | Chain, stated step by step: (i) L→`descent` FORCED (§7, L5); (ii) CC 1602 §5 (W2): a condition unmet in the banked frames "can only be met by an import from a differing closure" (Fig 6 :23); (iii) CC §6 reversers are imports, none banked (W2). Hence supplying the forced descent at general grade, in the opened bank, routes through import. | a banked non-import supply of general violation-side descent (reverses step ii's premise at grade) |
| R5 | I → U (does import need uniform family?) | **INDEPENDENT** (schema) | The import schema's steps (describe `R`; find the predicting frame; carry the atom — Fig 8 :27-31 via §4) contain no ∀`n` family step; GC-3 requires the candidate to hold its discipline at general grade in its own terms (W9), not as a per-`n` family. | a candidate frame whose general discipline is essentially a uniform family |
| R6 | I → L (does import need limit/descent route?) | **INDEPENDENT** (schema) | Import steps contain no stage-limit derivation (§3.2). CD forces the descent *field's* supply for atom-import (I5) — supplying a field is not using the limit *route*; the distinction is kept, not merged. | a row forcing imported supplies to be limit-derived |

Self-pairs **U→U, L→L, I→I: NOT RUN (A=A)** — FB fence (W7); listed, never scored. Route→route tally (bookkeeping): FORCED 1 (R4, derived) · INDEPENDENT 4 (R1, R2, R5, R6) · UNTESTED 1 (R3) · NOT RUN 3.

### 8.3 Identifications kept side by side (never merged, never resolved by majority)

1. **Atom-import (CD 1604) vs single-field import (GC-3).** I3–I6, I8 read FORCED under CD's atom-import sentence (W4). Under GC-3's single-field reading (W9), each import edge is target-dependent and would read UNTESTED until a candidate is gated. Both readings stand; the matrix (§8.1) carries the atom-import reading with this note attached, and §10 names GC-3 as the room that would re-read the row.
2. **Gate-check / local check / toy checker vs BO `check`.** Fig 6's source gate + shadow test, GB-3's `cheapCheck` (W6), and GC-1's independent toy checker (W9) are isomers of BO `check` (W1) — same "check" atoms, different bond (grade + object checked). Fig 12 :117 isomer discipline via CB/CC (W2/W3). Hence U6 INDEPENDENT while I6 is FORCED only via CD's explicitly *unbounded non-producing* check wording.
3. **BO §2 code fragment vs canonical eight.** BO §2's structure sketch lists seven fields with `price` annotated (§3/§4.3); the canonical eight (§3.1) follow CC §4.1 / CA §9 (W2). `capture_sound`/`no_author` folded as constraints; `gates`, `provenance/shadow` cross-cutting. Spec clarification, not a route verdict.
4. **"Limit/descent" route name vs BO `descent` field.** R-L's forced cluster (L2/L4/L5) binds the descent-form limit. Compactness/diagonal/ultrafilter variants: NOT SEARCHED this pass, no status claimed; a future formalization re-reads L5's scope (§10).
5. **CB construction order vs CC criticality rank.** CB 1603: `capture → bond → descent → check` (W3). CC 1602: `bond > capture > check > descent > price > exhibit > wf > carrier` (W2). CD 1604 (W4) resolves the divergence as construction-vs-criticality (build order ≠ break order; capture/bond top-two in both) — kept side by side here; neither order alone forces any route edge (decision rule §3.3).
6. **CV 1629 premise edges vs GC-2 route edges.** CV's simultaneity/temporal edges (W8) are premise-dependency over CI's seven facets; GC-2's edges are route→field dependencies over BO's eight fields. Different edge sets, different closures; CV cited as fence (both readings POSSIBLY TRUE there; TOY co-presence control) and not re-scored here. GB-1's abandoned CV mapping (W5) is likewise respected: no toy commutation result is transferred onto any edge above.

---

## 9. SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, how far?** Started from the GC-2 registration (is every toy→general lift circular in the precise sense of supplying a general-grade field it purports to derive?) and the exact BO types; ended with 24 route×field edges + 6 route→route edges scored per pair — forced clusters localized (Law-2 cluster wf/bond/descent for R-L; CD choke cluster capture/bond/descent/check/price for atom-import), four schema independences on R-U, the special case decided FORCED with its row, the rest left honestly UNTESTED with reversers. Residual **unchanged in kind** (the atom/slot (ii) stays OWED; nothing here supplies any field): the new content is the dependency map itself, as a filter.
2. **What traction held?** Six required figure lines quoted verbatim before verdicts (§4) with six strain tests and the one-pool cap; routes bound as ordinary terms before scoring (§3.2, Fig 5 discipline via W2/W3); decision rule fixed before scoring (§3.3) with the conjunction trap explicitly refused; every FORCED edge anchored to a named banked row, every INDEPENDENT to a stated schema argument or TOY instance, every UNTESTED to the absence of a deciding row plus its reverser. Refused terms with what refused them: atom-conjunction as forcing (§3.3 rule); Fig 8 metaframe scope as impossibility (Fig 8 :40-41); gate-check = BO check (§8 identification 2); CV edges re-scored under route names (§8 identification 6).
3. **What is still open, what would close it?** 12 field edges + R3 UNTESTED. Closers are already-registered rooms or new formalizations, per edge in §10: the GC-1 build (U3/U4/U7/U8 and R1/R2 at build grade), GC-3's gate table (I1/I2/I7 and the single-field re-reading of I3–I6/I8), a limit-variant formalization (L1/L3/L6/L7/L8, L5's scope), a descent-supply row (would reverse R4's premise). Nothing here closes any of them; no edge verdict is a receipt (Fig 9 :60).
4. **What did the aggregate surface (unbundled, never summed)?** (a) R-U forces no general field in the opened bank — its ∀`n` step is schema-independent of carrier/wf/descent/check at general grade, and its lift-step edges sit UNTESTED, which is exactly GC-1's own TOY-SCHEMA fence restated as edges; (b) R-L's forced cluster is precisely Law 2 (wf + bond + descent) — the limit's exhaustion engine typed at general grade; (c) atom-import's forced cluster is precisely CD's choke sentence — Law 1 fusion plus descent, check, priced actions; (d) the only derived route→route forcing is L→I, and it is forced *through* the descent edge, not beside it; (e) uniformity and import are schema-independent of each other and of the limit route (R1/R2/R5/R6) — the three routes are not a chain; (f) every agreement among CB/CC/CD/BO rows is one evidence pool (Fig 2 :40), so the clusters locate the wall without corroborating any impossibility. Six readings, never merged into "the lifts are circular" as a single verdict.
5. **Each one's status?** *Must remain true:* the verbatim tether and its scope fences (Fig 9 :60, Fig 8 :39/:40-41, Fig 6 :21/:23, Fig 2 :40); BO corrected typings; the route ceiling; two grades unmerged; UNTESTED ≠ no-edge; the decision rule. *Possibly true:* any supply reverser in §6/§8 (a general-grade field from an unopened closure; a non-Law-2 limit form; a GC-1/GC-3 landing moving its edges). *Excluded:* any general impossibility/circularity theorem beyond the map; any existence claim for a field; any grade merge (TOY instance → general field); any P/NP claim; any kernel build here; any averaging of the 24+6 edges into a score.
6. **Which is a room?** None new opened by this pass. The testable leftovers belong to already-registered rooms (GC-1 build; GC-3 hunt) plus one possible future formalization room for non-descent limit variants — named in §10 as edges, not opened here. Re-opening BO/CC/CB/CD/GB/FB/CV would be repetition (failure 5).

---

## 10. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure?** Refused — the three routes are defined in §3.2 before scoring, with their mechanisms distinguished from the fields they might supply; isomers (gate-check/local-check/toy-checker vs BO `check`; price functions vs general price) are named in §8 and never identified. No banked closure is re-run under a route name.
2. **Anchor read too narrowly?** Refused — anchors are the full BO field types at general grade (all-PPT, violation-side, unbounded, unsummed) fixed in §3.1 before scoring; TOY instances (GB-3 fold/check/witness) are read at their declared grade and labeled forms/isomers, never silently promoted or silently excluded.
3. **Inert vocabulary?** Refused — every operative term cites its decider: FORCED/INDEPENDENT/UNTESTED (§3.3 rule), Law 1/Law 2/choke (W2/W3/W4), isomer (identification 2), filter-not-verdict (Fig 9 :60), NOT FOUND/NOT SEARCHED (Fig 8 :39). Delete any and an edge loses its anchor.
4. **Descriptive pricing?** Refused — no price is claimed anywhere; `price`-field edges rest on banked rows (CD choke sentence for I8; GC-1's named-functions fence for U8 UNTESTED) with bits/actions never summed and no scalarization introduced.
5. **Repetition as traction?** Refused — one document pass; GB-1/GB-3/FB/CC/CB/CD/CV/BO are cited once each with run numbers (§5), not re-run as reach; GC-1/GC-3 are cited as OPEN registrations, their future landings named as reversers, not borrowed as results.

---

## 11. NEXT PIECE — which edges future rooms could test

Per untested or scoped edge, the room that could move it (none opened here; GC-1 and GC-3 are already registered):

- **GC-1 build (registered, OPEN)** — tests the R-U row at TOY-SCHEMA grade: U3 `capture` (does the per-`n` fold land as defined?), U4 `bond` (is separation computed from graph data across `n`, per its tautology guard?), U7 `exhibit`, U8 `price` (do the named bound/price functions exist as functions of `n`?). A landing moves these from UNTESTED to schema-decided at toy grade; the general-grade lift step remains a separate edge-decision needing a row at grade.
- **GC-3 import hunt (registered, OPEN)** — tests I1 `carrier`, I2 `wf`, I7 `exhibit` per candidate gate, and re-reads I3–I6/I8 under the single-field reading (§8 identification 1): a candidate supplying, e.g., bond alone would flip I4's single-field reading without touching the atom-import reading.
- **A limit-variant formalization (future room, not registered)** — tests L1 `carrier`, L3 `capture`, L6 `check`, L7 `exhibit`, L8 `price`, R3 (L→U), and the scope of L5: formalizing a compactness/diagonal limit would decide whether L2/L4/L5 bind all limit forms or only the Law-2 descent form. Until then L5's NO-other-form claim is NOT SEARCHED, never ABSENT.
- **A descent-supply room (BO §5's named untried field; BP/BQ/BT lineage)** — tests supply, not forcing: a banked general violation-side descent would reverse R4's derived premise (L needs import) while leaving L5's forcing intact — forcing and supplying are different edges, kept apart throughout.
- **A uniform-vs-import bridge row (future)** — tests R2's lift reading: whether the ∀`n`⇒general step (U3/U4) is itself an import-shaped step. No banked row raises it today.

Until one of those lands, the map stands as scoped: CIRCULARITY-MAPPED-IN-OPENED-SOURCES, per-edge, no existence/impossibility beyond the map.

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. TWO GRADES NEVER MERGED. NOT FOUND / NOT SEARCHED NEVER ABSENT. NO IMPOSSIBILITY STAMPED. THE KERNEL IS THE ARBITER.
