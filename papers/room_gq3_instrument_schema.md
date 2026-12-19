# ROOM GQ-3 — forall-n instrument schema (tuple-complete at toy-schema grade): TOY build → INSTRUMENT-SCHEMA-PROVED-TOY-SCHEMA

**Said first:** schema completeness at toy-schema grade is NOT the general atom. The landing below is stamped TOY-SCHEMA only, with the G4 shadow mandatory: the ∀n theorem ranges over per-n finite classes `Fin (n + 1)` of honest masks on `n + 2` points — finite ∀ ≠ class ∀, and toy-schema tuple-complete ≠ general atom. General slot (ii) stays OWED (R3); nothing here fills it. The kernel is the arbiter.

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no circuit lower bound attempted or banked (ROUTE CEILING); the two grades (TOY-SCHEMA / general) are NEVER merged; every conditional premise stays formally open; NOT FOUND / NOT SEARCHED are never ABSENT (Fig 8 :39); this file writes ONLY its own artifact plus `lean/InstrumentSchemaToy.lean` (+ its `.olean`); it appends to no record and commits nothing; scratch under `C:/Users/Admin/Documents/PvNP-thread/gq3/` only. The main session independently recompiles + hash-verifies before any PAID stamp.

---

## 1. FIVE-LINE HEADER (verbatim from `papers/room_registrations.md`, ROOM GQ-3)

## ROOM GQ-3 - forall-n instrument schema build (tuple-complete at toy-schema grade)

- DECIDES: ONE Lean build generalizing ComposedInstrumentToy (GL-1 row 39, Fin 8) to a forall-n schema: for every n, an instrument instance (sample class, Q predicate, universal property over the class, exhibited violator outside, non-producing verifier seat) with EXACT bit/action cost functions of n stated in the theorem. Outcomes named BEFORE search: (a) INSTRUMENT-SCHEMA-PROVED-TOY-SCHEMA - kernel-checked forall-n packaging (axiom profile named, 0 sorryAx target); (b) INSTRUMENT-SCHEMA-REFUTED - a named n breaks the packaging (checked counterexample); (c) INSTRUMENT-SCHEMA-NOT-BUILT - priced obstruction. Gates: G1 distinct (forall-n schema closure vs row-39 single Fin-8 instance and vs GC-1 discipline separation); G2 outcomes differ; G3 distinct (no Fin-8 instance re-run as traction); G4 shadow stated (toy-schema tuple-complete != general atom; finite forall != class forall). FENCES: TOY-SCHEMA stamp every claim; two grades never merged; route ceiling; no P/NP claim; main session independently recompiles + hash-verifies before PAID. HONEST CEILING before search: one of three stamps at toy-schema grade.
- HOURS: medium (induction packaging; GC-1 precedent form).
- PRIOR CASE: GL-1 rows 32/39 toy instruments, GC-1 1724 forall-n form, taxonomy required tuple (Run 1783 S12), GQ-1 watch.
- ANALOGUE: one instrument blueprint, every size cut from it [actors / currency / anchor = schema passes / tuple completeness per n / finite classes].
- LIMIT: lean/ build discipline; scratch under C:/Users/Admin/Documents/PvNP-thread/ only; no claim.
- Closure searched: forall-n instrument packaging alone.
- Atom hoped for: toy-schema tuple-complete instrument, never the general atom.
- Artifact: `papers/room_gq3_instrument_schema.md` (+ lean/InstrumentSchemaToy.lean).
- Status: REGISTERED / OPEN / UNBANKED.

Registration frame note: Rule 10 (scoped) and Rule 11 below are the Common Rules of the same registering document (`papers/room_registrations.md`, Common Rules 10–11, lines 2429–2430), applied in §4; the axis principle is the taxonomy grid rule of `papers/projection_taxonomy.md` §12 ("a candidate dies at the first axis it cannot complete at its claimed grade"), applied in §7.

---

## 2. HONEST CEILING — the three outcome stamps, named BEFORE results

Declared before any theorem is reported, so whichever branch fires is the expected shape of the landing and none is retro-fitted:

- **(a) INSTRUMENT-SCHEMA-PROVED-TOY-SCHEMA** — kernel-checked ∀n packaging at toy-schema grade: per-n finite class, Q predicate per n, universal property over the class, exhibited violator outside with exact error/optimum gap, non-producing verifier seat, exact `bits(n)` / `actions(n)` as theorems, capstone packaging all per n; axiom profile named, 0 `sorryAx` target. TOY-SCHEMA stamp on every claim.
- **(b) INSTRUMENT-SCHEMA-REFUTED** — a named `n` breaks the packaging (checked counterexample: some member violates Q, or the violator satisfies Q, or a cost formula fails at that `n`).
- **(c) INSTRUMENT-SCHEMA-NOT-BUILT** — priced obstruction receipts (the build stalls at a named formalization step, in scratch-verified form), distinct from NOT FOUND.

**A ≠ B check (Rule 11).** The three outcomes lead to three different next moves (§11: full-mask-space characterization / landed negative with reverser / obstruction-receipts-only), so the A = B guard does not trigger and the build runs. Each branch is checkable against the kernel receipts alone.

**Gates (Rule 11).** G1 distinct: forall-n schema closure vs the row-39 single Fin-8 instance (cited, §5, never imported) and vs GC-1's discipline separation (GC-1 separated two disciplines on one graph family; this room packages Q + violator + verifier per n — different closure). G2 outcomes differ (§11). G3 distinct: no Fin-8 instance re-run as traction — the file imports only Mathlib (§8) and proves by induction on `n`, not by `decide` over a finite class. G4 shadow: toy-schema tuple-complete ≠ general atom; finite ∀ ≠ class ∀ (§7 stamps every axis with its general-grade gap nested).

---

## 3. CENSUS — formalization named BEFORE results (binding parameterization)

Named here, before any result is reported, so the packaging cannot be retro-fitted to whatever compiles. Kernel-cleanest following GC-1: per-n finite class, Q per n, induction on `n` / on the error bound, list-based cardinality, decidable bases (Nat equality, Bool), no `Finset`, no `Fintype.card`.

- **Parameter:** `n : Nat`, every `n` including `0`. Domain `domainSize n := n + 2` points indexed `0, …, n+1` (point `0` and last point `n+1` distinct at every `n`).
- **Sample class per n:** `Fin (n + 1)`, enumerated by `classList n := List.finRange (n + 1)`, `classCard n := (classList n).length = n + 1`. Member `i` indexes the honest mask below by its extra revealed point `i.val`. `Fin (2^k)` was considered and rejected as kernel-heavier (bit extraction from an index) with no stamp gained: the class here is the `n + 1` honest masks, not all `2^(n+2)` masks.
- **Objects (masks):** `Nat → Bool`, `true` = revealed; only points `< n + 2` are read by the error count.
  - `honestMask n i j := decide (j = 0 ∨ j = n + 1 ∨ j = i.val)` — reveals point `0`, the last point, and point `i.val`.
  - `violatorMask n j := decide (j = n + 1)` — reveals ONLY the last point.
- **Machines / target:** `allTrueMachine := fun _ => true` (the target table), `allFalseMachine := fun _ => false`.
- **Learner:** `learner n M` reads `M 0` once (`match M 0`): `true` → `allTrueMachine`, `false` → `allFalseMachine`.
- **Error / optimum:** `countDisagree P k` recurses on `k`, counting points `< k` where `P` is not `true`; `err n P := countDisagree P (domainSize n)`; `optimum n := err n allTrueMachine`.
- **Q per n:** `Qn n M : err n (learner n M) ≤ optimum n` — stated without naming the class (the ComposedInstrumentToy shape, slot (i) at toy grade).
- **Universal property:** `qUniversal : ∀ n i, Qn n (honestMask n i)` — one statement for all `n`, proved from `err_learner_honest` by induction-backed count lemmas, never by per-`n` `decide`.
- **Violator:** `violatorMask n`, with the gap stated BEFORE search as a theorem to prove or refute: learner error exactly `n + 2`, optimum exactly `0`, gap exactly `n + 2` (`gap_exact`), and outside the class because `violatorMask n 0 = false` while `honestMask n i 0 = true` for every `i` (`witnessOutsideClass`).
- **Verifier seat (no constructor/authoring op):** `verifierCheckUniversal n p i := p i` — applies a supplied universal object `p` at member `i`; the definition contains no enumeration, synthesis, or proof-producing operation (ComposedInstrumentToy shape). `verifierViolationCheck n := decide (optimum n < err n (learner n (violatorMask n)))` computes the violator's gap and authors no universal object; it never references `qUniversal`.
- **Exact costs (declared encoding, stated before results; bits ‖ actions never summed, Run 1493):**
  - `bitsPerMask n := domainSize n = n + 2` (1 bit per mask entry);
    `bitsClassTable n := classCard n * bitsPerMask n`;
    `bits n := bitsClassTable n + bitsPerMask n + bitsPerMask n` (class table + violator mask + target table). Intended theorem: `bits n = (n + 3) * (n + 2)`.
  - `actionsLearner n := 1` (one `M 0` read); `actionsErr n := countSteps (domainSize n)` where `countSteps k` recurses in lockstep with `countDisagree` (one point test per recursion step), intended theorem `countSteps k = k`, hence `actionsErr n = n + 2`; `actionsPerVerifierCheck n := 1` (one application `p i`); `actionsUniversal n := classCard n * actionsPerVerifierCheck n` (one supplied-object application per class member);
    `actionsViolation n := actionsLearner n + actionsErr n`;
    `actions n := actionsUniversal n + actionsViolation n`. Intended theorem: `actions n = 2 * n + 4`.
- **Capstone:** `instrumentSchema` packages, for every `n`, the universal property, the violation, outside-class membership, the exact gap, both cost formulas, the verifier application law, and the violation check — one theorem per `n`, ∀n. A minimal (ii)+(iii) pair is `toySchemaReceipt`.

**Question (residual in effect terms).** Does the ComposedInstrumentToy shape — universal Q over a finite class, fixed violator outside it, non-producing verifier, in one package — survive uniformization to every `n` with exact costs, or does some named `n` break the packaging? Posed per `n` and per object slot, never averaged.

---

## 4. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 14 :61-88** —
  > The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes.
  > ONE WEB, TWO INSTRUMENTS, TWO PROJECTIONS
  > THE WEB
  > one discrete node space; one budget;
  > one canonical check. No order, no
  > single path through it: a web.
  > No canonical order. No single path.
  > The readings project it; none of them
  > is it. (the mapping is a web, not a tree)
  > THE PATH - the function-arrangement's projection
  > a function on the nodes, one successor,
  > carrying a well-founded ranking. The
  > budget spends along the ranking.
  > forced gradient; no branching; the
  > potential contracts toward the sink.
  > the discarded branching re-enters
  > as the un-ranked remainder.
  > the forced reading
  > THE TREE - the relation-arrangement's projection
  > a relation on the nodes, many
  > successors, acceptance existential
  > over the branches. The verifier is
  > canonical; the search is not.
  > relational branching; existential over
  > the branches; the verifier smooth, poly.
  > the branching reading
  > The difference lives in the reading, not in the nodes: the two projections are the same web,
  > and the complementarity is the instruments’ independence.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
- **Fig 10 :42-44** —
  > A verifier that can reconstruct the claim cannot verify it.
  > Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues
  > none.

**Strain tests.** Fig 14 :61-88 governs complementarity of two readings of one web; it is not stretched: this schema is not the web, and its Lean ∧-packaging of Q + violator + verifier at toy grade is NOT a one-pass composition holding both readings at preserved cost (R14-1 stays open at general grade, §7 cost axis). What transfers is only the packaging discipline — one instrument named per reading, discards named (§7 discarded axis), verifier canonical and non-authoring — at TOY-SCHEMA grade. Fig 9 :60 governs the filter/witness split: `bits`/`actions` counts are the budget (filters); the kernel theorems (`qUniversal`, `qViolated`, `gap_exact`, `instrumentSchema`) are the witnesses — no count hands down a verdict. Fig 8 :39 governs every negative here: had branch (b) or (c) fired, the result would scope to this named parameterization at toy grade, never ABSENT in general. Fig 10 :42-44 governs the verifier seat, with one honest strain: `verifierCheckUniversal` is non-producing by inspection of its one-line definition (`p i`, no authoring operation) — a facsimile of the seat at toy grade, in the ComposedInstrumentToy shape; it does not prove any meta-claim that a general checker cannot reconstruct a claim. The seat is the function; the file's own proof script authored `qUniversal`, exactly as at Run 1553, and the two are never confused.

**Rule 10 (scoped) and Rule 11, applied.** Rule 10 (Common Rules): dependency-forced consequences exhibit necessity, never possession, but "a genuine exhibition (type-instance whose invariants force the outcome, kernel-checked at stated grade with definitions matched) IS supplied at that grade/model". Outcome (a) below is therefore stamped **SUPPLIED-AT-TOY-SCHEMA-GRADE** — a structural exhibition whose definitions match the registration's instance slots at toy grade — explicitly NOT DEP-FORCED and NOT supplied at general grade. Rule 11: the room passed the Tether gates (distinct closure, A≠B checkable, fifth-failure distinctness in §10, G4 shadow in §2/§7) before the build ran.

**One pool, not two witnesses (Fig 2 :40).** The domain, masks, learner, error count, class, Q, violator, verifier, and both cost functions all draw on one finite pool per `n` (the same `n + 2` points and mask bits). Their internal agreement (honest error = optimum) is one witness, not independent corroboration at each `n`; external corroboration is only the banked rows in §5, cited not re-run. The kernel compile anchors the toy claim only.

---

## 5. WORLD — banked rows (cited, NOT re-run)

- **ComposedInstrumentToy, Run 1553** (`papers/room_ah_composed_receipt.md`, `lean/ComposedInstrumentToy.lean`, OLEAN `88186962402F6421`): `qUniversal : ∀ i : Fin 8, Q (honestMask i)` by one `decide`; `qViolated` at the x=6 `witnessS` (error 4 > 2, matched to `ExtrapolationToy.partial_slack_real`); `verifierCheckUniversal` applies a supplied object, never authors it; capstone `composedInstrument`; `[propext, Quot.sound]` on the capstones, 0 `Classical.choice`, 0 `sorryAx`; TOY grade only. **Cited as the Fin-8 shape this build generalizes. It is not imported and not re-run as traction (G3):** this file's learner/masks are newly defined for general `n` and proved by induction.
- **GC-1 uniform family, Run 1724** (`papers/room_gc1_uniform_family.md`, `lean/UniformFamilyToy.lean`, OLEAN `6A2B5D82A7507C8C`, 1,102,104 bytes, 51 audited theorems, 0 `Classical.choice`, 0 `sorryAx`): one process family, same fold construction per `n`, bound/price functions of `n` named before results, ∀n separation by induction, list-based formulation avoiding the Finset choice taint. **Cited for the ∀n build form (named-before-results functions, induction engine, per-coordinate prices, taint isolation in scratch) only;** its discipline-separation content is not re-proved here.
- **Projection taxonomy, Runs 1782/1783** (`papers/projection_taxonomy.md` §12): the required tuple for the supposed atom/instrument — discarded coordinate, residue fate, lineage, fiber, genesis, cost, plus selection state — with the grid rule that a candidate dies at the first axis it cannot complete at its claimed grade; "UniversalToy/ComposedInstrumentToy satisfy every axis at Fin-8 toy grade only". **Cited as the tuple this schema instantiates at toy-schema grade (§7), never merged upward.**
- **Two currencies, Run 1493** (`lean/TwoCurrencies.lean`): no faithful scalarization of the bits/actions product order. This room's price grammar is that row applied: `bits(n)` and `actions(n)` per-coordinate, never summed.
- **GL-1 rows 32/39** (Run 1763 inventory): row 32 UniversalToy (8 oracles, one uniform proof object, non-producing verifier), row 39 ComposedInstrumentToy above. Cited at TOY grade only; no general-grade cell is discharged by them.

World corroborates only; a conflict would send us back to the census, never flip a figure verdict. No banked row above is re-screened as reach for GQ-3's question, and none is re-run.

---

## 6. PER-OBJECT CENSUS (actor / currency / anchor; per object, never averaged)

| object | actor | currency | anchor | status (TOY-SCHEMA) |
|---|---|---|---|---|
| honest class at n (`Fin (n+1)`, `classList n`) | the schema | bits `(n+1)(n+2)` (class table) | `classCard n = n+1` | held — `classCard_formula` |
| Q per n (`Qn n M`) | the learner predicate | — (statable without naming the class) | `err ≤ optimum n` | held — defn §3 |
| universal property | the prover term `qUniversal` | actions `n+1` to check (one application per member) | ∀n ∀i, Q holds | held — `qUniversal`, `err_learner_honest` |
| violator (`violatorMask n`) | the fixed witness | bits `n+2` (mask) ‖ actions `n+3` to check (1 read + `n+2` tests) | error `= optimum + (n+2)`, outside class | held — `qViolated`, `gap_exact`, `witnessOutsideClass` |
| optimum | the all-true machine | bits `n+2` (target table) | `optimum n = 0` | held — `optimum_eq_zero` |
| verifier seat | the checker (applies, never authors) | actions `1` per check | supplied `p`, applied at `i` | held — `verifierCheckUniversal`, `verifierCheckUniversal_apply` |
| violation checker | the checker (computes gap) | actions `n+2` point tests inside `err` | Bool accept at every n | held — `verifierViolationCheck_true` |
| price grammar | the measurer | bits `(n+3)(n+2)` ‖ actions `2n+4`, unsummed | per-coordinate exact functions | held — `bits_formula`, `actions_formula` |

Partition: the class, Q, the universal proof, the violator, the optimum, both verifier faces, and the two currencies are separate rows; no averaging into "the schema (mostly) works".

---

## 7. REQUIRED-TUPLE STAMPS (taxonomy §12 axes at toy-schema grade; general gaps nested)

The schema instantiates the §12 required tuple **at toy-schema grade only**. Per the axis principle, it dies at the first axis it cannot complete at the *general* grade (genesis/discarded, below) — that death is stated, never averaged away:

| axis (§12) | TOY-SCHEMA instantiation (held) | general grade (nested gap) |
|---|---|---|
| discarded coordinate | Named discards: `err` counts only points `< n+2`; the learner reads only `M 0`. Discarded detail re-enters as the violator residue (error `n+2`). | "None binding, jointly covering both readings" NOT instantiated — OWED general. |
| residue fate | Remainder-carried at toy grade: violator mask + exact count `n+2` carried in the capstone at every `n` as composable state (Fig 13 :88-89 shape). | Remainder-carried across general crossings NOT claimed. |
| lineage | Lineage-carrying at toy grade: proof terms + full axiom audit + OLEAN hash + this artifact (Fig 13 :127-130 shape); verifier keeps the supplied term, strips checker authorship (slot viii shape). | Proof-term lineage over an algorithm class NOT claimed. |
| fiber | Verdict-stable many-to-one at toy grade: all `n+1` honest masks map to Q-true (error = optimum 0); violator exhibited outside the fiber, Q-false. | Verdict-stable fiber over the general algorithm space NOT claimed. |
| genesis | **Minted at toy-schema grade only** (facsimile minting; SUPPLIED-AT-TOY-SCHEMA under scoped Rule 10). | Exhibited-general / imported-with-definitions-matched NOT instantiated — the general genesis stays OWED; this is the first axis where the general-grade candidate dies. |
| cost | Priced per-coordinate at toy grade: `bits n = (n+3)(n+2)`, `actions n = 2n+4`, theorems, never summed. | R14-2 general finding-out cost NOT closed. |
| selection state | Contact-selected at toy grade by the learner's `M 0` read (ground/setup here-now = the reveal bit at 0). | General contact-selection rule NOT claimed. |

**G4 shadow (restated):** tuple-complete at toy-schema grade ≠ general atom completing the tuple; finite ∀ over `Fin (n+1)` ≠ ∀ over a class. Slots (iv)/(v) (non-natural, non-relativizing) are structural-at-toy / OWED-at-general, as at Run 1553 — no stamp here discharges them generally.

---

## 8. BUILD + PER-n DISPOSITION + COST TABLE

**Build:** `lean/InstrumentSchemaToy.lean` (single file, 14,505 bytes; namespace `InstrumentSchemaToy`). **Exact imports: `import Mathlib.Tactic` only** — no other import, nothing imported from ComposedInstrumentToy / UniversalToy / ExtrapolationToy / UniformFamilyToy. Header options: `autoImplicit false`, `maxHeartbeats 100000000`, `maxRecDepth 5000000`, linters `unusedVariables`/`defProp` off (ComposedInstrumentToy/GC-1 precedent). `#print axioms` audit at the file's bottom over every declaration (24 defs + 26 theorems = 50). Compiled by this pass in `PvNP-Lean/lean`:

- `lake env lean -o InstrumentSchemaToy.olean InstrumentSchemaToy.lean` → **EXITCODE 0**; recompiled twice more within this pass, **hash-identical** each time. The main session still independently recompiles + hash-verifies before any PAID stamp (per registration fences).
- **OLEAN size 213,608 bytes; SHA256-16 `91BE03EB1E60D75D`** (full SHA256 `91BE03EB1E60D75DB863F3C88EDC9783ABA8E7FAA8641FAF62106F0B5C71B32C`).
- **Axiom audit (50 audited declarations):** 28 axiom-free (all 24 defs, plus theorems `domainSize_eq`, `honestMask_zero`, `violatorMask_zero`, `verifierCheckUniversal_apply`), 18 `[propext]`, 4 `[propext, Quot.sound]` (`qViolated`, `verifierViolationCheck_true`, `instrumentSchema`, `toySchemaReceipt`); **0 `Classical.choice`, 0 `sorryAx`**. Build-process note (GC-1 precedent): the first scratch draft proved `honestMask_zero`/`violatorMask_zero` by `simp [honestMask]`, which pulled `Classical.choice` into those two theorems and everything downstream; the taint was isolated in scratch (`C:/Users/Admin/Documents/PvNP-thread/gq3/`) and removed by term replacements (`rfl` — kernel reduction of the `decide` on `Nat` equality), after which the audit above holds. The tainted probe was discarded in scratch, not counted as reach. No `Fintype`/`decide`-over-a-class instance is used anywhere; the only `decide`s are the computable Nat/Bool equality tests inside the mask and checker definitions, and the ∀n engine is induction (`countDisagree_allTrue`, `countDisagree_allFalse`, `countSteps_eq`), never a finite `decide` over `n`.

**Dispositions (per n; every statement ∀n over toy predicates at TOY-SCHEMA grade).**

- **Class — `n+1` honest members at every n: HELD.** `classCard_formula : classCard n = n + 1` (list-based, `List.length_finRange`).
- **Universal property — Q at every honest member, every n: HELD.** `honestMask_zero` (axiom-free `rfl`) → `learner_of_true` → `err_learner_honest : err = 0` → `qUniversal : ∀ n i, Qn n (honestMask n i)` against `optimum_eq_zero`.
- **Violator — ¬Q with exact gap, every n: HELD.** `violatorMask_zero` (axiom-free `rfl`) → `learner_of_false` → `err_learner_violator : err = n + 2`; `qViolated : ∀ n, ¬ Qn n (violatorMask n)`; `gap_exact`: violator error `= optimum n + (n + 2)`, honest error `= optimum n`, difference `= n + 2`.
- **Outside the fiber — every n: HELD.** `witnessOutsideClass : ∀ n i, violatorMask n ≠ honestMask n i` (the two masks differ at point `0`), so universal proof and violation never contradict — the slot (ii)/(iii) shape at toy scale.
- **Verifier — non-producing, every n: HELD.** `verifierCheckUniversal n p i := p i` with `verifierCheckUniversal_apply` (axiom-free `rfl` law); `verifierAcceptsUniversal` accepts the supplied `qUniversal` object by application only; `verifierViolationCheck_true` (Bool accept at every n) computes the gap without referencing `qUniversal`. No constructor/authoring operation occurs in either verifier definition (Fig 10 strain, §4).
- **Costs — exact functions of n: HELD.** `bits_formula`, `actions_formula`, `actionsErr_formula` (§3 table below).

**Per-n disposition table (generic n; values are the ∀n theorems instantiated, at TOY-SCHEMA grade).**

| object at parameter n | count / error | Q verdict | verifier |
|---|---|---|---|
| honest members `i : Fin (n+1)` | `n+1` members; learner error `0 = optimum n` each | true, all members (`qUniversal`) | accepts supplied `p` at each `i` by application |
| violator `violatorMask n` | learner error `n+2 = optimum n + (n+2)` | **false** (`qViolated`); gap exactly `n+2` | violation checker accepts (Bool true) |
| membership | violator `≠` every honest member | outside the universally-certified class | — |
| totals | domain `n+2` points; class `n+1` | agree on class, part at violator, every n | — |

At `n = 0` this reads: class `Fin 1` (1 honest mask), domain `{0, 1}`, honest error `0`, violator error `2`, gap `2` — the ∀n theorems at `n = 0`, not a separate finite check. Branch (b) (a named `n` breaking the packaging) is thereby refuted at every `n` by the same ∀n statements; its reverser would be a concrete `n` with a member violating Q or a cost formula failing, neither of which the ∀n proofs leave room for under these definitions.

**Cost table (per-coordinate; bits ‖ actions never summed; TOY-SCHEMA).**

| object / check at n | bits (1 bit per mask entry) | actions (point tests / applications) |
|---|---|---|
| class table (`n+1` honest masks) | `(n+1)(n+2)` | — (static table) |
| violator mask + target table | `(n+2) + (n+2)` | — (static tables) |
| **bits(n) total** | **`(n+3)(n+2)`** (`bits_formula`) | — |
| universal check (apply supplied `p` at all members) | — | `(n+1) · 1 = n+1` (`actionsUniversal`) |
| violator check (learner + error count) | — | `1 + (n+2) = n+3` (`actionsViolation`: `actionsLearner + actionsErr`, `actionsErr_formula`) |
| **actions(n) total** | — | **`2n+4`** (`actions_formula`) |

Exact functions named: `classCard n = n+1`, `bits n = (n+3)(n+2)`, `actionsErr n = n+2`, `actions n = 2n+4` — all theorems (`classCard_formula`, `bits_formula`, `actionsErr_formula`, `actions_formula`), all `[propext]`, 0 choice. The counts are budget (Fig 9 :60): they price the schema's tables and checks; the verdicts above are the kernel theorems.

**VERDICT: (a) INSTRUMENT-SCHEMA-PROVED-TOY-SCHEMA** — equivalently SUPPLIED-AT-TOY-SCHEMA-GRADE under scoped Rule 10 (§4). For every `n`: finite class `Fin (n+1)`, Q per `n`, universal property over the class, exhibited violator outside with exact gap `n+2` over optimum `0`, non-producing verifier seat, exact bit/action cost functions — packaged in the capstone `instrumentSchema` (∀n, ∧-packaged per n), kernel-checked EXIT 0 with the audit above. Branches (b) and (c) did not fire: no named `n` breaks the packaging (not b, by the ∀n theorems); the build landed clean (not c). NOT FOUND is never ABSENT (Fig 8 :39): every claim is scoped to the toy predicates and the §3 parameterization — finite ∀ ≠ class ∀, toy-schema tuple-complete ≠ general atom, no general slot (ii) supplied, no P/NP scope transfer, toy labels only.

---

## 9. SIX-QUESTION AUDIT

1. **Start:** the question "does the Fin-8 composed shape uniformize — per-n class, Q, violator, verifier, exact costs, ∀n?" → now one ∀n capstone with exact per-n dispositions and cost theorems; residual localized to the general-grade tuple axes (§7 genesis/discarded), never averaged away.
2. **Traction:** five Tether passages quoted verbatim before verdicts (§4: Fig 14 :61-88, Fig 9 :60, Fig 8 :39, Fig 2 :40, Fig 10 :42-44); ComposedInstrumentToy/GC-1/taxonomy/TwoCurrencies precedents opened and cited, none re-run (§5); one file built and compiled EXIT 0 three times, hash-identical; the first draft's `Classical.choice` carrier (`simp` on the mask-zero goals) isolated in scratch and removed by `rfl` term proofs (§8).
3. **Open:** the full-mask-space characterization (branch-a next piece, §11); anything at general grade (not searched, never ABSENT); slots (iv)/(v) at general grade.
4. **Aggregate (unbundled):** class `n+1` members; Q true at every honest member and false at the violator, every `n`; gap exactly `n+2` over optimum `0`; violator outside the class at every `n`; verifier applies supplied objects only, 1 action per check; bits `(n+3)(n+2)` ‖ actions `2n+4` as functions of `n`, unsummed; no averaging into "the schema works (mostly)".
5. **Statuses:** MUST-REMAIN-TRUE — Fig 14 :61-88 complementarity (no one-pass general composition claimed), Fig 9 :60 filter≠witness, Fig 8 :39, Fig 2 :40 one-pool cap, Fig 10 :42-44 non-producing seat shape, scoped Rule 10, Rule 11 gates, axis principle (general-grade death at genesis/discarded), Run 1493 unsummed grammar, two-grade fence, TOY-SCHEMA ≠ general atom; POSSIBLY TRUE — the full-mask-space Q characterization (next piece, branch a); EXCLUDED — (b)/(c) stamps for this build, tuple-complete at general grade, general slot (ii), any P/NP scope transfer, any claim beyond the toy predicates at any `n`.
6. **Rooms:** none new opened by this pass; NEXT PIECE per branch below is the only pull (GQ-1 watch, GQ-2/GQ-4/GQ-5 stand registered separately, untouched here).

---

## 10. FIVE-NAMED-FAILURES CHECK

1. **renamed closure** — refused: the ∀n schema closure is distinct by definition and by theorem shape from the Fin-8 instance (cited §5, not imported, no `decide` over a fixed class) and from GC-1's discipline separation (different predicates: Q/optimum/violator/verifier vs pLike/npLike bounds); the parameterization, cost functions, and gap were fixed in §3 before results, and per-n dispositions show agreement on the named class and parting at the named violator at every `n`.
2. **anchor read too narrowly** — refused: the anchor is Q-vs-optimum per mask at parameter `n`, read at full width (every honest member, the violator, outside-class membership, both verifier faces, both cost coordinates); error-count steps are named separately from applications, not silently accepted as the same currency.
3. **inert vocabulary** — refused: "schema", "honest class", "violator", "optimum", "non-producing verifier", "bits(n)/actions(n)" are each demanded as decidable/provable definitions (`honestMask`/`violatorMask`, `learner`, `countDisagree`/`err`, `Qn`, `verifierCheckUniversal := p i`, `bits`/`actions` recursions) and proved or computed by named theorems, never used decoratively; every stamp carries its TOY-SCHEMA qualifier.
4. **descriptive pricing** — refused: bits and actions are measured as exact FUNCTIONS OF n under a declared encoding (1 bit/entry; 1 read + 1 test/point + 1 application), proved as `bits_formula`/`actions_formula` — never summed into one score; no scalarization appears anywhere in §8.
5. **repetition as traction** — refused: this is one build pass on one outcome boundary; the Fin-8 receipt is cited once with its scope (§5), not re-run, and GC-1's ∀n form is borrowed as discipline, not re-derived as reach; scratch probes (choice-taint isolation) were discarded for the landed `rfl` formulations, not counted.

---

## 11. NEXT PIECE (per outcome branch)

- **Branch (a) — TAKEN: INSTRUMENT-SCHEMA-PROVED-TOY-SCHEMA (SUPPLIED-AT-TOY-SCHEMA-GRADE).** Next single piece: the full-mask-space characterization at the same toy grade — replace the named honest class `Fin (n+1)` by ALL masks over the `n+2` domain points (enumerated as lists/`Fin (2^(n+2))` bit patterns, declared before the build) and prove, as one theorem family over the same learner/error definitions, that `Qn n M ↔ M 0 = true` for every mask, with the violator block exactly the `2^(n+1)` masks with `M 0 = false` (error `n+2` each) and the class block exactly the `2^(n+1)` masks with `M 0 = true` (error `0` each). That converts this room's named-class universal into a full-space census at toy grade (still finite ∀ ≠ class ∀, still filling no general slot, still no P/NP scope) and prices the class-table bits lift from `(n+1)(n+2)` to `2^(n+1)(n+2)` honestly.
- **Branch (b) — not taken.** Had a named `n` broken the packaging, the next piece would have been the landed negative with its reverser (the checked counterexample at that `n` and what definition change would have to be named before any new search). Closed by the ∀n theorems (`qUniversal`, `qViolated`, `gap_exact`, cost formulas); reopening requires differently declared definitions, named before any new search — not a reinterpretation of this toy.
- **Branch (c) — not taken.** Had the build stalled, the next piece would have been DZ-pattern kernel-checked obstruction receipts in scratch-verified form. The build landed EXIT 0 with clean audit; the fallback was held ready and unused (the first draft's choice taint was isolated and removed in scratch, §8, not banked as an obstruction).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM. TWO GRADES NEVER MERGED. TOY-SCHEMA FILLS NO GENERAL SLOT. FINITE ∀ ≠ CLASS ∀. NOT FOUND IS NEVER ABSENT. THE KERNEL IS THE ARBITER. MAIN SESSION RECOMPILES + HASH-VERIFIES BEFORE PAID.
