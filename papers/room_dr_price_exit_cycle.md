# ROOM DR — thread T2b: repair-dependency cycle in the price-exit register (candidate 3)

Status: WATSON pass / COMPLETE / UNBANKED. Artifact: `papers/room_dr_price_exit_cycle.md`. This file writes ONLY its own artifact; it appends nothing to the record, makes no commit, builds no kernel, and fires no falsifier. The main session stamps the landing. No scratch file was needed; any scratch would live under `C:/Users/Admin/Documents/PvNP-thread/` only.

Scope line, stated FIRST (before any analysis):

- **All exits are NAMED, not PAID.** CX fractional pad, CY kV refund, CZ buy-down are each a *named price*, each `...PRICE-NOT-FOUND`; DA is the exit floor, two-sided (`...NOT-DISCHARGED`). No exit was paid; F1 stays resolved NO; the bind holds (Runs 1634-1638, synthesis H7). A named price is not a paid price.
- **BUNDLE-ERASURE warns that "coupled" could be a label erasing independence.** The single word "coupled" can hide at least three distinct things here: (i) a genuine one-way dependence of CZ on CX/CY; (ii) a mutual back-edge that would make a real cycle; (iii) nothing more than three not-founds listed together. This pass SPLITS them per exit (Fig 14 :120, threads ledger §4 Run 1652) instead of inheriting the bundle.
- **T1 is RE-OPENED as PRIOR CASE, with the one-shape release held.** Run 1657 withdrew "one named-not-exhibited structure": convergence is ONE POOL (MUST REMAIN TRUE); the object is NOT ONE SHAPE. T1 is the object, T2 is the dependency among its repairs (§4 adjacency); pulling T2b must re-open T1, but this pass does not import a single "cycle object" and does not merge registers (CI's premise circularity is a structural ANALOGY to this repair cycle, not an identification — Run 1639 sharpening (3)).
- **Fences held intact:** NOT FOUND never ABSENT, NOT SEARCHED never ABSENT (Fig 8 :39); two grades never merged (NAMED/PAID, independent-not-found/dependent-not-found, one-way-dependency/mutual-cycle, structural-description/process-reading); no P=NP or P≠NP claim; no circuit lower bound (route ceiling); the kernel is the arbiter. Every verdict below is a status of READS over the opened/banked closure, never a claim about the mathematics.

---

## 1. FIVE-LINE HEADER (verbatim from `papers/room_registrations.md`, ROOM DR)

- DECIDES: WATSON resolution pass on ONE register of T2. THIS ROOM: the price-exit register — candidate 3's three exits coupled (CZ buy-down needs CX fractional pad OR CY kV refund; both NOT FOUND; DA exit floor). QUESTION: is the coupling a genuine dependency cycle among repairs, or three independent not-founds mislabelled as coupled? Per exit actor/currency/anchor, never averaged. FENCES: all exits NAMED not PAID; NOT FOUND never ABSENT, two grades never merged, no P/NP claim, route ceiling, kernel arbiter. RE-OPEN T1 as PRIOR CASE. HONEST CEILING before search: PRICE-EXIT-COUPLING-CONFIRMED-OR-INDEPENDENT-IN-OPENED-SOURCES with per-exit edges named; no existence/impossibility. A = B -> do not run it.
- HOURS: one document pass over banked rows; failures NOT SEARCHED never ABSENT.
- PRIOR CASE: CX 1636 / CY 1634 / CZ 1637 / DA 1635 [three exits + floor], synthesis 1638 H5 [exits coupled not parallel], threads ledger 1651/1657, route ceiling.
- ANALOGUE: three locked doors where each key is behind another door - or three doors with no key at all [actors / currency / anchor = CX/CY/CZ exits / paid prices / the coupling].
- LIMIT: no P!=NP claim, no circuit bound, no collapse, two grades never merged; no kernel build; scratch under C:/Users/Admin/Documents/PvNP-thread/ only.

Registration frame (verbatim): Closure searched = the price-exit coupling register alone. Atom hoped for = per-exit dependency disposition, never a receipt. Artifact = `papers/room_dr_price_exit_cycle.md`. Status at registration = REGISTERED / OPEN / UNBANKED.

---

## 2. HONEST CEILING (declared BEFORE search, held throughout)

Declared before any edge is disposed, so the scoped close is the **expected** outcome and is **not** an impossibility claim:

- **Expected close:** `PRICE-EXIT-COUPLING-CONFIRMED-OR-INDEPENDENT-IN-OPENED-SOURCES`, one disposition per exit and per named edge, with **per-exit edges named** — E1 CZ.buy-down → CX.fractional-pad; E2 CZ.buy-down → CY.kV-refund; E3 CZ.buy-down → zero-pads (no production); E4 DA.tight-at-3 → {CX, CY} price break; E5 the back-edge {CX, CY} → CZ (the edge a genuine mutual cycle would need); E6 the cross-edge CX ↔ CY. The negative is **informative**: it names exactly which junctions are dependent and which not-founds are independent.
- **No existence, no impossibility, no absence claim.** An edge NOT FOUND is never ABSENT; an unopened variant grammar or tail is NOT SEARCHED, never ABSENT (Fig 8 :39). Claiming the back-edge E5 impossible would be a forbidden P/NP-adjacent hardness claim; claiming a paid receipt would merge grades. Neither is done.
- **Fences cited, not re-run:** Runs 1634/1635/1636/1637 (the four sibling closures), Run 1638 H1-H7, Run 1639 sharpenings (1)-(5), Run 1096 (offset arithmetic, quantization, nondecreasing kV), threads ledger Runs 1651/1657/1658 (§4 BUNDLE-ERASURE / adjacency, §6 T1 one-shape release, the 1658 sharpenings), synthesis H5, Fig 9 :55-58, Fig 2 :40, Fig 6 :21/:23, route ceiling. None is re-derived here.
- **A ≠ B check.** The two registration outcomes are genuinely different acts. **(A)** A genuine dependency *cycle* among the three repairs: each repair presupposes another (e.g. CZ needs CX, and CX or CY in turn needs CZ), a closed loop with no exit. **(B)** Three independent not-founds mislabelled as coupled: each exit could be priced without reference to the others, "coupling" being a mere bundle label. A ≠ B; the room runs. **A third cell C is admitted by the ceiling and is what the census tests:** a genuine *one-way* dependency fan-in (CZ and DA draw on CX/CY) terminating in two independent not-found leaves — coupling confirmed in the H5 sense, circularity not established. Cell C is still "COUPLING-CONFIRMED-OR-INDEPENDENT-IN-OPENED-SOURCES with per-exit edges named"; it asserts neither existence nor impossibility.

---

## 3. QUESTION (in effect terms), said FIRST

**Question:** In the price-exit register alone, is the link among the three exits a genuine dependency **cycle** among repairs, or three **independent** not-founds mislabelled as coupled — disposed **per exit** (actor / currency / anchor, never averaged) and **per edge**?

The split that governs the whole pass (the registration's dichotomy refined to a trichotomy, inside the declared ceiling):

| | **A — mutual cycle** | **B — independent not-founds** | **C — one-way fan-in** |
|---|---|---|---|
| What it claims | each repair presupposes another; closed loop, no exit | three purchases, each self-contained; "coupled" is a bundle label | CZ/DA depend on CX/CY; CX and CY are independent leaves |
| What would settle it | a back-edge from CX or CY to CZ | no dependency edge at all between exits | forward edges E1-E4 present; back-edge E5 NOT FOUND |
| Where it lives | the registration's "genuine dependency cycle" horn | the registration's "three independent not-founds" horn | a refinement inside `COUPLING-CONFIRMED-OR-INDEPENDENT-IN-OPENED-SOURCES` |
| Verdict grade | NOT ESTABLISHED (E5 NOT FOUND, never ABSENT) | FALSE for CZ, TRUE for CX↔CY (per-exit, split) | CONFIRMED as the opened-source disposition |

**A and B are not the only cells, and B is not uniformly false.** The whole point of BUNDLE-ERASURE is that the registration's either/or can itself be a bundle; the per-edge census decides which cell each exit falls in. No average over exits is taken (Fig 1 :28: the gap is measured per object, not per step).

---

## 4. TETHER — verbatim, BEFORE any verdict

Quoted from `watson/FIGURES_TEXT.md` before any object or edge is judged. The four lines the task requires are marked **(required)**.

- **Fig 2 :40 (required)** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" → Runs 1634/1635/1636/1637, synthesis 1638 H5, and Run 1639 all derive from the **same banked census engine and the same record**; their agreement that "the exits are coupled" is **one evidence pool, not three or five independent witnesses** (§4.2). This is the decisive guard for the word "coupled."
- **Fig 9 :60 (required)** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → The named prices (offset 5, the two tolls, the falsifiers) are **filters/prices**, not the dependency verdict. Only a paid receipt or an opened back-edge could hand the "cycle" verdict; neither was opened.
- **Fig 8 :39 (required)** — "So a search that finds nothing is never a proof of absence." → Every NOT FOUND below (E5 back-edge, E6 cross-coupling, the two not-found leaves) is a scoped status of reads, never ABSENT and never an impossibility. The declared ceiling predicts this close.
- **Fig 6 :21 (required)** — "MINT composes inside the closure and can never add an atom." → No recomposition of the three named prices inside the pad/width closure adds the missing atom (a paid exit). The back-edge E5, if it exists, must enter from a frame whose closure differs (Fig 6 :23), with provenance gate + shadow test — it cannot be minted by re-listing the exits.
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → A genuine cycle would need a new kind of dependency, not a rearrangement of the same prices; none was opened.
- **Fig 9 :55-58** — "a case in two conditions is not a harder case of either... becomes a specific compound." → CZ's buy-down is a *compound* (CX OR CY OR zero-pads), not a third independent case; this is H5's cited line.
- **Fig 14 :120** — "a bundle masquerading as one must be SPLIT before it is searched." → Grounds the BUNDLE-ERASURE split of "coupled" into E1-E6 and the T1/T2 register separation.
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." → The four exits are priced on separate lines; no "average coupling" over CX/CY/CZ/DA.
- **Fig 3 :20-21** — "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces..." → Distinguishes a real dependency edge (CZ's re-key consumes the split's output; CZ's buy-down consumes CX/CY) from mere co-listing.
- **Fig 12 :125-126 / :130** — "A composition costs in two currencies, and they do not add... Summing them into one figure is the error this names, not the fix for it." → d_nu units (CX) and kV/dk steps (CY) are different currencies; "coupling" must never be a scalar sum of the two tolls.
- **Fig 10 :42-43** — "A verifier that can reconstruct the claim cannot verify it. / Soundness requires the checker to be unable to produce what it is checking." → A future back-edge or paid receipt must be anchored in a check the corridor cannot author (the kernel), not in the producing census's own assertion.

### 4.1 Strain tests (a line governing a different quantity forces re-census; none did)

1. **Fig 8 :39 read as "the back-edge E5 is impossible."** Refused: it licenses NOT FOUND, never ABSENT, never impossibility. The ceiling already predicts this close. Correct quantity.
2. **Fig 9 :60 read as "the named prices settle the coupling verdict."** Refused: prices are filters; only a paid receipt or an opened back-edge hands a verdict. Correct quantity.
3. **Fig 2 :40 read as "Runs 1634-1637 are four independent witnesses that exits are coupled."** Refused — load-bearing: one census engine, one record, one pool. Correct quantity.
4. **Fig 6 :21 read as "recomposing the exits lowers the bind."** Refused: mint cannot add an atom; no recomposition of named prices pays a price. Correct quantity.
5. **Fig 9 :55-58 read as "the buy-down is a single compound, so a cycle is proved."** Refused: a compound names a *dependence*, not a *back-edge*; the two readings are different quantities (one-way vs mutual). Correct quantity.
6. **Fig 14 :120 / T1 release read as "one cycle spans T1 and T2."** Refused: T1 one shape released; registers are distinct; CI circularity is an analogy, not an identification. Correct quantity.
7. **Fig 12 :125-126 read as "the two tolls sum into the coupling."** Refused: d_nu units and dk steps are separate currencies; no scalarization (Fig 12 :130). Correct quantity.

### 4.2 One pool, not several witnesses (Fig 2 :40)

The figure verdict here — coupling is a property of read edges, and NOT FOUND is not absence — is triangulated across Fig 2 (shared evidence = one witness), Fig 9 (filter/witness), Fig 8 (search ≠ absence), Fig 6 (mint cannot add an atom; import moves the wall), Fig 3 (dependency order), Fig 14 (split before search), Fig 1 (per object), Fig 12 (two currencies), Fig 10 (non-producing check) — **nine low-overlap lines, one evidence pool**, not nine independent confirmations. The banked rows themselves (Runs 1634-1637, 1638, 1639, 1096, threads ledger 1651/1657/1658) are likewise **one evidence pool**: same corridor engine, same record. WORLD (§7) is the lower-grade corroboration pool; no row quote flips a figure verdict (Common Rule 3).

---

## 5. PER-EXIT CENSUS — actor / currency / anchor, never averaged

A **price** here is a banked row with all three: **(a)** an actor that spends it, **(b)** a currency it spends, **(c)** an anchor that settles it (a banked datum or a kernel receipt). Four exits and six edges are censused; each is disposed on its own line. The registration's question is asked of each, not once globally.

### O1 — CX: the fractional-drop bump pad (exit, independent leaf)

- **Actor:** the bump pad at a staging link (cell 5472's first pad), seeking a fractional `d_nu` (Run 1636).
- **Currency:** `d_nu` units — quantized whole units `{0,-1}` at 98 staging links, `{0,-1,-2}` at 73,095 population links; depth gain iff `d_nu = -1`. A fraction of a packing unit is the uncharged price.
- **Anchor:** the quantization law (98/98) + bump law 316/316 + the Run 1096 falsifier "one produced fractional-`d_nu` pad would reopen F1".
- **Status / grade:** `FRACTIONAL-BUMP-PRICE-NOT-FOUND` (Run 1636) — NAMED, NOT PAID, never ABSENT. NEXT: F3 priced designed pad with kernel obligations. No dependency on CY or CZ was opened (E5/E6 for this object: NOT FOUND).

### O2 — CY: the width-step refund (exit, independent leaf)

- **Actor:** a width step 14..17 seeking a kV drop (Run 1634).
- **Currency:** kV / `dk` — `dk` in `{0,+1,+1,+1}` over 13..17; kV fresh-exact 13,13,14,15,16; "THE WIDTH NEVER REFUNDS." A negative `dk` is the uncharged refund.
- **Anchor:** the nondecreasing-kV law (13→17) + the kV-drop falsifier; F2c/F5 tail-15+ priced rows cited, not re-run.
- **Status / grade:** `WIDTH-REFUND-PRICE-NOT-FOUND` (Run 1634) — NAMED, NOT PAID, never ABSENT. No dependency on CX or CZ was opened (E5/E6 for this object: NOT FOUND).

### O3 — CZ: the gap-2 key buy-down (exit, dependent)

- **Actor:** the two gap-2 re-key pads (forced `[1]→[1,1]` split, then ν-preserving `[1,1]→[2]` re-key) producing the depth-2 `[2]` carrier (Run 1637).
- **Currency:** offset units (pads) — exact banked price 2 units = 2 pads = offset 5; 3 pads = offset 6; split-first forced by dependency order.
- **Anchor:** Run 1096 anatomy + offset arithmetic `3 + UNITS + SUM(dk) >= 4` + split-first typing.
- **Status / grade:** `GAP2-KEY-OFFSET-PRICE-NOT-FOUND` (Run 1637) — the producible anatomy at offset 5 is HELD as a FORM; the buy-down to `<= 3` is NOT FOUND, never ABSENT. **This exit is not self-contained**: its buy-down draws on CX (fractional pad) OR CY (kV refund) OR zero-pads (no production). That is a genuine dependency (E1/E2/E3), not a third parallel purchase. Whether the dependency runs back (a mutual cycle) depends on E5, which is NOT FOUND.

### O4 — DA: the offset-floor arithmetic (floor, convergent)

- **Actor:** the accounting `3 + UNITS + SUM(dk) >= 4` (Run 1635).
- **Currency:** UNITS (pad count) + `SUM(dk)` (width steps) — two separate premises, never summed into one scalar.
- **Anchor:** conditional theorem DISCHARGED (given `UNITS>=1`, `SUM(dk)>=0`; Run 1096 row (5) + A2 :421); contingent NOT DISCHARGED (enumerated price rows; A2 "never a universal").
- **Status / grade:** `OFFSET-FLOOR-ARITHMETIC-NOT-DISCHARGED` (Run 1635) — two-sided. Tight-at-3 is reachable only by a PRICE break: CX (`UNITS=0`) or CY (`SUM(dk)=-1`), both NOT FOUND, neither PAID. DA adds no sixth repair; it names the same two leaves (E4).

### 5.5 Dependency edges (the actual register under test)

| Edge | Claim | Opened-source disposition |
|---|---|---|
| **E1** | CZ.buy-down → CX.fractional-pad | **CONFIRMED dependency** (H5, CZ 1637; Run 1636 falsifier). One-way; not a cycle. |
| **E2** | CZ.buy-down → CY.kV-refund | **CONFIRMED dependency** (H5, CZ 1637; Run 1634 falsifier). One-way; not a cycle. |
| **E3** | CZ.buy-down → zero-pads | **CONFIRMED as absence of production**, not a paid exit (CZ 1637: "zero pads = no production"). |
| **E4** | DA.tight-at-3 → {CX, CY} price break | **CONFIRMED dependency** (DA 1635: tight-at-3 reachable only via CX or CY). Convergent onto the same leaves. |
| **E5** | {CX, CY} → CZ (the back-edge a genuine mutual cycle needs) | **NOT FOUND IN OPENED SOURCES** — neither CX (F3 designed pad) nor CY (tail-15+ / F2c alternate) is priced by reference to CZ. Never ABSENT; NOT SEARCHED beyond the closure. |
| **E6** | CX ↔ CY (cross-coupling between the two not-founds) | **NOT FOUND** — different actors, currencies, anchors, closures and falsifiers; "coupled" here would be a bundle-erasing label. Never ABSENT. |

### 5.6 Per-exit finding (never merged, never averaged)

Four exits/edges for which the register's either/or is false as stated, and one refinement: CZ is genuinely dependent (E1-E3), CX and CY are genuinely independent not-founds (E5/E6 for them), DA is convergent (E4), and the only edge that would make a *cycle* (E5) is NOT FOUND. No exit carries a paid receipt; no two exits are averaged into one "coupling strength" (Fig 1 :28, Fig 12 :130). Whether a back-edge exists in an unopened frame is NOT SEARCHED, never ABSENT (Fig 8 :39).

---

## 6. WORLD (corroboration only; never flips a figure verdict)

One evidence pool was read this pass — the banked rows themselves. Quoted with run number and anchor, verbatim:

- **Run 1638 synthesis H5** (`papers/synthesis_granularity_yield_3.md`, line 22) — "The three exits are coupled, not parallel. Closing CZ's gap-2 buy-down requires CX's fractional pad OR CY's kV refund (or zero pads = no production). CX and CY are both NOT FOUND, so the buy-down is closed by dependence on exits that do not exist." Status: MUST REMAIN TRUE (specific compound, Fig 9 :55-58).
- **Run 1639 sharpening (1)** (`record/TETHER_VPVNP_TRANSFER_RECORD.md`, `:24489`) — "independence is a claim about the CONDITIONS on the floor (both bind at once, evading one does not evade the other), NOT about the repairs - this is why H5's repairs are coupled; independent tolls + coupled exits are consistent, not contradictory."
- **Run 1639 sharpening (3)** — "H5's echo of CI circularity marked STRUCTURAL ANALOGY NOT IDENTIFICATION - CI's cycle is logical premise-graph of seven slot-ii parts, candidate 3's cycle is repair dependencies; different registers, not to be merged."
- **Threads ledger §4 / Run 1652** (`papers/threads_ledger.md`, line 60) — "BUNDLE-ERASURE — named process finding. A bundled status erases type distinctions that change what the object *is*... It is the central methodological result across the five candidates — a PROCESS finding... NOT a mathematical result and NOT reach."
- **Threads ledger §6 / Run 1657** (lines 70-73) — "ONE POOL CONFIRMED... but ONE NAMED SHAPE RELEASED"; T1 "survives MUST REMAIN TRUE only as one-pool convergence of descriptions"; "T2 re-opened as PRIOR CASE (adjacency held)."
- **Threads ledger Run 1658 sharpenings** (lines 74-77) — T2 repair cycle frame-robust (DM 1654), FILTER-NOT-BOND (DN 1655), and "T2 next pull, unbundled by register: DQ premise-graph / DR price-exit / DS cross-frame / DT temporal discriminator, T1 PRIOR CASE with the one-shape release."
- **Registration ANALOGUE (ROOM DR)** — "three locked doors where each key is behind another door - or three doors with no key at all."

**Reading (Common Rule 3 / Fig 2 :40):** these rows corroborate the **dependence** (H5) and the **type distinction** (Run 1639: conditions-independent vs repairs-coupled) inside **one evidence pool**; they are not independent witnesses to a mutual cycle. The lock-and-key analogue is a **mapping of relations, not looks** (Fig 4 :19-20; Gentner 1983): it predicts exactly the fork the census finds — one door's key sits behind two others, while those two have no key at all — but an analogy cannot supply a back-edge or a receipt. No external source was opened this pass; unopened tails and variant grammars are **NOT SEARCHED**, never ABSENT. No source not read is cited. The temporal reading of the fork (simultaneity cycle vs temporal schedule) is **not decided here**: CV 1629 is UNLANDED and belongs to Room DT; both readings stay POSSIBLY TRUE.

---

## 7. PER-EXIT DEPENDENCY VERDICT + OVERALL VERDICT

**`PRICE-EXIT-COUPLING-CONFIRMED-OR-INDEPENDENT-IN-OPENED-SOURCES` — resolved per exit and per edge below. Scoped negative/positive status of reads; NOT an existence claim, NOT an impossibility claim, NOT an absence proof, NOT a cycle proof.**

Per exit (one line each, never merged):

1. **CX (fractional pad):** INDEPENDENT NOT-FOUND — different currency (`d_nu` units), anchor (quantization 98/98) and falsifier from CY/CZ; no back-edge to CZ opened (E5/E6 NOT FOUND). NAMED NOT PAID.
2. **CY (kV refund):** INDEPENDENT NOT-FOUND — different currency (dk/kV), anchor (nondecreasing 13→17) and falsifier from CX/CZ; no cross-edge to CX or back-edge to CZ opened (E5/E6 NOT FOUND). NAMED NOT PAID.
3. **CZ (buy-down):** DEPENDENT NOT-FOUND — its buy-down genuinely draws on CX OR CY OR zero-pads (E1/E2/E3 CONFIRMED). So "three independent not-founds" is FALSE *for CZ*. Circularity (a back-edge) is NOT ESTABLISHED (E5 NOT FOUND). NAMED NOT PAID.
4. **DA (floor):** CONVERGENT FLOOR — tight-at-3 reachable only by the CX/CY price breaks (E4 CONFIRMED); adds no new repair; two-sided classification held. NOT DISCHARGED, never ABSENT.

Overall:

1. **Coupling CONFIRMED in the H5 sense:** CZ is not a third parallel exit; it is a dependent exit. H5 "coupled not parallel" stands, and Run 1639's correction is applied — the *conditions* on the floor (UNITS≥1, SUM(dk)≥0) are independent, the *repairs* are coupled; these are consistent, not contradictory.
2. **"Three independent not-founds" is PARTLY true and PARTLY false:** true for CX↔CY (E6 NOT FOUND — they are independent not-founds in different closures, and "coupled" there would be a bundle-erasing label); false for CZ (E1/E2 make it dependent). The registration's dichotomy is itself a bundle; the per-exit split decides it.
3. **"Genuine dependency cycle" is NOT ESTABLISHED in opened sources:** the dependency graph is a **one-way fan-in** (CZ, DA → CX, CY) terminating in two independent not-found leaves — a DAG, not a closed loop. The only edge that would close it (E5, CX/CY → CZ) is NOT FOUND, never ABSENT. Dependence confirmed; circularity unlanded. The registration's stronger "cycle" word overstates the opened dependency if read as mutual.
4. **What is NOT concluded:** NOT that E5 is impossible, NOT that no back-edge exists in an unopened frame (NOT SEARCHED, never ABSENT), NOT that the exits are paid, NOT a P/NP claim, NOT a circuit lower bound, NOT an atom verdict, NOT a type verdict about T2's process reading (CV 1629 UNLANDED → Room DT). The structural description of T2 stays MUST REMAIN TRUE where examined; this pass resolves the *register's edges*, not the atom's kind.
5. **Grade discipline:** NAMED price / PAID price; independent not-found / dependent not-found; one-way dependency / mutual cycle; structural description / process reading; T1 object / T2 repairs-dependency — all two-grade pairs held apart, never merged, never averaged.
6. **Arbitration:** the kernel is the arbiter. No kernel build was performed here; any future back-edge or paid receipt must be kernel-checked with a clean axiom audit. Route ceiling intact.

---

## 8. SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, how far?** Started at ROOM DR's single question and declared ceiling; ended with a four-exit, six-edge census (actor/currency/anchor + disposition), the four required Tether lines verbatim before verdicts + seven strain tests + one evidence pool, a banked-row WORLD corroboration with the lock analogue, and the refined "one-way fan-in, circularity unlanded" verdict. Residual **narrowed in description** (which edges depend, which not-founds are independent, which single edge would close a cycle), **unmoved in reach** (no exit paid, F1 still NO, bind unchanged).
2. **What traction held?** Four required lines quoted verbatim before verdicts; NAMED-not-PAID, BUNDLE-ERASURE and the T1 one-shape release stated first; edges disposed one by one; H5 confirmed while the *kind* of coupling was sharpened (one-way vs mutual) using Run 1639's correction; E5/E6 marked NOT FOUND never ABSENT and NOT SEARCHED where relevant; the 98/98, 316/316 and sibling closures cited, not re-run. Refused terms with what refused them: "cycle proved" (E5 NOT FOUND + Fig 8 :39), "three independent not-founds" uniformly (E1/E2 + Fig 9 :55-58), "four independent witnesses" (Fig 2 :40), "coupling between CX and CY" (BUNDLE-ERASURE, E6), "one shape spanning T1/T2" (Run 1657 release).
3. **What is still open, what would close it?** One edge class: the back-edge E5 — a priced dependency of CX or CY on CZ (or any row where a repair of one exit consumes another exit's output), with actor/currency/anchor stated per §5 and passing the kernel. Also a paid receipt for any exit. Closed only by a kernel-checked STEP with clean axiom audit; never by re-labelling the existing not-founds "coupled." No P/NP claim, no circuit lower bound.
4. **What did the aggregate surface (unbundled)?** (a) dependence ≠ circularity; (b) conditions-independent ≠ repairs-independent; (c) CZ dependent ≠ CX/CY dependent; (d) one-way fan-in ≠ parallel exits; (e) CX currency ≠ CY currency (no sum); (f) "coupled" as relation ≠ "coupled" as bundle label; (g) structural description ≠ process reading; (h) T1 object ≠ T2 repairs-dependency; (i) NOT FOUND ≠ ABSENT; (j) one evidence pool ≠ five witnesses; (k) NAMED price ≠ PAID price. Eleven readings, one line each, never merged.
5. **Each one's status?** *Must remain true:* all figure lines as quoted; Runs 1634-1638 H1-H7 and Run 1639 sharpenings as banked; the one-pool status (Fig 2 :40); H5 "coupled not parallel"; the four-exit/six-edge census; the ceilings and fences; route ceiling. *Possibly true:* a back-edge E5 in an unopened frame (NOT FOUND, never ABSENT; differing-closure import, Fig 6 :23); the temporal reading of the fan-in (CV 1629 UNLANDED, Room DT); general frame-invariance of T2's cycle (DS testing selection bias). *Excluded:* any banked mutual-cycle proof in the opened register; any paid-exit receipt; any ABSENCE or impossibility claim; any P=NP/P≠NP claim; any circuit lower bound; any collapse; any kernel build; any grade merge; any averaging of exits or currencies; any re-screening of the cited censuses as reach.
6. **Which is a room?** None new. The buy-down homes are already named: CX's priced designed pad (F3), CY's tail-15+/F2c alternate, DA's theorem-vs-contingent classification, and the temporal discriminator (Room DT). What is needed is either a paid receipt or an opened back-edge, not another rotation of the exit list. (A ≠ B checked in §2; the disposition lands in refined cell C, inside the declared ceiling.)

---

## 9. FIVE-FAILURES CHECK

1. **Renamed closure?** No — this is a per-edge disposition of the price-exit register, not a re-run of the 98/98 or 316/316 censuses, the cell-5472 staging census, or Rooms CX/CY/CZ/DA. Those are cited as banked rows; no pad, width or offset count is re-derived.
2. **Anchor read too narrowly?** Figures quoted verbatim before verdicts (all four required lines + supporting lines with internal `Fig N :line` anchors); banked rows quoted with run number and anchor; unopened frames/tails marked NOT SEARCHED, never ABSENT. Both arbiters named: the kernel for receipts (no build here) and the community as validation seat (Run 1515 discipline carried). T1 reopened as PRIOR CASE with the one-shape release, as adjacency requires.
3. **Inert vocabulary?** Every operative term cites its decider: *coupled* (H5 + §5 edges), *independent* (Run 1639 conditions-vs-repairs + E6), *cycle* (E5, NOT FOUND), *one-way fan-in* (E1-E4), *named/not paid* (Runs 1634-1637, H7), *price break* (DA 1635 + H3), *bundle erasure* (Run 1652, Fig 14 :120), *one-shape release* (Run 1657), *process reading UNLANDED* (CV 1629, Room DT). Delete any and a verdict loses a guard.
4. **Pricing descriptive?** No price invented and no scalarization: the 2-unit/offset-5 price is read from banked arithmetic; CX's d_nu units and CY's dk steps are held apart with their units (Fig 12 :125-126/:130); "coupling strength" is never computed as an average or sum over exits. No cost is upgraded to a receipt or a hardness claim.
5. **Repetition as traction?** No descendant re-derived or re-counted; Runs 1634-1637, 1638 and 1639 are cited as ONE evidence pool each (Fig 2 :40); the lock analogy is a relation map, not a source; the temporal discriminator is named (Room DT) but not fired here; T1's released one-shape reading is not silently reinstated.

---

## 10. NEXT PIECE

No kernel build is handed and no receipt is claimed. The single next piece that would decide this register is **E5, the back-edge**: a banked, kernel-checked row in which a repair of CX (fractional pad) or CY (kV refund) consumes CZ's re-key output — or any paid exit receipt that closes the fan-in — with actor/currency/anchor stated per §5, the two currencies unsummed (Fig 12 :130), a provenance gate and a non-producing shadow test (Fig 6 :12-13, Fig 10 :42-43), and a clean axiom audit (0 `sorryAx`, 0 `Classical.choice`). Failing that, the register stands as resolved here: coupling CONFIRMED as a one-way dependency fan-in (CZ and DA draw on CX/CY), CX and CY INDEPENDENT not-founds, circularity NOT ESTABLISHED (E5 NOT FOUND, never ABSENT, NOT SEARCHED beyond the closure). The simultaneity-vs-temporal reading of the fan-in is handed to Room DT (CV 1629 UNLANDED), not decided here; the frame-persistence question to Room DS; T1 stays re-opened as PRIOR CASE with the one-shape release held.

Until such a back-edge or receipt is banked, the per-exit census above stands as a scoped status of reads, never a mathematics claim: all exits NAMED, none PAID, F1 resolved NO, the bind unchanged.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO P=NP / P≠NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. TWO GRADES NEVER MERGED. ALL EXITS NAMED NOT PAID. NOT FOUND NEVER ABSENT; NOT SEARCHED NEVER ABSENT. A PRICE IS NOT A PAID PRICE. DEPENDENCE CONFIRMED IS NOT CIRCULARITY PROVED. "COUPLED" IS NOT A LICENSE TO ERASE INDEPENDENCE (BUNDLE-ERASURE). PER EXIT AND PER EDGE, NEVER AVERAGED. T1 RE-OPENED AS PRIOR CASE, ONE SHAPE RELEASED. THE KERNEL IS THE ARBITER.
