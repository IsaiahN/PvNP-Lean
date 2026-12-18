# ROOM GA-1 — FB pair `SLOT → R1` (does a slot-(ii) discharge grade the price row?)

Status: REGISTERED / OPEN / UNBANKED (this document is the artifact, not a landing). One document pass over banked rows and the named bracket; no kernel build, no record append, no commit, no other file written.

---

## 1. FIVE-LINE HEADER (verbatim from ROOM GA-1 registration, `room_registrations.md` :1832-1836)

```
DECIDES:     WATSON pass on ONE ordered OWED pair — `SLOT → R1` (FB 1701 pair 2, UNTESTED, "none banked / reverse of E8 not banked"). NAMED TEST: take a banked slot-(ii) discharge candidate and ask whether it propagates a grade to R1's priced injective one-way sharp t=2 XOR gain — measure the bracket α₂ ≤ α₁² + 1/p (GNW95; Runs 1438/1439) before and after at fixed polynomial size; a landed row removing the 1/p slack for injective f makes the pair tested-edge; a row showing the averaging step is intrinsic (Fig 1 :22) makes it tested-no-edge. NEVER use RelCor → SLOT (FB T5 tested-no-edge). FENCES: UNTESTED ≠ no-edge, NOT FOUND/NOT SEARCHED never ABSENT, two grades never merged, no P/NP claim, route ceiling, kernel arbiter. HONEST CEILING before search: SLOT-R1-PAIR-SCORED-IN-OPENED-SOURCES with status tested-edge / tested-no-edge / UNTESTED; no existence/impossibility. A = B -> do not run it.
HOURS:       one document pass over banked rows & the named bracket.
PRIOR CASE:  FB 1701/1705, GA 1707, E8 EA 1671, Runs 1438/1439, runs 1552/1553, route ceiling.
ANALOGUE:    tracing one untraced wire in a wiring diagram [actors / currency / anchor = SLOT→R1 pair / grade propagation / FB matrix].
LIMIT:       no P!=NP claim, no circuit bound, no collapse, two grades never merged; no kernel build; scratch under C:/Users/Admin/Documents/PvNP-thread/ only.
```

The DECIDES line is non-empty; A ≠ B is checked in §3, so the pair is run. HOURS is held apart from what the pass tells us (Fig 12 :126-130): one document pass buys a per-pair status, never a grade, a receipt, or a price.

---

## 2. QUESTION

In effect terms: the corridor holds two standing unpaid rows — `SLOT` (slot (ii) of SHAPE(Q,f), the universal-and-PROVED condition on one Q, Run 1494) and `R1` (the priced injective one-way sharp t=2 XOR gain, Run 1497) — and FB 1701 left their ordered pair `SLOT → R1` as **UNTESTED** (pair 2: "none banked / reverse of E8 not banked"; reverser "a banked, opened row raising SLOT → R1"). Does any **banked, opened row** raise this ordered pair and return a grade:

- **tested-edge** if a landed banked row, taking a banked slot-(ii) discharge candidate, removes the **1/p slack** in `α₂ ≤ α₁² + 1/p` (GNW95; Runs 1438/1439) for **injective f** at fixed polynomial size — i.e. the slot-(ii) discharge propagates a grade to R1's priced gain;
- **tested-no-edge** if a landed banked row shows the **averaging step is intrinsic** (Fig 1 :22 — "Aggregating across slots is how a live signal disappears into an average"; Run 1438: "the slack lives in the averaging step the figures forbid"), so the discharge cannot reach the bracket;
- **UNTESTED** if neither.

What each option leads to: tested-edge would move R1's grade (forbidden here — route ceiling, no grade moved by a scorer); tested-no-edge would bank a scoped negative with a standing reverser; UNTESTED leaves the pair NOT SEARCHED/NOT FOUND, never ABSENT, and hands it back as a named reversal target. No option here pays a price, lands a receipt, or claims existence/impossibility.

**Explicit exclusion.** `RelCor → SLOT` is FB's T5 **tested-no-edge** row (`room_fb_owed_graph.md` :138/:187, E6: conditional, wrong grade/nature, never unconditional `∀ A, Q(A)`). It is a **different ordered pair and the reversed direction**; it is NOT used, reused, renamed, or read as evidence for `SLOT → R1`. Doing so is the error the registration forbids.

---

## 3. HONEST CEILING BEFORE SEARCH, AND A ≠ B CHECK

**Declared ceiling before any read:** `SLOT-R1-PAIR-SCORED-IN-OPENED-SOURCES` — one ordered pair, one status from {tested-edge, tested-no-edge, UNTESTED}, with its forcing banked row and its reverser. No existence claim (edge exists), no impossibility claim (no edge can exist), no grade moved, no price paid, no general receipt. This ceiling is stated before the WORLD read and is not raised by it.

**A ≠ B check.** Under the FB nine-node census (`room_fb_owed_graph.md` :52-53) A = `SLOT` is node N1 (slot (ii)/atom — universal proof `∀ A, Q(A)` plus witness-side twin; currency bits + actions unsummed; Run 1494 / Run 1650 §4 / Room EE 1676) and B = `R1` is node N2 (priced action 1 — injective one-way sharp t=2 XOR; currency action gain, remove 1/p at fixed polynomial size; Run 1497 / Rooms W/X/Y/Z 1527-1534 / Run 1650 §4 object 2). **A ≠ B on actor, currency and anchor**, so the pair is not a self-pair (NR-self) and runs.

The one banked **R1 naming drift** is kept side by side and NOT merged: Room EE 1676 reads "R1 (the general-grade atom / slot (ii))" while Run 1497 reads "R1 = injective one-way sharp t=2 XOR" (FB E7 identification note, `room_fb_owed_graph.md` :109/:235). This is a **label reading, not a propagation edge and not a grade merge**; the registration enumerates nine distinct nodes and banks pair 2 as UNTESTED, not NR-ident. Resolving the drift by majority is forbidden (method rule 6), and treating it as A = B would be the anchor read too narrowly (failure #2). The pair stays distinct and is scored.

---

## 4. DOMAIN CENSUS / PER-OBJECT CENSUS (actor / currency / anchor, never averaged)

R by arity/symmetry/scale: two OWED rows (N1 slot-(ii), N2 R1), one ordered pair (`SLOT → R1`), one named test (bracket before/after at fixed polynomial size). Partition, not union: the two rows are distinct nodes; the banked slot-(ii) discharge candidates form a separate object class (TOY/finite receipts) that must not be averaged with the general-grade atom.

| object | actor | currency | anchor | banked status |
|---|---|---|---|---|
| **A = SLOT** (N1) | prover for all PPT / would-be violator `f` | a universal proof `∀ A, Q(A)` + witness-side twin (iii); bits + actions unsummed | Run 1494's one unfilled slot; Room EE 1676 | slot (ii) **unfilled** at general grade; TOY facsimiles only |
| **B = R1** (N2) | amplifier / inverter | action gain — drop `1/p` in `α₂ ≤ α₁² + 1/p` at fixed polynomial size | Runs 1438/1439 bracket; GNW95 | **OWED** (Run 1439: only surviving atom) |
| **pair `SLOT → R1`** | grade propagation between two unpaid rows | a grade (not a price, not a payment, not edge-degree) | FB 1701 pair 2; FB 1705 81-pair matrix | **UNTESTED** (forcing row "none banked / reverse of E8 not banked") |
| **slot-(ii) discharge candidates** (scored only if banked & opened) | UniversalToy / ComposedInstrumentToy / FacsimileReceipt / FOI blueprint / VerifierSeatToy | universal proof object + non-producing check; two-currency Pareto pair, never summed | OLEAN receipts, TOY/finite grade stamped | all **TOY**; general lift UNPRICED (Fig 6 :21) |
| **E8 price-row readings** (cited, not re-run) | price rows EA/EF/EG/ET | grades at own (mostly TOY) grade | EA 1671 / EF 1675 / EG 1677 / ET 1696 | one evidence pool (Fig 2 :40); none pays R1 |
| **forbidden pair** `RelCor → SLOT` | relevance proof at Wee's O | conditional OWF, not unconditional universal Q | FB T5 tested-no-edge (E6, Run 1450) | **excluded** — different pair, reversed direction |

Order by dependency: SLOT (unfilled atom) and R1 (unpriced gain) are independent OWED rows; their pair is the untraced wire; the TOY receipts sit strictly below both and cannot be promoted across the grade fence (Fig 6 :21).

---

## 5. TETHER (primary, verbatim) — FOUR REQUIRED LINES BEFORE VERDICTS

Read from `watson/FIGURES_TEXT.md` (generated from Isaiah's original SVGs). Quoted **before** any verdict, as required.

- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  → Here: the FB dependency graph and this pair-scoring are **filters** (budget/routing). Only a landed banked row removing the 1/p slack would be a **witness** for tested-edge. A filter may not hand us a grade verdict.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
  → Here: pair 2's UNTESTED status and the banked "no edge in opened rows" result are **scoped NOT FOUND over banked, opened rows only, NOT ABSENT** (FB 1705). No banked row raising the pair is not a no-edge; the reverser stands.
- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."
  → Here: the banked slot-(ii) discharge candidates are **TOY receipts minted inside the closure**; composing them cannot add the **general-grade** atom, so they cannot fill SLOT and cannot propagate a general grade to R1. The general lift is UNPRICED (Runs 1552/1553); two grades never merged.
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
  → Here: EA 1671 / EF 1675 / EG 1677 / ET 1696 are readings of **one** price-row evidence pool (E8 / Run 1650 §4); their agreement that R1 is OWED is **one witness, not four**. Agreement cannot be counted as propagation.

**Named-test criterion line (also quoted verbatim, governs the tested-no-edge condition):**

- **Fig 1 :22** — "Aggregating across slots is how a live signal disappears into an average."
  → Run 1438: "the slack lives in the averaging step the figures forbid." This line genuinely governs the **averaging step that holds the 1/p slack**, so it is in-scope as the tested-no-edge criterion. Strain test below: no banked row actually applies it to the **injective** case, so it remains a criterion, not a verdict.

**Strain tests** (if a line governs a different quantity than the one decided, the domain is wrong — re-census):

1. Fig 9 :60 governs **filter vs witness**, exactly the distinction between this scorer and a landed grade row — in scope.
2. Fig 8 :39 governs **search-result vs absence**, exactly UNTESTED vs ABSENT — in scope.
3. Fig 6 :21 governs **mint vs atom/addition**, exactly why TOY slot-(ii) receipts cannot supply a general grade — in scope.
4. Fig 2 :40 governs **agreement under shared evidence**, exactly the E8 price-row readings — in scope.
5. Fig 1 :22 governs **averaging/aggregation loses the signal**, the named averaging step of the bracket — in scope as a criterion; but a banked row would be required to turn it into a tested-no-edge verdict, and none exists (§7). Criterion retained, verdict withheld.
6. Refused as wrong quantity: Fig 12 :125-130 (two currencies, never summed) governs **price composition**, not grade propagation — it cannot decide this pair (no price is paid here). Refused: Fig 3 (dependency order) is a map, not a grade witness; its "chain order" must not be averaged into an edge.

**Triangulation:** Fig 9 + Fig 8 + Fig 6 + Fig 2 are four low-overlap lines, each governing a quantity actually decided (filter/witness, search/absence, mint/atom, agreement/pool). No figure names SLOT, R1, the bracket, or the pair; the bridge to those is the reader's inference, recorded as inference, never as a figure verdict. Verdict: **TRIANGULATED, with the one-pool cap of Fig 2 :40 applied** (E8 readings count as one witness).

---

## 6. WORLD (banked rows cited, not re-run)

Only banked, opened rows are scored; none is re-derived. Web reads are unnecessary here (HOURS: one document pass over banked rows and the named bracket); nothing is marked NOT SEARCHED because no external source is consulted.

- **FB 1701 / 1705** (`room_fb_owed_graph.md`; record :24551 / :24555): 81 ordered pairs one row each — tested-edge **0**, tested-no-edge **6**, UNTESTED **60**, NOT RUN 15 (9 NR-self + 6 NR-ident). Row 2 `SLOT → R1`: **UNTESTED**, forcing banked row "none banked (reverse of E8 not banked)", reverser "a banked, opened row raising SLOT → R1". FB 1705 adds the explicit scoped-NOT-FOUND clause: "no edge in opened rows" is **NOT ABSENT** (Fig 8 :39); the 60 UNTESTED pairs were **never raised**; the six no-edges are matrix outputs, not a substitute. Tally unchanged.
- **GA 1707** (record :24557): scoping pre-check launched GA-1 as RESIDUAL on exactly this pair and named the bracket test; it is a scoping resolution, **not** a receipt and not a re-run.
- **Runs 1438/1439** (record line 52): 1438 — "NO-SLACK FALSE in general, **OPEN for injective f**: the best proved `α₂ ≤ α₁² + 1/p` (GNW95); the slack lives in the averaging step the figures forbid; the route now = removing the 1/p slack." 1439 — "the general case PRUNED (dream XOR lemma refuted, Viola 2026; black-box proofs barred, GSV18); the **INJECTIVE ONE-WAY case OPEN — the only surviving atom**." These bank the bracket and its open status; they do **not** remove the slack for injective f.
- **E8 price rows (cited, not re-run):** EA 1671 (record :24521) — "PAID GRADE TOY … general-grade priced actions R1/R2/R3 stay OWED, two grades never merged"; A!=B check resolved transparently; TOY landing only. EF 1675 — R2 "namable but non-qualifying … general actions UNPRICED." EG 1677 — R3 "two-level shape YES / status NO-change … R3 OWED." ET 1696 — "R2 UNPRICED, R3 OWED, slot (ii) unfilled." FB E8 (`room_fb_owed_graph.md` :110): **None supplies an OWED→OWED edge; none pays a grade.** The "reverse of E8 not banked" is precisely the missing direction.
- **R1 technique/bar closures (cited, not re-run):** Rooms W/X/Y/Z/AA (1530-1535) — technique-renamed, no-named-route, GSV template injectivity-**blind**, bar EXTENDED-AT-CRYPTO-GRADE, random-injection genus found. Room AA 1535: "THE ATOM R1 STAYS OWED — the completed row is a **bar in (q, l), never a proof in α**." No row removes the 1/p slack in α. Room EE 1676: "R1 does NOT decompose into conditional theorem + contingent price-list premises; slot (ii) stays unfilled."
- **Banked slot-(ii) discharge candidates (scored only, not re-run):** UniversalToy (Run 1503, OLEAN C699F956E70B25DD) — one universal proof object over 8 oracles, non-producing verifier; "slot (ii) at general grade stays OWED." ComposedInstrumentToy (Run 1553, OLEAN 88186962402F6421) — `qUniversal` over an 8-member finite class, concrete x=6 violator, non-producing verifier; "TOY/FINITE-MODEL … does NOT fill general-grade slot (ii)." FacsimileReceipt (Run 1568, OLEAN 5E9A4338D8775F61) and FacsimileBank (Run 1569) — facsimiles passing Lean, TOY grade stamped, "NOT the general-grade slot (ii)." VerifierSeatToy (Run 1574, OLEAN 7F21EF1D373BCCB7) — finite-grade non-producing verifier seat only, "NOT the atom." FOI blueprint (Run 1552) — six TOY receipts compose to carry all eight SHAPE slots **at TOY grade**, "the sole missing piece = GENERAL-GRADE UNIVERSAL AUDIT ATOM … a REACHABILITY FAILURE (Fig 6 :21), never a missing bond"; general lift UNPRICED. **None of these touches `α₂`, the `1/p` slack, the XOR gain, or the averaging step** — they price finding-out/non-producing verification, a different quantity (strain test 6).

---

## 7. PER-PAIR DISPOSITION (one row, as required)

| # | A → B | Status | Forcing banked row | Reverser | Named-test outcome |
|---|---|---|---|---|---|
| 2 | **SLOT → R1** | **UNTESTED** | FB 1701 pair 2: "none banked / reverse of E8 not banked"; FB 1705: 60 UNTESTED never raised, no-edge-in-opened-rows = scoped NOT FOUND (Fig 8 :39). GA 1707 launched it as RESIDUAL. | "a banked, opened row raising SLOT → R1" (FB 1701/1705). | **Neither condition fired.** No banked, opened row removes the `1/p` slack for injective f at fixed polynomial size (tested-edge), and no banked, opened row shows the averaging step is intrinsic for the injective case (tested-no-edge). The bracket stands at `α₂ ≤ α₁² + 1/p` before and after — no propagation measured, because no candidate row was banked to measure it. |

**Why not tested-edge:** the only rows that bank the bracket (1438/1439) bank it as **OPEN for injective f** and as a **bar in (q, l), never a proof in α** (Room AA 1535); the slot-(ii) receipts that exist are TOY and do not touch the bracket (§6). No row to measure "before and after" exists; inventing a discharge candidate is forbidden.

**Why not tested-no-edge:** the general case is pruned (Viola 2026; GSV18), but the **injective** case — the only one this pair concerns — is explicitly OPEN (Run 1439). No banked row shows the averaging step is **intrinsic for injective f**; Fig 1 :22 is a figure line, not a banked row. The one tested-no-edge no-edge result that exists, RelCor → SLOT (T5), is a **different pair** and is excluded.

**Fence held:** UNTESTED ≠ no-edge; NOT FOUND / NOT SEARCHED never ABSENT. Nothing was searched externally (no source consulted), so nothing is marked NOT SEARCHED against a source. The pair returns to the queue with its reverser standing.

---

## 8. BETWEEN-LOOP AUDIT (six questions)

1. **Where did you start, and how far have you come? Residual then/now.** Started at one ordered OWED pair with a named test. Ended with **one row**: `SLOT → R1` remains **UNTESTED**, forcing row and reverser preserved. No standing status moved; SLOT stays unfilled, R1 stays OWED, FB tally unchanged. The wire is still untraced; this pass only confirms no banked, opened row has traced it.
2. **What traction has been found? Held terms / refused terms.** Held: filter≠verdict (Fig 9 :60); search≠absence (Fig 8 :39); mint adds no atom (Fig 6 :21); one pool (Fig 2 :40); averaging loses the signal (Fig 1 :22); FB UNTESTED≠no-edge; E8 reverse-not-banked; 1438/1439 bracket OPEN for injective f; Room AA bar-in-(q,l)-not-proof-in-α; TOY≠general. Refused, with what refused them: "tested-edge" (no banked row removes 1/p — inventing a candidate forbidden); "tested-no-edge" (no banked row shows averaging intrinsic for injective f); "use RelCor→SLOT T5" (different pair, reversed direction — direct banked contradiction); "TOY receipts discharge SLOT" (grade merge, Fig 6 :21); "four E8 rows are four witnesses" (one pool, Fig 2 :40); "R1 = SLOT naming drift means A=B" (label reading, not edge/merge — failure #2). This is **classification traction**, not reach traction — no atom, no receipt.
3. **What is still open, and what would close it?** Open face `SLOT → R1`; closed only by **a banked, opened row raising the pair** and running the named test: a row removing `1/p` for injective f at fixed polynomial size → tested-edge; a row showing the averaging step intrinsic for injective f → tested-no-edge (both with reversers and route-ceiling fences). Absent such a row the pair stays UNTESTED. No grade moved, no P/NP claim. Unopened sources are NOT SEARCHED, never ABSENT.
4. **What did the aggregate surface? Unbundled, one line each, never merged.** (i) tested-edge vs tested-no-edge vs UNTESTED; (ii) UNTESTED vs ABSENT; (iii) NOT FOUND vs NOT SEARCHED; (iv) grade propagation vs price payment; (v) SLOT vs R1 vs RelCor vs the three crossings vs PREM; (vi) R1 naming drift vs propagation edge; (vii) TOY slot-(ii) receipt vs general atom; (viii) bracket removal vs bar-in-(q,l); (ix) general-case pruning vs injective-case openness; (x) filter/graph vs verdict/receipt; (xi) one E8 pool vs four price rows; (xii) the named pair vs the forbidden pair. Twelve readings, one line each, never summed into "no propagation."
5. **What is each one's status? Must-remain-true / possibly-true / excluded.** MUST REMAIN TRUE: declared ceiling; the four required figure lines + Fig 1 :22 criterion verbatim BEFORE verdicts; strain tests; one-pool cap; A≠B; per-object census; pair disposition; banked rows cited not re-run (FB 1701/1705, GA 1707, EA/EF/EG/ET, 1438/1439, 1503/1552/1553/1568/1574, Rooms W/X/Y/Z/AA, EE 1676, Run 1494); two-grade fence; route ceiling; kernel arbiter. POSSIBLY TRUE: a banked, opened row raising SLOT→R1; a grade removing 1/p for injective f; a row showing averaging intrinsic for injective f; a differing-closure import (Fig 6 :23) reaching the atom. EXCLUDED: existence/impossibility of an edge; any grade moved; any receipt, price, or general slot-(ii) fill; any P/NP claim; any circuit lower bound; any grade merge; any use of RelCor→SLOT; treating NOT FOUND/NOT SEARCHED as ABSENT.
6. **Which of them is a room? Every question neither forced nor excluded.** Forced: this one pair, scored (done — UNTESTED). Excluded: existence/impossibility, grades, receipts, prices, the forbidden pair. Neither forced nor excluded and therefore still a room/question: the **reversal target itself** — a banked, opened row raising SLOT→R1 — which, if it lands, is a different pass. No new room is launched here; GA-1's registration is discharged by this artifact, not re-opened.

---

## 9. FIVE-NAMED-FAILURES CHECK (`OWF_WORKING_METHOD.md` §five named failures / registration Common rule 8)

1. **Rooms that rename a closure.** Refused. Closure searched = "the SLOT→R1 ordered pair alone"; atom hoped for = a per-pair status, never a receipt. A second pass over the same banked rows for the same UNTESTED disposition would be A = B and is refused. The forbidden-pair substitution (RelCor→SLOT) would be a renamed closure and is explicitly rejected.
2. **The anchor read too narrowly.** Refused: the anchor is the banked row + figure line, not an impression of "open." UNTESTED is not read as no-edge; "no edge in opened rows" is not read as ABSENT; general-case pruning is not read as injective-case closure; a bar in (q, l) is not read as a proof in α; TOY receipts are not read as general slot (ii); the R1 naming drift is not read as an edge or a merge; one E8 pool is not read as four witnesses.
3. **Inert vocabulary.** Refused: *UNTESTED / tested-edge / tested-no-edge / forcing row / reverser / scoped NOT FOUND / one pool / bar-in-(q,l) / grade propagation / TOY vs general* each change a disposition or cite a decider. Deleting "tested-no-edge" would let the averaging criterion hand a verdict (Fig 9 :60); deleting "one pool" would invent four witnesses; deleting "two grades" would fuse TOY receipts into the general atom; deleting "UNTESTED≠no-edge" would license the RelCor→SLOT error.
4. **Pricing that is descriptive.** Refused: no price invented, summed, or scalarized. Grade propagation is a **grade coordinate**, not a payment; the bracket `α₂ ≤ α₁² + 1/p` is the **named test quantity**, not a cost; the `1/p` slack is an open term, not a paid debit. No "propagation score," no summed edge degree, no scalarization of bit/action currencies (Fig 12 :125-130).
5. **Repetition as traction.** Refused. One loop over one pair; FB 1701/1705, GA 1707, EA 1671, Runs 1438/1439, 1503/1552/1553/1568/1574, Rooms W/X/Y/Z/AA and EE 1676 are **cited, never re-run or re-derived**. The pair is scored once; its UNTESTED status is not dressed as a landing. No kernel build, no record append, no commit, no other file written.

---

## 10. NEXT PIECE

The disposition generates one named reversal target (threads ledger: navigation, never verdict):

- **Keep `SLOT → R1` OPEN as UNTESTED.** It moves to tested-edge or tested-no-edge only when **a banked, opened row raises the pair** and runs the named bracket test: a row removing the `1/p` slack for injective f at fixed polynomial size (tested-edge, with its reverser), or a row showing the averaging step intrinsic for injective f (tested-no-edge, with its reverser). No candidate is invented here; only banked, opened rows are scored.
- **Reverser standing:** "a banked, opened row raising SLOT → R1" (FB 1701/1705). Until one lands, the pair is NOT SEARCHED/NOT FOUND, **never ABSENT** (Fig 8 :39).
- **Do NOT route through `RelCor → SLOT`** (FB T5 tested-no-edge) and do not rename `SLOT → RELCOR` into this pair. The two-grade fence (TOY≠general, Fig 6 :21), the one-pool cap (Fig 2 :40), the filter≠verdict rule (Fig 9 :60) and the route ceiling hold on any future pass.

Fence on the next piece: re-read against Fig 9 :60 — a filter/graph/spec may not hand the verdict; Fig 8 :39 — NOT FOUND and NOT SEARCHED are never ABSENT, UNTESTED is never a no-edge; Fig 6 :21 — mint adds no atom, so a TOY slot-(ii) receipt is not a general grade; Fig 2 :40 — one E8 pool, not four witnesses. Two grades never merged; route ceiling; kernel arbiter.

This pass changes no grade, lands no room, scores one pair, and makes no existence, impossibility, or absence claim.

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO P=NP OR P≠NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. NO EXISTENCE OR IMPOSSIBILITY CLAIM (ABOUT AN EDGE, A GRADE, A GENERAL-GRADE RECEIPT, OR PRICEABILITY-IN-PRINCIPLE). NO PRICE PAID. NO RECEIPT. TWO GRADES NEVER MERGED (TOY/general; slot-(ii)/price-row; filter/verdict; UNTESTED/tested-edge/tested-no-edge; bar-in-(q,l)/proof-in-α). NOT FOUND NEVER ABSENT; NOT SEARCHED NEVER ABSENT. THE ONE PAIR, NEVER AVERAGED. ONE EVIDENCE POOL, NOT FOUR WITNESSES (FIG 2 :40). FILTERS ARE NOT VERDICTS (FIG 9 :60); SEARCH IS NOT ABSENCE (FIG 8 :39); MINT CANNOT ADD THE ATOM (FIG 6 :21); AVERAGING LOSES THE SIGNAL (FIG 1 :22). THE FORBIDDEN PAIR `RelCor → SLOT` (FB T5) IS NOT USED. NO KERNEL BUILD; NO RECORD APPEND; NO COMMIT. VALIDATION SEAT = THE KERNEL PLUS THE MATH/SCIENCE COMMUNITY. THE KERNEL IS THE ARBITER.
