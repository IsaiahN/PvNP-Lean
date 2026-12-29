# WATSON ROOM 61: records-only targeted OUTWARD/import scan of OpenGoat (`notes/`, live `pequalnp.com` gap list, graveyard)

MODE: grounded. Tier C. Records-only room: 0 `.lean` edits, 0 Lean builds, 0 kernel receipts, 0 existing paper or script modified, 0 sibling touched, LOCAL COMMIT ONLY (no push; main session pushes sequentially). Sole deliverable: `PvNP-Lean/papers/watson_opengoat_scan_61.md`. No P = NP claim and no P != NP claim; no `sorry`, `admit`, or `axiom` is used or smuggled.

```
DECIDES:     if OpenGoat's notes/, live pequalnp.com gap list, and graveyard contain
             an algorithm family or construction mechanism relevant to
             (A) #3SAT notin FP / #P not subset FP or
             (B) P = NP => PP = P / P = NP => #P = FP
             that is genuinely NEW relative to master tables B1-B16, A1-A12, and
             the substrate table, then name it with exact source and exact
             failing/survival status; if no such family exists, book
             NO-MATCH-OpenGoatAlgorithmFamilies61 with the exact census of what
             WAS found and why each item is already in our tables or is
             substrate-only. Verdict below: NO-MATCH-OpenGoatAlgorithmFamilies61
             on both A and B (unbundled); 0 NEW-ALGORITHM-FAMILY, 0 crossing atoms.
HOURS:       one records-only opened-source scan: 1 GitHub notes/ directory +
             1 full note + 3 auxiliary directories; 11 site/API endpoints;
             1 live desk board export (830 gaps, 734 titled, of 25,911 open gaps);
             graveyard index 40,425 entries exhaustively tallied by status/program;
             390 graveyard detail JSONs opened (all 150 non-meta + 120 library +
             120 meta, seed 61); 2 cslib-frontier calibration entries; 1 Refuto
             Appendix B.6 audit; 1 in-repo C1-C9 audit. ~35 tool calls,
             0 Lean compiles, 0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  HEAD 4db4bf951404b36631eab8311508cfb712268273
             (open-goat/pequalnp-proofs, 2026-12-06T23:00:30Z, "Land 59 proofs
             (record-first archive)"), the exact commit audited in Refuto
             arXiv:2612.29792 Appendix B.6; in-repo HEAD 2aa8abd5;
             papers/circuit_angle_relativization.md C1-C9 (CROSSES = 0);
             papers/watson_exact_count_certificates_60.md (C_=P / EQ /
             EqToThresholdBridge, CROSSES = 0, NO-MATCH for PP subseteq P^{C_=P});
             cslib-frontier Crown (OpenGoat2026Crown, PR #22238) and CarryChain
             (OpenGoat2026CarryChain, opengoat.com/papers/note-3).
ANALOGUE:    a salvage yard catalogued by part number rather than by the shape
             of the machine it came from (actors = note / desk gap / graveyard
             row / reduction split; currency = algorithm family [named method],
             construction mechanism [named gadget], counterexample [Lean-checked
             negation twin], barrier [published theorem], all separate and never
             summed; anchor = opened URL + commit/date + exact verbatim quote,
             never an abstract or a title). Monty-Hall fractional coverage is
             search only ([B]); zero factor in SUPPORT x REACHABILITY x NOVELTY
             forces INERTNESS and mints no candidate.
LIMIT:       closure(Gamma61) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             The 830 listed gaps of 25,911 open gaps and the 390 opened graveyard
             detail records of 40,425 graveyard entries are declared fixed
             denominators; "NO-MATCH" is a formal condition on this declared
             closure and these declared denominators, never an impossibility
             proof for unlisted gaps, unopened details, or future literature.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency, exact URL/commit ledger

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed sliderule / tolerance, declared BEFORE the first opened source (never widened)

| item | fixed value (never re-widened) | exact outcome |
|---|---|---|
| C1 GitHub `notes/` | entire directory `open-goat/pequalnp-proofs@main:notes` + every file in it | 1 markdown note (`note-1-edge-function-exact-size.md`, 7,225 bytes, blob `9b8d124c...`) + 1 data directory (`notes/data/lrat-link`, 7 scripts/shell files); 0 `notes/graveyard` |
| C2 auxiliary repo paths | `methods/find`, `reemit`, `contents/` root, `discussions?per_page=100` | 2 example `.lean.txt` files, 2 roster JSONLs, 100 discussions listed; 0 graveyard/abandoned-labelled discussion or directory |
| C3 live gap list | `https://pequalnp.com/desk/board` single export, `updated_at = 2026-12-29T05:57:34.501Z` | 830 gaps returned (500 `through_og`, 330 `at_cap`, 2 `paused_dead`), 734 with `title`; `open_gaps = 25,911`; `/desk/next` = HTTP 410 Gone |
| C4 graveyard index | `https://data.pequalnp.com/data/graveyard.7064c2beb142.json` full index | 40,425 entries, all 5-tuples, all `a[1] = "r"` (refuted), all `a[2] = null` (no barrier-tagged `blocked` entry); program tally: meta 38,699 / lib 1,576 / clb 81 / pcx 42 / gct 24 / alg 3 |
| C5 graveyard detail cap | 390 detail JSONs = all 150 non-meta entries + 120 library + 120 meta (`random.seed(61)`), fixed before opening any detail | 390/390 opened, 0 errors; 386/390 exact-negation-twin refutations (375 "literal negation pair" + 11 "Its negation"), 4/390 substantive counterexamples; 0 `barrier != null`; 0 substantive counting-algorithm family |
| C6 match tolerance | exact named algorithm family or construction mechanism with verbatim opened-source quote; membership in B1-B16 / A1-A12 / substrate requires exact named correspondence, not loose thematic similarity | 0 NEW-ALGORITHM-FAMILY; every found item classified ALREADY-IN-TABLE, SUBSTRATE-ONLY, or DEFECTIVE-OR-VACUOUS |
| C7 receipt gate | three-axiom kernel check (EXIT = 0, `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`) for kernel receipts; exact declaration name at pinned rev for cslib; verbatim published theorem statement + venue/URL for barriers; Refuto B.6 failure-mode screen before counting any reduction/gap as a receipt | 0 kernel receipts produced; 0 OpenGoat gaps or reductions promoted to receipts |
| C8 wall-clock / tool cap | one records-only pass, no Lean build | ~35 tool calls, 0 compiles, 0 pushes |

**Refusals booked before the first run (never re-dialed):**
- **R1 (live-gap denominator):** 830/25,911 = **3.203%** of `open_gaps` is exposed by `/desk/board`. The remaining 25,081 gaps are **NOT censused**; NO-MATCH is explicitly *not* a claim of absence over them (Fig 8 :39, rule 8).
- **R2 (graveyard-detail denominator):** 390/40,425 = **0.965%** of graveyard detail JSONs is opened. The index status/program tally is exhaustive (40,425/40,425), the detail census is the declared 390; no claim about unopened 40,035 details.
- **R3 (site rendering):** `/pnp/live` and `/desk` HTML are JS-rendered ("Reading the record.", "Loading"); only their backing JSON/API exports are opened and quoted. A title is never promoted to a receipt or to a novelty claim (anchor currency rule ii).
- **R4 (no reduction receipt):** Refuto Appendix B.6 defects apply at commit `4db4bf9`; no OpenGoat reduction, gap, or "checked" claim is treated as a receipt for A or B.
- **R5 (no post-hoc widening):** if a candidate fails exact B1-B16 / A1-A12 / substrate correspondence, it is booked as already-in-table or substrate-only; tolerance is not loosened to make it "new".
- **R6 (claim boundary):** no P = NP and no P != NP claim; no claim of `#3SAT ∉ FP`, `#P ⊄ FP`, `PP ⊆ P`, or `#P ⊆ FP`.

- **[B] Monty-Hall fractional coverage.** The 830/25,911 gap slice and the 390/40,425 graveyard detail slice are **search diagnostics** used to locate any genuinely new algorithm family. They are not proof obligations and not receipts; every verdict below is an exact tally on a declared denominator or a verbatim opened-source quote.
- **[C] Two independent moves (unbundle-vs-import) when a compound residue is actually two named errors.** The single user question splits into **two independent targets** and **two independent moves** before any verdict:
  1. **Target A (lower bound):** `#3SAT ∉ FP` / `#P ⊄ FP`. Move = **UNBUNDLE** the *counting-algorithm invention* question (B-tables) from the *lower-bound method* question (A-tables), and from *restricted-class circuit lower bounds* (substrate). `L-alg-004` and `og-235d688b338b` are lower-bound/circuit items, not counting-algorithm inventions; their failure is A-table/substrate, not B-table.
  2. **Target B (conditional collapse):** `P = NP ⇒ PP = P` / `P = NP ⇒ #P = FP`. Move = **IMPORT-OR-ABSENCE**: check whether any OpenGoat note/gap/graveyard row supplies a decision-to-counting or equality-to-threshold *upper-bound* mechanism (the missing bond of `circuit_angle_relativization.md` §7 and `watson_exact_count_certificates_60.md` §0 E4). Result: explicit **NO-MATCH** for such a bond, plus import of `PP ⊆ P^{C_=P}` absence (room 60) as an already-booked error, not a new one.
  3. **Compound residue E3 (graveyard "algorithm families"):** "40,425 dead approaches" is not one residue. UNBUNDLE into (i) 386/390 exact-negation-twin finite probes (vacuous as algorithm-family evidence: the negation of a checked finite statement, not a failed algorithm), (ii) 4/390 substantive false claims with named counterexamples, (iii) `plan_v2.json` `ruled_out` stood-down routes, (iv) barrier-labelled `blocked` entries = **0**. Only (ii) and (iii) can name a mechanism at all, and all of them are proof-complexity / circuit / GCT substrate.
- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma61)` = `closure(Gamma60)` (`2aa8abd5`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md` C1-C9, rooms 46/48/50-60, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf) + this room's opened-source ledger in §0.7 + this paper. Outside `closure(Gamma61)` the universe is **unclosed and a compound of infinity**: all unlisted desk gaps, all unopened graveyard details, all future OpenGoat PRs, all polynomial-size formulas, all oracles, and all evolving literature are not closed by this declaration. Every `NO-MATCH`, `SUBSTRATE-ONLY`, `ALREADY-IN-TABLE`, `DEFECTIVE-OR-VACUOUS`, `INERTNESS`, and `CROSSES = 0` below is a formal condition on this declared closure and the declared C1-C8 denominators, never an impossibility proof outside it.

### Anchor currency (five named failures, rule ii)

Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; published barriers anchor to verbatim published theorem statements plus exact venue/page/URL; OpenGoat live/graveyard claims anchor to exact opened URL + commit/version stamp + verbatim quote. Titles and abstracts are **never** anchors. Kernel receipts are anchored by three-axiom kernel checks, NOT by "checked lemma" claims alone; Refuto B.6 is applied before any reduction/gap is counted. No citation is promoted to a kernel receipt.

### DECISIVE SHADOW TEST (run FIRST, before any novelty ruling)

| shadow item | exact statement / quote (opened source) | verdict in this room |
|---|---|---|
| **S1 Refuto Appendix B.6 (commit `4db4bf9`)** | "Because Step 1 sampled 400 R_meta files and checked hypotheses individually, we built a separate mechanical harness tailored to reduction structure and swept all 3,947 checkable R_meta reductions... The sweep confirmed the same six contradictory-pair files, flagged 64 parent-restating splits (all 64 confirmed by hand to leave the parent unchanged), identified 11 reductions leaving a subgoal unused in the proof term (6 leaving the parent unchanged), and detected 5 cyclic strongly connected components spanning 21 reductions across 19 distinct parent steps" | **GATES** every OpenGoat reduction/gap: 6 contradictory/false subgoal pairs, 64 parent-restating splits, 11 unused subgoals, 5 cyclic components / 21 reductions / 19 parent steps, 2 false subgoals (`R_meta_5813_2/h_lower`, `R_meta_2876_1/h_or`). 0 gap/reduction counted as a receipt. Published audit, no kernel receipt here. |
| **S2 room 60 missing bridge** | `PP ⊆ P^{C_=P}` = `PP ⊆ P^{EQ}`: "EXPLICIT NO-MATCH for `PP ⊆ P^{C_=P}` (equivalently `PP ⊆ P^{EQ}`) and for `EQ ∈ NP ⇒ PP ⊆ NP`" | **REFUTES** any claim that OpenGoat's live gap list or graveyard supplies Target B's decision-to-counting bond; absence carried, not re-derived. |
| **S3 `circuit_angle_relativization.md` C1-C9** | "**CROSSES: NONE in `closure(Γ)`.** Every named candidate is **DOES NOT CROSS**, with its exact failing term." | **REFUTES** treating CTW depth-2 THR∘THR, Razborov-Smolensky, Hastad ACC⁰, Williams algorithmic method, or Stockmeyer approximation as a crossing atom; carried unchanged. |
| **S4 folklore oracle + Beigel 1994 + Rothe Thm 3.1** | `∃ A, P^A = NP^A` and `PP^A != P^A`; Beigel: `P^{NP^A} ⊄ PP^A`; Rothe Thm 3.1: `C_=P^A` contains a `BPP^{⊕P^A}`-immune set | **REFUTES** relativizing derivations of Target B from Target A; reported, never averaged with the BGS attribution disagreement (§6.1-6.2 of C1-C9). |

### 0.7 Exact URL / commit ledger of every source opened

| # | exact URL | commit / version / stamp | role |
|---|---|---|---|
| U1 | `https://api.github.com/repos/open-goat/pequalnp-proofs/contents` | HEAD `4db4bf951404b36631eab8311508cfb712268273`, 2026-12-06T23:00:30Z | repo root census (`notes`, `methods`, `reemit`, `tools`, `lean`, `tests`) |
| U2 | `https://api.github.com/repos/open-goat/pequalnp-proofs/commits/main` | `4db4bf951404b36631eab8311508cfb712268273`, "Land 59 proofs (record-first archive)" | exact anchor commit (matches Refuto B.6) |
| U3 | `https://github.com/open-goat/pequalnp-proofs/tree/main/notes` + `https://api.github.com/repos/open-goat/pequalnp-proofs/contents/notes` | tree sha `e5282121de3e9e1bdcaa3f7a322a76d561adcce3` | `notes/` directory census |
| U4 | `https://raw.githubusercontent.com/open-goat/pequalnp-proofs/main/notes/note-1-edge-function-exact-size.md` | blob `9b8d124c85310a022f6a49510cb3d560aea72b2d`, note dated 2026-11-23 | full note opened |
| U5 | `https://api.github.com/repos/open-goat/pequalnp-proofs/contents/notes/data/lrat-link` | tree sha `f85e3276378435f8db76b026091745ccac1a2e00` | LRAT link helper census |
| U6 | `https://api.github.com/repos/open-goat/pequalnp-proofs/contents/methods/find` | tree sha `f4d89119a2db489ebd32a3317898aaa37c6e79b0` | `methods/find/` census |
| U7 | `https://api.github.com/repos/open-goat/pequalnp-proofs/contents/reemit` | tree sha `0d5af0d229e85a10b81abe9d0ac16e3c0e907fd5` | `reemit/` census |
| U8 | `https://api.github.com/repos/open-goat/pequalnp-proofs/discussions?per_page=100` | 100 discussions listed, 2026-11-24 to 2026-12-28 | graveyard/abandoned-label check |
| U9 | `https://pequalnp.com` , `https://pequalnp.com/pnp` , `https://pequalnp.com/pnp/live` | site export, "© 2026 OpenGoat" | front door + live gap page ("Reading the record.") |
| U10 | `https://pequalnp.com/desk` , `https://pequalnp.com/desk/next` | `/desk/next` = **HTTP 410 Gone** | desk HTML + next-endpoint check |
| U11 | `https://pequalnp.com/desk/board` | `updated_at = 2026-12-29T05:57:34.501Z` | live gap list export (830 gaps) |
| U12 | `https://pequalnp.com/graveyard` | `<title>The graveyard · OpenGoat</title>` | graveyard page opened |
| U13 | `https://pequalnp.com/assets/bb6241b5ddcf/js/graveyard.js` , `.../js/data.js` | asset build `bb6241b5ddcf` | graveyard schema + `data/graveyard.*.json` locator |
| U14 | `https://data.pequalnp.com/head.json` | version `e314469168a3b025.1798523737451`, `generated_at = 2026-12-29T05:55:37.451Z` | file index + counters |
| U15 | `https://data.pequalnp.com/data/graveyard.7064c2beb142.json` | 40,425 entries | full graveyard index |
| U16 | `https://data.pequalnp.com/data/lemma/<id>.<ref>.json` | 390 opened, e.g. `L-alg-002.5044d744f289`, `L-alg-003.bc31b2c2118c`, `L-alg-004.50019e579dfa`, `L-gct-016.a01048f1a34d` | graveyard detail census |
| U17 | `https://data.pequalnp.com/data/map/overview.live.json?n=1057736` | base `data/map/overview.b3f9e53cb667.json` | 4 programs, IDs 19,786 + 21,264 + 25,542 + 77 = 66,669; `dead = 0`, `across = 0` |
| U18 | `https://data.pequalnp.com/data/plan.43c1768a84bb.json` , `.../plan_v2.95b8a1e85377.json` | `2026-11-24T20:32:00Z` / `2026-11-27T07:03:00Z` | `ruled_out`, `decisions`, `bets` |
| U19 | `https://data.pequalnp.com/data/papers.24dea669c578.json` | 167 papers, `states_at = 2026-12-15T00:34:02.749Z` | paper-title census |
| U20 | `https://data.pequalnp.com/data/letters.57590f761c03.json` | 5 letters | specialist-letter census |
| U21 | `https://data.pequalnp.com/data/strategy_notes.live.json?n=1798523737451` , `https://data.pequalnp.com/live.json` | `2026-12-29T05:55:52.002Z` / `05:55:37.451Z` | strategy headlines census |
| U22 | `https://data.pequalnp.com/data/search/index.c01994a0e9cc.json` | 36 shards | search-index schema check |
| U23 | `https://raw.githubusercontent.com/cslib-community/cslib-frontier/main/CslibFrontierResults/Entries/Crown.lean` | `OpenGoat2026Crown`, `PEqualNP.Outside.L_meta_17187 (PR #22238)`, `open-goat/pequalnp-proofs@283aa4af...` | upstream calibration |
| U24 | `https://raw.githubusercontent.com/cslib-community/cslib-frontier/main/CslibFrontierResults/Entries/CarryChain.lean` | `OpenGoat2026CarryChain`, Note 3 v2 1 Dec 2026, PRs #96877/#99852 | upstream calibration |
| U25 | `https://arxiv.org/abs/2612.29792` , `https://arxiv.org/html/2612.29792v1` (Appendix B.6, Table 14) | v1, 17 Dec 2026; audited commit `4db4bf9` (Lean 4.36.0) | independent Refuto audit cross-check |
| U26 | Local `PvNP-Lean/papers/circuit_angle_relativization.md` | in-repo HEAD `2aa8abd5` | C1-C9 audit |
| U27 | Local `PvNP-Lean/papers/watson_exact_count_certificates_60.md` | in-repo HEAD `2aa8abd5` | room 60 bridge absence |
| U28 | Local `watson/LOCAL_PRACTICE.md`, `watson/FIGURES_TEXT.md`, `watson/instructions.txt` | 2026-12-09 addendum; canonical figure text | governing practice + verbatim figure lines |

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) `notes/` corpus (1 note + 1 helper dir); (b) live `/desk/board` gap families (830 listed of 25,911); (c) graveyard entries (40,425 indexed, 390 detail-opened); (d) ruled-out / stood-down strategy routes and upstreamed calibration results. Symmetry: a *named algorithm family* (B-table), a *lower-bound method* (A-table), a *restricted-class circuit lower bound* (substrate), and a *finite negation-twin refutation* (vacuous as method evidence) are NOT interchangeable. Scale: uniform polynomial-time counting/decision over arbitrary polynomial-size inputs, not a finite exhaustive probe and not an oracle transcript.
- **Notes domain:** actors = `note-1` edge-function gate elimination, `lrat-link` proof-link generators; currency = gate count [gates], proof-link bytes [bytes]; anchor = checked rows L-meta-204/104/102/106/105/154/115/113 and verbatim note text.
- **Live-gap domain:** actors = 830 gap cards (`question` 504, `prove` 265, untitled 61; `hard` 550, `solid` 230, `open` 43, `warmup` 7); currency = named method/gadget [family], price [points], listed share [count]; anchor = verbatim gap title from `/desk/board` + exact `id`.
- **Graveyard domain:** actors = 40,425 refuted rows, 390 opened details, 386 negation twins, 4 substantive counterexamples, 0 barrier-tagged blocked entries; currency = counterexample [Lean-checked negation twin], `why_died` [reason string], program [tag]; anchor = exact `data/lemma/<id>.<ref>.json`.
- **Calibration/barrier domain:** actors = `OpenGoat2026Crown`, `OpenGoat2026CarryChain`, Refuto B.6 sweeps, C1-C9; currency = kernel check [trio axioms], reduction defects [count], CROSSES [count]; anchor = pinned cslib declarations + Refuto Table 14 + in-repo C1-C9.
- **Partition or union (Fig 9 :54-58):** UNION with named compounds; unbundled per [C] into Target A vs Target B and into the four graveyard sub-populations. Dependency order (Fig 3 :20-23): fixed budget → shadow test → opened-source census → novelty classification → factor assessment → unbundled verdicts. A novelty claim read below the opened-source anchor is a reading of nothing.

## 1. S1 - PERCEIVE (step 1): the single question, unbundled

**SINGLE QUESTION (verbatim intent, unbundled).** Do OpenGoat's `notes/`, the live `pequalnp.com` gap list, and the graveyard contain any ALGORITHM FAMILY or CONSTRUCTION mechanism relevant to (A) `#3SAT ∉ FP` / `#P ⊄ FP` or (B) `P = NP ⇒ PP = P` / `P = NP ⇒ #P = FP` that is genuinely NEW relative to B1–B16, A1–A12, and the substrate table?

**SHAPE AS AN ORDINARY TERM (`SHAPE61`, Fig 5 :65-66):** slots = `(source ∈ {notes/, desk/board, graveyard, plan_v2, upstream calibration}, target ∈ {A, B}, family_name, table_class ∈ {NEW-ALGORITHM-FAMILY, ALREADY-IN-TABLE, SUBSTRATE-ONLY, DEFECTIVE-OR-VACUOUS, NO-MATCH})`; bond = `⊢` only for opened-source verbatim anchors, `⇏` for the missing decision-to-counting bridge; falsifiers = Refuto B.6 defect counts, exact negation-twin count 386/390, exact denominator refusals R1/R2, and the C1-C9 failing terms; prices = `listed_gaps` [count], `opened_details` [count], `counterexamples` [count], `kernel_receipts` [count], never summed across currencies.

## 2. S2 - ROUTE (step 2): five-kind classification of what the census found

| route kind | items in this room | exact reason |
|---|---|---|
| **TRANSFERRED** | `Crown` (`2n` De Morgan one-hot lower bound), `CarryChain` (`3m−1` exact size), `note-1` gate elimination (`|E| + τ(G) − 1`), `L-alg-002` BSW width-k saturation death, `L-alg-003` Res(lin)/CDCL-over-parities death, `L-alg-004` integer Res(lin) death, `og-235d688b338b`, all desk PRG/hitting-set/#SAT items | already present as substrate or as B1–B16 / A1–A12 entries; carried unchanged, not re-derived |
| **NOVEL** | **none** | 0 NEW-ALGORITHM-FAMILY at fixed tolerance C6 |
| **BROKEN·rebinding** | `L-gct-016` ("The adjugate kills the radical of the determinant's Hessian") | bound to a false n=1 step; "False at n = 1: M = [0], E = [1]... True for n >= 2; restate with 2 <= n" |
| **BROKEN·mechanism** | `plan_v2` "A system of gadgets for exact matching as a road to a reduction"; `L-alg-002`, `L-alg-003`, `L-alg-004` | named mechanism refuted by checked counterexample (mixed-state cancellation; BSW Tseitin width; graph-PHP expander; semantic weakening) |
| **REFUTED** | 386/390 graveyard negation twins; `plan_v2` `ruled_out` counting arguments on crown/cycles and one-row-one-column counts | exact negation of checked finite statements or capped by own checked upper-bound circuits; no surviving algorithm family |

## 3. S3-S4 - Exact census tables with verbatim quotes and classifications

### 3.1 GitHub `notes/` and auxiliary directories (C1-C2)

| item (exact source) | verbatim quote | classification | why already in tables / substrate-only |
|---|---|---|---|
| `notes/note-1-edge-function-exact-size.md` (U4, blob `9b8d124c...`, 2026-11-23) | "This note asks a question: is this known? The statements below are checked by a machine checker (Lean 4 with Mathlib); no claim is made about whether they are known." ; "So, for f_G alone (A empty), on these classes the least circuit size is exactly \|E\| + tau(G) - 1, NOT gates included" ; "The bound is linear and does not bear on superlinear circuit lower bounds." | **SUBSTRATE-ONLY** | gate elimination on sparse graph edge functions; restricted-class circuit lower bounds (substrate) + A1/gate-elimination family; explicitly linear and not a counting algorithm or decision-to-counting bond; no `#3SAT`, `#P`, `PP`, or majority statement |
| `notes/data/lrat-link/{decode,genmono,gennot,genrow,mkrow}.py` (U5) | directory `notes/data/lrat-link`, 7 entries incl. `genrow.py` (11,057 B) | **SUBSTRATE-ONLY** | proof-complexity / LRAT proof-link generation infrastructure (substrate: proof complexity); no counting or search-to-count algorithm |
| `methods/find/example-bp-tree16.lean.txt`, `example-or16-columns.lean.txt` (U6) | 2 example `.lean.txt` files (1,718 B; 914 B) | **SUBSTRATE-ONLY** | branching-program / OR-column proof-search examples (substrate); no named counting algorithm |
| `reemit/pilot-roster.jsonl`, `reemit/roster.jsonl` (U7) | 2 roster files (3,398 B; 461,451 B) | **DEFECTIVE-OR-VACUOUS** (as algorithm evidence) | re-emission bookkeeping, not an algorithm family |
| `notes/graveyard`, `reemit/graveyard`, discussions graveyard/abandoned labels (U3, U7, U8) | absent in U3/U7; U8 100 discussions listed are Welcome/desk/refutation-unit/repository-mismatch threads | **NO-MATCH** (repo-side graveyard) | no repo-side graveyard exists; the graveyard is site-side (§3.3) |

### 3.2 Live `pequalnp.com` gap list (`/desk/board`, U11; 830 gaps, 734 titled, of 25,911 `open_gaps`; see R1)

| gap family (exact `id` example) | verbatim title quote | classification | table correspondence / failing status |
|---|---|---|---|
| `og-235d688b338b` | "Suppose #SAT for depth-2 linear threshold circuits with n inputs and n^(1+eps) wires runs in time 2^(n(1-delta)). Show that E^NP has a function outside depth-2 threshold circuits with n^(1+eps') wires" | **SUBSTRATE-ONLY** | conditional `#SAT` *upper bound ⇒ restricted-class lower bound* (reverse direction of Target A); restricted-class circuit lower bounds substrate; supplies no `#3SAT ∉ FP` method and no `P = NP ⇒ PP = P` bond |
| `og-e32614e44bca` | "Show that MKTP with threshold N/2 on N-bit inputs requires depth-d AC^0 circuits of size exp(Omega(N^(1/(2d))))... using a random self-reduction that is preserved under restrictions" | **ALREADY-IN-TABLE** | random self-reduction = B1 self-reducibility shape + A4 natural-property/MKTP meta-complexity substrate; applied to MKTP, not `#3SAT` |
| `og-1821240a9489` | "Make Kabanets-Impagliazzo quantitative for a restricted model: show that an explicit hitting set of size s^k for arithmetic formulas of size s and individual degree 2 implies either NEXP is not in P/poly or that the n x n permanent needs formulas of size n^g(k)" | **ALREADY-IN-TABLE** | B12 hitting-set/PRG derandomization; arithmetic-formula/permanent hardness-randomness substrate |
| `og-c11c7d73dc2d` | "Formalize the local-PRG method for De Morgan formula lower bounds on MKtP and MCSP over N-bit truth tables." | **ALREADY-IN-TABLE** | B12 local-PRG derandomization applied to formula *lower bounds* (A4/meta-complexity substrate), not to counting |
| `og-695d65c0ac89` | "compute both the minimum support size of an unweighted pseudorandom distribution with error 1/16 and the minimum support size of a weighted PRG" | **ALREADY-IN-TABLE** | B12 PRG / weighted-PRG derandomization, width-3 read-once BP finite instance |
| `og-89ff319d9627` | "Formalize Patrascu's reduction from 3SUM on n integers in [-n^3, n^3] to Convolution 3SUM, using an explicit almost-linear hash family modulo a random prime" | **ALREADY-IN-TABLE** | B5 hash isolation / hashing family (3SUM-to-3SUM reduction, not #3SAT counting) |
| `og-fe339177ea95`, `og-7c0b0b436e43` | "lower bounds from a PPZ-style isolated-solution count specialized to majority's boundary inputs" ; "lower bound based on counting isolated or critical satisfying assignments" | **ALREADY-IN-TABLE** | B11 short counting proofs / PPZ isolated-solution count, used for depth-3 circuit *lower bounds* (substrate) |
| `og-eb0f42b3208c` | "prove the probabilistic coding theorem pK^t(x) <= log(1/Pr[S outputs x]) + c log n... in the Lu-Oliveira-Zimand style argument" | **ALREADY-IN-TABLE** | B13 fixed-Dfun89 sampled-window / meta-complexity coding theorem (Lu-Oliveira-Zimand), time-bounded Kolmogorov substrate |
| coarse remainder of the 830 gaps (tally on titles, overlapping categories) | 518 finite exact enumeration/certificates, 221 communication/query complexity, 173 circuit/formula/BP lower bounds, 86 proof complexity, 47 GCT/permanent/Pfaffian, 13 meta-complexity, 13 counting/#SAT/PP | **SUBSTRATE-ONLY** / **NO-MATCH** | finite exact circuit sizes, communication lower bounds, Res(+)/PC/SoS, GCT Pfaffians; no new uniform counting-algorithm invention and no `P = NP ⇒ PP = P` construction; 96 untitled rows are not classified as methods (R3) |

### 3.3 Graveyard (`https://pequalnp.com/graveyard`, U12; index U15; details U16)

Verbatim page anchors: `<title>The graveyard · OpenGoat</title>`; `"Every approach that died, and why."`; `"A dead end is on the record too. Each one here names what it claimed, the barrier or counterexample that ended it, and what it left behind."`

**Exhaustive index tally (40,425/40,425):** all entries 5-tuples `[id, status, barrier_or_null, unix_ts, ref]`; `status` tally = `{"r": 40425}` (0 `"b"` = **0 barrier-labelled blocked entries** despite the page's Relativization / Natural proofs / Algebrization / Counterexample filter buttons); `a[2] = null` on all 40,425; program tally = meta 38,699 (95.73%), lib 1,576 (3.90%), clb 81 (0.20%), pcx 42 (0.10%), gct 24 (0.06%), alg 3 (0.007%).

**Opened detail census (390/40,425 = 0.965%, C5/R2):** `literal negation pair` 375 (96.15%), other exact-negation-twin phrasing 11 (2.82%), **substantive counterexamples 4 (1.03%)**; `barrier != null` 0; `why_died` present on 5 records (all 4 substantive + `L-gct-016` / `L-alg-004` overlap). Representative verbatim twin quote: `"Its literal negation pair, L-meta-1239, is checked (run-979519); recorded by the hub in the same act."` (`L-meta-1245`) and `"Its negation, L-pcx-109, is checked (run-027511, on an outside runner). The statement of L-pcx-109 is exactly the negation of this one."` (`L-pcx-110`). These are finite decided pairs, **not failed algorithm families**.

| substantive graveyard entry (exact source) | verbatim quote (`counterexample.description` / `why_died`) | classification | why already in tables / substrate-only |
|---|---|---|---|
| `L-alg-002` "Candidate 1: width-k resolution saturation decides 3-SAT" (U16) | CE: "Tseitin formulas on split grids (degree 3) are unsatisfiable 3-CNFs with no width-k resolution refutation, for every k: a Duplicator strategy, since deleting k+1 edges leaves a component over half" ; `why_died`: "candidate dead (BSW 2001)" | **SUBSTRATE-ONLY** / **DEFECTIVE-OR-VACUOUS** (refuted decision algorithm) | width-k resolution saturation is a *decision* algorithm for 3-SAT killed by Ben-Sasson–Wigderson (J. ACM 48(2), 2001) width lower bounds; proof-complexity substrate + A5/A6 proof complexity; refuted, not a counting mechanism for A or B |
| `L-alg-003` "Candidate 3 premise: unsatisfiable 3-CNFs have polynomial-size Res(lin) refutations" (U16) | CE: "Candidate 3 premise false: for every polynomial some unsatisfiable 3-CNF (graph pigeonhole on an expander, L-pcx-048) has no Res(lin) refutation within it; Res(lin) lines are at most twice Res(+) lines (L-pcx-018)." | **SUBSTRATE-ONLY** / **DEFECTIVE-OR-VACUOUS** | CDCL-over-parities / Res(lin) refutation-size premise refuted; B4 Yates/ANF + proof-complexity substrate; refuted, not a survival receipt |
| `L-alg-004` "HARD LINK: bit PHP needs superpolynomial dag-like Res(lin) refutations over the integers" (U16) | CE: "Semantic weakening derives \"two pigeons share a hole\" as one line; each of its equations is cut against one clause. Bit PHP has a dag refutation of size at most a degree-9 polynomial in 2^l at every l, so no superpolynomial bound holds." ; `why_died` (last): "EGI needs Pr[sigma falsifies L] = 2^-rank (F2 only: rank-q nested sums are all false w.p. 1/2 over Z); line-determined closure gives only width (L-lib-102)" | **SUBSTRATE-ONLY** / **DEFECTIVE-OR-VACUOUS** | 9 recorded attempt deaths (Delayer + Littlewood-Offord, Braun F2 over Z, Alon-Furedi, EGI rank, fat lines); proof-complexity substrate; a *lower-bound* link refuted, not a counting-algorithm family |
| `L-gct-016` "The adjugate kills the radical of the determinant's Hessian" (U16) | CE: "False at n = 1: M = [0], E = [1]. det_1 is a variable so its Hessian is zero and E is in the kernel, but the adjugate of a 1 x 1 matrix is 1, so adj(M) E = E. True for n >= 2; restate with 2 <= n." ; `why_died`: "superseded: seat-redteam-1 settled the lemma." | **BROKEN·rebinding** / **SUBSTRATE-ONLY** | GCT geometric step (A8 asymptotic spectrum / GCT substrate), broken by boundary n=1; no counting-algorithm content |
| 386/390 negation twins (e.g. `L-meta-1245`, `L-pcx-110`, `L-lib-28596`, `L-clb-804`, `L-gct-228`) | "Its literal negation pair, ... is checked (run-...); recorded by the hub in the same act." / "Its negation, ... is checked (...). The statement of ... is exactly the negation of this one." | **DEFECTIVE-OR-VACUOUS** (as algorithm-family evidence) | finite exhaustive search / `decide` complements: circuit-size, ring-resolution, cover-formula, masked-Pfaffian finite probes; 0 algorithm families |

### 3.4 Ruled-out strategy routes, calibration results, and Refuto cross-check

| item (exact source) | verbatim quote | classification | table correspondence / failing status |
|---|---|---|---|
| `plan_v2.json` `ruled_out` (U18, `2026-11-27T07:03:00Z`): "A system of gadgets for exact matching as a road to a reduction" | "the fan-out gadget found has mixed states on both sides of the target count, so copies can cancel; stood down the same evening." | **SUBSTRATE-ONLY** / **BROKEN·mechanism** | circuit-lower-bound reduction gadget; construction mechanism refuted by cancellation, not a counting algorithm |
| `plan_v2.json` `ruled_out`: "Counting arguments on the crown, on a second family beside it and on cycles as a road to the threshold" | "Our own circuits cap them: the crown has a circuit of about 3n gates (checked in Lean, L-meta-19062), under the threshold; a proposed floor of 4n - 6 on that second family was refuted (checked in Lean, L-meta-18140)." | **SUBSTRATE-ONLY** | restricted-class circuit lower bounds; killed by own upper-bound circuits |
| `plan_v2.json` `ruled_out`: "Any count made on the one-row-one-column inputs (reads of inputs, rectangles, wires that mix rows with columns)" | "a circuit on these inputs is within a linear allowance of a circuit for the edge rule on all inputs, and every graph has a circuit that gathers the name bits at about two gates a line a side" | **SUBSTRATE-ONLY** | circuit-size accounting, not model counting |
| `Crown.lean` (U23) | `"PEqualNP.Outside.L_meta_17187 (PR #22238)"` ; "2 * n ≤ c.size for every n ≥ 3 over the De Morgan basis when not gates are charged." | **SUBSTRATE-ONLY** | restricted-class circuit lower bounds (already in substrate); confirmed via pinned cslib declaration `two_mul_le_size_of_computes_crown` |
| `CarryChain.lean` (U24) | `"L-meta-98338, L-meta-98342, L-meta-107371, and §2 exact size 3m - 1"` ; `https://opengoat.com/papers/note-3` | **SUBSTRATE-ONLY** | exact circuit size for carry chain; substrate, no counting algorithm |
| `papers.json` (U19, 167 papers), `letters.json` (U20, 5 letters), `strategy_notes.json` (U21) | titles e.g. "Fractional packings with prescribed integer counts", "Counting subfunctions for element distinctness", "The growth rate of mask counts on disjoint triples"; letter LT-002 "Is the exact value \|E\| + tau(G) - 1 ... known?" | **SUBSTRATE-ONLY** / **NO-MATCH** | finite exact counts of circuit/permanent/formula objects, not counting algorithms for `#3SAT`; no new B1-B16 family |
| Refuto Appendix B.6 (U25, commit `4db4bf9`) | "6 ... Contradictory / false subgoal pair", "64 ... Parent-restating split", "11 ... Unused subgoal (12 subgoals)", "21 ... Cyclic component (5 components, 19 parent steps)"; "Manual inspection of sibling subgoals in the 11 unused-subgoal reductions uncovered two false subgoals" (`R_meta_5813_2/h_lower`, `R_meta_2876_1/h_or`) | **DEFECTIVE-OR-VACUOUS** (receipt gate) | independent audit: 0 OpenGoat reduction/gap promoted to a receipt here; no new algorithm family survives this gate |

## 4. SUPPORT × REACHABILITY × NOVELTY factor assessment (before minting)

No item is proposed as NEW by this room. The three nearest surface candidates are scored explicitly on all three factors **before** any mint; a zero in any factor forces `INERTNESS-<name>61` and mints NO candidate (Fig 6 :21-22).

| nearest surface candidate | SUPPORT | REACHABILITY | NOVELTY | product | booking |
|---|---|---|---|---|---|
| **N61-1** `L-alg-003` CDCL-over-parities / `Res(lin)` refutation-size premise (B4-adjacent) | **0** | 0 | 0 | **0** | `INERTNESS-ResLinCDCL61`: explicitly refuted by `L-pcx-048` expander graph PHP; also a *decision/refutation* algorithm, not a `#3SAT` counting mechanism |
| **N61-2** `og-235d688b338b` `#SAT` for depth-2 THR circuits ⇒ `E^NP` lower bound | 0 | **0** | 0 | **0** | `INERTNESS-THRSATBridge61`: wrong direction (upper bound ⇒ restricted lower bound, not `#3SAT ∉ FP` or `P = NP ⇒ PP = P`); restricted-class substrate |
| **N61-3** `og-e32614e44bca` random self-reduction preserved under restrictions (MKTP) | 0 | **0** | 0 | **0** | `INERTNESS-MKTPSelfRed61`: B1 self-reducibility already in table; target is MKTP `AC^0` lower bound, not `#3SAT` or `PP` |
| **N61-4** `plan_v2` exact-matching gadget system | **0** | 0 | 0 | **0** | `INERTNESS-ExactMatchingGadget61`: "mixed states on both sides of the target count, so copies can cancel"; stood down |

**Product verdict:** 0 candidates minted, 4 `INERTNESS` bookings, `CROSSES = 0` in `closure(Gamma61)`. MDL bargain: `cost(φ)` charges source-opening and exact tallying effort; `cost(R)` would be a genuinely new counting/decision-to-counting atom; acceptance is never claimed because no such atom surfaced (Fig 2 :45, Fig 9 :60).

## 5. S5-S6 - Unbundled verdicts against A and B

- **Verdict A (`#3SAT ∉ FP` / `#P ⊄ FP`): NO-MATCH-OpenGoatAlgorithmFamilies61.** No new algorithm family or construction mechanism for proving `#3SAT ∉ FP` or `#P ⊄ FP` exists in the opened `notes/` (1 note), the 830 listed live gaps, or the 40,425-entry graveyard (390 details opened) relative to A1-A12 and the substrate table. Exact census of what WAS found: 1 linear gate-elimination note (`|E| + τ(G) − 1`, substrate), 830 desk gaps dominated by finite exact enumeration/certificates (518), communication/query (221), circuit/formula/BP lower bounds (173), proof complexity (86), GCT (47), with the 13 counting/#SAT/PP-titled items all mapping to B1/B5/B11/B12/B13 or restricted-class `#SAT` upper-to-lower substrate; 4 substantive graveyard counterexamples all proof-complexity or GCT substrate (`L-alg-002`, `L-alg-003`, `L-alg-004`, `L-gct-016`), plus 386/390 exact-negation-twin finite probes that name no algorithm family at all. Refuto B.6 gate applied: 6 contradictory/false subgoal pairs, 64 parent-restating splits, 11 unused subgoals, 5 cyclic components / 21 reductions / 19 parent steps, 2 false subgoals at `4db4bf9`.
- **Verdict B (`P = NP ⇒ PP = P` / `P = NP ⇒ #P = FP`): NO-MATCH-OpenGoatAlgorithmFamilies61.** No new decision-to-counting or equality-to-threshold bond exists in the same sources relative to B1-B16 and the substrate table. The required non-relativizing upper-bound atom remains uninhabited in `closure(Gamma61)`: S2 carries room 60's explicit NO-MATCH for `PP ⊆ P^{C_=P}`, S3 carries C1-C9 `CROSSES = 0`, S4 carries the folklore/Beigel/Rothe barriers. Refuto B.6 additionally blocks treating any OpenGoat reduction as a receipt for such a bond.
- **Booking:** `NO-MATCH-OpenGoatAlgorithmFamilies61` (both A and B, formal condition on `closure(Gamma61)` and denominators C1-C8/R1/R2). `CROSSES = 0`; 0 `NEW-ALGORITHM-FAMILY`; 0 `NOVEL` routes; 0 kernel receipts.

## 6. S7 - Step 7 order and eight-step canonical walk

**SEARCHED (asked first).** Is a new algorithm family already in `closure(Gamma61)` and unfound? NO for A and B: B1-B16, A1-A12, substrate, rooms 56-60 (C1-C9, Q1-Q8, Theorem 58.2, PP fixed-k bootstrap, EQ/C_=P certificates) were compared against the full opened census; absence booked with exact denominators, never promoted to impossibility (Fig 8 :39).

**INWARD.** Does any in-repo receipt (kernel-checked in `closure(Gamma60)`) already supply a new counting family? NO: C1-C9 all `DOES NOT CROSS`; room 60 `EqToThresholdBridge` uninhabited; no new `.lean` work performed in this records-only room.

**OUTWARD / import (this room).** Opened U1-U28; found 0 NEW-ALGORITHM-FAMILY, 0 crossing atoms; imported calibration (Crown, CarryChain, Refuto B.6) and exact negative census only. Effects travel, causes do not (Fig 6 :30): the *effect-shape* of OpenGoat's work is finite exact certificate/reduction engineering on restricted models, which corroborates that no uniform decision-to-counting atom is present; no local OpenGoat mechanism vocabulary is imported into our proof obligation.

| canonical step | verdict / stuck location |
|---|---|
| 1 PERCEIVE | single unbundled question A/B with fixed denominators C1-C8 |
| 2 ROUTE | 0 NOVEL, 6 TRANSFERRED-class rows, 2 BROKEN, 3 REFUTED-class rows (§2) |
| 3 MINT | 0 minted; 4 `INERTNESS-<name>61` zero-factor bookings (§4) |
| 4 ACCEPT | no candidate reaches acceptance; MDL bargain not claimed |
| 5 SETTLE | `NO-MATCH-OpenGoatAlgorithmFamilies61` on A and B (§5) |
| 6 PROMOTE | `R_T` metered: 0 promotions, 0 kernel receipts, 0 atoms added |
| 7 gap questions | SEARCHED → INWARD → OUTWARD/import walked in order above; **STUCK AT step 3 MINT**: no OPENED source supplies an atom with SUPPORT > 0 and NOVELTY = 1; no candidate can be named because all found mechanisms are already in B1-B16 / A1-A12 / substrate or are refuted/vacuous, and 25,081 unlisted gaps + 40,035 unopened graveyard details remain outside the declared denominator |
| 8 REPEAT | one loop on `closure(Gamma61)`; a second loop on the same closure is refused as a rename |

**Triangulation:** Fig 6 :21-22, Fig 8 :32/:39/:57, Fig 9 :60, and Fig 13 :113/:134 are low-overlap lines converging on "0 crossing atoms in `closure(Gamma61)`; the required import, if any, lies outside the declared OpenGoat denominators". World corroboration: Refuto B.6, Crown/CarryChain entries, `notes/` text, `/desk/board`, graveyard details; none overrules the figures. Strain test: no strained line; BGS attribution disagreement in C1-C9 §6.1-6.2 is reported, never averaged.

## 7. All-figures compliance (13 + Operators + Symbols + Fig 14, quoted verbatim, applied simultaneously)

| figure | governing verbatim line(s) | how this ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | A, B, notes/, desk/board, graveyard index, graveyard details, Refuto gate kept in separate slots; no aggregate "algorithm progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | U1-U28 opened anchors settle the census; `/desk/board`, `head.json`, `graveyard.json`, and `papers.json` share one OpenGoat hub evidence pool and are counted as one witness, not four; 0 minted candidates means manufacture did not overrule the ground |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | budget → shadow test → census → classification → verdict; any Target B claim read below the missing `EqToThresholdBridge` is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | census fixes relations across 4 domains with separate currencies (family / counterexample / denial twin / defect count); `R_T = 0` metered |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `SHAPE61` and `NO-MATCH-OpenGoatAlgorithmFamilies61` typed with falsifiers and declared denominators; 0 terms settled by title alone |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | NOVELTY scored relative to B1-B16/A1-A12/substrate; 0 atoms imported, 0 minted, 4 `INERTNESS` bookings |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | room 61 differs from room 60 (internal B-6 containment audit) and C1-C9 (in-repo receipt audit): residual is the OUTWARD OpenGoat source census requested by the user |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma61)` declared [D]; NO-MATCH is formal inside C1-C8/R1/R2, never an impossibility over unlisted gaps or future literature; S4 barriers reported |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] unbundles Target A, Target B, and four graveyard sub-populations; C1-C8 are filters, verbatim opened quotes and exact tallies are witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | C1-C8 and `closure(Gamma61)` are conventions; NO-MATCH and INERTNESS are verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | habitat = enumerated U1-U28 export (1 note, 830 gaps, 40,425 graveyard rows, 390 details); no claim other sites or future PRs cannot contain an atom |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | missing `EqToThresholdBridge` typed; `listed_gaps` [count], `opened_details` [count], `counterexamples` [count], `kernel_receipts` [count] held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | viable in-closure paths from OpenGoat sources to a new counting atom = 0, reported as NO-MATCH/INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | "graveyard approach", "algorithm family", "checked lemma", "gap", "reduction" kept as distinct readings; 386 negation twins and 64 parent-restating splits are retained as noise/lineage, not mistaken for methods or receipts |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | `⇒` would require a new decision-to-counting bond (0 produced); `¬` books NO-MATCH, 4 INERTNESS, 0 barrier-labelled blocked entries; price of the missing bond is unchanged from room 60 |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma61)` declared; `R` per slot (A, B, notes, desk, graveyard), never averaged |

## 8. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma61)` declared in §0 before any source was opened; `closure(Gamma60)`, C1-C9, rooms 56-60, Crown/CarryChain and Refuto B.6 imported, not re-issued; one loop only, no second loop on the same closure.
2. **Anchor read too narrowly:** every claim in §3 is anchored to an OPENED URL + commit/version stamp + exact verbatim quote (U1-U28); 390 graveyard details opened rather than inferred from the index; Refuto B.6 exact defect counts quoted from Appendix B.6 at commit `4db4bf9`; R1/R2 book uncovered denominators explicitly; 0 titles or abstracts promoted to receipts; 0 kernel receipts claimed.
3. **Inert vocabulary:** `NO-MATCH-OpenGoatAlgorithmFamilies61`, 4 `INERTNESS-<name>61` bookings, `SHAPE61`, and the five census classes each refuse or admit a specific item; no descriptive label that cannot decide a step.
4. **Pricing that is descriptive:** C1-C8 fixed before the first opened source and never re-widened; R1-R6 booked before the scan; `listed_gaps` [count], `opened_details` [count], `counterexamples` [count], and `kernel_receipts` [count] in separate units and never summed; 0 post-hoc tolerance re-dial; 0 Lean compiles; 0 push.
5. **Repetition as traction:** one new question (targeted OUTWARD OpenGoat scan), one new exact census (notes + 830 desk gaps + 40,425 graveyard index + 390 details + Refuto gate), 4 new named `INERTNESS` bookings and 1 new `NO-MATCH` booking; B1-B16 / A1-A12 / substrate / C1-C9 / room 60 imported, not re-derived.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the user's request to check `notes/`, the live `pequalnp.com` gap list, and "the graveyard" for algorithm families not in our past tables; ended with `NO-MATCH-OpenGoatAlgorithmFamilies61` on A and B, 0 NEW-ALGORITHM-FAMILY, 0 crossing atoms, 4 `INERTNESS` bookings, exact 40,425-row graveyard index census, exact 390-row detail census, and exact 830-row live gap census (0 `.lean` edits).
2. **WHAT TRACTION HAS BEEN FOUND:** `notes/` = 1 note + 1 helper dir (0 graveyard); live `/desk/board` = 830 gaps / 734 titled of 25,911 (3.203%), 13 counting/#SAT/PP-titled items all mapped to B1/B5/B11/B12/B13 or substrate; graveyard = 40,425/40,425 indexed, 100% `"r"`, 0 `"b"`, 0 barrier-tagged; 390/40,425 (0.965%) details = 386 negation twins + 4 substantive counterexamples (`L-alg-002`, `L-alg-003`, `L-alg-004`, `L-gct-016`); `plan_v2` 12 `ruled_out` routes; Refuto B.6 6/64/11/5(21,19)/2 defect counts at `4db4bf9`.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `#3SAT ∉ FP`, `#P ⊄ FP`, `PP ⊆ P`, `#P ⊆ FP`, `PP ⊆ P^{C_=P}`, `EqToThresholdBridge` remain uninhabited. Closing requires an OPENED non-relativizing algorithm/construction atom outside the declared OpenGoat denominators (or an audit of the 25,081 unlisted gaps / 40,035 unopened details under a new declared room, not this one).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting (4 zero-factor rows); Target A vs Target B; B1/B5/B11/B12/B13 vs A1/A4/A5/A6/A8 vs substrate; negation twin vs substantive counterexample; `blocked`=0 vs `refuted`=40,425; Refuto B.6 defect counts; BGS attribution disagreement in C1-C9 reported, never averaged.
5. **STATUS PER QUESTION:** A = NO-MATCH-OpenGoatAlgorithmFamilies61; B = NO-MATCH-OpenGoatAlgorithmFamilies61; repo-side graveyard = NO-GRAVEYARD-FOUND (site-side graveyard exists at U12/U15); `/desk/next` = HTTP 410 Gone; N61-1..N61-4 = INERTNESS (product 0); C1-C9 / room 60 / Crown / CarryChain = TRANSFERRED, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-census room on U1-U28 (one question, five named failures #1/#5); next room, if any, is a genuinely external OUTWARD/import room with a new declared closure, or a separately scoped census of unlisted desk gaps under a new denominator.
7. **TRAVERSAL:** ZOOM (user request → repo notes → live desk export → graveyard index → 390 details → 4 substantive mechanism deaths → Refuto receipt gate), not a dial turn on tolerance; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from opened OpenGoat sources to a new counting atom = 0; every candidate has SUPPORT = 0 or REACHABILITY = 0 or NOVELTY = 0.
9. **SHAPE AS ANSWER:** `SHAPE61`, `NO-MATCH-OpenGoatAlgorithmFamilies61`, and 4 `INERTNESS-<name>61` bookings written as ordinary terms with declared falsifiers and separate prices.
10. **TRANSFER AUDIT:** carried unchanged: B1-B16, A1-A12, substrate table, C1-C9 (`CROSSES = 0`), room 60 `PP ⊆ P^{C_=P}` NO-MATCH and `EqToThresholdBridge`, Crown/CarryChain, rooms 56-59 results. Did NOT transfer: `L-alg-002`/`003`/`004` refuted mechanisms into B4/A6 (loss: refuted by checked counterexamples); `og-235d688b338b` into Target A (loss: wrong direction, restricted THR circuits); `og-e32614e44bca` into B1 novelty (loss: B1 already in table, MKTP not `#3SAT`); 386 negation twins into algorithm-family evidence (loss: finite exact-negation complements); any OpenGoat reduction into a receipt (loss: Refuto B.6 six failure modes). Attached at this stratum: exact U1-U28 ledger, C1-C8 denominators, 40,425/390/830 census tallies, 4 `INERTNESS` bookings.
11. **DEPTH:** broad-and-shallow OUTWARD source sweep followed by narrow detail opening on all non-meta graveyard rows; exact tally denominators declared before opening.
12. **DISTANCE (Doppler):** N_before = 3 requested source classes + 1 user interest ("algorithm families etc we haven't tried"); N_after = 1 exact repo-notes census + 1 exact 830-gap census + 1 exact 40,425-graveyard-index census + 1 exact 390-detail census + 1 exact Refuto B.6 gate + 4 INERTNESS + 1 NO-MATCH on A and B. Closed minus spawned = +6 named refusals/bookings, 0 kernel terms, 0 new atoms; net shift positive in diagnosis, 0 in formal closure. zoom depth = OpenGoat source-export stratum; error_named = yes (exact 386/390, 4/390, 0/40,425 barrier-tagged, 830/25,911, 6/64/11/5/21/19/2). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** user question → (1) `notes/` leaf: 1 note SUBSTRATE-ONLY, 0 graveyard; (2) live-gap leaf: 830/25,911 with R1 refusal, 8 named family rows ALREADY-IN-TABLE/SUBSTRATE-ONLY; (3) graveyard-index leaf: 40,425/40,425 tallied, 0 blocked; (4) graveyard-detail leaf: 390 with R2 refusal, 386 negation twins DEFECTIVE-OR-VACUOUS, 4 substantive SUBSTRATE-ONLY/BROKEN; (5) `plan_v2` ruled-out leaf: 3 named mechanisms SUBSTRATE-ONLY/BROKEN; (6) calibration leaf: Crown/CarryChain SUBSTRATE-ONLY; (7) Refuto B.6 leaf: receipt gate applied, 0 reductions counted. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** 4 `INERTNESS` bookings manufactured freely at fixed budget; opened sources and exact tallies decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** ~35 tool calls, 390 detail JSONs, 1 desk export, 0 Lean compiles, 0 tolerance widened, 0 push.
16. **WORK SPLIT:** search/census-heavy (~75% opened-source retrieval and exact tallying, ~25% figure/quote compliance and classification), consistent with a targeted OUTWARD/import scan.
17. **REPEAT / STATUS:** one loop on `closure(Gamma61)`; a second loop on the same closure is refused as a rename.

## 10. Verdict and explicit no-receipt / no-claim statement

**`NO-MATCH-OpenGoatAlgorithmFamilies61` (A and B, unbundled); `CROSSES = 0`; 0 `NEW-ALGORITHM-FAMILY`.** In the opened `notes/`, the live `pequalnp.com/desk/board` gap export (830 of 25,911), and the site-side graveyard (40,425 indexed, 390 details opened, plus `plan_v2.json` ruled-out routes), every algorithm family or construction mechanism found is either already in B1–B16 / A1–A12, belongs to the restricted-class circuit / proof-complexity / GCT / meta-complexity substrate, is a finite exact-negation twin (386/390), or is refuted by an opened counterexample (`L-alg-002`, `L-alg-003`, `L-alg-004`, `L-gct-016`, `plan_v2` exact-matching gadget). None supplies a new uniform counting algorithm for `#3SAT`/`#P` (Target A) or a new non-relativizing decision-to-counting / equality-to-threshold bond for `P = NP ⇒ PP = P` / `P = NP ⇒ #P = FP` (Target B). The site-side graveyard **exists** (U12/U15), while no repo-side `notes/graveyard`, `reemit/graveyard`, or graveyard-labelled directory exists (U3/U7/U8); `/desk/next` is HTTP 410 Gone and `/desk/board` is the live gap endpoint.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma61)` beyond this paper. `SHAPE61`, `NO-MATCH-OpenGoatAlgorithmFamilies61`, and the 4 `INERTNESS-<name>61` bookings are record classifications, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All Crown/CarryChain statements anchor to exact cslib declarations at pinned rev; Refuto B.6 anchors to the verbatim published Appendix B.6 at commit `4db4bf9`; OpenGoat claims anchor to opened URL + commit/version stamp + exact quote. Per S1, no OpenGoat gap or reduction is counted as a receipt without screening for the 6 contradictory/false subgoal pairs, 64 parent-restating splits, 11 unused subgoals, 5 cyclic components / 21 reductions / 19 parent steps, and 2 false subgoals.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `#3SAT ∉ FP`, `#P ⊄ FP`, `PP ⊆ P`, `#P ⊆ FP`, `PP ⊆ P^{C_=P}`, or `EQ ∈ P`, and does not assert that no new algorithm family exists outside `closure(Gamma61)`, among the 25,081 unlisted gaps, among the 40,035 unopened graveyard details, or in future literature. By [D], `NO-MATCH`, `INERTNESS`, `SUBSTRATE-ONLY`, `DEFECTIVE-OR-VACUOUS`, and `CROSSES = 0` are formal conditions on this declared closure and fixed denominators, not mathematical impossibility statements.
