# WATSON MEASURE-LADDER RULING (691113 resume)

Run: measure_ladder_resume_691113, stamps 20261209_171300 through 20261210_013006. Date: 2026-12-10.
Mode: grounded (the LP duals, the MILP covers and the all-inputs cover checks settle each rung; the census assertion settles the toy encoding).
Discipline note: this pass makes NO P=NP or P!=NP claim and states no lower bound against any circuit class. s_top(n) is minDNF(SAT_n) - 1 for the toy encoding at width n, a DNF-only statement (the toy's own honest scope, run177_toy_witness.py header). The filters remain filters.

## QUESTION

The measure-ladder pass's continuation. The prior pass died silently (exit 1, no traceback) inside a dense LP call at ~23.5 min, during n=10 rung s=12's first LP call, leaving 11 green rungs banked and four outputs unmeasured. In effect terms, what each option leads to: bank the demand rows demand(n) = 2*s_top(n)+1 CERT where a verified collapse DNF exists, and the C9 transport table's hardness bill gains the window at that width; bank honest LB floors where the wall-clock guards breached, and the table gains a lower bound with the priced failure attached. Decided here: (a) n=10 rungs 12 and 13; (b) the n=12/14 read-only dual re-verification; (c) the four new widths 6, 9, 11, 13.

## DOMAIN CENSUS

Relations: per width n, rungs s = 1, 2, ...; each rung is one LP/MILP call pair on the greedy set A; rungs are independent (each starts from an empty A), so the crash at rung 12 did not corrupt rungs 1-11.

Three domains, ordered by dependency:

1. INSTRUMENT (the ladder greedy). Actors: the per-rung LP (packing dual, max sum w subject to pattern loads <= 1) and MILP (minimum integer cover) calls, one subprocess per rung after the crash guard. Currency: rung verdicts, WITNESS (nu* > s, or no integer s-cover) and COLLAPSE (a full-correct s-term DNF), plus the A receipts. Anchor: the toy census (CENSUS_ACCEPTED, asserted per width) and the banked Run 183/816 receipts.
2. TRANSPORT TABLE (the demand rows). Actors: rows keyed by width n. Currency: demand(n) = 2*s_top(n)+1, Run 884's declared gate keying (watson_q85_rekey.md :114). Anchor: the collapse DNFs, each verified over all 2^n inputs.
3. PROJECTION (the +9.60/width law). Actors: fitted slopes over banked rows. Currency: slope and R^2. Anchor: the banked face values (Run 886/901/908). This domain depends on domain 2 and cannot move it.

## TETHER (primary, verbatim)

- Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor." -> What settles each row is the verified collapse DNF over all inputs, not the solver's claim and not the projection. A collapse DNF does not move when the instrument's presentation (dense or sparse) is pushed on; that was checked at n=7/8 (r4) and again by the independent re-verification of all 11 banked covers this pass. Triangulated (independent re-verification + the banked run's own check + the byte gates).
- Fig 3 :18 "The break is drawn between three and four as an illustration. Where a given chain stops is a reading, never a property of the chain." -> The prior pass's death at rung 12 is a reading of where that run's chain stopped, not a property of the ladder. The resume re-reads at the break itself (the exact rung that died) instead of optimizing links above it.
- Fig 3 :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." -> Nothing was concluded from the dead rung. The floor convention (bank at the last completed rung) is this line's operational form.
- Fig 12 :125 "A composition costs in two currencies, and they do not add." and Fig 12 :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall." -> The demand row is the bits currency (the hardness bill: k = 2*s_top+1 packing units per carrier, watson_q85_rekey.md :114-117). The wall-clock caps and the crash price the actions currency. The n=13 row is the two currencies meeting honestly: rungs 1-16 bought WITNESS certificates (bits-side progress), rung 17 breached its cap (actions-side refusal), and the row banks ">= 33 (floor)" rather than a face value. The two accountings are held apart, never summed. Triangulated with Fig 9 :60.
- Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." -> The rung cap and campaign cap are filters. The TIME-CAP verdict is never read as a statement about minDNF(SAT_13); it is a budget receipt. The verdicts are the WITNESS duals and the verified collapse DNFs only.
- Fig 6 :42 "What is recorded only grows. What is reachable is derived, and it can fall." -> The no-erase discipline: the eleven green rungs, the gate rows and even the three duplicate COLLAPSE rows (a relaunch artifact, see receipts) stay in the jsonl; the s_top verdicts read the first collapse row and are unaffected.
- Fig 13 :130 "A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." -> The A lists, the duals w, the covers and the logs banked per rung are the rungs; the ruling reads from them and re-derives nothing.

Triangulation: the governing pair (Fig 12 :125-126, Fig 9 :60) has low overlap; Fig 2 :29-30 and Fig 13 :130 anchor from independent sides. World corroboration below is confirming, not deciding.

## WORLD (secondary, each source read)

1. Logic synthesis, exact two-level minimization. Nowick, "The Quine-McCluskey Method Handout", Columbia CSEE W4823, 2016: "The goal of the method is to cover all the rows using a minimum-cost cover of prime implicants." Wikipedia, "Quine-McCluskey algorithm" (read 2026-12): "Step two of the algorithm amounts to solving the set cover problem; NP-hard instances of this problem may occur in this algorithm step." MIT 6.111 handout (Two-Level Boolean Minimization): "This is the classical minimum covering problem." nanoHUB ECE512 slides (Raghunathan): "Find the minimum subset of columns that covers all rows. NP-complete problem!" Prediction for this pass: an exact minimum-cover certificate (the instrument's MILP integer_cover) is the field's standard sound instrument for a min-DNF statement, and the LP relaxation's dual (the instrument's packing LP) is the standard lower-bound side of the same chart. Corroborates: the WITNESS/COLLAPSE verdicts are ordinary, sound certificates, not exotic ones. The world decides nothing here; the verified DNFs do.
2. The record (the corpus's own prior runs). watson_q85_rekey.md :114-123: demand(n) = 2*s_top(n)+1, Run 884's declared gate keying; "+9.60/width, R^2 = 0.964, Run 886/901; classified ACCELERATING-UNDER-PROJECTION, Run 901's own word, two of the four rungs FLOORS at n = 12/14: s_top >= 27, >= 32"; "the meet n* = 7 is a TOUCH (2 = 2), the first exceed n = 8 (5 > 3)". Corroborates the keying and locates the meet; the projection is a classified projection, out of its fitted range below n = 7.

SEARCHED (asked first, per step 7): the closure searched is the record itself. The prior pass's green results (29 banked rows, the gate log) and the crash (the log's last line at 1411.5s, exit 1, no traceback) were read before anything was re-run; the eleven n=10 rungs and the n=7/8 gate legs were never re-derived. What the record holds and unfound: the rungs above 16 at n=13 are in the closure of the instrument but were not reached this pass; that is a budget fact (unreachable-at-this-cap), not an underivability claim (Fig 8 :40-42's distinction).

## VERDICT (from the figures)

The demand rows, banked:

| n | s_top | status | demand(n) = 2*s_top+1 | certificate |
|---|-------|--------|------------------------|-------------|
| 6 | 1 | CERT | 3 | COLLAPSE at s=2; the 2-term DNF (01****, 100***) verified correct over all 64 inputs |
| 9 | 9 | CERT | 19 | COLLAPSE at s=10; the 10-term DNF verified correct over all 512 inputs |
| 11 | 20 | CERT | 41 | COLLAPSE at s=21; the 21-term DNF verified correct over all 2048 inputs |
| 13 | >= 16 | LB floor (TIME-CAPPED) | >= 33 (floor) | rungs 1-16 WITNESS (nu* = 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 11.5, 13.0, 13.5, 15.0, 15.5, 17.0); rung 17 breached its cap (A size 130 at the cap, no verdict read) |

Supporting legs:

- (a) s_top(10) = 12 CERT, demand(10) = 25. Rung 12: WITNESS nu* = 12.5, A = 90, byte-identical (on and off lists) to the Run 816 bank. Rung 13: COLLAPSE, A = 97, byte-identical, the 13-term DNF banked and verified over all 1024 inputs. The exact call-shape that killed the prior pass completed cleanly in its isolated subprocess (297.6s and ~336s).
- (b) r5 PASS: the banked Run 1032 currency rows re-verified read-only, n=12 17/17 dual rows feasible with sum(w) = stored nu > s, top rung 27 matching; n=14 32/32, top rung 32 matching. The floors s_top >= 27, >= 32 stand.
- Gate legs r1-r4 (prior pass, untouched): n=10 rungs 1-11 byte-identical (sizes 11/20/26/31/36/47/52/61/66/73/85, every rung WITNESS with nu* = s+1); n=7 WITNESS 1,2 + COLLAPSE 3 (minDNF = 3, Run 183); n=8 WITNESS 1..5 + COLLAPSE 6 (minDNF = 6, DNF8N match); n=7/8 sparse-vs-dense verdict equivalence with identical A sizes.

Cost if wrong: a wrongly CERT'd row would overstate the hardness bill at that width and corrupt the C9 transport table's keyed window (the budget predicate wit.card < k reads these rows, watson_q85_rekey.md :116-117). A wrongly low floor would understate it, which is safe-side.

Undoable: yes. The rows are keyed artifacts in measure_ladder_691113_out.json and the jsonl; a correction is an appended, re-keyed row, never a deletion (Fig 6 :42).

Reversed by: (1) an independent re-run at the same width with a different presentation (the sparse/dense equivalence shape checked at 7/8); (2) any failure of the all-inputs cover check on a banked collapse DNF (the check itself is banked at Temp/opencode/mlr_collapse_verify_out.json; all 11 rows passed); (3) a census-assert failure on the toy encoding. A larger nu* or a shorter cover found later only raises s_top, which the floor rows already anticipate.

## THE DEVIATION CHECK (vs the +9.60/width projection)

Law: "+9.60/width, R^2 = 0.964, Run 886/901" (watson_q85_rekey.md :120); this pass's refit over the five banked demand rows = 9.17/width, anchored at demand(8) = 11 CERT. A deviation from a classified projection is a finding, not an error.

| n | measured | law projection | deviation | reading |
|---|----------|----------------|-----------|---------|
| 6 | 3 CERT | -7.34 | +10.34 | not a law reading: the projection is out of its fitted range below the meet n* = 7 (watson_q85_rekey.md :122). The row stands on its own certificate. |
| 9 | 19 CERT | 20.17 | -1.17 | a below-law CERT reading, inside the meet-side window. Finding: the law over-projected at 9 by about one unit. |
| 11 | 41 CERT | 38.51 | +2.49 | an above-law CERT reading, the first CERT row above the meet. Finding: consistent with the ACCELERATING-UNDER-PROJECTION classification. |
| 13 | >= 33 floor | 56.85 | (floor) | not a law deviation: the actions currency refused at rung 17 (Fig 9 :60). A floor is never read against a projection as a shortfall of the measured quantity. |

One more finding the figures surface: refit over the CERT-only contiguous window n = 7..11 (demand 5, 11, 19, 25, 41) gives slope 8.6/width, while the banked five-row refit (which contains the 12/14 floors, and floors understate) gives 9.17, and the local floor-to-CERT step from 11 to 12 is >= 14/width. The acceleration reading survives every leg this pass added; no averaging was done (each row keeps its own reading).

## THE ALL-FIGURES COMPLIANCE TABLE

| Figure | Governing line (verbatim) | How the ruling upholds it |
|---|---|---|
| Fig 1 | :3 "Everything here either produces a residual or consumes the library." | Every rung produced a residual (WITNESS, COLLAPSE, TIME-CAP, death receipt); nothing in the run consumed the library without one. |
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | Verdicts kept per rung, per width, per mode; the s_top reads are per-width readings, never averaged across widths. |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks... If it moves when you push on it, it is not an anchor." | The verified collapse DNFs are the anchors; the projection is not one and was never allowed to settle a row. |
| Fig 3 | :18 "Where a given chain stops is a reading, never a property of the chain." | The crash is a reading of one run's chain; the resume re-read at the break (rung 12) rather than above it. |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can." | Nothing was concluded from the dead rung; the floor convention operationalizes this line. |
| Fig 4 | :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | The dense/sparse round trip is metered: verdicts must match (they did at 7/8 and at every dual re-verification), the A receipts may differ and are recorded as the gap. |
| Fig 5 | :43 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | Four new rows and two closed rungs were banked only as certificates; the residual left (s_top(13) above 16) is stated, not hidden. |
| Fig 5 | :53 "refuted: a term we hold is wrong; a term is owed that says so" | The crash receipt refutes the un-isolated instrument; the owed term is the subprocess wrapper, minted and certified by the byte-identical completion of rungs 12/13. |
| Fig 6 | :42 "What is recorded only grows. What is reachable is derived, and it can fall." | No-erase: 83 banked rows including the duplicate COLLAPSE rows; s_top verdicts derive and could fall only on new evidence. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Each resume pass is a new room picked against the prior pass's surfaced residual (the dead rung); the byte gate selects between them. |
| Fig 8 | :48 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus." | Dense and sparse presentations are two frames on the same model; their verdict agreement is checked (identical A sizes at r4), not assumed. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The caps are filters; the TIME-CAP is a budget receipt, never a minDNF statement. |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The independent collapse re-verification reads the banked covers and brute-forces all 2^n inputs in a separate process; the census assertion is a non-authoring checker on the encoding. |
| Fig 10 | :62 "A ruling carries provenance like an atom." | Every row carries its receipt: verdict, A, nu, w, cover, mode, secs, log path. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The per-rung subprocess habitat is enumerated (one worker per rung, one attempt each), not improvised per death. |
| Fig 11 | :61 "Introduction is available; exclusion is not." | Rows are appended; nothing was subtracted from the habitat or the record. |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." / "Bits price the description. Actions price finding out whether it holds." | The demand row (bits) and the cap/crash receipts (actions) are held apart; the n=13 row banks the floor rather than mixing the accountings. |
| Fig 13 | :130 "A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | The A lists, duals and covers banked per rung are the rungs; the ruling reads from them. |
| Fig 13 | :3 "No system functions without any of them, none is built from the others, and everything else is a composition across the two kinds." | The three domains (instrument, table, projection) are compositions across distinct kinds of quantity; the projection domain is never treated as a measurement. |
| Operators | :63-64 "A bond costs what it could have been." / "The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available:" | The demand row prices the description side only; the actions side is separately receipted, and the two are never summed. |
| Operators | :77-78 "The price is unchanged... What a unary operator costs is open: an atom slot, nothing, or the choice of what to negate." | No claim is made about the unary negation price; it is untouched by this pass and named below as open. |
| Symbols | :36-40 R "The gap between prediction and observation. The central quantity..." | R is per rung and per width; the projection's deviations are R readings on the classified projection, reported as findings. |
| Symbols | :75-78 R_T "the round trip" / "The gap between what was sent up and what came back down" | The dense/sparse A-receipt gap is this pass's R_T; it is metered (r4, the byte rows) and never read as a verdict gap. |

No figure line governs s_top(13)'s collapse rung directly; what governs is the filter/verdict split (Fig 9 :60) and the two currencies (Fig 12 :125-126), which together force the honest floor. That is a boundary reading, not a gap: the quantities that would settle the row are named and priced below.

## RECEIPTS (the crash record, kept)

1. THE INSTRUMENT'S FIRST CRASH (prior pass): silent native death, exit 1, no traceback, inside a dense LP call (HiGHS/scipy), at ~23.5 min, at n=10 rung s=12's first LP call. Receipt: measure_ladder_691113.log's last line (1411.5s, rung s=11 banked) plus the 11 green rows.
2. THE RESUME: zero native deaths across every leg. Rung 12, the exact call-shape that died, completed WITNESS in 297.6s; rung 13 COLLAPSE. The wave law's condition (a second crash of the same call-shape) never fired; the pass was already chunked to single-rung subprocesses from the start.
3. EXTERNAL KILLS (harness timeouts, not instrument deaths, recorded for honesty): three (600s, 14400s, 14400s). Each mid-rung kill was followed by a fresh complete attempt in a later pass; no verdict was ever read from a killed run. Affected rows: n=13 s=11 (killed ~300s in; completed fresh at 1878.3s, WITNESS nu* = 11.5, A = 93) and n=13 s=17 (killed; completed fresh at 2419.5s, TIME-CAP).
4. KNOWN COSMETIC FLAW (flagged, kept per no-erase): the relaunch skip logic ran one rung past a banked collapse before the fix, adding three duplicate COLLAPSE rows (n=6 s=3, n=9 s=11, n=11 s=22, each verified correct and consistent with its width's minDNF). They change no verdict: s_top reads the first collapse row per width.

## WHAT I DO NOT KNOW (the unknowns, named)

- s_top(13): only the floor >= 16. The collapse rung is unfound; the law projects demand(13) ~ 57 (s_top ~ 28), so roughly a dozen rungs remain, each costing more than the last (rung 17 breached 2400s mid-greed with A = 130; per-rung time grew roughly 2.2x per width-step from rung 10 to 17).
- The first crash's root cause: never diagnosed (no traceback). The guard contains it; the shape has now survived four isolated reproductions. A pin of the scipy/HiGHS version is unpriced and untested.
- Whether demand(11)'s +2.49 above the law is acceleration or the law's local error: undecidable this loop; the next CERT window (a CERT at 12 or 14, or the 13 campaign's end) decides it.
- The Operators open items (:79 the second-sense disagreement on the parallel and identity bonds; :77-78 the unary negation price): untouched, still open.
- The meet-side structure below n = 7: demand(6) = 3 is a fresh CERT row the projection cannot read; the C9 table's shape below the meet is now measured at one width only.

## RECOMMENDATION FOR THE NEXT LOOP

1. Continue the n=13 ladder from rung s=17 with the rung cap raised to 4800s, or run the certified parallel form (the rung_n12_par shape, Run 215 rev 4) for rungs 17+. Priced: 1-2 days serial, roughly 4-8 hours parallel, to reach the projected collapse neighborhood (s ~ 28). The floor >= 33 stands in the table meanwhile.
2. Keep the crash guard as the instrument's permanent certified form: one subprocess per rung, one attempt, receipts on death, floors banked on breach. The wrapper is now certified by the byte-identical completion of the rung that killed the prior pass.
3. Tag every future demand row with its currency (Fig 12 :125-126): CERT rows carry bits-side face values with the verified DNF; floor rows carry the actions-side refusal receipt. Never let a row's two accountings merge.
4. On the next CERT row, refit the law over CERT rows only; the 12/14 floors understate and bend the fit upward.
5. One well-formed question per loop (the local practice rule): the next loop's question is "does the n=13 ladder collapse, and where", not the refit and not the crash diagnosis.

## Sources

- C:\Users\Admin\Desktop\decode\watson\instructions.txt (the WATSON spec)
- C:\Users\Admin\Desktop\decode\watson\THE_FORMULA.md (the eight steps)
- C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md (the figures, quoted by figure and line)
- C:\Users\Admin\Desktop\decode\watson\LOCAL_PRACTICE.md (mode, SEARCHED-first, the all-figures rule)
- C:\Users\Admin\Desktop\decode\measure_ladder_691113_registration.json (the frozen registration)
- C:\Users\Admin\Desktop\decode\measure_ladder_691113_rungs.jsonl (84 rows; the rungs are the terms)
- C:\Users\Admin\Desktop\decode\measure_ladder_691113_out.json (the assembled gate, receipts, projection check)
- C:\Users\Admin\Desktop\decode\n5_rung10_A.json (Run 816's bank; the byte gate's anchor)
- C:\Users\Admin\Desktop\decode\record\data\rung_n12_results.jsonl, rung_n14_results.jsonl (Run 1032's banked rows, re-verified read-only)
- C:\Users\Admin\Desktop\decode\watson_q85_rekey.md :114-123 (the demand keying and the +9.60/width law)
- C:\Users\Admin\AppData\Local\Temp\opencode\measure_ladder_691113.log and measure_ladder_resume_691113_*.log (the receipts)
- World (secondary, read): Wikipedia, "Quine-McCluskey algorithm" (https://en.wikipedia.org/wiki/Quine%E2%80%93McCluskey_algorithm); Nowick, "The Quine-McCluskey Method Handout", Columbia CSEE W4823, 2016 (http://www.cs.columbia.edu/~cs4823/handouts/quine-mccluskey-handout.pdf); "Two-Level Boolean Minimization", MIT 6.111 (https://web.mit.edu/6.111/www/f2017/handouts/qm.pdf); Raghunathan, ECE 512 lecture slides, nanoHUB (https://nanohub.org/resources/44153/download/2026.02.03-ECE512-L3.02-Raghunathan-slides.pdf). All corroborate; none decides.

NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
