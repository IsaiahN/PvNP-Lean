# THE CALIBRATION EXTENSION (Q45 / Q46 / Q47 / Q48)

Fired from Run 1102's residual: the calibration landed UN-GATED (25 of 25 cells MATCH) but every tested width was SMALL (parity and majority n = 3..6, SAT_6/7/8). THE RESIDUAL: WHERE DOES THE INSTRUMENT STOP MATCHING THE KNOWN VALUES?

**Mode: grounded.** **Scope line (binding, Run 1094's, in every row): ALL bounds computed here are FORMULA/DNF-SIZE BOUNDS ON SMALL TOY FUNCTIONS ONLY - no circuit-class claims, no P=NP or P!=NP claims, no lower bound against any circuit class.**

Artifacts: `calibration_ext_registration.json` (the pre-registration, frozen BEFORE any measurement, C2), `calibration_ext_out.json` (all cells), `calibration_ext.py` (the pass), unique log `calibration_ext_q4548.log` in Temp\opencode. ONE light compute pass, 1277.5 s (21.3 min), Python only, no Lean builds. The banked machinery REUSED, not rewritten: `calibration_pass.py`'s machinery head EXEC'D (which itself EXECs `run177_toy_witness.py`'s encoding head); `run_rung`, `run_campaign`, `s_top_from_rungs`, `nu_integrality`, `first_error`, `cover_correct` run verbatim. ONE pre-registered presentation fix: `packing_lp_dense` / `integer_cover_dense` re-bound to vectorized constructors of the IDENTICAL incidence arrays (same covers algebra, one precomputation per width). Same LP, same MILP, same greedy A-growth, same rung keying, same full-input check. Nothing algorithmic changed.

Honest process note: two pre-measurement crashed starts are in the log (a source-split bug, then an incidence-transposition bug in the presentation layer). Both fired before any verdict existed, both were fixed, and every banked verdict below comes from the third, clean start. No verdict was ever read from a killed run (the registration's guard).

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## SEARCHED FIRST (A3)

The record's closure, searched (Run 1102's banked result, reused read-only): no banked minDNF value for PARITY_n or MAJORITY_n as functions exists anywhere in the record. So the known values at the extended widths are derived independently PRE-RUN and frozen in the registration: PARITY_n minDNF = minCNF = 2^(n-1) (n=7: 64; n=8: 128; n=9: 256); MAJORITY_n minDNF = C(n, floor(n/2)+1) (35 / 56 / 126) and minCNF = C(n, ceil(n/2)) (35 / 70 / 126). The derivations are the same combinatorial arguments Run 1102 registered, extended by formula; they are the anchor (Fig 2 :29-30) and the instrument ranges against them, never the reverse.

## THE PRE-REGISTRATION (C2, committed before the run)

The sought-for shape bound as an ordinary term (Fig 5 :65-66): the extension table's shape, the MATCH criterion (WITNESS at s = known-1 AND COLLAPSE at s = known with the cover verified over ALL 2^n inputs), the DIVERGE definition, the UNCHECKED-AT-PRICE rule (cap-exhaustion is a PRICE, never a guess), the Q46 divergence protocol, the Q47 tightness criterion and the Q48 end-to-end shapes were all frozen in `calibration_ext_registration.json` before the instrument fired. Caps pre-registered per width (per-rung 300 s; cell caps 600/900 s; pass budget 2400 s) with the stop rule: on cap-exhaustion, UNCHECKED-AT-PRICE. Per-cell verdicts, never averaged.

## LOOP 1 - Q45: THE MATCH/DIVERGE BOUNDARY AT THE EXTENDED WIDTHS

The two-rung protocol (exactly the rungs the MATCH criterion needs: s = known-1 and s = known), per cell:

| function | n | side | rung s = known-1 | rung s = known | instrument | known | verdict |
|---|---|---|---|---|---|---|---|
| PARITY | 7 | DNF | WITNESS (nu* = 64.0 > 63) | COLLAPSE, cover verified over all 128 inputs | 64 | 64 | MATCH |
| PARITY | 7 | CNF | WITNESS (nu* = 64.0 > 63) | COLLAPSE, cover verified | 64 | 64 | MATCH |
| MAJORITY | 7 | DNF | WITNESS (nu* = 35.0 > 34) | COLLAPSE, cover verified | 35 | 35 | MATCH |
| MAJORITY | 7 | CNF | WITNESS (nu* = 35.0 > 34) | COLLAPSE, cover verified | 35 | 35 | MATCH |
| PARITY | 8 | DNF | WITNESS (nu* = 128.0 > 127) | COLLAPSE, cover verified over all 256 | 128 | 128 | MATCH |
| PARITY | 8 | CNF | WITNESS (nu* = 128.0 > 127) | COLLAPSE, cover verified | 128 | 128 | MATCH |
| MAJORITY | 8 | DNF | WITNESS (nu* = 56.0 > 55) | COLLAPSE, cover verified | 56 | 56 | MATCH |
| MAJORITY | 8 | CNF | WITNESS (nu* = 70.0 > 69) | COLLAPSE, cover verified | 70 | 70 | MATCH |
| PARITY | 9 | DNF | WITNESS (nu* = 256.0 > 255) | COLLAPSE, cover verified over all 512 | 256 | 256 | MATCH |
| PARITY | 9 | CNF | WITNESS (nu* = 256.0 > 255) | COLLAPSE, cover verified | 256 | 256 | MATCH |
| MAJORITY | 9 | DNF | WITNESS (nu* = 126.0 > 125) | COLLAPSE, cover verified | 126 | 126 | MATCH |
| MAJORITY | 9 | CNF | WITNESS (nu* = 126.0 > 125) | COLLAPSE, cover verified | 126 | 126 | MATCH |

**THE BOUNDARY, NAMED PER FUNCTION: the instrument does NOT stop matching anywhere in the extension. DIVERGE cells: 0. UNCHECKED-AT-PRICE cells: 0. MATCH cells: 12 of 12, per cell, never averaged.** For PARITY_n the match holds through n = 9 on both sides (DNF and CNF, 64/128/256). For MAJORITY_n the match holds through n = 9 on both sides (DNF 35/56/126; CNF 35/70/126, including the even-n asymmetry 56 vs 70 at n = 8). The divergence boundary, if one exists, lies BEYOND n = 9: not reached here, and per Fig 8 :39 that is a searched-and-not-found result, not a proof of absence. The cost boundary (the price wall) was also not hit within the pre-registered caps: the most expensive cell (PARITY_9 DNF, 249.0 s) completed inside its cap.

## LOOP 2 - Q46: THE DIVERGENCE PROTOCOL (pre-registered BEFORE any run; its non-firing)

The protocol was frozen in the registration BEFORE any measurement (C2): on any DIVERGE cell, (1) re-derive the known value at source by a SECOND, DIFFERENTLY-STRUCTURED exact computation (full maximal-1-subcube enumeration plus a hand-rolled exact branch-and-bound set cover: no LP, no MILP, no SciPy; implemented and ready in `calibration_ext.py`), then (2) bisect the instrument's steps: the cover verification, the MILP integer cover, the LP-dual rung; the discriminator: BUG = the second derivation reproduces the registered known value and the instrument does not, with the bisection naming the wrong step; PHENOMENON = both agree on a value different from the registered derivation (then the registration's derivation is re-read, per cell).

**VERDICT: THE PROTOCOL DOES NOT FIRE.** Zero completed cells diverged from the registered known values, so both the BUG arm and the PHENOMENON arm stayed unexercised. The discriminator and the bisection stand pre-registered in `calibration_ext_registration.json` and implemented in `calibration_ext.py` (`maximal_1subcubes`, `exact_min_cover`, `run_q46`) for any future divergent cell. The protocol's cost-if-wrong is unchanged from Run 1102's close: a future BUG verdict re-grades every downstream reading of the exact-minDNF instrument; a PHENOMENON verdict re-grades the registered derivation only, per cell.

## LOOP 3 - Q47: THE TIGHTNESS VERDICTS AT THE EXTENDED WIDTHS

Tightness is measurable because the MATCH criterion certifies BOTH sides of the bound: a WITNESS at s = known-1 (a genuine lower-bound certificate: nu* > known-1, or no integer (known-1)-cover) plus a COLLAPSE at s = known (a genuine upper bound: a DNF/CNF verified correct over ALL 2^n inputs). The instrument therefore reproduces the tight value EXACTLY, not just a floor.

| function | n | DNF side | CNF side | tightness verdict |
|---|---|---|---|---|
| PARITY | 7 | TIGHT-REPRODUCED (64 exact, both rungs) | TIGHT-REPRODUCED (64 exact) | TIGHT at n=7, both sides |
| PARITY | 8 | TIGHT-REPRODUCED (128 exact) | TIGHT-REPRODUCED (128 exact) | TIGHT at n=8, both sides |
| PARITY | 9 | TIGHT-REPRODUCED (256 exact) | TIGHT-REPRODUCED (256 exact) | TIGHT at n=9, both sides |
| MAJORITY | 7 | TIGHT-REPRODUCED (35 exact) | TIGHT-REPRODUCED (35 exact) | TIGHT at n=7, both sides |
| MAJORITY | 8 | TIGHT-REPRODUCED (56 exact) | TIGHT-REPRODUCED (70 exact) | TIGHT at n=8, both sides (the asymmetry itself tight) |
| MAJORITY | 9 | TIGHT-REPRODUCED (126 exact) | TIGHT-REPRODUCED (126 exact) | TIGHT at n=9, both sides |

No UPPER-ONLY, no FLOOR-ONLY, no UNCHECKED-AT-PRICE anywhere in the extension. Every completed cell carries the full two-sided tight certificate.

## LOOP 4 - Q48: THE KNOWN-ANSWER SEPARATION, END TO END

The end-to-end check runs the FULL ladder machinery (every rung, supply + demand rungs + the depth ledger), not just the minDNF cell, and verifies the WHOLE shape against the known answer. Verdict per candidate:

| candidate | the known answer | what ran | what matched | verdict |
|---|---|---|---|---|
| A: the parity no-gap shape | NO separation: minDNF = minCNF = 2^(n-1) | FULL ladders of PARITY_7, both sides, fresh: all 64 rungs each (104.9 s + 107.5 s) | rungs 1..63 all WITNESS (nu* = s+1 exactly), COLLAPSE exactly at 64 with covers verified over all 128 inputs, DNF = CNF = 64, fractional parts all 0.0 at every one of the 63 witness rungs (the gap-0 Konig tier, Run 1091's naming, now certified at n = 7 too) | REPRODUCED FULL-LADDER |
| B: the majority asymmetry | a known DNF-vs-CNF gap at even n; the odd-n mirror | FULL ladders of MAJORITY_7 both sides (35 = 35, the odd mirror) + the n = 8 two-rung cells (56 vs 70) + the banked rows 4-vs-6 and 15-vs-20 read-only | every rung 1..34 WITNESS, COLLAPSE at 35 on both sides; the n = 8 asymmetry DNF 56 < CNF 70 both tight; the banked rows unchanged | REPRODUCED |
| C: the F4 fractional dual | the known LP-gap cell (nu* = 2.5 at the CNF-side s = 2 rung) | FULL ladders of F4 at n = 4, fresh, both sides (the round trip, Fig 4 :28-29) | DNF: rung 1 WITNESS (nu* = 2.0), COLLAPSE at 2. CNF: rungs 1/2/3 WITNESS (nu* = 2.0 / 2.5 / 4.0), COLLAPSE at 4; the fractional episode nu* = 2.5 at s = 2 reproduced exactly | REPRODUCED END-TO-END |

**A fresh depth-ledger row, banked per cell (no averaging, no claim beyond the ledger reading): MAJORITY_7's CNF side carries TWO fractional witness rungs (nu* = 1.333 at s = 1, nu* = 2.5 at s = 2), while its DNF side is integral at every rung and PARITY stays integral at every rung on both sides including the full n = 7 ladders.** At the calibrated widths n <= 6 the majority ledger showed 0 fractional rungs on both sides (Run 1102's rows), so this is the first measured fractional episode on a majority side: the dual-integrality shape is width-dependent, measured, and named as a fact about the ledger, not interpreted further here (the scope line holds).

## FIGURE COMPLIANCE (all 15 referenced; each applied or marked silent)

| figure | governing line | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." | Per-cell verdicts only; the tally counts cells but no aggregate pass rate stands as a verdict. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | The anchors: the pre-run registered derivations (frozen, untouched by the run); the instrument ranges against them, never the reverse. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The instrument link is measured at the new widths, not assumed: 12 two-rung cells + 6 full ladders, per cell. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: F4's full ladders re-run FRESH against the banked Run 1102 rows; the gap measured 0 (the fractional episode reproduced at the same rung with the same nu*). UPHELD |
| Fig 5 | :65-66 "Write down what an answer would look like, bind it, and let it accrue a residual like anything else." :66 "Committing a prediction before a run is this, already working." | The whole extension shape, criterion, protocol, caps and stop rule were frozen in the registration before any compute; the prediction was refusable and was not refused. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The extension reuses the calibrated instrument (Run 1102's) verbatim in structure; nothing rebuilt from a description; the one change is a pre-registered presentation fix that builds identical arrays. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room." | The known-answer cells are a different room from the record's own rows: independent pre-run derivations at widths the record never measured. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The divergence boundary beyond n = 9 is banked as not-reached-at-this-price, never as "the instrument never diverges". UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict." | The caps are filters; every verdict is the WITNESS/COLLAPSE certificate verified over ALL 2^n inputs. No filter handed over a verdict (0 UNCHECKED cells meant the filters never had to speak). UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" :47 "a convention that decides an outcome has stopped being one" | The caps, the block order and the two-rung protocol are declared conventions of this pass; none of them decided a verdict (every completed cell would have matched under any cap large enough to finish). UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The toy functions are a substituted habitat: the extension proves the instrument's wiring extends to n = 9 and claims nothing beyond it (the scope line). UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | Bits (the registration, the banked files) and actions (the 1277.5 s of compute) held apart; the cost rows name seconds, the verdicts name certificates; never summed. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway." | Nothing was extrapolated: had a cell capped, it would have banked UNCHECKED-AT-PRICE with the price named; the unknowns are named below. UPHELD |
| Operators | :64-66 "|phi| = (k+1) log2(|atoms|+1) + (k-1) log2(|bonds|)" | No line governs the LP-dual/cover arithmetic itself: no line governs this quantity, marked silent. |
| Symbols | :36-40 "R ... always a slice: what cannot be perceived yet is residual and simply cannot be read." | The widths beyond n = 9 are a named slice, not read; the divergence boundary there is residual. UPHELD |

## VERDICT AND RECOMMENDATION

**THE INSTRUMENT'S MATCH EXTENDS TO n = 9 UNBROKEN: 12 of 12 two-rung cells and 6 of 6 full-ladder cells MATCH the registered known values, every one TIGHT on both sides, 0 DIVERGE, 0 UNCHECKED-AT-PRICE, per cell, never averaged. The Q46 protocol did not fire (its discriminator stands pre-registered). The known-answer separations reproduce END TO END: the parity no-gap shape as a full ladder, the majority asymmetry including the new 56-vs-70 row, and the F4 fractional dual at its exact rung.** Consequence: every downstream reading of the exact-minDNF instrument now carries the extended boundary: calibrated and tight through n = 9 on PARITY_n and MAJORITY_n, both sides, at the minutes-scale price. The demand-keying rows of the ladder are untouched by this pass (the demand keying is Run 884's declared convention; Q14's constant status travels with them as before).

Cost if wrong: had a DIVERGE fired, Q46's BUG/PHENOMENON discriminator would have re-graded either the instrument's downstream readings or the registered derivation, per cell; that close did not fire. Undoable: yes, per cell - each cell's receipts (the two rung certificates, the verified cover, nu*, the ledger) are in `calibration_ext_out.json`. Reversed by: one cell at any width within the instrument's exact reach where the instrument's verified certificates contradict an independently derived exact minDNF (the Q46 protocol is the standing procedure for exactly that event).

## UNKNOWN NAMED, THE CLOSURE SEARCHED

- The divergence boundary beyond n = 9: NOT REACHED here. Whether the instrument diverges at some larger width is residual (Fig 8 :39: a search that finds nothing is not a proof of absence). The natural next width, if ever priced: n = 10 (3^10 = 59049 patterns, known values 512/512 parity, 210/210 majority; extrapolating this pass's per-cell costs, the n = 10 cells sit at roughly 2 to 4 times the n = 9 price, still within a light pass).
- The MAJORITY CNF-side fractional episodes at n = 7 (nu* = 1.333 at s = 1, 2.5 at s = 2): measured and banked as a ledger fact; their mechanism is unexplained here (no figure line governs this quantity: that is a gap for Isaiah, not a licence to let the world decide).
- minDNF(SAT_n) at n >= 12 beyond the banked floors and minCNF(SAT_n) at 6/7/8: untouched (read-only reuse of Run 1102's rows; SAT_n's own width extension was not in this pass's registered cells).
- Run 1097's priced open question (the four rank = minDNF equalities): untouched by this pass.
- The searched closure named: the record (TETHER_VPVNP_TRANSFER_RECORD.md, the watson_* files) holds no banked minDNF for PARITY_n or MAJORITY_n beyond n = 6 prior to this pass; the known values here are the pre-run independent derivations frozen in the registration.

NO P=NP OR P!=NP CLAIM ANYWHERE. NO CIRCUIT-CLASS CLAIM. P VS NP: OPEN.
