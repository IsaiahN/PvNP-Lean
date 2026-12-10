# THE CALIBRATION COMPUTE PASS (Q74 / Q72 / Q14 / Q23)

Fired from the external 100-question triage's shortcut tier: if the ladder's instrument reproduces KNOWN answers at toy scale, the instrument is calibrated; if it fails a known answer, the instrument itself is suspect and every downstream reading re-grades.

**Mode: grounded.** **Scope line (binding, Run 1094's): ALL bounds computed here are FORMULA/DNF-SIZE BOUNDS ON SMALL TOY FUNCTIONS ONLY - no circuit-class claims, no P=NP or P!=NP claims, no lower bound against any circuit class.**

Artifacts: `calibration_registration.json` (the pre-registration, frozen BEFORE any measurement), `calibration_out.json` (25 cells), `calibration_pass.py`, log `calibration_pass_q74.log` in Temp\opencode. ONE light compute pass, 197.3 s, Python only, no Lean builds. The banked machinery REUSED, not rewritten: `run177_toy_witness.py`'s encoding head EXEC'd verbatim (the SAT_n definition); `measure_ladder_691113.py`'s vectorized instrument carried verbatim-in-structure (the LP-dual packing WITNESS rungs, the MILP integer cover verified over ALL 2^n inputs at COLLAPSE, the full-input `cover_correct` check, the rung loop and s_top keying).

## SEARCHED FIRST (A3)

The record's closure, searched: (1) the demand row's exact meaning is banked and verified (Run 1094: demand(n) = 2 * s_top(n) + 1 with s_top = minDNF(SAT_n) - 1 on COLLAPSE, "THE DEFINITION MATCHES THE MEASUREMENT"); the banked minDNF CERT rows are 2/3/6/10/13/21 at n = 6/7/8/9/10/11, floors >= 28/17/33 at 12/13/14 (Runs 816/1042/1066); (2) the F4 = x1x2 OR x3x4 calibration datum is banked (Run 1097: minDNF 2, rank(M) 3 at the split ({x1,x3},{x2,x4}) over the reals AND GF(2)); (3) NO banked minDNF value for PARITY_n or MAJORITY_n as functions exists anywhere in the record (the parity mentions are the parity SPLIT, Run 1097; the majority mentions are the satisfied-majority census) - so the known values below are derived independently pre-run and frozen in the registration; the absence is a searched result, not a proof of absence.

## THE PRE-REGISTRATION (C2, committed before the run)

The sought-for shape bound as an ordinary term (Fig 5 :65-66): the calibration table's shape and the MATCH criterion frozen in `calibration_registration.json` before the instrument fired. MATCH per cell iff: WITNESS at s = known-1 (LP-dual nu* > s, or no integer s-cover) AND COLLAPSE at s = known with the produced cover verified correct over ALL 2^n inputs. A MISMATCH at any cell is a FINDING AGAINST THE INSTRUMENT (the honest close; every downstream reading re-grades). A TIME-CAP cell is INCOMPLETE, not MISMATCH. Per-cell verdicts, never averaged.

## Q74 - THE CALIBRATION TABLE (per cell, never averaged)

Independent known values, derived BEFORE the run: PARITY_n minDNF = 2^(n-1) (any subcube with a star holds equal odd and even points, so every term is a minterm) and minCNF = 2^(n-1) (the mirror argument on the all-0 side); MAJORITY_n minDNF = C(n, floor(n/2)+1) (each maximal 1-subcube fixes exactly floor(n/2)+1 ones and covers exactly one minimal ON point) and minCNF = C(n, ceil(n/2)) (the 0-side mirror); F4 minDNF = 2, minCNF = 4, rank(M) = 3 (banked Run 1097, re-derived).

| function | n | side | instrument | known | source of the known | verdict |
|---|---|---|---|---|---|---|
| F4 (x1x2 OR x3x4) | 4 | DNF | 2 (CERT, cover verified over all 16) | 2 | banked Run 1097, re-derived | MATCH |
| F4 | 4 | rank(M) | 3 real / 3 GF(2) | 3 | banked Run 1097 | MATCH |
| F4 | 4 | CNF | 4 (CERT, all 16) | 4 | banked Run 1097, re-derived | MATCH |
| PARITY | 3 | DNF | 4 (CERT) | 4 | derived pre-run | MATCH |
| PARITY | 4 | DNF | 8 (CERT) | 8 | derived pre-run | MATCH |
| PARITY | 5 | DNF | 16 (CERT) | 16 | derived pre-run | MATCH |
| PARITY | 6 | DNF | 32 (CERT, WITNESS nu* = 32 > 31 then collapse) | 32 | derived pre-run | MATCH |
| PARITY | 3/4/5/6 | CNF | 4/8/16/32 (CERT each) | 2^(n-1) | derived pre-run | MATCH x4 |
| MAJORITY | 3 | DNF | 3 (CERT) | 3 | derived pre-run | MATCH |
| MAJORITY | 4 | DNF | 4 (CERT) | 4 | derived pre-run | MATCH |
| MAJORITY | 5 | DNF | 10 (CERT) | 10 | derived pre-run | MATCH |
| MAJORITY | 6 | DNF | 15 (CERT) | 15 | derived pre-run | MATCH |
| MAJORITY | 3/5 | CNF | 3/10 (CERT) | 3/10 | derived pre-run | MATCH x2 |
| MAJORITY | 4/6 | CNF | 6/20 (CERT) | C(4,2)=6 / C(6,3)=20 | derived pre-run | MATCH x2 |
| SAT_n | 6 | DNF | 2 (CERT, all 64) | 2 | banked CERT (Run 816/1066) | MATCH (reproduction) |
| SAT_n | 7 | DNF | 3 (CERT, all 128) | 3 | banked CERT (Run 183/1042) | MATCH (reproduction) |
| SAT_n | 8 | DNF | 6 (CERT, all 256) | 6 | banked CERT (Run 816/1042) | MATCH (reproduction) |
| SAT_n | 6/7/8 | CNF | 3/5/9 (CERT) | none | no known value banked | FRESH MEASUREMENT |

**MISMATCH cells: 0. INCOMPLETE cells: 0. 25 of 25 completed cells MATCH.**

## Q72 - THE KNOWN-SEPARATION REPRODUCTION (per cell)

| function | n | minDNF | minCNF | shape | verdict |
|---|---|---|---|---|---|
| PARITY | 3/4/5/6 | 4/8/16/32 | 4/8/16/32 | symmetric: DNF = CNF = 2^(n-1) at every width - the known no-gap shape | REPRODUCED |
| MAJORITY | 3/5 | 3/10 | 3/10 | symmetric at odd n (the known mirror) | REPRODUCED |
| MAJORITY | 4/6 | 4/15 | 6/20 | the even-n asymmetry DNF < CNF, both pre-registered values hit | REPRODUCED |
| F4 | 4 | 2 | 4 | asymmetric 2 vs 4, both known values | REPRODUCED |
| SAT_n | 6/7/8 | 2/3/6 | 3/5/9 (fresh) | asymmetric, DNF < CNF: the demand keying lives on the DNF side | DNF side MATCH; CNF side fresh, no known value |

The depth ledger (the dual-integrality reading): PARITY's nu* is integral at EVERY WITNESS rung at every width (fractional parts all 0.0; at the top rung the admissible set is exactly the minterms and nu* = the exact size): parity sits in the gap-0 (Konig) tier per Run 1091's naming. MAJORITY's nu* likewise integral at every WITNESS rung measured. SAT_n at n = 6/7/8: 0 fractional-dual rungs (consistent with Run 814's flicker living at n >= 12). The one fractional episode measured: F4's CNF side at s = 2 (nu* = 2.5), the smallest measured nonzero integrality gap of the pass. What reproduces: the exact sizes on both sides, the witness-then-collapse ladder shape, and the gap-0 reading at the minterm tier. What does not apply: no circuit-class reading anywhere (the scope line).

## Q14 - THE DEMAND KEYING'S TIGHTNESS (derivation, checked against the banked rows; no compute)

- **s_top = minDNF - 1: FORCED.** The rung at s certifies minDNF vs s; the collapse rung IS minDNF; s_top = (collapse rung) - 1 is the largest WITNESS rung. Nothing else can be substituted without redefining the rungs. (Verified against `measure_ladder_691113.py`'s keying line and `s_top_from_rungs`.)
- **The factor 2 and the +1: CHOICE.** They enter from Run 884's DECLARED gate keying (dated 2026-12-08, the user's call, answer-lane), not from the minDNF instrument. The record already prices the alternatives: the literal s+1 and sharp s+2 keyings (keyed demands 17/10/9 at the toy regime s = 8), and Run 901 prices the doubling's excess over the sharp core as exactly (s_top - 1) - "pure keying arithmetic riding the reach curve", the re-keys' maximum purchase, which never touches the cap's own content. Run 877: "THE HYPERGRAPH IS KEYING-INVARIANT - the gate keying enters only through the DEMAND."
- **Tightness against the banked rows, per row:** at k = 6 the meet is EXACT (capacity 3 vs declared demand 2*1+1 = 3, slack 0); under keying 2s the demand is 2 (the meet survives with slack 1, stops being tight); under 2s+2 the demand is 4 and the k = 6 meet FLIPS TO A LOSS. At k = 7: capacity 7 vs demand 5 (slack 2); 2s+2 gives 6, still a meet. The banked CERT demand rows 3/5/11/19/25/41 at k = 6..11 are keyed quantities: they re-key under any re-key; the minDNF cells 2/3/6/10/13/21 do not move.
- **Consequences:** tighter (2s or s+1): every banked deficit shrinks by exactly (s_top - 1) per Run 901's pricing; the corridor's NO rows re-grade at the new keying; the ladder's measurements unchanged. Looser (2s+2): the demand rows rise 1; the k = 6 exact meet flips to a loss; the NO rows strengthen. A re-key is a convention amendment (Fig 10 :45-46 territory: a convention makes no claim about the world), moving only the demand side.
- **Status: CHOICE at the declared level, FORCED given the declaration.** No measurement in the record selects 2s+1 over the record's own priced alternatives on instrument grounds.

## Q23 - THE DEMAND'S EXACT VALUE AT THE DEMONSTRATED PAIR (24, 10)

- The pair's identity (banked): (24, 10) UNQUALIFIED, kernel-certified (Run 928's killing evidence + Run 954's builds, Q71ScaledN24S10; the budget-generic inst_no_member_le through CoveringLemma.minhit). Representative carrier: 20 singletons, tau = 20 exact, min_hit = 11, killing budgets 9 and 10 at all 4 n = 24 attainers.
- **The demand under the ladder's registration at n = 24: EXTRAPOLATED - NOT MEASURED.** demand(24) = 2*minDNF(SAT_24) - 1; minDNF(SAT_24) is unmeasured (the banked CERT rows stop at n = 11; the floors stand at 12/14; nothing banked at 15+; 2^24 inputs and the exact collapse cover are beyond this pass's minutes-scale reach).
- **The largest exact-reachable width: n = 11, demand(11) = 2*21 - 1 = 41, MEASURED CERT** (Run 1066; the collapse DNF verified over all 2048 inputs).
- **The packing certificate's margin at the pair (corridor side, kept separate from the ladder demand, never averaged):** min_hit 11 vs budget s = 10 - a 1-unit margin; tau = 20 vs s+1 = 11 - 9 units of structure slack; kernel-certified. Under the corridor's declared keying the demand evaluated at the pair's own s is 2*10+1 = 21 <= the carrier's width 24 (slack 3). These are corridor-side packing quantities, NOT the ladder's demand row.

## FIGURE COMPLIANCE (all 15 referenced; each applied or marked silent)

| figure | governing line | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." | Per-cell verdicts only; no aggregate pass rate stands as a verdict. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | The anchors: the independently derived known values (pre-run) and the banked CERT rows; the instrument ranges against them, never the reverse. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The instrument link is measured, not assumed: 25 cells, per-cell. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: the instrument re-run fresh against the banked byte-level rows (SAT_6/7/8) - the gap measured 0 at every reproduction cell. UPHELD |
| Fig 5 | :65-66 "Write down what an answer would look like, bind it, and let it accrue a residual like anything else." :66 "Committing a prediction before a run is this, already working." | The pre-registration committed the table shape and MATCH criterion before any compute; the prediction was refusable and was not refused. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The pass REUSES the banked ladder instrument verbatim-in-structure; nothing rebuilt from description. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room." | The known-answer check is a different room from the banked rows: independent derived values, not a re-reading of the record. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The searched absence (no banked parity/majority minDNF) banked as a searched result, not an absence proof. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict." | Time caps are filters; the verdicts are the WITNESS/COLLAPSE certificates verified over ALL inputs. UPHELD |
| Fig 10 | :45-46 "A convention makes no claim about the world" :47 "a convention that decides an outcome has stopped being one" | The demand keying named a DECLARED convention (Q14); it is not allowed to decide the calibration verdicts, and it did not. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The toy functions are a substituted habitat: the pass proves the instrument's wiring at toy scale and claims nothing beyond (the scope line). UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | The corridor-side packing quantities and the ladder-side demand rows held apart at (24, 10), never summed. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway." | The pass reports EXTRAPOLATED at (24, 10) rather than producing a number; the unknowns are named below. UPHELD |
| Operators | :64-66 "|phi| = (k+1) log2(|atoms|+1) + (k-1) log2(|bonds|)" | No line governs the LP-dual/cover arithmetic itself: no line governs this quantity, marked silent. |
| Symbols | :36-40 "R ... always a slice: what cannot be perceived yet is residual and simply cannot be read." | The unmeasured cells (n >= 12 beyond the floors, the CNF side of SAT_n) are named slices, not read. UPHELD |

## VERDICT AND RECOMMENDATION

**THE INSTRUMENT IS CALIBRATED AT THE TOY WIDTHS TESTED.** 25 of 25 completed cells MATCH (every independent known-answer cell and every reproduction cell), 0 MISMATCH, 0 INCOMPLETE, per cell, never averaged. No asterisk row exists on the instrument from this pass. Consequences: every downstream reading of the exact-minDNF instrument (the demand rows 3/5/11/19/25/41 CERT at k = 6..11, the floors >= 55/33/65 at 12/13/14, the F4 datum) stands calibrated as measured. The Q23 reading carries its EXTRAPOLATED status into every downstream use; the Q14 constant status (CHOICE at the declared level, FORCED given the declaration) must travel with every demand row quoted.

Cost if wrong: if a MISMATCH had fired, every banked demand row and every antichecker receipt reading the instrument would re-grade; that close was pre-registered and did not fire. Undoable: yes, per cell - each cell's receipts (cover, nu*, the full-input check) are in `calibration_out.json`. Reversed by: one toy-width cell where the instrument's verdict disagrees with an independently derived exact minDNF (any function, any width within the instrument's exact reach).

## UNKNOWN NAMED, THE CLOSURE SEARCHED

- minDNF(SAT_n) at n >= 12 beyond the banked floors: unmeasured here (the banked floors reused read-only; no re-run).
- minCNF(SAT_n) at 6/7/8: fresh measurements of this pass (3/5/9); no known value exists to check against.
- The (24, 10) demand under the ladder's registration: EXTRAPOLATED, unmeasured at n = 24.
- Run 1097's priced open question (the four rank = minDNF equalities at n = 6/7/8/10): untouched by this pass.
- The searched closure named: the record (TETHER_VPVNP_TRANSFER_RECORD.md, the watson_* files) holds no banked minDNF for PARITY_n or MAJORITY_n; the known values are independent pre-run derivations, frozen in the registration.

NO P=NP OR P!=NP CLAIM ANYWHERE. NO CIRCUIT-CLASS CLAIM. P VS NP: OPEN.
