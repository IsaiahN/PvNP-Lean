# WATSON RUN: THE 24 CENSUS ENGINE DECISION (the pricing pass's completion; the takeover disclosed)

Mode: grounded (the pricing rests on banked rows re-derivable from
engine24_out.json + scan_rewrite_out.json + the two micro-benchmark
logs; the one new number is this pass's own capped re-benchmark; no
census ran; nothing was built and nothing was fired).
Date: 2026-12-11. Fired per Run 1161's recommendation (banked in
watson_scan_rewrite.md Loop 4, rows 2-3) and the frozen pre-registration
engine24_out.json (the branch table UNCHANGED; the completion appended
beside it, never over it).

Constraints held: the ONE bounded re-benchmark hard-capped 10 minutes
wall and <= 20 carriers (it landed at 67.9s of 600s); the banked
instruments consumed read-only; no Lean builds; no new census run;
TETHER_VPVNP_TRANSFER_RECORD.md not written; no existing watson_*/posts
file edited; unique logs engine24_complete_*.log in Temp/opencode; no
P=NP or P!=NP claim anywhere; no lower bound against any circuit
class; no em-dashes.

---

## THE QUESTION (single, effect terms)

WHAT IS THE 24 CENSUS'S ENGINE DECISION: does the C port of the
cascade's inner loop (E2) bring the depth-4 24 census inside a fireable
envelope (<= ~8 h wall), priced from the frozen design draft, the
banked class, and ONE bounded re-benchmark - with the dead pass's
takeover disclosed. Effect: branch (a) designs and prices the port and
hands the fire decision to the main session; branch (b) parks the 24
leg at the priced envelope; branch (c) names the find-side route first.

## THE TAKEOVER, DISCLOSED (the measurement debt, named and repaid)

- Pass 1 (engine24_20261211_023806.log): PID 28936 ran 2.43 CPU-h past
  its minutes-class estimate and was killed by the main session's
  takeover per the escalation rule (the 3h+ precedent). Disclosure
  correction, banked plainly: the log on disk DOES carry one of the two
  numbers - the scan-only row STANDS (51,273,428 probes in 29.20s =
  1.756M probes/s on the 8,001-carrier stride sample; pass 2's header
  acknowledges it). The verdict-side number died with the pass: the
  verdict stage ran on mis-attributed chunk-local owners (pass 2's
  banked correction (a): the giant-minlist bug), a native-class death.
- Pass 2 (engine24_20261211_064248.log): died at startup (2 log lines,
  before the ftab line). No verdict number.
- The debt is repaid by this pass's re-benchmark (below), inside the
  cap, with the corrected per-chunk attribution and a per-carrier
  checkpointed subprocess ledger so a native death or a slow B&B call
  banks the cap-stop, never a hang.
- Named discrepancy, carried: the frozen fired_by cites
  TETHER_VPVNP_TRANSFER_RECORD.md line 23646; the record on disk holds
  23,042 lines. The fire provenance stands independently on
  watson_scan_rewrite.md Loop 4's recommendation rows.

## SEARCHED, ASKED FIRST (A3)

The frozen pre-registration consumed verbatim: the candidate engines
(E1 current Python at the banked class; E2 the C port of the inner
loop, the verdict side staying Python; E3 the find-side constructor
instruments priced against the measured 15.6x find/check ratio); the
branch table (a)/(b)/(c); the inner-loop analysis (where the
per-candidate element work sits: the expansion, skip A, the probes
bincount, skip B's domination CSR, the f-gather, the frontier
rebuild); the banked profile shares (Run 1079: the domination broadcast
41.5-46.6 percent and rising, the f-gather 10.7-13.9 falling); the
prior C-port row (watson_sweep_speedup.md: 2-4x realistic for PATH N,
LESS at 20+ where the gather ceiling binds) consumed as a bound for
THAT loop, not this one, the disagreement carried not averaged. The
banked rows: the 23 census (accepted 4,592,362; fail 132,459 exact;
probes 29,397,538,945; wall ~13.9 h across two runs; the achieved
all-in class 0.66-1.34M probes/s; ge3 2,733,789 = 59.51 percent); the
24 envelope (accepted projection 9,242,857; probes pred 7.8e10, range
6.2-9.5e10; the E1 face 15-31 h). No prior row prices the 24 census's
engine decision (the closure searched, engine24_out.json
searched_result.closure_searched). No constructor instrument in the
closure returns per-carrier tau/nu decisions without the minlist: that
absence is itself banked and re-banked below.

## THE RE-BENCHMARK (the pre-registered shape, capped)

Instrument: engine24_complete.py + engine24_complete_ledger.py (the
corrected form of the disclosed benchmark; the wave law applied). Cap
600s wall, 20 carriers (deterministic stride 229,618 across the
accepted array), census depth 4, n=23. Log
engine24_complete_20261211_064846.log; ledger
engine24_complete_ledger_20261211_064846.jsonl. Elapsed 67.9s: NO
cap-stop.

- THE ONE NUMBER: the per-ge3-carrier verdict cost = 0.530 ms/call
  mean (13 of 13 ge3 calls completed; median 0.075 ms, p90 0.119 ms,
  max 6.041 ms; by bucket: m=6: 0.077, m=7: 0.036 x2, m=9: 0.040 x2,
  m>12: 0.833 x8, the max dragging that bucket; the census pays exactly
  one call per ge3 carrier). Small-sample error named: 13 calls; 0
  fail carriers in the sample (the banked 23 share predicts ~0.6); the
  fail-verdict tail UNMEASURED and priced as a band below.
- The scan-only consistency row: 1.739M probes/s on the 20 carriers
  (135,171 probes, 6,759/carrier vs the census mean 6,401). Kept
  BESIDE the standing pass-1 class 1.756M on 8,001 carriers. Never
  averaged (A4): the 8,001-carrier number remains the scan term's
  class; the 20-carrier row corroborates it.
- The m<3 bookkeeping floor: 9.6 us/carrier measured (0.025h at the 24
  population: negligible).
- The m histogram on the sample: {1:1, 2:1, 6:1, 7:2, 9:2, 13:1,
  19:1, 20:1, 25:2, 28:1, 31:1, 48:1}.
- First attempt of this pass died at 67.6s on a format-string
  transcription slip, caught by the interpreter before the ledger ran
  (the gates precedent: Run 1161's two slips, caught and fixed); the
  second attempt completed. Both logs unique on disk.

## THE PRICING (terms committed before the number was read; C2)

Direction check, committed in the frozen JSON and unchanged: the
sought-for shape (an engine inside the window) is bound as an ordinary
term; the branch table fires on the priced envelope, the pricing is
never widened to reach the window; the falsifier is a parked row.

Constants: P24 = 7.8e10 probes central (6.2-9.5e10); N24 = 9,242,857;
the scan class 1.756M probes/s standing; s_C (the C-port speedup on
the scan side) 4-20x, central 10x, derivation: this loop's measured
class sits 70-150x above its gather floor (1.756M/s vs the 91-93M/s
pure-gather ceiling at 2^24), so the wall is numpy per-op dispatch plus
temporaries (what a fused C scalar loop removes), not memory traffic;
the prior PATH N row's 2-4x is the carried low anchor for a different
(memory-bound) loop; ge3 rate at 24: 0.55-0.75 central 0.65 (the 23
rate 59.51 percent, the comp mix rising); fail rate at 24: 2.9-3.3
percent; overheads 0.7h (the fail-cell completion budget-capped 0.5h +
calibration ~2 min + the ftab-24 build ~2.2 min + the prelude ~6s).

| engine | priced envelope for the depth-4 24 census | inside <= ~8h? |
|---|---|---|
| E1 the current Python engine | P24 / 0.66-1.34M probes/s all-in = 16.2-32.8h central (the banked 15-31h row stands) | NO |
| E2 the C port of the inner loop | scan term 0.49-3.76h central 1.23h; verdict-satisfied term 0.7-5.0h central 0.89h (v = 0.530 ms measured, band upper 5.7x the measured mean); fail tail 0.04-4.9h central 0.04h (dv unmeasured, band upper 113x the measured mean, bounded by the completion economics 0.9s/cell all-in with the rescan dominating); bookkeeping 0.025h; overheads 0.7h. CENTRAL 2.9h | YES on the central and on every single-adverse face |
| E3 the find-side constructor | UNPRICED GAP: no instrument in the closure returns per-carrier tau/nu without the minlist; the 15.6x ratio prices a gap, not an engine; building one is import, not port | cannot be priced from the closure |

The E2 band's faces, named: s_C=4 alone 4.7h; v=3ms alone 7.0h;
dv=60ms alone 7.9h; P24 high with s_C=4 alone 5.4h: EVERY single named
unknown at its adverse edge stays inside the window. The joint-worst
stack (all four adverse at once) lands 15.3h, outside, and is named as
the stack, not the face.

## THE BRANCH ADJUDICATION

BRANCH (a) FIRES. E2's priced envelope lands the 24 census inside the
fireable window on the central (2.9h) and on every single-adverse
face; no single named unknown at its edge breaks the window; only the
joint-worst stack does, and it is named. E1 parks at 15-31h (outside,
>= 2x the window). E3 cannot fire branch (c): the find-side route has
no instrument in the closure to name (the banked absence), and its
15.6x ratio prices the gap the constructor candidates C6/C8 attack in
their own loops, not this engine decision.

The recommended engine: E2, the C port of the cascade's inner loop,
DESIGNED AND PRICED, NEVER BUILT AND FIRED in this pass. The design:
the fused C scalar loop carries the per-frontier-element work (the
candidate expansion, skip A/L1, the probes bincount, skip B's
domination subset tests with the per-carrier CSR built once per level
in C, the f-gather, the frontier rebuild); the verdict side, the
prelude, the chunk caps, the wave law, the banking and the gates stay
Python. Acceptance test: the R1a/R1b/R1c gate form (byte-identical
minlists, per-carrier probes and verdicts vs the banked engines). The
stale-cursor lesson carries: per-bank state dicts clear their keys per
bank; per-chunk banking.

## THE FIRE HANDOFF

THE FIRE DECISION IS THE MAIN SESSION'S. The leg fires only on the
main session's office; this pass designed and priced. Reversers, named
up front: (i) the port's acceptance-gated speedup landing below ~4x
with P24 at the high edge (reversed by the R1-form gates plus a
measured port class); (ii) the ge3 verdict mean at 24 landing >= ~4x
the 23 measured mean (reversed by a 24-sample ledger); (iii) the
fail-verdict tail measured >= ~60 ms/call (reversed by a fail-targeted
ledger on the banked 23 fail JSONL). Cost if wrong: a built port that
fails its gates stops before any census run (reversible; the banked
engines unchanged); a census fired on a wrong envelope is bounded by
the wave law and the session guard, and a partial bank is never
presented as a census row.

## THE FULL-FIGURE CENSUS (all 15, simultaneously)

| figure | governing line (verbatim) | how the ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." :28 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | the pricing keeps every reading per object: the scan-only rows kept separate (8,001-carrier vs 20-carrier, never averaged), the verdict buckets kept separate (m=6/7/9 vs m>12), the fail tail a separate term with its own band; the branch fires on the envelope per candidate, not on a blend. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." :42 "Buy independence in proportion to the cost of being wrong." | the anchors are the banked rows and the measured number: the 23 census row, the pass-1 scan-only class, and this pass's ledger - none moves because the pricing wanted the window; the 20-carrier row is an independent re-measurement of the same class and agreed. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | the break was located before the pricing: the verdict side's per-carrier cost was the unmeasured link (the dead pass died trying to measure it); this pass measured it before pricing E2's envelope. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." :24 "downward: something that makes the next search cheaper. Never a replay of what worked once." | the pass banks a METHOD (the corrected ledger instrument, the capped pricing form, the named-unknown band discipline) and consumes the banked rows as head starts; no 23 number is replayed as a 24 measurement. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | support (Run 1161's recommendation is banked demand), reachability (E2 composes the banked engine and the C port's design sketch, no atom imported), novelty (SEARCHED first: no prior row prices this); the sought-for shape (inside the window) was bound in the frozen JSON as an ordinary term and the pricing held it refusable: the joint-worst stack lands outside and is named. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." :48-49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited." | the instrument was improved from pass 1's returning scan-only row and pass 2's corrected design, not built from this brief; the closure was searched first and the absence (no constructor instrument) re-banked. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | this room differs from the dead pass's room: the dead pass surfaced the verdict term as the residual; this room's whole design is that term's measurement (the ledger), not a re-run of the same shape. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." | E3's absence is a SEARCHED absence (no instrument in the closure), not a proof that no constructor can exist; the 24 leg's non-firing under E1 is unreachable-at-budget, priced, never an absence claim. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | the question is ONE well-formed question (the branch table's fork on one envelope); the pricing split the envelope into named terms so each flip point is rankable and reversible. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | the pricing does not certify itself: the gates (the R1 form) are gates, not the ground; the ground is the measured rows; the takeover disclosure carries the dead pass's cost as provenance, not as vindication. UPHELD |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the classes priced (1.756M/s, 0.530 ms/call) are properties of the engine AND the machine's memory hierarchy measured in its habitat; the 20-carrier sample is a substituted habitat for the census and is banked as a consistency check, never as capability. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | the port's design carries its bonds (the CSR once per level, the byte-identical acceptance gates, the stale-cursor discipline), not just its operation list; the two currencies held apart: the build's lines price BITS, the census's probes and the wall price ACTIONS, never summed. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." :127-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | no seventh engine arranged: E2 composes the record's own kinds (the banked cascade, the C port's named loop work, the verdict side unchanged); every pricing row carries its lineage (the frozen JSON, the logs, the ledger). UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | the refusals are explicit: this run REFUSES the E1 face as fireable, refuses to widen the pricing to reach the window, and refuses to price E3 from a ratio alone; no new operator is claimed. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | the grounds named per claim: the banked census rows, the pass-1 scan-only class, this pass's ledger number, the frozen branch table - re-readable, frame-independent. UPHELD |

No figure is silent on this question's quantities after the census.

## THE ROWS (four-column)

| loop | question | verdict | reversed by |
|---|---|---|---|
| 1 (SEARCHED) | is the engine decision already priced in the closure, and what does the dead pass's debt consist of | no prior row prices it; the dead pass's scan-only row stands (1.756M probes/s) and its verdict number is the debt; the takeover disclosed; the stale TETHER line pointer named | a banked row surfacing with a 24-engine pricing (the closure re-searched on any new bank) |
| 2 (the re-benchmark) | what is the per-ge3-carrier verdict cost at n=23 under the current engine | 0.530 ms/call mean (13 calls; median 0.075, p90 0.119, max 6.041; 0 fail carriers named); scan-only corroborated at 1.739M/s on 20 carriers beside the standing 1.756M; bookkeeping 9.6 us/carrier; 67.9s of the 600s cap, no cap-stop | a fail-targeted ledger returning a fail-verdict tail >= ~60 ms/call; a 24-sample ledger returning a ge3 mean >= ~4x |
| 3 (the pricing) | what envelope does each candidate engine price for the 24 census | E1 16.2-32.8h (outside); E2 central 2.9h (inside on the central and every single-adverse face; the joint-worst stack 15.3h outside and named); E3 unpriced gap (the banked absence) | the port's acceptance-gated speedup below ~4x with P24 high; any term's measured value landing outside its named band |
| 4 (the adjudication) | which branch fires | BRANCH (a): E2 designed and priced, the fire decision the main session's; E1 parks; E3 cannot fire (c) | the reversers in rows 2-3; the main session's own fire discipline |

## WHAT I DO NOT KNOW, AND THE CLOSURE SEARCHED

- The fail-verdict tail (dv) is UNMEASURED: the sample caught no fail
  carrier (0 of 20 vs ~0.6 expected). It is priced as a band
  [0.04h, 4.9h] and is the widest single unknown in the envelope; a
  fail-targeted ledger on the banked 23 fail JSONL would pin it and is
  the named next instrument (a new pre-registration, not this pass).
- The C-port speedup s_C is a designed band, not a measurement: 4-20x
  central 10x, derived from the loop's 70-150x headroom over its
  gather floor and the carried PATH N anchor. The R1-form acceptance
  gates plus a measured port class settle it on contact.
- The ge3 rate and fail share at 24 are projections from the 23 row
  and the width trend, not measurements.
- The dead pass's verdict-stage death cause is identified only up to
  the banked correction (the mis-attributed owners bug); whether the
  native-class death had a second cause is UNIDENTIFIED.
- The stale TETHER line pointer (fired_by cites line 23646; the record
  holds 23,042 lines) is unexplained: named, not filled.
- Searched closure: engine24_out.json (frozen + the completion),
  watson_scan_rewrite.md, watson_sweep_speedup.md (the prior C-port
  row), scan_rewrite_out.json (the 23 row), the four scan_rewrite
  scripts, engine24_micro.py + engine24_micro2.py (the dead passes'
  instruments), the three engine24 logs, this pass's two scripts and
  two logs. No fresh world sources: the question is record-internal
  and the record's own instruments answered it.

## SOURCES

- engine24_out.json (the frozen pre-registration + the appended
  completion), scan_rewrite_out.json (the 23 census row)
- scripts/engine24_complete.py, scripts/engine24_complete_ledger.py
  (this pass's instrument), scripts/engine24_micro.py,
  scripts/engine24_micro2.py (the dead passes' instruments),
  scripts/scan_rewrite_engine.py + scan_rewrite_build.py (the banked
  engine and harness, consumed read-only), scripts/q67_band.py (the
  banked verdict engine)
- Logs: Temp/opencode/engine24_20261211_023806.log (pass 1, the
  takeover), engine24_20261211_064248.log (pass 2, died at startup),
  engine24_complete_20261211_064846.log + 
  engine24_complete_ledger_20261211_064846.jsonl (this pass)
- watson_scan_rewrite.md (Run 1161: the 23 row, the recommendation),
  watson_sweep_speedup.md (the prior C-port pricing row)

NO P=NP OR P!=NP CLAIM ANYWHERE. No lower bound against any circuit
class. The filters remain filters. The port is designed and priced,
never built and fired in this pass. Circle.
