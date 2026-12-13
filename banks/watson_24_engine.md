# WATSON RUN: THE 24 CENSUS ENGINE DECISION (priced, not fired)

Mode: grounded (the pricing rests on banked rows re-derivable from
scan_rewrite_out.json, q67_band_out.json and the census's own fail
JSONL; the new measurements rest on three disclosed micro-benchmark
passes with a 400/400 byte-exact correctness anchor against the
census's banked fail rows; the reconciliation residual is carried, not
averaged).
Date: 2026-12-11. Fired per Run 1161's recommendation (the main
session's office, stamped in TETHER_VPVNP_TRANSFER_RECORD.md line
23646). One question, one loop chain.

Constraints held: the port DESIGNED AND PRICED, NEVER BUILT AND FIRED
in this pass (the fire is the main session's); NO new census run; the
micro-benchmarks disclosed before each run, minutes-class, on small
carrier sets; no existing file edited; TETHER_VPVNP_TRANSFER_RECORD.md
not written; unique logs engine24_*.log in Temp/opencode; no P=NP or
P!=NP claim anywhere; no lower bound against any circuit class; no
em-dashes.

---

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## THE QUESTION (single, effect terms)

Run 1161's recommendation, fired: WHAT IS THE 24 CENSUS'S ENGINE
DECISION, priced not fired: does a C port of the cascade's inner loop
bring the 24 census inside a fireable envelope (<= ~8 h wall), and
what is the priced envelope under each candidate engine? Effect: the
answer decides whether the falsifier-bearing 24 measurement (the fail
share must exceed 2.8843 percent; the floor fail > 266,595; the
constant-form expectation ~296,000-298,000) fires this session-class
or stays parked, and it banks the port's design and acceptance gates
so the next pass can build without re-pricing.

Direction check (C2), committed in engine24_out.json BEFORE any
pricing or measurement: the sought-for shape ("an engine inside the
window") is bound as an ordinary term; the branch table fires on the
priced envelope, never on the wanted answer; the pricing is never
widened to reach the window; if no candidate clears the window
honestly, the 24 leg stays PARKED and the row banks the parked status.

## DOMAIN CENSUS

Four things, ordered by dependency: (1) THE INSTRUMENT (the banked
pruned cascade's scan side and the banked verdict engine; currency:
probes, f-evals and wall seconds; anchor: the banked byte rows and the
banked walls). Everything downstream consumes it. (2) THE MEASUREMENT
(the per-term cost decomposition the record had never isolated; anchor:
this pass's micro-benchmarks, anchored 400/400 byte-exact against the
census's own fail rows). (3) THE CANDIDATE ENGINES (E1, E2-narrow,
E2-extended, E3; anchor: the banked class rows and the banked
projections). (4) THE FIRE (the main session's office; anchor: the
pre-registered fire conditions).

## LOOP 1 - SEARCHED, ASKED FIRST

Fig 6 :48-49 "more search at the same reach: is it in here and
unfound? The closure does not change. Same atoms, same wall, more of
the space actually visited."

THE INNER LOOP, READ IN FULL (scripts/scan_rewrite_engine.py,
pruned_cascade_chunk, all 167 lines; scripts/scan_rewrite_build.py,
chunk_wrap_verdicts + pruned_census_width; the resume and finalize
headers): the per-candidate element work sits in SIX places per
frontier element: (a) the candidate expansion (cand = m | BVf[oo*c+jj],
a gather plus OR); (b) skip A, the L1 adjacency filter (okA = (cand &
Af[oo*c+jj]) == 0, a gather plus AND plus compare); (c) the probes
bincount; (d) skip B, the domination filter (the per-level CSR:
concatenate + stable argsort + bincount + cumsum, then per candidate
m subset tests (cand_rep & ml_flat) == ml_flat through np.repeat and
logical_or.reduceat in DOM_CUME blocks); (e) the f-gather (bf[zi[oo2]
^ cand2], two gathers plus XOR plus compare); (f) the frontier rebuild
(three concatenates per level). The verdict side (chunk_wrap_verdicts)
runs the m==0/1/2 fast paths and calls the banked verdict engine on
every m>=3 carrier: greedy_pack/greedy_hit, the bipartite matching,
and on greedy-disagree carriers set_pack_exact and hitting_exact, the
last searching sum_{k<=H} C(|U|,k) combinations against all m masks.

THE CLOSURE SEARCHED: no prior row prices the 24 census's engine
decision. Run 1079's prior C-port row (watson_sweep_speedup.md) is
consumed, NOT averaged: it priced PATH N's whole scan at realistic
2-4x, LESS at 20+ where the gather ceiling binds, because PATH N's
wall was dominated by ONE numpy op's memory traffic (the domination
broadcast over an accumulated minlist). The pruned cascade is a
different loop: its wall is spread across ~10-15 numpy passes per
frontier element plus per-level CSR rebuilds, and its measured class
(0.66-1.34M probes/s all-in) sits 70-150x above the 2^24
gather-equivalent floor (91-93M/s, banked). The prior row bounds ITS
loop; it does not price THIS one. Also searched: no constructor
instrument in the closure returns per-carrier tau/nu decisions without
the minlist (the SEARCHED absence is banked; it governs E3 below).

THE FINDING THIS LOOP BANKS: the achieved class 0.66-1.34M probes/s
is an ALL-IN average, and the all-in is where a live signal
disappears: no banked row isolates the verdict side's cost. Residual:
the decomposition.

## LOOP 2 - THE MEASUREMENT (the disclosed micro-benchmarks)

Enters from Loop 1's residual. Disclosed in the pre-registration
before the first run: ONE instrument purpose, small carrier sets,
minutes-class, nothing banked as census data.

PASS 1 (engine24_micro.py, log engine24_20261211_023806.log): the
scan-only class on a deterministic stride sample of 8,001 accepted
carriers at n=23, census depth 4: 51,273,428 probes in 29.20s =
1.756M probes/s (per-carrier probes 6,408, matching the banked 23
per-c rates 6,800-8,100; the per-carrier probes cross-check passes).
The verdict phase then DIED with exit 1, no traceback, carrying a
defect of mine: cross-chunk minlists passed to one verdict call, so
owner attribution was wrong (garbage into the exact-set machinery).
The death is banked as a measurement-pass defect, NAMED; it does not
transfer to the census (the census's attribution was correct, and its
own first attempt's native death stays cause-unidentified in the
record).

PASS 2 (engine24_micro2.py, log engine24_20261211_064248.log): the
corrected form: per-chunk attribution; the m>=3 verdicts through a
per-carrier checkpointed ledger (one JSONL line per call; the wave
law: a repeat death skips and names the carrier). ZERO native deaths
in 4,825 ge3 verdicts: the verdict engine is stable on
correctly-attributed minlists (a finding). Results: multi 63.6
percent, ge3 60.3 percent (the banked 23 ge3 rate 59.5); the m<3
bookkeeping 1.0 us/carrier (negligible); the verdict ledger: mean
28.5 ms, median 0.067 ms, p90 0.945 ms, p99 418 ms, max 46,538 ms;
BY PATH: bipartite 539 calls 0.031 ms; greedy-agree 3,625 calls
0.147 ms; exact-mixed 421 calls 85.6 ms; FAIL-noHS 222 calls
454.9 ms; the top 1 percent of calls pay 85.4 percent of the verdict
wall. The sample's fail count 229 of 8,001 = 2.86 percent (the banked
2.8843: the sanity check passes).

PASS 3 (engine24_micro3.py, log engine24_20261211_065638.log): the
disclosed extension, because the pricing's decisive term (the fail
carriers' cost) needed the census's own rows: a deterministic stride
of 400 fail carriers from scan_rewrite_leg_fails_n23.jsonl, minlists
re-derived with the banked cascade at census depth 4, timed per call.
THE CORRECTNESS ANCHOR: 400 of 400 reproduce the banked row EXACTLY
(tau, nu, H, m, path): my minlist derivation IS the census's own.
Cost: mean 211.3 ms, median 13.4 ms, p90 432.8 ms, p99 2,906.9 ms,
max 13,580.5 ms; FAIL-noHS mean 218.4 ms; FAIL-nonbipartite 0.2 ms;
the top 10 percent pay 78.5 percent. Census-scale projection (the
banked path counts x the per-path means): the fail side alone =
27,937s = 7.8 h at 23.

THE RECONCILIATION RESIDUAL (carried, never averaged): the census's
logged walls (the first attempt's leg ~15.5-16.2 ks for groups 0-17
plus 99.67 percent of group 18; the resume's census 34,860s; total
~50.4 ks paid for ~63.3e9 probes and ~4.55M ge3 verdicts) do NOT hold
against my measured rates: the scan at my measured 1.756M/s is 36.0 ks
and the fail-verdict side alone is ~31.7 ks paid: a ~1.4-2x
unexplained factor on the verdict side (and possibly ~1.4x on the
scan side). Named candidates: (i) the census-era runtime state was
faster than today's (unverified; the R1c-era scan cross-check, the
resume's 3.00s on the 22 sample vs my 1.756M/s today, argues the scan
rate did NOT move, so this candidate is weak for the scan and
untestable for the verdicts); (ii) harness amortization differences
(the leg's K_CAP=1024 chunks and bigger EXP_CAP slices vs the gates'
256); (iii) an error in my satisfied-side exact-mixed rate (the 23
satisfied path labels were never fully banked: the rate is ranged
1.9-9.2 percent of ge3). The banked rows are the anchor and do not
move: the pricing carries BOTH brackets (my measured rates =
conservative; the census-implied rates = optimistic) and the branch
fires on the conservative one. This residual is the run's R_T (Fig
11 :70): the micro-benchmark is a substituted habitat and its rates
prove the wiring class, never the census's own wall.

## LOOP 3 - THE PRICING (per candidate; the 24 inputs banked)

The 24 inputs: accepted 9,242,857 (a projection: the population law
x2.0135); probes ~7.5e10 (banked range 6.2-9.5e10); ge3 ~5.55M (the
60 percent law); fails: the constant-form expectation 296,000-298,000,
the floor > 266,595 (the threshold row; a projection). The per-fail
verdict cost grows mildly with width (the banked structure: m mean
25.1/28.2/32.6/37.2 at 20/21/22/23, ~+9 percent/width; H mean
4.25/4.48/4.73/4.95, ~+0.22/width), pricing the 24 per-fail cost at
~1.3-1.4x the 23 measured mean.

E1 - THE CURRENT PYTHON ENGINE AT THE BANKED CLASS: the banked face
~15-31 h (7.5e10 probes at the all-in 0.66-1.34M probes/s). The
decomposition says the face is top-heavy at 24: the scan-only term is
7.5e10/1.756M = 11.9 h (today bracket) and the verdict term is
296k x 211-295 ms = 17-24 h today-bracket (5-8 h census-implied) plus
the satisfied side 3-12 h today-bracket: the honest E1 face ~20-40 h
today-bracket, ~13-22 h census-implied. NOT inside the window in
either bracket.

E2-NARROW - THE C PORT OF THE SCAN'S INNER LOOP ONLY (the scope Run
1161's wording names first): the scan term at the C class 5-50M
probes/s (the projection: the per-probe element work is ~8-12 memory
touches plus ~15-30 ALU ops; the banked pure-gather ceiling 91-93M/s
at 2^24 is the floor's anchor; the central projection 20-30M/s):
25 min - 4.2 h. The verdict term UNCHANGED (Python): 8-24 h
today-bracket. TOTAL 8-28 h: the verdict term ALONE busts the window.
E2-NARROW IS REFUTED AS SUFFICIENT. This is the run's own refutation
of the preference shape Run 1161's wording suggests first: the inner
loop that must move is not only the scan's.

E2-EXTENDED - THE C PORT OF THE CASCADE'S INNER LOOP AND THE VERDICT
SIDE'S EXACT-SET MACHINERY: (the design) a single C module exposing
per-chunk cascade(n, zi[], comp[], bf, depth) -> minlists and
verdict_chunk(minlists) -> the per-carrier verdict fields (tau, nu,
H, m, tau_multi, path) plus the fail rows; the bitset form of
hitting_exact/set_pack_exact/min_vertex_cover_exact (positions as
uint32 masks: one subset test = one AND; the calibrated Python cost
is 47 ns per proxy-unit m x sum C(|U|,k), the C price ~1-3 ns:
the fail mean ~2-15 ms/call, the combinatorial tail bounded (H<=10,
m<=~350: the C worst case ~0.5 s); the greedy paths and the bipartite
test in C with the tie-break order pinned); the prelude, the chunk
caps, the wave law, the banking, the JSONLs and the gates stay
Python; bf consumed zero-copy as the banked ftab's own bytes.
THE DETERMINISM CLAUSE: integer-only (int64 masks, int32 position
masks), serial execution, the same counting conventions (probes
post-L1 pre-domination), the same level structure and frontier order
in the scan, and in the verdict the mask-ascending input order with
the stable sorts and the first-max tie-breaks of greedy_pack/
greedy_hit replicated exactly; the outputs are exact integer
quantities plus the path LABEL, which is order-sensitive and is
therefore byte-compared by the gates.
THE ACCEPTANCE TEST (the same form as Run 1161's R1 gates): R1a' the
full-ftab byte-compare (bf consumed, trivially green, 5 widths);
R1b' the pruned-C scan vs the banked PATH N on the ENTIRE 14-16
populations (58,287 carriers byte-identical; the Python reference
re-run ~45 s); R1c' the 20-22 sampled cells vs the banked PATH R
(3,005 cells, per-carrier probes byte-equal); R1d' the fail-row
anchor: a deterministic 400-row sample of the banked 23 fail rows
re-derived and re-verdicted, byte-equal on tau, nu, H, m, path (the
pass-3 pattern, already demonstrated 400/400); R1e' a 23-window
tier-satisfied sample. Any mismatch stops the build.
THE PRICED ENVELOPE AT 24: the scan 0.4-4.2 h; the fail verdicts 296k
x 2-15 ms = 10-75 min; the satisfied verdicts 5.25M x the C bulk
5-30 us plus the C exact-mixed ~0.5-2 ms at the 1.9-9.2 percent rate
= 10-65 min; the aux (the ftab build ~2 min, the calibration ~5 min,
the completion budget 1800s, the receipts ~15 s, the Lean module
minutes) ~0.7-1 h. CENTRAL ~2-3 h; ENVELOPE ~1.2-6.5 h: INSIDE THE
FIREABLE WINDOW in the conservative bracket, with the
census-implied bracket shrinking it further.
THE PORT'S COST: ~500-700 lines C plus the ctypes shim plus the
acceptance runs (~15-30 min of gate time): one session-class build.
THE RISKS NAMED: the determinism clause's tie-break pinning (the
fiddliest part; gated by R1b'/R1c'/R1d' which byte-compare the path
LABEL); the combinatorial tail in C (bounded, priced); the memory
class (no numpy temporaries; bf 16.7 MB shared read-only; the R3 caps
re-price downward and may rise in throughput); the stale-cursor
lesson (Run 1161: the per-bank state dicts must clear their keys per
bank; inherited); the reconciliation residual (carried as the band's
width; the acceptance run measures the port's own rates before any
fire, so the fire conditions below do not depend on resolving it).

E3 - THE FIND-SIDE CONSTRUCTOR INSTRUMENTS, priced against the
measured 15.6x find/check ratio: SEARCHED (Loop 1): no instrument in
the closure returns the per-carrier census decision (tau vs nu over
the FULL minlist of size <= depth) without the scan that IS the find
side. The 15.6x ratio prices the CHECK side's cheapness (the 1.88e9
calls of the compressed law, already exercised as the K-check
receipts); it does not price a census engine. C6/C8 are certificate
-construction candidates for a different question. Importing a
constructor for the census would be a budget-limit import (TRAPPINGS
C3): the 24 census is unreachable-at-this-engine-class, NOT
underivable-in-principle; the remedy is the priced engine, not a new
atom. E3 IS NOT PRICED TO A WALL AND DOES NOT SUFFICE.

## LOOP 4 - THE ADJUDICATION

The branch table, fired on the priced envelopes: (a) fires for
E2-EXTENDED ONLY: its priced envelope lands the 24 census inside the
fireable window in the conservative bracket. E2-narrow is REFUTED
(the verdict term alone busts the window). E1 stays parked at its
face. (c) does not fire (E3 does not suffice). No candidate other
than E2-extended clears the window, so (b) would fire only if
E2-extended's acceptance gates fail, which is a post-build event and
not priced here.

## THE ROWS (four-column)

| loop | question | verdict | reversed by |
|---|---|---|---|
| 1 (SEARCHED) | where does the per-candidate element work sit, and is a C port already priced | six sites in the cascade's per-frontier-element loop; the verdict side's exact-set machinery identified as a first-class term the record had never isolated; Run 1079's prior C-port row consumed as a bound for PATH N's loop, not this one | a fresh profile contradicting the six-site decomposition; the banked rows re-readable in scan_rewrite_out.json |
| 2 (the measurement) | what does the scan-only class and the verdict side cost, per path | the scan-only class 1.756M probes/s (the 8,001-carrier sample, per-carrier probes matching the banked); the verdict ledger: the satisfied bulk ~0.15 ms, the exact-mixed 85.6 ms, the FAIL-noHS 218-455 ms, the top 1 percent paying 85 percent; the fail side anchored 400/400 byte-exact against the census's own rows at mean 211.3 ms; the pass-1 death named (my cross-chunk defect, garbage into the exact-set machinery; zero deaths after the fix in 5,225 verdicts) | any byte mismatch at the anchor (the gate STOPS); a repeat native death at the same carrier (the wave law skips and names it) |
| 3 (the pricing) | what is the priced envelope under each candidate | E1: ~15-31 h banked face, top-heavy at 24 (the decomposition 20-40 h today-bracket): PARKED. E2-narrow: the scan 25 min-4.2 h but the Python verdict term 8-24 h busts the window: REFUTED as sufficient. E2-extended: central ~2-3 h, envelope ~1.2-6.5 h: INSIDE. E3: not priced to a wall, does not suffice | the acceptance gates (R1a'-R1e'); a measured C scan class below 2.6M probes/s; a measured C fail-verdict mean above 15 ms; the reconciliation residual resolving against the envelope (then the row re-prices) |
| 4 (the adjudication) | which branch fires | (a) fires for E2-EXTENDED ONLY; the 24 census is FIREABLE AT THE RECOMMENDED ENVELOPE, priced and NOT fired; the fire is the main session's | a gate mismatch at the acceptance run; the pre-registered fire conditions unmet |

## THE FULL-FIGURE CENSUS (all 15, simultaneously)

| figure | governing line (verbatim) | how the ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." :28 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | the run's central finding IS this figure: the achieved class 0.66-1.34M probes/s was an all-in average and the verdict term lived inside it invisibly; the per-path, per-carrier decomposition surfaced it; every reading is per carrier, per path, per m bucket. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." :42 "Buy independence in proportion to the cost of being wrong." | the anchors are the banked rows and the census's logged walls: they do not move; my measured rates are ranged AGAINST them and the ~1.4-2x residual is reported as a disagreement between two frames, never averaged; the 400/400 byte-exact anchor is an independent re-derivation, not a re-read. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | the record assumed the scan was the break (Run 1079's profile, Run 1161's wording); the measurement moved the break: at 24 the verdict side's exact-set machinery is the link that does not work; a scan-only port would optimise the link that already works relatively. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." :24 "downward: something that makes the next search cheaper. Never a replay of what worked once." | the bank carries a METHOD (the port's design, its determinism clause, its acceptance gates, the measured cost structure), not a replay of the 23 run's numbers; the banked per-path costs are consumed as head starts that make the 24 decision cheaper. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | the guards priced as a product: support (the 24 census is the falsifier-bearing measurement, real banked demand), reachability (the port composes the banked engines' own semantics, no atom imported), novelty (SEARCHED: no prior engine-decision row exists); the sought-for shape (an engine inside the window) was bound with its branch table and its E2-narrow form was REFUTED by the verdict measurement: the refusable preference did its job. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | the port improves from the banked cascade and the banked verdict engine, both byte-anchored and already returning; nothing is built from this brief's description alone; the fail-row anchor (400/400) is the worse instrument already returning. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the rooms differ in closure: the closure search, the scan-only instrument, the verdict ledger, the fail-row anchor, the reconciliation, the pricing; the reconciliation room voted against the first pricing shape and the design changed (E2-narrow refuted, E2-extended priced): the ground voted between rooms. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." | the 24 census at the current engine is unreachable-at-this-engine-class, NOT underivable: the remedy priced is the engine, not a new atom; E3's import is explicitly refused as a budget-limit import; no absence claim is made anywhere about the 24 fail share. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | one well-formed question per loop (the engine decision), the pricing split per candidate; the all-in class reading told the run to leave, the per-path structure told it where to arrive, and the elimination (E2-narrow refuted) happened after arrival, each cut ranked and reversible. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | the micro-benchmarks do not re-run the census: their non-access is what makes the pricing worth having; the 400/400 anchor reproduces the census's ROWS, it does not re-derive their truth; every number carries its log, JSON and line provenance, and the pricing stays a pricing (the ground for the envelope is the acceptance run's future measurement, not this pass's confidence). UPHELD |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the measured rates are a property of the engine AND this machine's state today: the ~1.4-2x residual against the census-era walls is the habitat's envelope measured and named, not assumed away; the micro-benchmark is a substituted habitat: it proves the wiring class (the cost structure, the anchors) and never the census's own wall; the residual is this crossing's R_T, carried. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | the port design carries its bonds: the determinism clause, the canonical orders, the tie-break pinning, the counting conventions, the wave law, the gates; the two currencies held apart: the build's lines (BITS, the C module + the shim + the gates) and the census's probes and verdict-calls (ACTIONS) are priced in separate rows, never summed. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." :127-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | no seventh member arranged: the port composes the record's own kinds (the banked cascade, the banked verdict engine, the banked gate forms, the banked prelude and caps); the record carries its lineage: the three logs, the ledger and checkpoint files, the registration JSON, the anchors; the record IS the term. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | the refusals are explicit: this run REFUSES the E2-narrow scope (the verdict term refutes it), REFUSES to average the reconciliation residual, and REFUSES to fire (the fire is not this pass's office); no new operator is claimed: the port composes banked edges. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | the grounds named per claim: the banked fail rows (the 400/400 anchor), the census's logged walls (the run logs), the banked projections (the registration), the banked class rows (scan_rewrite_out.json); re-readable, frame-independent; the frames (the record's instrument frame, this pass's measurement frame) keep their labels separate. UPHELD |

No figure is silent on this question's quantities after the census.
Named gaps for Isaiah (carried, not filled): (a) no figure line governs
the reconciliation of two frames' wall measurements of the same work
(the ~1.4-2x residual): a measurement-hygiene gap; (b) no figure line
prices the verdict side's exact-set machinery: the banked 15.6x
find/check ratio prices the K-check, not the tau/nu computation the
census pays per ge3 carrier.

## THE RECOMMENDATION AND THE FIRE HANDOFF

1. THE ENGINE DECISION, BANKED: the recommended engine is E2-EXTENDED,
the C port of the cascade's inner loop AND the verdict side's
exact-set machinery, with the determinism clause and the acceptance
gates R1a'-R1e' as banked above. The priced envelope at 24: central
~2-3 h, envelope ~1.2-6.5 h, inside the fireable window in the
conservative bracket.
2. THE 24 CENSUS'S STATUS: FIREABLE AT THE RECOMMENDED ENVELOPE,
PRICED AND NOT FIRED. Until the port lands and its acceptance gates
run, the 24 leg stays parked at E1's face (~15-31 h banked; the
decomposition says top-heavy at 24).
3. THE FIRE CONDITIONS, PRE-REGISTERED FOR THE MAIN SESSION (all
four must hold; they are measurable in the acceptance run BEFORE any
census fire): (i) the acceptance gates R1a'-R1e' green (byte-identical,
including the 400-row fail-row anchor and the path LABEL);
(ii) the port's measured scan class >= 5M probes/s on the gate
populations; (iii) the port's measured fail-verdict mean <= 15 ms on
the fail-row anchor sample; (iv) the assembled 24 envelope from the
measured terms <= 8 h. If (iv) lands at 6-8 h, the session guard (the
halfway checkpoint, the Run 1161 pattern) rides as banked.
4. CARRY the verdict-side finding as an instrument note: the banked
all-in class (probes/s) is not a scan rate; any future pricing that
reads it as one repeats the average this run caught (Fig 1 :22). The
per-path cost structure banked here (the satisfied bulk ~0.15 ms,
the exact-mixed ~86 ms, the FAIL-noHS ~211-455 ms at 23, top-heavy in
the tail) is the head start for every future census pricing.
5. CARRY the pass-1 lesson: garbage attribution into the exact-set
machinery can kill the process natively (exit 1, no traceback); the
wave law's per-call checkpointing is the fix pattern for any verdict
-side run; the census's own first-attempt death remains
cause-unidentified in the record and this finding does not transfer.
6. DO NOT price the 24 leg against E3 or any constructor import: the
SEARCHED absence is banked; the constructor candidates (C6/C8) price
against the 15.6x ratio for the certificate-find question, not the
census.

## WHAT I DO NOT KNOW, AND THE CLOSURE SEARCHED

- The reconciliation residual (~1.4-2x between my measured per-call
  costs and the census's logged walls) is UNEXPLAINED: the named
  candidates (the census-era runtime state; the harness amortization;
  my satisfied-side exact-mixed rate) are untested; the pricing
  carries both brackets and fires on the conservative one. A ~30 min
  instrument run timing the verdict side on a 2,000-cell sample
  through the census's own harness (K_CAP=1024 chunks) would shrink
  the band; not paid in this pass.
- The satisfied-side exact-mixed rate at 23-24 is RANGED (1.9-9.2
  percent of ge3): the 23 satisfied path labels for the first
  attempt's window were never banked; the band is carried into the
  envelope.
- The 24 inputs are projections (the accepted 9,242,857; the probes
  6.2-9.5e10; the fails 296k-298k against the floor 266,595): the
  census itself is the measurement.
- The C-class projections (the scan 5-50M probes/s; the fail verdict
  2-15 ms) are priced from the loop structure, the banked gather
  ceilings and the calibrated proxy-unit cost, NOT measured: the
  acceptance run measures them before any fire.
- The pass-1 death's cause is banked as my cross-chunk attribution
  defect (garbage into the exact-set machinery); whether the census's
  own first-attempt native death shares any mechanism is UNKNOWN and
  the record's cause stays unidentified.
- Searched closure: the record's run lines (896/923/930/945/1055/
  1061/1065/1078/1079/1161), scan_rewrite_out.json, q67_band_out.json,
  q61_cap_out.json, q71_scaled_out.json, the four scan_rewrite
  scripts in full, the banked verdict engine's source (q67_band.py
  lines 329-485), the census's own fail JSONL (146,823 rows), the
  census's run logs (the wall accounting), the TETHER record's
  24-engine rows. No fresh world sources: the question is
  record-internal and the record's own instruments answered it.

## SOURCES

- scripts/scan_rewrite_engine.py (the cascade, read in full),
  scripts/scan_rewrite_build.py (the harness and the verdict side),
  scripts/scan_rewrite_resume.py, scripts/scan_rewrite_finalize.py
  (headers), scripts/q67_band.py lines 329-485 (the verdict engine),
  scripts/engine24_micro.py + engine24_micro2.py + engine24_micro3.py
  (this pass's instruments)
- engine24_out.json (the frozen pre-registration + the results),
  engine24_registration content banked therein
- Temp/opencode/engine24_20261211_023806.log, _064248.log, _065638.log
  (the three disclosed passes), engine24_verdict_calls.jsonl (the
  4,825-call ledger), engine24_fail_verdict_calls.jsonl (the 400-call
  anchor ledger)
- scan_rewrite_leg_fails_n23.jsonl (the census's own fail rows: the
  anchor), scan_rewrite_out.json (the banked 23 row and the walls),
  q67_band_out.json (the 20-22 rows and the fail cells), the census's
  run logs scan_rewrite_20261210_132422.log and
  scan_rewrite_20261211_003247.log (the wall accounting)
- TETHER_VPVNP_TRANSFER_RECORD.md line 23646 (the firing row; read,
  not written)

NO P=NP OR P!=NP CLAIM ANYWHERE. No lower bound against any circuit
class. The filters remain filters. Circle.
