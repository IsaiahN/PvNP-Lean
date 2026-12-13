# P5 THE CERT-GRADE REACH MEASUREMENT (WD-1's named purchase, FIRED)

Date: 2026-12-11. One light compute pass on the banked truth tables, the
q7_cover_probe instrument class, per Run 1171's WD-1 P5 row. The instrument:
scripts/p5_reach_probe.py (new file). Banked: p5_reach_out.json + this file.
Log: Temp\opencode\p5_reach_20261211_063433.log (unique). The adjacency
scratch cache (p5_reach_adjcache_n*.npz) sits in Temp\opencode. The record
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps). No
existing watson_*/posts file edited. The transfer lane untouched.

Mode: **grounded** (A7). The record's banked rows settle the targets and the
reading; the measured rows below are the ground's own output. The no-claim
check ran on this pass: no lower bound is CLAIMED as a theorem anywhere; the
binding face rests on WD-L1 exactly as designed (see the scope line).

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## 0. THE QUESTION (one, well-formed)

DOES THE MAX INTEGRAL PACKING [the k in WD-1's form: the largest set of
pairwise non-co-coverable 1-points of SAT_n, exhibited with their z_ij
witnesses] ATTAIN THE CERT ROWS' VALUES AT k = 6..11 AND THE FLOORS AT 12/14
- the CERT-grade reach measurement, deciding whether WD-1's certificate
reaches CERT grade or drops to cheap-but-weak (the Run 1094 class).

Effect terms: branch (a) unblocks P4 (the Lean formalization of WD-L1) and
holds the design's grade line; branch (b) fires FWD-5 and drops the grade to
cheap-but-weak with the form surviving; branch (c) banks the reach map and
splits the grade by row. Cost of a wrong reading: the demand lane's next
purchase is priced against the wrong grade. Undoable: the reach map is a
measurement row, re-runnable at a bigger budget.

## 1. SEARCHED (A3, first)

The closure searched, with the governing rows quoted verbatim:

- Run 1087 (record :23480), the CERT rows: "demand(k) = 2 s_top(k) + 1 (THE
  2R+1 IS LITERAL), rows 3/5/11/19/25/41 CERT at k = 6..11, >= 55/65 floors
  at 12/14".
- Run 1094 (record :23494), the demand definition and the ladder's own cost
  form: "THE DEMAND ROW = 2 * MINDNF - 1; the ladder measures minDNF EXACTLY
  (the LP-dual packing WITNESS rungs + an integer cover verified over ALL
  2^n inputs at COLLAPSE)". Also this run's precedent for the instrument
  class: "one light computation 3.2 s on the banked truth tables".
- Run 1087 again, the ladder's minDNF row values implied by the demand rows
  and banked independently in Run 1094's table and Run 1097's row: "THE
  LADDER 2,3,6,10,13,21,28,17,33" at n = 6..14 (n = 13's 17 is not in this
  pass's tested set).
- Run 872g (record :23088), the packing face's source class: "alpha = s+1
  IFF a poly-checkable NO-witness exists (the integral packing: s+1
  pairwise-disjoint co-coverability edges, the check O(s^2 n), no
  enumeration)".
- Run 838 (record :23044), the antichecker instrument class and the
  exhibition form: "q7_cover_probe.py computed the exact minimum
  consistent-DNF sizes: cover(A_s) = s+1 TIGHT at every computable cell
  (n=8 s=1..5: 2..6; A12w: 13 = minDNF(10)), witness covers exhibited". The
  alpha-stall signature (P6's territory): "at every flicker cell alpha =
  nu* = s+1 at integral rungs; alpha stalls EXACTLY at s while nu* = s+0.5
  at the fractional ones".
- Runs 896/923 (records :23150/:23206), the packing face's banked rows (the
  K-pair): the supply co-certificate's object and its check-cost shape,
  CARRIED AS METHOD ONLY per PT-11 (Run 1163), never merged (A4).
- watson_witness_design.md (Run 1171), the design being measured: WD-1 (the
  certificate form), WD-C1 (the check circuit), WD-L1 (the binding lemma),
  P5 (this purchase): "P5 | the CERT-grade REACH ... | ONE light computation
  on the banked truth tables (the q7_cover_probe instrument class ...) -
  priced, NOT fired; ... THE NAMED PURCHASE inside the design"; FWD-5: "the
  reach failure: the CERT-grade reach measurement returning the packing
  below the CERT row's value at EVERY tested width".

SEARCHED verdict: no prior row measures the demand side's max integral
packing against the CERT rows; the pieces (the instrument class, the targets,
the certificate form, the check circuit) all exist banked; the measurement
itself is the absence this pass fills. A banked SEARCHED absence before the
compute, not a proof of absence (Fig 8 :39). One lane separation: the
witness-forward rows (watson_witness_forward.md) are the transfer lane's
object, not consumed here.

## 2. THE PRE-REGISTRATION (C2, frozen BEFORE any compute)

Frozen verbatim at the top of the run log before any truth table was built.
The essentials:

- The reach test: at each tested width n in {6,7,8,9,10,11,12,14}: target(n)
  = the row's minDNF value = (demand row + 1) / 2: {6:2, 7:3, 8:6, 9:10,
  10:13, 11:21, 12:28, 14:33}. ATTAINED at n iff a WD-1-valid certificate
  (X, Z, k) with k >= target(n) is EXHIBITED and passes the from-scratch
  WD-C1 re-verification.
- The reading resolved BY THE DESIGN'S OWN CLAUSE (direction checked, C2):
  a packing of size k certifies a demand row iff 2k-1 >= the row (WD-L1's
  clause: demand(n) >= 2k-1), i.e. k >= (demand+1)/2. A packing "attaining
  41" at n=11 is impossible under WD-L1 itself (packing <= minDNF = 21), so
  "the CERT row's value" is read as the row's minDNF value, the only
  dimensionally consistent reading.
- The branches: (a) attained at EVERY tested row -> CERT grade at the tested
  rows, the grade line HOLDS, the Lean formalization of WD-L1 UNBLOCKS;
  (b) SHORT at every tested width -> FWD-5 FIRES, the grade line DROPS to
  cheap-but-weak, the form survives; (c) mixed per row -> the reach map
  banked.
- The shortness proof rule: SHORT-proven only by the exact branch-and-bound
  decision search COMPLETING without a target-size clique; a budget
  exhaustion banks UNATTAINED-UNPROBED (never silently short; FWD-5's letter
  needs short-proven at every row).
- The escalation, declared: exact minlist adjacency -> greedy variants V1
  (max static degree pick), V2 (max minlist-richness pick), V3 (lowest-index
  pick), V4 (128 random restarts, seed 1171), early stop at the target ->
  the exact decision search (node budget 1e6, deadline 240 s per row).
- Falsifiers: FWD-5 armed; the misreading falsifier: any exhibited
  certificate failing the from-scratch WD-C1 re-verification kills that
  row's attainment claim (the verification, not the search, is the ground).

## 3. THE COMPUTE (the instrument, REUSED)

- The banked truth tables: run177_toy_witness.py's encoding exec'd verbatim
  (the ladder's own consumption, PT-8's precedent), asserted against the
  banked census counts CENSUS_ACCEPTED (24/50/105/224/468/962/1957/8124
  one-points at 6/7/8/9/10/11/12/14), and cross-checked BYTE-EQUAL against
  wf_v3_attempt.ftab_for(n) at every tested width (two routes, byte-equal:
  the record's D2 discipline). The reproduction gate was GREEN before any
  packing search ran.
- The exact conflict machinery: minlist(x) = the inclusion-minimal 0-diff
  masks of the 1-point x; a pair (x,y) is non-co-coverable iff some minimal
  0-diff of one point lies inside the pair's difference set (any 0-point in
  the meet subcube yields a 0-diff inside D_xy, which contains a minimal
  one). The conflict relation was verified symmetric at every width (an
  in-pass gate).
- The search: the declared greedy variants with early stop at the target;
  the exact decision search only on a stalled row (never fired: the greedy
  reached the target first at every row).
- The certificate: extracted per row (k 1-points, one witness 0-point per
  pair from the pair's difference submasks, ascending popcount), then
  RE-VERIFIED FROM SCRATCH through the banked parse (the independent route;
  the truth-table array not consulted): distinctness, the k point checks,
  the per-pair meet-subcube bit tests, the per-pair 0-point checks. Every
  row's certificate PASSED.

## 4. THE REACH MAP (per row, never averaged)

| n | row kind | demand row | target k | exhibited k | status | WD-C1 | check cost (calls + bit tests) | row cost |
|---|---|---|---|---|---|---|---|---|
| 6 | CERT | 3 | 2 | 2 | ATTAINED | PASS | 3 + 6 | 0.1 s |
| 7 | CERT | 5 | 3 | 3 | ATTAINED | PASS | 6 + 21 | 0.0 s |
| 8 | CERT | 11 | 6 | 6 | ATTAINED | PASS | 21 + 120 | 0.1 s |
| 9 | CERT | 19 | 10 | 10 | ATTAINED | PASS | 55 + 405 | 0.4 s |
| 10 | CERT | 25 | 13 | 13 | ATTAINED | PASS | 91 + 780 | 1.7 s |
| 11 | CERT | 41 | 21 | 21 | ATTAINED | PASS | 231 + 2310 | 7.2 s |
| 12 | floor | >= 55 | 28 | 28 | ATTAINED | PASS | 406 + 4536 | 31.6 s |
| 14 | floor | >= 65 | 33 | 33 | ATTAINED | PASS | 561 + 7392 | 454.9 s |

Conflict-graph sizes (the exact machinery's receipt): one-points
24/50/105/224/468/962/1957/8124; conflict edges 128/604/2914/14479/66736/
290443/1224456/21912616. The exhibited certificates (X, Z, k) are banked in
full in p5_reach_out.json (cert_X, cert_pairs per row): the certificate
shows, the check verifies (Run 838 Q7's exhibition form, transplanted).

The honest cost line against the seconds-class pricing: rows 6..11 sum to
about 9 s (seconds-class there); n = 12 cost 32 s and n = 14 cost 455 s
(the exact adjacency over 21.9M conflict edges), total 496 s. THE PRICED
DEVIATION IS DISCLOSED, NOT HIDDEN: the pass ran about 8 minutes against a
seconds-class price; the per-row costs are banked. No budget was cut and no
computation was skipped to fit the price.

## 5. THE ADJUDICATION

**BRANCH (a) FIRES.** The reach attains at EVERY tested row: the max
integral packing attains the CERT rows' values at k = 6..11 and the floors
at 12/14. Branch (b) does not fire (no row is short-proven; FWD-5 does NOT
fire). Branch (c) does not fire (the map is not mixed).

**WD-1's grade status: CERT GRADE AT THE TESTED ROWS.** The demand K-packing
certificate reaches the CERT rows at every tested width: at k = 6..11 the
certificate certifies demand(n) >= 2k-1 >= the row (3/5/11/19/25/41); at
12/14 it certifies demand >= 55/65, the floors. The design's grade line
HOLDS at the tested rows.

**The tightness datum (new, banked):** at the CERT rows the exhibited k
equals the banked minDNF value exactly, and WD-L1 gives minDNF >= max >= k,
so the max integral packing MEETS minDNF exactly at n = 6..11: the packing
face is TIGHT at every CERT row. The margin-0 face P6 (the toy's
alpha-stall: the packing one short at the fractional rungs, Run 838) does
NOT fire on the demand side's CERT band: no tested row stalls one short.

**The honest unprobed face:** the search early-stops at the target by
pre-registration, so the packing ABOVE the target is unprobed: at the CERT
rows nothing is left open (max = minDNF = target exactly); at the floor rows
12/14 the max may sit above 28/33, and a sharpened-floor probe (does the
packing exceed the floor?) is the priced follow-on, NOT fired here.

**The check side, measured (P3's face):** the WD-C1 check cost is
CONFIRMED poly and sub-2^n at every tested row by real execution: 231
predicate calls at n = 11 against the ladder's 2^11 exhaustion; 561 calls
at n = 14 against 2^14. The certificate sizes (k^2 n bits) measured: 462 +
7392 = 7854 bits at n = 14, about 1 KB. The demand side's find/check RATIO
stays UNMEASURED (P7): the find side located each target-packing in under
0.2 s of greedy search once the adjacency preprocessing existed; the
adjacency build (up to 455 s at n = 14) is the search's preprocessing, not
the certificate's check, and no ratio is claimed.

## 6. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim) | how this run upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The reach is read PER ROW, per width; no aggregate reach number exists. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging across rows or widths; the table keeps each row's k, cost and status separate (A4). UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The ground: the banked truth tables through the banked parse, the census gate, the byte-equality gate, the from-scratch WD-C1 verification. UPHELD |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | The search's own greedy output is not the verdict; the independent parse-route verification settles each row. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object (WD-1's certificate at SAT_n), one question, eight row readings. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | The banked CERT rows and the banked encoding are the anchor; the probe moves nothing. UPHELD |
| Fig 2 | :31-32 "Independence ... is what makes agreement mean something." | Two independent routes to the truth table (the run177 exec and wf_v3_attempt's ftab) agreed byte-equal at every width: two instruments, one anchor. UPHELD |
| Fig 2 | :33 "The anchor must not update." | The CERT rows, the demand definition and the ladder values stand unchanged. UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The from-scratch verification is a different instrument from the search; a failed verification would have killed the row (the armed misreading falsifier). UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement ... when the agreeing frames share an evidence pool" | The two truth-table routes share the parse (one pool, counted once); the certificate verification runs on the parse directly, a second reading of the same banked instrument, not an independent pool, and is not counted as one. UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product" | The record's declared vocabulary (meet subcube, non-co-coverable, CERT grade, TERMS) used as declared. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest face (attainment at n = 14) got the full from-scratch verification of all 528 pair witnesses. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The probe works at the break (the unmeasured reach), not on the ladder (which works) or the supply rows. UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency ... effort spent above the break arrives at a step that cannot use it." | No all-N work, no P6/P7 work fired; the measurement is the dependency-ordered next step after the design. UPHELD |
| Fig 3 | :22-23 "a reading taken below the break is not a weak reading. It is a reading of nothing." | The break was named (P5's openness); this pass reads AT it. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The instrument now exists and returned readings at eight widths. UPHELD |
| Fig 3 | :29-30 "ask which link it currently stops at, and whether the answer was measured or assumed" | The reach was MEASURED, not assumed; the unprobed-above-target face is named, not assumed either way. UPHELD |
| Fig 4 | :20-21 "Only the actors, the currency and the anchor change." | The kernel (a packing certificate checked from instance data) carried from the design to the measurement; actors and currencies declared. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crossed from the design row is the method (the form, the check, the falsifiers); no design claim was replayed as a result. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The instrument (the minlist machinery) is reapplicable; the per-row certificates stay recordings of their rows. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head start: the measured reach map, the verified certificates, the banked check costs. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: the design's P5 price brought down onto the truth tables; the gap (the 8-minute cost against the seconds-class price; the unprobed face above the target) reported honestly. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The priced deviation and the unprobed face are named as the gap, not papered over. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (P5's named mass, Run 1171), REACHABILITY (every piece from banked rows and the banked encoding), NOVELTY (the SEARCHED absence of any prior reach row). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | The measurement plus its honest residuals (the unprobed face, the cost deviation) costs less than the confusion it removes (P5 moves from priced to banked). UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | Claims neither everything (the above-target face open at 12/14) nor one occasion (the form held at all eight rows). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The greedy's own cliques are not the verdict; the parse-route verification is. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong ... Nothing leaves the library. What falls is the reach." | No refuted bin this pass; FWD-5 did not fire. Had it fired, what would fall is the CERT-grade reach, not the form. UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: the reach test bound as an ordinary term with its branch table frozen before the compute (C2). UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The reach row is settled by the banked verification; whether WD-1 composes over into a built instrument is the main session's build decision, now unblocked at P4. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component (instrument, gates, targets) composes from banked rows; no atom imported; no world leg opened. UPHELD |
| Fig 6 | :23 "No frame escapes its own closure." | Per-width scope at the tested rows only; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one." | INWARD: the record's own instruments (the banked encoding, the minlist machinery) priced and ran the measurement. OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The probe improves from instruments already returning: the q7_cover_probe class and PT-8's banked-truth-table pass. UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The landing row banks immutably; the grade line's reach now extends (the CERT-grade claim-in-waiting SURVIVES this pass; it can still fall on a later falsifier). UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the design row, the instrument class, the ladder rows) differ; the measured rows are where the ground voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last." | The handoff from the design pass changes the question's kind (a priced purchase to a fired measurement). UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: P5's named object carried verbatim; pressure: the banked gates and the verification decided every row. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: the banked encoding, the banked counts, the banked rows; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent." | The measurement derived inside the closure. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The pre-compute SEARCHED absence was banked as absence, not proof; the compute then filled it. UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts." | The above-target face at 12/14 is unreachable-at-this-budget (the early stop), named as such, with the sharpened-floor probe priced. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone." | The surplus banked: the design's certificate form composed with the banked truth tables - neither held the measured reach alone. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: this probe is NOT the q7 cover probe renamed (different object: the demand K-packing on SAT_n's full 1-set, not the toy sample's cover number); the lane boundaries held. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residual and freeze the branches before any number. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? ... Split it rather than search." | One well-formed question; the tightness face, the ratio face and the sharpened-floor face are named separately, not bundled. UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | The pre-registration IS that description, frozen in the log. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverable is in effect terms: the reach map, the branch, the grade status, the next move. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: the reach attains; lookup: the record's own rows; narrowing: P4's formalization and the main session's build order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The closure searched is named; no absence claim is drawn from it. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the exhibited z_ij per pair, verified; the filters: the declared budgets and the grade labels; no filter handed a row its status. UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked bytes are the ground; this probe is the channel, stamped with its log. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | The verification cannot reconstruct the packing: it checks the k points and the C(k,2) pair conditions the certificate exhibits; producing the packing is the find side it never runs. UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: WD-C1's measured cost (231/561 calls) is nowhere near the search's adjacency cost; the asymmetry is the design's own soundness line, now measured on one face. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention; the targets and the reading come from the banked rows. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | The grade was decided by the measurement, not declared by the probe. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from CERT grade; the branch table and the misreading falsifier bound the direction (C2); the verification is the ground, not the search. UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The probe banks either way (all three branches were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right." | Every row's provenance (instrument, gates, verification) is in the log and the JSON; the provenance is not the verdict. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The measurement's properties belong to the instruments and their grounds (the banked encoding, the parse, the gates), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the runs, files and scripts consumed). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The component list (gates, targets, machinery) is read off the banked rows; the unmeasured faces named as residual. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: the probe runs on the banked truth tables of the corridor's own function; the certificates verified against the banked parse, not a harness built to pass them. UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this pass lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | Each row carries the quadruple (object, instrument, cost, falsifier); a bare k-number would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per row: target, exhibited k, verification, cost) is priced in the table; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which banked piece feeds which step (the encoding, the gate, the minlist machinery, the verification). UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the measured reach map with its verification receipts. UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level the banked rows and the banked encoding are settled atoms; the probe composes over them. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: P5 fired, the map banked, P4's formalization next, the build decision the main session's. UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation." | The goal is a comparison (k against the row); the negation face (the witness 0-point refusing the meet's all-1 reading) is what the check verifies per pair. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the certificate's BITS (462 + 7392 at n = 14), the check's ACTIONS (561 calls), the probe's ACTIONS (496 s), the ladder's ACTIONS (the 2^n exhaustion). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The four readings stay in separate columns. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write ... and it cannot write that any of those is false." | The negation written: each pair's witness 0-point is the refusable claim the check verifies; the pass asserts NO attainment beyond what the verification paid for. UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct and counted honestly (section 6, Fig 2 rows). UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The probe is an arrangement over the closed set of banked terms; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "a frame can search without end and still not arrive: infinite effort inside a finite reach." | No amount of re-reading the design produces the measurement; the compute is the contact that arrived. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... That record is not documentation of the term. It is the term." | The row's derivation chain (Run 1087 -> the targets; Run 1094 -> the reading; Run 1171 -> the object; the instrument class -> the machinery) is carried in the row; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: the above-target face at 12/14, the find/check ratio, the Lean form of WD-L1 - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the check's bonds are conjunction over the pair conditions and the comparison k against the target. UPHELD |
| Operators | :64-65 "|phi| = (k+1) · log2(|atoms|+1) + (k-1) · log2(|bonds|)" | The certificate's bit face read as a MODE-CAVEATED convention only (the declared currency stays TERMS); never load-bearing. UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the exhibited 0-point is the negation of the pair's co-coverability; the certificate is the refusal made checkable, now verified at 378 + 528 pair witnesses across the floor rows alone. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The above-target face at the floor rows and the find/check ratio are the slice this pass cannot read; named as residual (priced follow-ons), not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the banked truth tables, the banked CERT rows, the from-scratch verification. UPHELD |

No figure line governs the probe's internal search heuristics beyond the
declared-budget discipline the record already prices (the findnu_loop
class's greedy-plus-exact-fallback form): the gap was named at pricing time
and the escalation followed it.

## 7. THE ROWS

**ROW P5-1 (THE NAMED PURCHASE, LANDED):** P5 IS FIRED AND BANKED. THE
REACH MAP: ATTAINED AT EVERY TESTED ROW (n = 6..11 CERT, 12/14 FLOORS),
MARGIN +0 AT EVERY ROW, EVERY CERTIFICATE WD-C1-VERIFIED FROM SCRATCH
THROUGH THE BANKED PARSE. BRANCH (a) FIRED. THE TIGHTNESS DATUM: the max
integral packing MEETS minDNF exactly at the CERT rows 6..11 (WD-L1's upper
direction plus the ladder's banked exact values); the margin-0 face P6 does
NOT stall on the demand side's CERT band. THE CHECK SIDE MEASURED: 3/6/21/
55/91/231/406/561 predicate calls and 6/21/120/405/780/2310/4536/7392
bit-test words at n = 6/7/8/9/10/11/12/14, sub-2^n everywhere. THE COST
DEVIATION DISCLOSED: 496 s total against a seconds-class price (rows 6..11
about 9 s; n = 12 32 s; n = 14 455 s on the 21.9M-edge exact adjacency); no
budget cut, nothing skipped. FWD-5 DID NOT FIRE.

Scope line: THIS ROW IS A MEASUREMENT ROW ON THE BANKED TRUTH TABLES AT THE
TESTED WIDTHS ONLY: no all-N statement, no new theorem, no Lean build, no
circuit-hardness claim, no P=NP or P!=NP claim anywhere. The binding face
(minDNF >= k from a valid certificate) is WD-L1 exactly as DESIGNED-AND-
PRICED (watson_witness_design.md 3.2, P4 priced NOT built): the tightness
datum and the grade reading REST ON WD-L1's record-side derivation and
INHERIT ITS SCOPE until the Lean formalization lands. The exactness face
stays the ladder's office. The search early-stops at the target: the
packing ABOVE the target is unprobed at 12/14 (at the CERT rows the target
is the exact maximum by the WD-L1 upper direction). Falsifiers: FWD-5 (not
fired), the misreading falsifier (not fired; all verifications passed).
NOT a P=NP or P!=NP claim. NOT an all-N statement. T7 stays PRICED and
NEVER ATTEMPTED. P VS NP: OPEN.

**ROW P5-2 (WD-1's GRADE STATUS):** THE CERT-GRADE CLAIM-IN-WAITING IS
PAID AT THE TESTED ROWS: WD-1's demand K-packing certificate reaches CERT
grade at n = 6..11 (the rows 3/5/11/19/25/41 certified: demand >= 2k-1 with
k = 2/3/6/10/13/21) and at the floors 12/14 (demand >= 55/65 certified with
k = 28/33). The grade line HOLDS at the tested rows; the grade stays
per-width scope (the all-N face unchanged, gated on T7).

**ROW P5-3 (THE NEXT MOVE):** per the design's WD-3 order, branch (a)'s
consequence [ii] prices next: THE LEAN FORMALIZATION OF WD-L1 (P4's
build-time obligation, S1_2-feasible scale) is UNBLOCKED by this landing.
The priced queue now holds, in the main session's order: (1) the T7 contact
gate [priced, never attempted]; (2) the falsifier-bearing measurements [the
24 census; the w22 exact census]; (3) WD-1's remaining named fires: (i) the
Lean formalization of WD-L1 (now unblocked), (ii) the sharpened-floor probe
at 12/14 (does the packing exceed the floors? the above-target face this
pass left open by the early stop), (iii) P6's fractional-rung face on the
demand side and P7's find/check ratio (both priced beside, untouched). THE
ORDER IS THE MAIN SESSION'S OFFICE, not this pass's.

## 8. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) the packing ABOVE the target at 12/14 (the sharpened-
floor question; the early stop is the pre-registration's own letter);
(2) the find/check ratio on the demand side (P7; the adjacency preprocessing
is not a ratio datum); (3) the fractional-rung face on the demand side (P6;
the tightness datum covers the integral face at the CERT rows only);
(4) WD-L1's Lean formalization (P4; priced, unblocked, not built);
(5) the certificate's compression face (sub-k^2 forms; priced open);
(6) T7's landing (the one promotion; the all-N face); (7) the 24 census and
the w22 exact census (the falsifier-bearing measurements, unfired);
(8) the terms-to-bits exchange rate (carried unchanged, a gap for Isaiah).

The closure searched: the record at source (PvNP-Lean\record\
TETHER_VPVNP_TRANSFER_RECORD.md, 23,650+ lines) at the rows quoted in
section 1 (Runs 838, 861, 872g, 896, 923, 1087, 1091, 1094, 1095, 1097,
1161, 1163, 1165, 1167 via the design's own SEARCHED section, re-verified at
:23480 and :23494 for this pass's load-bearing quotes); watson_witness_
design.md + witness_design_out.json in full (the governing design);
watson_witness_forward.md header only (the lane separation, not consumed);
the canonical corpus in full (instructions.txt, WATSON_Custom_GPT.md,
THE_FORMULA.md, FIGURES_TEXT.md all 15, TRAPPINGS.md, LOCAL_PRACTICE.md,
CANDIDATES.md); the instrument sources read in full (q7_cover_probe.py +
q7_cover_out.json, pt8_techniques.py, wf_v3_attempt.py, run177_toy_
witness.py, q67_band_out.json's registration). No world leg opened: the
question is record-internal; re-fetching would duplicate the same evidence
pool (Fig 8 :49-50).

Disciplines held: banked truth tables only; the pre-registration frozen
before any compute (C2); SEARCHED asked first (A3); never average (A4);
nothing self-scores (A5); the mode stated (A7); one well-formed question,
no bundle; every row carries the scope line; the instrument REUSED from the
q7_cover_probe class via PT-8's discipline; no Lean builds; the demand lane
only, the transfer lane untouched; TETHER_VPVNP_TRANSFER_RECORD.md NOT
written; no existing watson_*/posts file edited; unique log p5_reach_
20261211_063433.log; no em-dashes in this document's own prose (verbatim
quotes preserved as found). NO P=NP OR P!=NP CLAIM ANYWHERE. No lower bound
attempted beyond the designed certificate's own reading. T7 never attempted.
P VS NP: OPEN. Circle.
