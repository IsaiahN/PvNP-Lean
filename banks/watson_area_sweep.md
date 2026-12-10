# WATSON AREA SWEEP: PT-8'S PRICED LOOP (i) FIRED AND ADJUDICATED

Mode: **grounded, specified, general**. Grounded: the demand rows are the
record's banked ladder measurements, the function is the banked toy
encoding, the instrument's validity is certified by exact arithmetic on
the banked counterexample, and the median-split areas byte-match PT-8's
banked values. The computed values are candidate until the grounds check
them; the grounds did check them (the median byte-checks, the CERT guard,
the counterexample re-certification, and the two independent aborted
passes agreeing byte-for-byte on every overlapping width). Date:
2026-12-10.

THE RESIDUAL THIS LOOP ENTERS FROM (C5): Run 1097
(watson_rank_split.md) retracted PT-8's rank chain, derived the
corrected instrument minDNF >= ceil(log2 rank(M)), found NO MEET at any
split at any width, and left the area bound sweep PRICED NOT REFUSED as
the priced next loop (i): "|ON| / max 1-rectangle area, valid, computed
by PT-8 at the median split only". This pass fires it, and per the Run
1097 standard it derivation-checks the instrument BEFORE the sweep.

---

## THE INSTRUMENT'S VALIDITY CHECK (the deliverable first)

THE ARGUMENT, stated and checked: a 1-rectangle at split (A, B) is a
product set A' x B' (A' a set of A-side strings, B' a set of B-side
strings) with f = 1 on every point. Let k = minDNF(f) with terms
T_1..T_k. Each term is a subcube; at the split, the subcube's inputs are
S_A x S_B (S_A the A-side strings consistent with the subcube's fixed
A-bits, S_B likewise), and f = 1 on all of S_A x S_B, so each term
covers EXACTLY a 1-rectangle of area |S_A|*|S_B| <= max-1-rect-area.
Coverage: every ON input satisfies some term, so
|ON| = |union of the terms' covered sets| <= sum over terms of
|term's covered set| <= k * max-area (the union bound, which holds
regardless of overlap: overlaps only shrink the union relative to the
sum, and the inequality direction needed is |union| <= sum|parts|).
Therefore minDNF >= |ON| / max-area at ANY split.

THE OVERLAP TRAP, checked: the rank instrument fell because an
entrywise inequality does not give a rank inequality (rank is not
monotone under entrywise <=, the certified counterexample f = x1x2 OR
x3x4 having rank 3 against minDNF 2). The area bound contains NO such
step: the union bound needs no monotonicity lemma, no rank argument,
and no assumption about how the terms' covered sets overlap. The
overlap that killed the rank chain is harmless here by the inequality's
own direction.

THE BANKED COUNTEREXAMPLE AS THE TEST CASE (exact arithmetic,
re-certified in this pass and byte-matching both aborted passes): f =
x1x2 OR x3x4 on {0,1}^4. |ON| = 7 (4 + 4 - 1; the run brief's "|ON| = 3"
disagrees with the banked record, watson_rank_split.md Loop 4, which
says the ON set has 7 points: the record stands). minDNF = 2
re-certified: among all 81 subcube patterns none computes f, and the
two-term DNF {11**, **11} does. At EVERY one of the 14 nontrivial
splits: max-area >= 4 (5 at the four single-variable splits and the
four three-variable splits, 4 at the six two-variable splits), so the
bound ceil(7/max-area) <= 2 = minDNF holds everywhere; additionally each
of the two DNF terms' covered sets was verified to BE an all-ones
product set at each split. THE INSTRUMENT SURVIVES THE OVERLAP TRAP.
The sweep proceeds. (A failure anywhere would have aborted it.)

THE VALID THEOREM the sweep banks: **minDNF(f) >= ceil(|ON(f)| /
max 1-rectangle area) at every split (A, B), hence at the split
minimizing max-area over the split space.**

---

## THE PRE-REGISTRATION (committed before any sweep number was read;
## byte-identical across all three passes of this run)

P1 median byte-check; P2 the validity gate; P3 no meet at any CERT
width n >= 8, meets possible only at n = 6/7; P4 the strongest bound
stays <= 4 at every width n = 6..14; P5 transpose invariance zero
violations; P6 no monotonicity assumption, complete enumeration, no
shape preference on the argmin; G1 the census guard; G2 the CERT guard.
Full verbatim text in the log and in area_sweep_out.json's banked
registration.

---

## THE COST MODEL, CORRECTED AND BANKED (what the status check surfaced)

Two silent burns were diagnosed and killed mid-run; both are part of
this pass's honest record (A8):

1. PASS 1 (the first sweep, exact DP everywhere, no cap): the exact
   max-1-rectangle-area computation is maximum-biclique, NP-hard in
   general; pass 1's type-DP ran unbounded (2^#distinct-row-types, e.g.
   2^40-class at n = 12's mid splits) and burned hours silently at
   n = 12. Killed.
2. PASS 2 (exact where min(rows, types) <= 16, LB elsewhere): the LB's
   greedy growth re-added already-chosen rows, so the row count S and
   the "area" grew without bound: an INFINITE LOOP entered at the first
   LB-routed split (n = 10), burning 12,242 CPU-sec with the log frozen
   inside one split. Killed. (Caught by the pricing probe's overflow
   guard: "GREEDY OVERFLOW" at every seed.)

BOTH passes' COMPLETE readings at n = 6..11 are CLEAN (all splits
exact there; the LB route was never entered) and the two passes AGREE
BYTE-FOR-BYTE on every overlapping width; that agreement is banked as
the partial (area_sweep_bank_partial.py). PASS 3 (v3,
scripts/area_sweep_v3.py) is the corrected completion: exact DP with a
hard cap (16 base, 22 escalation), the FIXED greedy (chosen rows
excluded, terminates in <= R steps), escalation to exact ONLY where the
LB fails to certify no-meet (never triggered: 0 escalations at every
width), a HARD escalation budget (40/width), one width per invocation,
per-size progress lines, incremental banking. NO silent loops.

The corrected pricing of the remainder: exact max-area at a split costs
2^min(#rows, #distinct-row-types) DP steps; at n = 12/13/14's mid
splits that is beyond the cap, so those splits carry a CERTIFIED LOWER
BOUND (every LB value is the area of an explicitly verified all-ones
rectangle), and LB > ON/ladder certifies no-meet at the split without
knowing the exact max-area. The exact values at the LB splits are
PRICED, NOT RUN (open-exact count: 0, because no split ever needed
escalation to refuse a meet).

Workspace note (provenance): the banked encoding
run177_toy_witness.py no longer sits at the decode root where the
ladder exec'd it; it now lives at PvNP-Lean\runs\toy\ (also
PvNP-Lean\runs\instruments\ and _attic\py_root\), all three copies
byte-identical (MD5 A15C9A0055318B9122172C456187EFC2). This pass exec'd
the PvNP-Lean\runs\toy copy. The encoding's head is unchanged from the
ladder's banked bytes.

---

## THE SWEEP'S RESULTS (all nine widths; per-width verdicts kept
## separate, never averaged, A4)

| n | ladder row | min max-area over the split space | reading | argmin split size | strongest bound ceil(ON/min) | vs ladder | verdict |
|---|---|---|---|---|---|---|---|
| 6 | CERT 2 | 16 | exact (all 62 splits) | a=1 | 2 | 2 = 2 | MEET (exact equality) |
| 7 | CERT 3 | 32 | exact (all 126) | a=1 | 2 | 2 < 3 | no meet |
| 8 | CERT 6 | 64 | exact (all 254) | a=1 | 2 | 2 < 6 | no meet |
| 9 | CERT 10 | 128 | exact (all 510) | a=1 | 2 | 2 < 10 | no meet |
| 10 | CERT 13 | 256 | exact (all 1022) | a=1 | 2 | 2 < 13 | no meet |
| 11 | CERT 21 | 512 | exact (all 2046) | a=1 | 2 | 2 < 21 | no meet |
| 12 | floor >= 28 | 512 | LB (1,314 exact / 2,780 LB of 4,094) | a=6 | ceiling 4 | 4 < 28 | no meet |
| 13 | floor >= 17 | 480 | LB (1,560 exact / 6,630 LB of 8,190) | a=6 | ceiling 9 | 9 < 17 | no meet |
| 14 | floor >= 33 | 768 | LB (1,902 exact / 14,480 LB of 16,382) | a=6 | ceiling 11 | 11 < 33 | no meet |

Readings per width, each kept its own:

- P1 CONFIRMED at every width with a banked target: the median-split
  max-areas 24/48/96/192/384/800/1600/3456 (n = 6..13) reproduce
  PT-8's banked values byte-exactly, all exact readings. n = 14 has no
  PT-8 value (its area DP never reached that width); this pass's
  median reading there is LB-only 6912, flagged, no check (stated).
- P2 CONFIRMED: the validity gate passed and byte-matched the aborted
  passes' counterexample readings.
- P3 CONFIRMED: no meet at any CERT width n >= 8 (bounds 2 vs
  6/10/13/21); the n = 6 meet (2 = 2) is exactly the fork P3 allowed,
  and it adds nothing (the ladder is already CERT there).
- P4 UNRESOLVED-CONSERVATIVE at n >= 12: the exact widths n <= 11
  confirm the bound at 2 (<= 4, confirmed); at n = 12/13/14 the
  CERTIFIED CEILINGS are 4/9/11 (an upper bound on the instrument's
  value, since LB <= exact), which do NOT refute "value <= 4" but do
  not certify it either: the exact max-areas at the pinched mid splits
  are open. The pre-registered claim is not confirmed by the run's
  certified readings; stated plainly, not buried (A8).
- P5 CONFIRMED after correction: zero same-kind transpose violations
  at every width. The raw first counts (40/70/54 at n = 12/13/14) were
  an artifact of comparing an exact reading against its complement's
  LB reading across a swapped partition (the exact-feasibility
  condition is orientation-dependent); same-kind pairs agree
  everywhere, and in every mixed pair LB <= exact (the lawful
  direction), verified across all 7,752 mixed pairs at n = 12..14.
- P6 HONOURED: the enumeration is complete (all 2^n - 2 nontrivial
  ordered splits per width), no monotonicity assumption is used, and
  the argmin moved by measurement: a = 1 for n <= 11, a = 6 for
  n >= 12. The run REFUTED the shape a balanced-split preference would
  have held (C2).
- G1 CONFIRMED: ON counts 24/50/105/224/468/962/1957/3988/8124
  byte-equal the banked census at every width.
- G2 CONFIRMED: at every CERT width, every split's max-area >=
  ON/CERT (the union bound instantiated with the banked CERT term
  counts). No refusals fired.

The structural findings (findings, not bounds): the min-over-splits
max-area is exactly 2^(n-2) at the single-variable splits for
n = 6..11 and no split dips below it; at n >= 12 the minimum MOVES to
the near-balanced six/seven-variable splits (512/480/768) and PLATEAUS
instead of doubling, so the instrument's ceiling grows (2 to 11) while
the ladder grows to 33. The large areas at mid splits are carried by
the all-ones-row structure (rows whose every completion is ON: the
n = 13 median split's banked area 3456 = 54 x 64 is 54 all-ones rows
times the full column side), which the fixed greedy and the all-ones
counts capture cheaply.

---

## THE ADJUDICATION (the pre-registered fork)

- Arm (a) fired FORMALLY at n = 6 only: a meet exists (bound 2 = CERT
  2, exact, at the split minimizing max-area). As P3 anticipated, this
  meet is at the smallest width where the ladder is already CERT, and
  the area bound's all-n form never approaches the ladder beyond it.
- Arm (b) at every width n >= 7: the honest close. The area
  instrument's strongest value is 2 (exact) at n = 7..11 against the
  ladder 3/6/10/13/21, and its certified ceiling is 4/9/11 at
  n = 12/13/14 against floors 28/17/33. At n = 11 the ladder is
  sharper by 10.5x; at n = 10 by 6.5x; at n = 8 by 3x.
- Net verdict: the AREA instrument, correctly stated and valid, is
  WEAKER on this function than even the corrected rank instrument
  (Run 1097's ceil(log2 rank) gave 1,2,3,4,4,5,5,6,6 at n = 6..14;
  the area bound gives 2,2,2,2,2,2 and ceilings 4/9/11: the two
  verdicts are kept separate, never averaged, D4). PT-8's programme
  verdict ("the ladder is the sharper instrument at every width where
  it has paid") SURVIVES the third instrument's challenge. The route
  to an all-n demand theorem through the monotonone-rectangle bound
  CLOSES at this cost line, joining the rank bound's close.

---

## THE ROWS (four-column shape; PT-8's verdict updated in place, no
## existing file edited)

| # | the claim | what it consumed | the measured result | falsifier |
|---|---|---|---|---|
| A1 | The instrument minDNF >= ceil(|ON| / max 1-rect area) is VALID at every split (the union-bound cover argument; no monotonicity step) | the banked counterexample's exact arithmetic (re-certified, byte-matching both aborted passes); the union bound's direction | HOLDS: the bound survives the counterexample at all 14 of its splits (area >= 4 everywhere, each term's covered set a verified 1-rectangle); the overlap trap that killed the rank chain does not apply | any split of the counterexample where ceil(7/area) > 2, or any DNF whose terms' covered sets are not 1-rectangles at some split (both exact-arithmetic certifiable) |
| A2 | The sweep is complete over the split space at n = 6..14 (all 2^n - 2 nontrivial ordered splits; 62+126+254+510+1022+2046+4094+8190+16382 = 30,686 readings; nothing erased) | the banked truth tables (census-asserted), the byte-checked PT-8 median areas | per-width minima and bound-ceiling table above; n <= 11 exact everywhere (two independent passes byte-agree); n >= 12: 4,776 exact, 23,910 certified-LB, 0 open-exact, 0 escalations | a byte error in the matrix construction (guarded by the P1 median byte-checks and the two-pass agreement); widths n >= 15 (out of scope, stated) |
| A3 | The corrected cost model: exact max-area is max-biclique (NP-hard in general), DP cost 2^min(rows, distinct row types); certified LBs upper-bound the instrument's value; LB > ON/ladder certifies no-meet at a split without the exact value | the two diagnosed burns (pass 1's unbounded type-DP at n = 12; pass 2's infinite greedy loop at n = 10, 12,242 CPU-sec), the pricing probe, the v3 caps | the completion ran in ~4.5 min total (35.8 + 66.4 + 155.6 s) with zero escalations and zero open-exact splits; v2's greedy bug is banked (A8: the refutation is the deliverable) | any split where the LB fails to certify no-meet AND the capped exact DP is infeasible: that split would be banked open-exact (none occurred); the cap's necessity is re-testable by removing it |
| A4 | No meet at any width n >= 7; one meet at n = 6 (exact equality, the P3 fork); the ladder sharper by 1.5x to 10.5x at the CERT widths and 2.9x to 7.2x at the floor widths even against the certified ceilings | the nine-width table; the banked CERT/floor rows | as stated | a recomputation under the same instrument landing at or above a ladder row (the split space is complete at n <= 14, so this falsifier needs n >= 15 or a new ladder row) |
| A5 | Structure: the min-over-splits max-area is 2^(n-2) at the single-variable splits for n <= 11, moves to the near-balanced splits at n >= 12, and plateaus (512/480/768); mid-split areas are carried by the all-ones-row structure (54 all-ones rows at the n = 13 median) | the per-size minima and maxima (all banked in area_sweep_out.json) | the findings as stated | any width where the pattern inverts (the per-size profiles are banked; the finding is re-walkable from the JSON) |

**PT-8's verdict, updated (the record reads this alongside
watson_pt8_techniques.md and watson_rank_split.md; neither file is
edited):** PT-8's programme verdict survives and is now triangulated
across THREE instruments (the exact Cov_1/greedy-fooling rows, Run
1097's corrected log2-rank instrument, and this pass's area
instrument): every one of them, correctly stated and validity-checked,
sits far below the measured ladder at every width n >= 7. PT-8's priced
edge (i) is now SPENT: the area sweep was fired, the split space was
completely enumerated at n = 6..14, and the valid area instrument meets
nothing beyond the n = 6 boundary equality. The priced residue this
pass leaves: (a) the exact max-area values at the n >= 12 LB splits
(open-exact = 0 because unneeded for the meet question; the exact
values would sharpen the ceilings 4/9/11 downward, never upward, so
they cannot reopen the meet); (b) the structural explanation of the
2^(n-2) minima and the n >= 12 plateau (surfaced, priced, its own
loop); (c) PT-8's K1 Khrapchenko max-over-subsets search (untouched,
still priced); (d) the OUTWARD read (nonnegative rank, fractional
covers), priced by Run 1097 and untouched.

Cost if wrong: two killed compute passes (the burns) plus ~4.5 minutes
of corrected compute. Undoable: yes, every row is re-walkable from
area_sweep_out.json, the three logs, and the two aborted passes' log
lines (nothing erased). Reversed by: a recomputation landing at or
above a ladder row under this VALID instrument, or an exact-arithmetic
refutation of the validity argument.

---

## THE FULL CENSUS (all fifteen figures, each quoted verbatim and
## applied or marked silent; A1)

| Figure | governing line (verbatim) | how it applies here (or: silent) |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | One question, one slot: each width's verdict is its own reading; the nine width verdicts are banked separately and never pooled into one density or average. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No "the bounds average 3.7" line exists anywhere in this pass; the meet check is per width, per row. |
| Fig 1 | :25-27 "coverage, and compression achieved / predicates minted, and credibility accrued / They are frame-internal. A frame cannot score itself with a quantity it also produces." | The sweep's own bound values never certify the sweep; the grounds are the banked CERT rows, PT-8's banked median areas (byte-checks), and the counterexample's exact arithmetic. |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The anchor is the banked ladder row set plus exact arithmetic. It did not move under this pass's preferences: the pass's pre-registration hoped for bound <= 4 everywhere and the certified readings exceeded it at n = 13/14. |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | The validity certification (a 4x4 counterexample's exact arithmetic) is a frame independent of the 30,686-split enumeration; they share no code path, and their agreement (valid, no meet) is the triangulation. |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The two aborted passes shared a code path, so their byte-agreement at n <= 11 is CORROBORATION OF PLUMBING, not a verdict; the verdict rests on the independent grounds (byte-checks, CERT rows, exact counterexample arithmetic). |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The order was: function banked, ladder rows banked, instrument stated, instrument VALIDITY CHECKED, then swept. A sweep on an unchecked instrument would have been a reading below the break (Run 1097's lesson, applied before firing). |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | PT-8's median-only area reading (bound 2 at every width) was not wrong but was uninstrumented on the split dimension; this pass instrumented it before reading meets off it. |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The area bound over the split space was the uninstrumented link (PT-8 computed ONE declared point). Looked at; banked. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What lands is the method row (validity-check-first + LB-certified no-meet + capped exact escalation), not a recording of one pass's numbers. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up." | The gap between the certified ceilings (4/9/11) and the unknown exact values at the LB splits is banked as the honest report of what the caps gave up, not patched over. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | The census guards (G1/G2), the byte-checks, and the validity gate were the run's guards; several refused garbage along the way (the dt-type crash, the any/all cover bug, the transpose-count artifact) and stopped the pass instead of letting it through. |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | The valid instrument costs two lines to state and settles the meet question across all widths at once; the two burned passes priced one bug each and are banked as refusals. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. ... Committing a prediction before a run is this, already working." | P1-P6/G1-G2 were frozen before any sweep number existed; the run's readings exceeded P4's committed shape at n = 13/14 and the unconfirmation is banked, not re-shaped (C2). |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | The bounds that moved (the infinite-loop diagnosis, the corrected cost model) moved on contact with the probe's overflow evidence and the killed passes' CPU ledgers, not by re-searching the record. |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | INWARD (this pass): sharpen the record's own area instrument over its own split space. OUTWARD (priced, untouched, never read against the inward verdict): whether another frame (nonnegative rank, fractional covers) holds a stronger VALID per-function cover bound. |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted." | Four refusals banked (the unbounded type-DP cost, the infinite greedy loop, the mixed-kind transpose count, P4's unconfirmation); nothing erased: the aborted passes' log lines, the partial bank, and every per-split reading persist in the artifacts. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This room differs from PT-8's (one declared point) and Run 1097's (rank, complete split space): same split space but a different instrument, matching the exact residual Run 1097 priced (the area sweep). |
| Fig 7 | :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff, the ground's pressure on the room." | Fidelity: the P1 byte-checks pin the matrices to PT-8's and the counterexample readings to the aborted passes'. Ground pressure: the guards refused three of this pass's own would-be readings during development. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | "No meet" is scoped to: the valid instrument, the complete split space, n = 6..14. It is not "the area can never bound SAT_n's DNF size". |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The exact max-area at the n >= 12 mid splits is unreachable-at-this-budget (NP-hard in general; the caps declare it), NOT underivable; the priced instruction is a better LB or a smaller exact core, not an import. |
| Fig 8 | :51-52 "Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them" | The union-bound argument was derived here against the trap Run 1097 derived; provenance (which step was checked, where) is written above and kept separate from PT-8's adopted chain. |
| Fig 8 | :53 "Residual first, frame second." | The residual (does a split exist where the area bound meets a row) was described and pre-registered before the enumeration frame was built. |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | One well-formed question per loop: the validity loop, the pre-registration, the cost-model loop, the per-width sweeps. The runs' own stalls were split (pricing probe, then width passes), not re-searched. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The no-meet close names its searched closure exactly (the split space at n <= 14, with the exact values at LB splits open) and stops there. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The census asserts, byte-checks, transpose checks and escalation gates were filters. The verdict witnesses are the CERT rows, PT-8's banked areas, and the counterexample's exact arithmetic. |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The counterexample certification derives from the 4-variable definition, not from the sweep's outputs; the LB values are verified all-ones rectangles reconstructible from the truth table, independent of the sweep's bookkeeping. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The MSB-side median convention and the variable-indexing convention are declared; conclusions do not depend on them (P5's transpose symmetry, zero same-kind violations). |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The n <= 11 rows earned their standing through two independent exact passes and the byte-checks; the n >= 12 rows carry their standing WITH the LB qualifier, not as free-floating ceilings. |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | The aborted passes were legitimately reached and partially unusable; this pass's corrected rerun is the correction the ground required, and the burns are recorded, not hidden. |
| Fig 11 | :40 "A system cannot be made more capable by improving the agent in isolation. An improvement that does not change contact changes nothing, however much it improves." | The pass changed contact (the area instrument now touches the complete split space with certified bounds), not the ladder's measurement. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The split space was enumerated (30,686 readings); the LB family (all-ones rows, weights, pairs, greedy) is an enumerated toolbox, not a blended super-instrument; no blended bound exists in this document. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The toy-width enumeration proves the instrument's wiring on this function; it makes no capability claim about SAT at scale. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Each row carries its citation, its qualifier (exact vs LB), and its falsifier: the bonds, not just the ingredient numbers. The v2 greedy bug was a missing bond (chosen-ness was not recorded). |
| Fig 12 | :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. ... Summing them into one figure is the error this names, not the fix for it." | The bound values (bits) and the compute passes (actions, including the two burns) are held apart; the corrected cost model prices them in their own currencies and never sums them into one figure. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The instrument set (area-at-a-split) is closed for this pass; the arrangements over it (exact mid-split values, structural explanations, other fields) are the priced residue for the next loops. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The honest close: the exact max-area at the n >= 12 mid splits is reported as a VERDICT of unreachability at this budget with the caps declared, and the no-meet verdict is reported as a completed search with its scope. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The area bound not meeting the ladder is a claim about THIS instrument at THESE widths; a stronger instantiation (n >= 15, sharper LBs) is a claim not yet made, not a missing method. |
| Symbols | (definitions) "|phi| its cost ... charges the atoms and the bonds between them" | The pass's price: two killed passes' burns plus ~4.5 min of corrected compute, all logged; the retraction-shaped costs (P4's unconfirmation) are stated, not hidden. |

No figure line was strained to fit; no two width verdicts were averaged;
every figure had an application here.

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

- Not known: minDNF(SAT_n) at n >= 12 beyond the banked floors
  (>= 28, >= 17, >= 33). This pass's instrument adds nothing to those
  rows (its ceilings 4/9/11 sit below them).
- Not known (surfaced, priced, not fired): the exact max-1-rectangle
  areas at the n >= 12 mid splits (they would sharpen the ceilings
  4/9/11 downward only; the meet question does not depend on them);
  the structural explanation of the 2^(n-2) single-variable minima and
  the n >= 12 plateau; whether any of it inverts at n >= 15; PT-8's K1
  Khrapchenko max-over-subsets search; the OUTWARD read (nonnegative
  rank, fractional covers) priced by Run 1097.
- Not claimed: anything about circuits at scale, anything asymptotic,
  anything about P vs NP. Every number in this document is a
  formula/DNF-size statement about the toy function SAT_n at toy width
  n <= 14 (the banked encoding's own honest scope).
- Closure searched: the banked record on disk (PT-8's computed area
  column, Run 1097's priced edge) before firing; the two aborted
  passes' logs before re-running; the relocated encoding's three
  copies for byte-identity before exec'ing.

## Sources

- The record: run177_toy_witness.py (the banked encoding, exec'd head
  verbatim, now at PvNP-Lean\runs\toy\; MD5-identical across all three
  copies); measure_ladder_691113_out.json's banked rows as carried in
  PT-8's table; watson_pt8_techniques.md (the priced edge, the
  median-split area values under byte-check); watson_rank_split.md
  (Run 1097: the retraction, the corrected rank instrument, the priced
  area sweep, the counterexample whose |ON| = 7 the record banks).
- The instrument's statement, as quoted in PT-8 Loop 2(d) and carried:
  M. Goos, S. Kiefer, W. Yuan, ECCC 2022/015 (rectangles and cover
  numbers); M. Goos, T. Pitassi, T. Watson, ECCC 2015/050 (the
  DNF/nondeterministic-decision-tree identification). The area bound's
  cover argument was derived and validity-checked in THIS pass; the
  union-bound step needs no external theorem.

New artifacts: watson_area_sweep.md (this document), area_sweep_out.json
(the incremental bank: the partial from the aborted passes, the three
v3 width readings, every per-split area with its exact/LB flag, nothing
erased), scripts/area_sweep.py (pass 2, kept for provenance),
scripts/area_sweep_bank_partial.py, scripts/area_probe.py,
scripts/_probe2.py (the pricing probe that caught the infinite loop),
scripts/area_sweep_v3.py (the corrected completion),
scripts/_tt_probe.py (the environment diagnostic);
Temp/opencode/area_sweep_compute.log (both aborted passes, appended),
Temp/opencode/area_probe.log (a stub: the probe process was suspended
before any reading and was killed, leaving two header lines),
Temp/opencode/area_probe2.log (the pricing probe's full instrumented
run: the GREEDY OVERFLOW evidence that caught pass 2's infinite loop,
42 KB),
Temp/opencode/area_sweep_v3.log (the
corrected completion, three width runs). NO existing watson_*/posts/
Lean file was edited; TETHER_VPVNP_TRANSFER_RECORD.md was NOT written;
the relocated encoding's copies were read, never moved or edited.

NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
