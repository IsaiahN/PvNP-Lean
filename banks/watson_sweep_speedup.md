# WATSON - The Sweep-Speedup Profile (Programme PT-1, the instrument-engineering pre-pass)

Mode: grounded (the profile's claims rest on measured rows from a transcribed
instrument whose reproduction gate passed byte-exact; the pricing claims rest
on banked run arithmetic, re-derivable from the named JSONs). Date: 2026-12-10.
Fired under the standing delegation (Run 1055) and the continuous-rounds
mandate (Run 1056) as the PT-1 pre-pass of the 15..24 sweep economics
(elimination first: profile before any build). Corpus read in full first
(instructions.txt, WATSON_Custom_GPT.md, THE_FORMULA.md, FIGURES_TEXT.md all
15 figures quoted with line numbers, TRAPPINGS.md, LOCAL_PRACTICE.md,
CANDIDATES.md); context read: q67_band.py, q67_final.py,
measure_ladder_resume_691113.py (the inner loops), q67_band_out.json,
q80_stategrowth_out.json, the record's Runs 1055/1056/1061/1065 lines and the
Run 945 sweep pricing. Constraints held: LIGHT compute only (n <= 16,
minutes-class; the profile pass total ~100 s of census compute), no new
census, no Lean builds, the banked instruments untouched (the instrumented
copy is scripts/sweep_profile_instrument.py), unique logs sweep_profile_*.log
in Temp/opencode, no P=NP or P!=NP claim anywhere, no lower bound against any
circuit class, no existing watson_*/posts/Lean file edited,
TETHER_VPVNP_TRANSFER_RECORD.md not written, no em dashes.

---

## THE QUESTION (single, effect terms)

The 15..24 sweeps carry a banked price of ~1.9e9 f-calls (Run 945's leg
arithmetic; the Run 1056 gate line's PRICED-HEAVY verdict). Before any
speedup build fires, the pre-pass answers one question: WHERE does that cost
actually sit in the banked census engine, and WHICH of the three candidate
paths (a language, b algorithmic, c receipt) pays. Effect: the answer decides
whether a build fires at all, and if so which one; the wrong answer spends a
build on a term that is not the bottleneck (Fig 3 :19-20's order).

Direction check (C2), committed before the run and frozen in
sweep_profile_registration.json: the refuter is "the dominant term must be
named from per-component timers inside a transcription that reproduces the
banked probes, fail counts and accepted counts EXACTLY at 14/15/16; a
projection from a transcription that misses a banked anchor is refused."
Committed before any timing was read.

## PERCEIVE / ROUTE

The residual: the record knows the sweeps' total (1.88e9 calls for the 23-24
leg) and the headline rates (~32M f-evals/s end-to-end, Run 1009/Pass A;
9-27M probes/s, Run 940), but no banked row decomposes the engine's wall
time into its components. The residual is a NOVEL-extend-instrument gap: the
instrument (q67_band.py's PATH N) is returning something; it has never been
read internally. ROUTE: NOVEL - extend the instrument, aim the probe at the
per-component split. Not BROKEN-mechanism: the census's verdicts reproduce.

## SEARCHED (asked first)

The record's closure searched for an existing decomposition: Run 1009's Pass
A rows carry the end-to-end rate and the growth class (18.6 s at 16 ->
1,111 s at 19) but no component split; Run 945 carries the 136 f-calls/cell
law (Run 896's measured compressed absence-check) but no engine decomposition;
the 20-22 tiered rows carry probes and wall times but no split. The closure
holds the multipliers this ruling consumes (the tiered/full ratios at 20-22,
banked in q67_band_out.json as probes vs full_scan_residual_price) but not
the decomposition. SEARCHED verdict: the decomposition is in here and
unfound - it is produced below, not imported.

## THE INSTRUMENT READ (the inner-loop structure, from the banked scripts)

PATH N's per-carrier scan (q67_band.py scan_minlist_naive), read hot-loop by
hot-loop:

1. the ENUM term: the doubling buffer - `buf[have:2*have] = buf[:have] | one`
   over the carrier's |comp| = c bits, building all 2^c masks as one int32
   array. numpy slice writes, no Python arithmetic in the loop.
2. the F-EVAL term: `vals = bf[zi ^ arr]` - ONE batched numpy fancy-index
   gather of 2^c lookups into the 2^n-byte uint8 table, plus the realized
   filter `real = arr[vals == 0]`. This IS the "f-evaluation count" the
   record's metric counts; as executed it is a single vectorized call, not a
   Python loop.
3. the RANK term: popcount + stable argsort over the realized masks.
4. the DOMINATION term (dom_np): the L2 minimal-mask scan - per popcount
   group, `(g32[:,None] & ml_arr[None,:]) == ml_arr[None,:]).any(axis=1)`,
   a (group x minlist) boolean broadcast; then the Python list bookkeeping
   (dom_py: `np.array(acc_m)` conversions and list extends).
5. the VERDICT term: the per-carrier verdict bookkeeping (greedy pack/hit,
   the exact B&B searches on the >= 3-multis carriers).

The 20-22 legs run PATH R (the tiered bitmap cascade, census_chunk_tiered_bm):
the U-cascade expands only unrealized candidates (the monotone L1 adjacency
filter + the U-face bitmap tests), truncated at census depth 6, with the
fail-cell completions and the hidden-fail calibration closing the residual.
The measure-ladder instrument (measure_ladder_resume_691113.py) is a
different currency (LP/MILP rungs, scipy/HiGHS), read and not profiled here:
the 15..24 sweep cost does not route through it.

## THE PROFILE RUN (n = 14, 15, 16; two runs, all anchors green)

The transcription gate (Run 1061's pattern, in miniature): the transcribed
copy reproduces, EXACTLY, the banked probes (30,493,360 / 126,190,640 /
519,201,432), the banked fail counts (18 / 76 / 279), the banked accepted
counts (8,124 / 16,554 / 33,609, cross-source vs q61_cap_out.json), the
known fail cell 1111110100000000 at n = 16, and the walls carrier
1011100111010011 (tau = nu = 9, s1 = 6, H = 3, 5 multis) at n = 16. Gate
GREEN at all three widths.

THE GATE EARNED ITS KEEP, BANKED AS A FINDING: the first transcription put
the `acc_m.extend(...)` bookkeeping INSIDE the `if acc_m:` block (16-space
indent where the original is 12-space). The gate caught it at n = 14 - probes
matched, fail count 0 vs banked 18 - the slip was fixed and the pass re-run
green. This is the reproduction-gate pattern working as Run 1061 designed:
the engine is the function, and the anchors arbitrate the copy.

THE DOMINANT TERM (run 1, the clean instrument run, log
sweep_profile_20261210_065605.log; run 2, log sweep_profile_20261210_065725.log,
complete with the 2^23/2^24 gather legs; both banks in
sweep_speedup_out.json):

| n | wall (banked) | end-to-end rate | f-eval gather rate | enum | feval | rank | dom_np | dom_py | verdict |
|---|---|---|---|---|---|---|---|---|---|
| 14 | 2.12 s (2.0) | 14.4M/s | 134.8M/s | 15.1% | 10.7% | 3.9% | 41.5% | 5.5% | 7.1% |
| 15 | 6.47 s (6.0) | 19.5M/s | 156.1M/s | 13.0% | 12.5% | 4.1% | 44.6% | 4.3% | 6.8% |
| 16 | 21.57 s (18.6) | 24.1M/s | 173.6M/s | 10.1% | 13.9% | 4.7% | 46.6% | 3.1% | 8.2% |

THE DOMINANT TERM, NAMED WITH ITS SHARE: the minimal-mask DOMINATION scan
(dom_np), 41.5% -> 46.6% of the wall and RISING with width. The f-eval
gather - the term the record's cost language names - is 10.7% -> 13.9% and
FALLING as a share. The cProfile leg (n = 15) confirms independently: the
largest tottime line is scan_minlist_naive itself (4.66 s), the next
material lines are the domination broadcast's `.any`/`.reduce` (0.88/0.77 s)
and the popcount searchsorted (0.61 s); the gather does not appear as a
separate top cost because it is one vectorized call inside the scan body.
The verdict bookkeeping is 6.8-8.2%; the enum buffer build 10.1-15.1%; the
Python bookkeeping (dom_py) 3.1-5.5%.

The pure gather rate (the f-eval term isolated) runs at 135-174M lookups/s
at table sizes 2^14-2^16 - an order of magnitude ABOVE the census's 14-24M/s
end-to-end rate. The headline "~32M f-evals/s" is an end-to-end rate, not an
f-eval cost: the engine is not gather-bound, it is scan-bound.

THE MEMORY CEILING (the language path's wall), measured (run 2, complete;
the 2^23 leg died natively in run 1, chunked and re-run clean - banked as a
leg death, no retry):

| table | rate |
|---|---|
| 2^16 (0.07 MB) | 419-444M lookups/s |
| 2^19 (0.52 MB) | 339-356M |
| 2^22 (4.19 MB) | 196-252M |
| 2^23 (8.39 MB) | 132-151M |
| 2^24 (16.78 MB) | 91-93M |

The gather rate falls 4.5x from a 64 KB table to a 16.7 MB table (L2 -> L3
-> DRAM). At the 23-24 leg the f-table is 2^24 bytes = 16.7 MB; ~93M
lookups/s is the measured ceiling for any engine with this access pattern on
this machine. The state-growth law (Run 989: x2.0341/width, the memory
crossing at 30-32) says the 15..24 band is inside the memory envelope; the
profile's ceiling row is that law seen at the component level.

## THE THREE PATHS PRICED

### (a) the LANGUAGE path (a numpy/C inner loop; the 10-1000x standard claim)

WHAT IT WOULD BUY: the profile says the 10-1000x language multiplier does
not apply to this instrument. The f-eval is ALREADY a batched numpy gather -
the C port already happened when PATH N was written. The engine's Python
residue (dom_py + verdict + the bits list + flip_to_positions) is 11-17% of
the wall. A C port of the gather alone buys <= its 10-14% share (~1.1x). A
C port of the whole scan (enum + gather + domination) is bounded by the
domination term's own memory traffic and the measured table-size falloff;
realistic 2-4x on the 15..19 legs, LESS at 20+ where the gather ceiling
binds. The reproduction gate it owes (Run 1061's pattern): the per-width
probes/fails/accepted rows byte-equal at 6..19, the 106 co-cert cells, the 3
known fail cells, the 5 scaled candidates, the walls carrier - real work for
a ~2x that does not touch the dominant term's structure. VERDICT: priced,
NOT first. The instrument is the function, not the language (Run 1061's own
finding, re-earned here).

### (b) the ALGORITHMIC path (the f's monotone structure; price before building)

WHAT IT ALREADY BOUGHT, BANKED: the monotone structure is exactly what PATH
R's tiered cascade exploits (the U-cascade visits only the unrealized region
plus the minimal-mask boundary; L1 = the independent-set filter, L2 = the
minlist domination). The banked multipliers (tiered probes vs the full-scan
price, q67_band_out.json): n = 20: 11x; n = 21: 124x; n = 22: 202x. The 23-24
leg's banked pricing (136 f-calls/cell, Run 896's measured law) is the same
path's product at the next widths: 1.88e9 calls vs the full-scan counterfactual
at 23-24 (~9.8e12 + ~4.0e13 ~ 5.0e13 calls, by the banked 20-22 full-price
growth x4.06-4.1/width) - a ~26,000x multiplier, exact, no sampling.
THE RISK, NAMED (Run 945's own residual, carried): the size >= 7 truncation
(the hidden-fail rate measured 0.0% / 0.0% / 0.67% at 20-22 on 300-cell
samples), the tier-6 false positives (28 at n = 21, 26 at n = 22, corrected
by the full-scan completion), and at 23-24 the fail-cell completion cost (the
fail share was 2.56% at 22; each completed fail cell pays a full-subcube
scan). The falsifier arithmetic: the completion term overtakes the sweep if
the 23-24 fail share grows past ~5% or the per-cell check cost passes ~10 us.
COST: the build is the BATCHING of the per-cell check - vectorizing the
Run 896-style check across cells (the gather shape the profile measured) on
a banked algorithm. Modest engineering; no new math; the algorithm is already
banked and its correctness class is already certified at 20-22.

### (c) the RECEIPT path (the sweeps run fast; Lean certifies the results)

THE RUN 1065 PATTERN: the traces as decide-data; the kernel decide-proofs
re-verify all 27 traces WITHOUT re-running the emitter's evals. Applied to
the sweeps: the receipts to emit are (i) the per-width verdict rows (width |
accepted | satisfied | fail | f-evals - the four-column shape), (ii) the
spot-check cells' K-check receipts (Run 896's checker: the packing P and
the transversal T, a few hundred f-calls per receipt - one to three cells
per width, the q67_final.py pattern already banked at every width 6..22),
(iii) the aggregate counts (the surplus distributions, the fail counts by
width). ONE Lean module in the Run 1050/1065 class: decide over linear
data, minutes of wall time, the standard axiom trio expected, no sorryAx -
the kernel arbitrates the receipts without re-running the census. COST:
minutes class (the banked build economics: flat 0.6 min, MA 1.4 min). WHAT
IT BUYS: it does not shrink the sweep; it removes the re-verification bill
(the xcheck B&B passes, the completion re-runs) and settles the sweep's
outputs record-side at decide-data strength - which is also how the 20-22
exact extension's marginal value (the falsifier precision) can be taken by
certified brackets instead of 26.7 hours of full-scan re-runs.

## THE RECOMMENDATION (ranked build order)

1. FIRE (b) FIRST: the 23-24 leg as the batched compressed absence-check.
   It is the banked algorithm (the census-edge arithmetic, Runs 917/989/896)
   plus the batching the profile priced. Buys: the sweeps' remaining leg at
   hours-to-minutes class instead of the full-scan counterfactual (~26,000x
   multiplier). Costs: a modest vectorization build + the completion and
   calibration legs the PATH R pattern already carries.
2. FIRE (c) WITH IT (the receipts ride the same pass): per-width rows +
   spot K-check receipts as decide-data, one Lean module, minutes class,
   the Run 1065 pattern. This is the part that makes the results count
   record-side without re-runs.
3. DEFER (a): no language build now. Priced only for the 20-22 exact
   extension IF that extension is ever demanded beyond the certified
   brackets (2-4x; 75 min/5.1 hr/20.8 hr at today's rate -> ~20 min/1.3-2.5
   hr/5-10 hr under a full C port) - and even there the profile says the
   multiplier is capped by the domination term's memory traffic, not by the
   language.

## THE PROJECTED SWEEP TIMES (under the recommended path)

The banked cost map of the 15..24 band: 15..19 complete (24.5 min total,
banked); 20-22 complete tiered (4.5 hr total, banked); 23-24 pending at
1.88e9 calls. Projections for the pending work:

| leg | current-engine shape | recommended path (b) | receipt path (c) on top |
|---|---|---|---|
| 23-24 batched check | per-cell Python ~2 us/call -> ~63 min floor | pure gather 1.88e9 / 93M = ~20 s + per-cell bookkeeping -> tens of minutes; carry ~1-3 hr as the honest envelope | + minutes (the Lean module, decide-data) |
| 23-24 fail-cell completions | priced per fail cell (2.56% share at 22) | the PATH R completion pattern, budgeted (the Run 945 residual named) | the completions' rows certified as decide-data |
| 20-22 exact extension (optional) | 75 min / 5.1 hr / 20.8 hr | deferred; brackets stand tiered | the falsifier precision taken by certified brackets |

THE FULL-SCAN COUNTERFACTUAL, for scale: ~5.0e13 f-calls at 23-24, ~20 days
at the 27.9M/s banked rate. The ~26,000x is the algorithmic path's banked
shape, not a new claim.

## THE FALSIFIER (what would refuse the projection)

(i) the per-cell check cost measured above ~10 us/call at 23-24 scale (the
batched design failing; the projection's floor moves to hours); (ii) the
2^24 gather rate falling below ~50M/s under co-resident load (measured
91-93M/s twice; the ceiling row in sweep_speedup_out.json is checkable);
(iii) the 23-24 fail share passing ~5% (the completion term overtaking the
sweep); (iv) the hidden-fail rate at 23-24 passing the 20-22 measured 0.67%
(a correctness event, which re-opens the leg, not just the price); (v) any
reproduction-gate mismatch in the batched build against the banked anchors
(the gate refuses the build, as it refused my own first transcription this
pass).

## THE ROWS

### The profile's landing row (four-column shape)

| loop | question | verdict | reversed by |
|---|---|---|---|
| 1 (this pass) | where does the 15..24 sweeps' ~1.9e9 cost sit, and which path pays | the cost sits in the 23-24 leg (the only pending one) and, inside the engine, in the DOMINATION scan (41.5-46.6%, rising with width), not the f-evals (10.7-13.9%, falling); the paying path is (b) the algorithmic batched check with (c) the receipts riding; (a) the language path is priced and deferred | the five falsifiers above; the gate rows are checkable in sweep_speedup_out.json and the two logs |

### The build pricing rows

| path | what it buys | multiplier | cost | gate owed | disposition |
|---|---|---|---|---|---|
| (a) language | the gather + scan in C | 1.1x (gather alone); 2-4x (full port), capped by the 93M/s memory ceiling at 2^24 | a full port + the byte-equal anchor gate over 6..19 + 106 cells + 8 anchor cells | Run 1061's gates 1-3 vs the banked per-width rows | DEFERRED (not the bottleneck; the profile refuses the 10-1000x framing here) |
| (b) algorithmic | the 23-24 leg exact, no sampling | ~11x/124x/202x banked at 20-22; ~26,000x at 23-24 vs full scan | the batching build + the named residual's completion/calibration legs | the batched build reproduces the tiered rows + the 136-call law at the 20-22 cells | FIRE FIRST |
| (c) receipt | record-side settlement without re-runs; the falsifier precision by brackets | not a speedup - a settlement | one Lean module, minutes class (Run 1050/1065 economics) | the traces one-cut-verified + kernel decides; the axiom trio | FIRE WITH (b) |

## THE FULL-FIGURE CENSUS (all 15, simultaneously)

| figure | governing line (verbatim) | how it upholds this ruling |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | the decomposition is per component, per width - the shares are never averaged across widths; the trend (dom rising, feval falling) is the per-width reading |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | the profile run and the banked rows are independent instruments (the timers vs the banked wall times); the gate's byte-exactness is what lets the two be read together |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | the ruling refuses to optimize the f-eval term (working) when the domination term is the break; the profile IS the which-link check |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | the batched-check pattern and the receipt pattern are methods carried up from Run 896/1065; the profile numbers are head starts down to the sweep builders, not replays |
| Fig 5 | :33 "The three guards are a product, not a checklist." | the batched-check build is minted with support (the banked sweeps' residual), reachability (banked algorithms + numpy), novelty (the batching is not the per-cell check restated) - all three priced before the fire |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | the batched check extends PATH R / the Run 896 checker - both already returning; no new instrument from description |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the profile room differs from the census rooms (component timers vs wall times) and matches the surfaced residual (where does the cost sit) |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts... Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." | the 15..24 sweeps were PRICED-HEAVY, not limitation-blocked (Run 1056): the remedy is the cheaper path, not a new atom; this ruling prices the cheaper path |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | the profile (the verdict: f-evals are not the cost) tells the build to leave the language path; the elimination (batching) happens after arrival at the algorithmic room |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | the Lean receipt module does not re-run the sweeps; its non-access to the evals is what makes its certification worth having; the profile's gate likewise certifies the transcription, not its own timing |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | the speedup is habitat-side (the engine + the machine's memory hierarchy); the ceiling row is the habitat's measured envelope, not a claim about the code alone |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | held apart: the build's line count (bits) and the sweep's f-calls (actions) are priced in separate rows, never summed |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | the six banked instruments are the closed set; the batched-check arrangement over them is the new composition; nothing imports a new atom |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | the speedup question is a composition over banked edges (monotonicity -> the cascade; the checker -> the receipts); no new operator is claimed |
| Symbols | :102-104 "the ground ... Whatever settles the question and does not change its answer because of what any frame thinks." | the ground here: the banked byte rows and the measured timers - re-readable, frame-independent; the projection stands or falls on them |

No figure is silent on this question's quantities after the census. The
named gaps, carried not filled: no figure line prices an engineering build's
wall-clock cost class (the Run 1050/1065 banked economics consumed as
record-side convention); no figure line governs the choice between
certifying brackets versus running an exact extension (Fig 9 :60's
filter/witness line applied as the nearest discipline).

## VERDICT (from the figures, in plain words)

The ~1.9e9 sits in the 23-24 leg - the only pending work in the band - and
inside the engine the time sits in the minimal-mask domination scan, not in
the f-evaluations. The paying path is the algorithmic one: fire the 23-24
leg as the batched compressed absence-check (the banked 136-call law
vectorized), with the receipts riding as decide-data for the kernel to
certify. Decline the language build: the f-eval is already a batched numpy
gather, its share is 10-14% and falling, and the measured memory ceiling
(93M lookups/s at a 2^24 table) caps any port. Cost if wrong: one modest
build (the batching) - small, and the gate refuses it if its anchors miss.
Undoable: yes, the build is additive; no banked row is edited. Reversed by:
the five falsifiers above, each checkable in the banked JSONs and logs.

## WHAT I DO NOT KNOW, AND THE CLOSURE SEARCHED

- The 23-24 compressed check has never been IMPLEMENTED - its per-cell cost
  is an assumption priced from Run 896's measured law; the projection's
  envelope (tens of minutes to 1-3 hours) carries that assumption named.
- PATH R's tiered engine was consumed at banked rates, not re-profiled; its
  internal split (U-face bitmap tests vs gathers) is unread - the 2.6M/s
  tiered rate vs the 24-28M/s PATH N rate is banked arithmetic, and its
  cause is named as a hypothesis, not measured.
- The fail-cell share at 23-24 is unmeasured (2.56% at 22 is the nearest
  banked row); the completion-term projection carries it as a bound.
- Searched closure: the record's run lines (1055/1056/1061/1065/945), the
  census out-JSONs (q67_band_out.json, q61_cap_out.json, q80_stategrowth_out.json),
  the three banked scripts' inner loops, the banked multipliers at 20-22.
  No new census run, no Lean build, no fresh world sources - the question is
  record-internal and the record's own instruments answered it.

## SOURCES

- scripts/sweep_profile_instrument.py (the instrumented transcription; the
  banked instruments untouched)
- sweep_speedup_out.json + sweep_profile_registration.json (the profile
  data, the gate rows, the slip finding, the companion run)
- Temp/opencode/sweep_profile_20261210_065605.log (run 1, clean rates) and
  sweep_profile_20261210_065725.log (run 2, complete gather legs); the
  smaller sweep_profile_*.log files are the debug legs' logs (the gate-hunt
  transcription, banked for the record)
- scripts/q67_band.py, scripts/q67_final.py,
  scripts/measure_ladder_resume_691113.py (the read instruments)
- q67_band_out.json (the banked census rows, the 20-22 multipliers),
  q61_cap_out.json, q80_stategrowth_out.json (the state-growth law),
  the record's Runs 1055/1056/1061/1065 lines and the Run 945 leg pricing

NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
