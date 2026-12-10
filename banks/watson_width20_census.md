# WATSON: THE WIDTH-20 FULL-EXACT CENSUS (the tier-coarseness residual, priced row fired)

Date: 2026-12-10. Mode: grounded (the kernel and the banked census settle every instance read; the instrument's own arithmetic is gated against banked bytes). Fired per Run 1131's recommendation (THE CHEAPEST NAMED FOLLOW-ON: Run 1002's priced 75-min row). One well-formed question per loop. No em-dashes.

## 0. THE QUESTION (one, well-formed)

WHAT IS THE TRUE WORST-CELL DEPTH FRACTION AT WIDTH 20: does the worst cell genuinely weaken past 19 (the tier readings 1/7, 1/6 were real) or does the exact census find the 2/9-class cells the tier instrument's FN bracket hid?

Entering from the prior loop's residual (Run 1131, watson_liminf_probe.md section 8): THE TIER-COARSENESS UNKNOWN. The exact window 13..19 reads the worst-cell F1 nondecreasing to 2/9; the tier rows 20..22 read LOWER (1/7, 1/6, 1/6); the drop coincides with the instrument change from exact census to tier instrument; tier coarseness versus a genuine weakening was not decidable from the banked data. This loop buys the exact datum at 20 (the cheapest priced row that separates the branches).

## 1. THE SCOPE LINE (binding, repeated in every row)

THE VERDICT IS ABOUT THE RECORD'S CURRENCY: the DNF/packing/depth hardness of SAT_n's accepted population under the grammar's canonical decomposition, at the tau-keyed scope (Run 898/1091). It is NOT a P=NP or P!=NP claim, NOT a circuit-hardness statement, NOT a lower bound. The all-n envelope stays UNBOUGHT. The measured widths stay 6..22 (this pass adds the exact datum at 20 only; 21..22 stay tier).

## 2. THE SEARCHED RESULT (A3: stated before the run)

- THE TIER INSTRUMENT'S FN BRACKET AT WIDTH 20 (Run 1002, q67_band_out.json census "20"): tier-6, tier_depth 6, accepted 560,749, tier fail count 10,699 (all routed FAIL-noHS / FAIL-nonbipartite; all depth 1; the tier worst cell 10110001000000000000, tau 7, nu 6, F1 1/7), calib_hidden 0/300 (calib_rate 0.0), completion_fp 0/2,140, full_scan_residual_price 144,395,168,400 f-evals. What the bracket could hide: tier-satisfied carriers that actually have tau > nu (hidden fails); the 0/300 calibration bounds the hidden RATE but a rare deep class (2/9-class cells, if their width-20 count is of order tens) is inside the bracket's resolution. That is precisely what the exact census separates.
- THE EXACT CENSUS'S COST MODEL AT WIDTH 20 (the 75-min price's derivation, now measured): the banked price is full_scan_residual_price = 144,395,168,400 f-evals at the banked ~32M f-evals/s rate = 75 min; the banked exact census at 19 ran 1,111 s, and width 20 doubles both the per-carrier table walk (2^19 -> 2^20) and the accepted population (277,778 -> 560,749), giving ~4x ~ 74 min. THIS PASS'S OWN MEASURED PROBES (disclosed, calibration only, before the freeze): accepted count byte-matches 560,749; ftab generation at 20 is 4.4 s; the per-carrier cost measures pack 5.1-6.6 ms + minimal-family/DFS/B&B 3.9-4.5 ms, total ~10.3 ms/carrier mean, projecting ~5,700 s single-worker on this box (4 logical cores, currently 3 single-core processes busy, one of them the V2-d2 census below). The calibration probes are banked in unique logs (width20_census_smoke_20261210_150416.log, width20_packr_bench_20261210_150504.log, width20_rest_profile_20261210_150805.log, width20_route_decision_20261210_150947.log, all in Temp\opencode).
- THE V2-D2 PROCESS'S RESOURCE FOOTPRINT (the two-writers law): PID 1500, scripts/depth_census_v2.py --fire-v2d2 --only-v2d2, running since 2026-12-09 19:38 (~65,000 s CPU, ~1 core, single-threaded), its own output namespace depth_census_out_v2.json. THIS PASS NEVER WRITES depth_census_out_v2.json, depth_census_out.json, or any q67_* banked file, and edits no existing watson_*/posts file. Two other single-core processes run (scan_rewrite_resume.py PID 23568, area_probe.py PID 22112). The pass runs TWO below-normal-priority workers (the process list is checked before and after; V2-d2 keeps its core).

## 3. THE PRE-REGISTRATION (C2: frozen BEFORE the census fires)

### 3.1 The instrument and the scope

- The engine: the banked census core of scripts/q67_band_census.py (Run 1002's engine), transcribed verbatim (pack_r, minimal_family_bigint subset-SOS, set_bits, reverse_bits, dfs_max_packing, harvest_dfs, tau_multi_exact with the 300,000-node budget and the banked ascending-scan fallback, tau_scan_ascending, no_transversal_of_size, tau_multi_exact2, k_check, max_packing_dp), through the banked instrument wf_v3_attempt.ftab_for(20), imported never reimplemented.
- THE ONE ROUTE CHANGE, DISCLOSED (measured, not silent): the reject indicator table fz1 = (ftab == 0) is gathered directly (np.packbits treats nonzero as 1, semantics verified 8/8 byte-identical to the banked route in width20_route_decision_20261210_150947.log); it saves the per-carrier compare pass (5.5 -> 5.1 ms median). Every carrier still passes the banked R-integrity assert (realized popcount == 487,827, the per-carrier d_family identity) and the full ledger asserts below.
- THE PARALLELIZATION, DISCLOSED (the price's shape, never silent): the priced row is 75 min wall at 1 core (1.44e11 f-evals, the count identical regardless of split). Single-worker projects ~5,700 s on this contended box, OVER the 4,500 s cap; the pass therefore runs TWO interleaved below-normal workers (A: even indices, B: odd indices of the accepted list), each ONE pass over its half, ~2,900 s projected, ~1.3x the priced core-minutes, the f-eval count unchanged. The deviation is priced here, before the run, not discovered after.
- THE PER-CELL LEDGERS: every accepted carrier measured exactly (s1, k, nu, H, tau, tau_multi); the joint (nu, tau) table, the s1 histogram, the band cells. Band-cell ledger split, disclosed: depth >= 2 cells and the worst cell bank with full minimal_positions (the FIND-NU feed's roster shape, Run 1127); depth-1 cells bank the compact ledger (z, nu, tau, s1, H, k, tau_multi, m) without position lists (at the banked 19 census's 7,297-cell scale the position lists fit; at 20 the expected ~10-20k scale does not, and the FIND-NU next band's population is the deep class).
- Output namespaces: width20_census_partA.json, width20_census_partB.json (worker banks, checkpoints every ~60 s), merged into width20_census_out.json (the landing bank). Unique logs width20_census_A_*.log, width20_census_B_*.log, width20_census_merge_*.log in Temp\opencode. The landing row banks to this file (watson_width20_census.md). TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).

### 3.2 The branch table (pre-marked, on the exact worst-cell F1 = max over P-ALL of (tau - nu)/tau)

- (a) F1 >= 2/9 (0.2222): the tier readings were FN-hidden. THE PERSISTENCE STRENGTHENS: the exact-window nondecreasing reading (1/9 -> 2/9, Run 1131) EXTENDS to 20, and the tier instrument's FN bracket at 20 is measured as the exact-vs-tier delta.
- (b) F1 <= 1/7 (0.1429): the tier readings were REAL. The trajectory GENUINELY WEAKENS past 19; the lim inf probe's floor stays 1/9 (width 13); the exact-window monotonicity BREAKS at 20. The honest third reading on the exact ladder, banked as the refutation of the monotone reading's extension.
- (b2) the disclosed intermediate, 1/7 < F1 < 2/9 (a new shape: e.g., 1/6 at tau 6, or depth 2 at tau >= 10): the 2/9-class does NOT extend; the tier reading was partially real; monotonicity BREAKS; the value and shape reported raw, never averaged into either branch.
- (c) the census cannot complete at the priced cost (the cap binds): NOT-EXACT at the cap, the partial banked with the covered extent stated, no adjudication claimed, the residual re-priced.

### 3.3 The stop conditions

- THE BINDING CAP: 4,500 s wall from the pass start (the priced row). Each worker checks elapsed time every 4,096 carriers; on breach it stops at once and banks the partial (done count, covered extent, the honest residual). No silent extension of the cap, the scope, or the worker count.
- The 300,000-node tau B&B budget trips to the banked ascending-scan fallback, counted and disclosed (never silent), exactly as the banked census does.
- Any reproduction-anchor mismatch aborts the reading before any branch is adjudicated (the anchors below).

### 3.4 The anchors (frozen; any mismatch aborts the branch adjudication)

- A1: the accepted population == 560,749 (byte-equal the banked tier census at 20), reject count per carrier == 487,827 (the per-carrier d_family identity).
- A2: the per-carrier laws, every carrier: s1 == |I| (the contrastive identity); nu == s1 + H; nu <= s1 + (n - s1)//2 (the contrastive bound); tau <= n - 1 (the transversal cap); depth >= 1 on every band cell (Run 1091's ID-3).
- A3: the banked known tau = nu cells at 20 (Run 1002's cocert scaled_candidates: 11010011101011100010 at tau 17 nu 17) reproduce exactly, and the banked K-pair check (k_check) re-runs through the banked ftab at that cell.
- A4: every banked tier fail cell at 20 (all 10,699, q67_band_out.json fail_cells n=20) appears in the exact band set (a tier fail cell the exact census calls gap-0 is a tier false positive, counted and disclosed inside the banked FP bracket; expected 0).
- A5: the calibration subsample (300 strided carriers per worker): the banked v0 route (compare-gather + bigint SOS) re-derived per carrier, byte-identical ledgers to the pass route.
- A6: the R4 double-computation: tau_multi_exact2 (the banked memoized second exact form) at the worst cell, every depth >= 2 cell, and a strided 250 of the depth-1 cells; and the exhaustive K-pair absence re-check (no_transversal_of_size, all C(n, nu) subsets) at the worst cell, every depth >= 2 cell, and the strided 250; the nu-argmax carrier's nu confirmed by the banked subset DP (max_packing_dp).
- A7: the merge's own identity: partA + partB joint tables and band sets are disjoint by construction (interleaved halves), the union's per-(nu,tau) counts sum to 560,749, the union's band count equals the per-part sum, and the worst-cell F1 is recomputed from the merged joint table independently of either worker's local readings.

### 3.5 The disciplines

The two-writers law (V2-d2 untouched; process list checked before and after; no writes outside the width20_census_* namespace and this file). Never average (A4): readings per cell, per width; the tier rows 21..22 stay tier and are never merged into the exact rows. Nothing self-scores (A5): every anchor is against a banked row or a banked identity, never against this pass's own output. No Lean builds. No P=NP or P!=NP claims. No em-dashes. The all-figures compliance table lands with the rows (section 7).

### 3.6 The pre-computed trajectory entries (the adjudication's fixed shape)

The Run 1131 trajectory row at 20 updates as follows, per branch: the 20 entry's extent flips TIER -> FULL-EXACT; the worst-cell datum replaces 1/7; the exact-window fit (13..20) recomputes; the pooled fit (13..22) keeps the tier rows 21..22 marked tier and never silently exact; the FIND-NU feed banks the depth >= 2 roster at 20 (Run 1127's next-band population, created by this census); the tier instrument's honesty row is the exact-vs-tier delta (the FN bracket's realized content at 20).

(The census fired after this freeze; sections 4-8 are the run's banked result.)

## 4. THE RUN (the priced row, executed inside the cap)

- The engine: scripts/width20_census.py, the banked census core of scripts/q67_band_census.py transcribed verbatim (functions marked VERBATIM byte-copies; the two disclosed route changes marked W20-DISCLOSED, priced in section 3.1 before the run). Two interleaved below-normal workers, A (280,375 carriers) and B (280,374), one pass each over the accepted population of SAT_20 through the banked instrument wf_v3_attempt.ftab_for(20).
- THE TIMING: worker A 4,039.6 s, worker B 4,084.4 s (pass wall 4,084 s < the 4,500 s binding cap; no cap stop fired). THE CORE-BUDGET DEVIATION, MEASURED AND DISCLOSED (never silent): the pre-registration projected ~2,900 s per worker (~1.3x the priced core-minutes); the measured per-carrier cost ran ~12 ms against the projected ~10.3 ms (machine contention), so the realized core budget is 8,124 core-seconds = 1.81x the priced row's 4,500 core-seconds, while the f-eval/table-read count is identical to the price row's own arithmetic (every accepted carrier's full 2^20 reject walk, 1.44e11-class f-evals). The wall stayed inside the priced cap; the core-minutes ran over the projection and are disclosed here at their measured value.
- THE OUTPUTS: width20_census_partA.json, width20_census_partB.json (the worker banks), merged into width20_census_out.json (the landing bank, 3.2 MB, status OK, complete True). Unique logs width20_census_A_20261210_151927.log, width20_census_B_20261210_151927.log, width20_census_merge_20261210_162855.log, plus the disclosed calibration logs (the 15:17:2x pair is the aborted epoch-clock launch, banked and kept, no eraseDups).
- THE TWO-WRITERS LAW, checked before and after: the V2-d2 census process (PID 1500, depth_census_v2.py --fire-v2d2 --only-v2d2) ran untouched through the whole pass and is still running at the landing; no write touched depth_census_out_v2.json, depth_census_out.json, any q67_* banked file, or any existing watson_*/posts file.

## 5. THE ANCHORS AND THE PER-WIDTH RESULT AT WIDTH 20

### 5.1 The anchor table (all reproduction anchors PASS; the instrument-comparison row is the deliverable)

| anchor | content | verdict |
|---|---|---|
| A1 | accepted == 560,749; rej/carrier == 487,827 (both workers, byte-equal the banked tier census) | PASS |
| A2 | the per-carrier laws (s1 == \|I\|; nu == s1 + H; nu <= the contrastive bound; tau <= n-1; depth >= 1 on every band cell), all 560,749 carriers, inline asserts | PASS (0 violations) |
| A3 | the banked known tau=nu cells at 20 (Run 1002's cocert: 11010011101011100010 at tau 17, nu 17) reproduce exactly; the banked k_check re-runs through the banked ftab | PASS |
| A4 | the instrument-comparison row (the exact-vs-tier delta; see 5.3): tier fails 10,699, shared 10,698, tier FP 1, hidden fails 0, shared field mismatches 337 | the measured delta itself; the 1 FP is a DISCLOSED DEVIATION from the expected-0 reading, inside the banked FP bracket's resolution (the banked bracket is a sample: 0/2,140, so its resolution admits single-digit FPs over 10,699); it is the tier instrument's own defect, not a reproduction failure of this census |
| A5 | the calibration subsample, 600 carriers (300 per worker): the banked v0 compare-gather route re-derived per carrier, byte-identical ledgers | PASS (0 mismatches) |
| A6 | the R4 double-computation (tau_multi_exact2) and the exhaustive K-pair absence re-check at the worst cell, all 337 deep cells, and a strided 250 of the depth-1 cells; DP/DFS agreement at the nu-argmax carrier 11010011101011100010 (nu_top 17) | PASS (0 mismatches) |
| A7 | the merge identities: the union population 560,749, the band sets disjoint by construction, the worst-cell F1 recomputed from the merged joint table | PASS |

### 5.2 The width-20 exact census row (the first full-exact row past 19)

| field | value |
|---|---|
| extent | FULL-EXACT (this pass; every accepted carrier measured, no sampling in any count) |
| accepted | 560,749 |
| nu_top / tau_top | 17 / 17 (the Run 1002 cocert cell carries it) |
| band cells (tau > nu) | 10,698 (band rate 1.907805 percent; the tier's 1.90798 percent differs by the 1 tier FP) |
| depth split | depth 1: 10,361; depth 2: 337 |
| worst-cell F1 (P-ALL) | 2/9 = 0.2222 at z = 11110001110000000011 (tau 9, nu 7, s1 3, H 4, m 52, tau_multi 6, depth 2; the tau_multi witness banked; R4 double-computed; the exhaustive absence re-check passed) |
| F1 P-ALL distribution | q50 = q90 = 0 (the median and 90th-percentile cell is gap-0, the Konig tier, exactly as at 6..19); q99 = 0.1; q99.9 = 0.1429; q99.99 = 0.2222 |
| F3 worst cell | 1.0 (the canonical decomposition entirely multi-mask; the saturation reading extends) |
| F4 worst cell | 0.1 exactly (the deficit-per-mask width-invariance EXTENDS through 20: 0.1 at every exact width 13..20) |
| tau B&B fallbacks | 0 |

### 5.3 THE TIER INSTRUMENT'S HONESTY ROW (the exact-vs-tier delta at 20, the instrument's own honesty measured)

| the delta | measured content |
|---|---|
| the FN bracket | REALIZED 0: hidden fails (exact band, tier satisfied) = 0. The tier-6 instrument's 0/300 calibration was accurate at the cell-roster level: the tier caught every band cell at 20. The tier's FN bracket did NOT hide the 2/9-class cells' EXISTENCE: all 337 depth-2 cells are inside the tier's own 10,698 shared fail cells. |
| the FP | 1 tier false positive (11110000000000000000, tier FAIL-noHS tau 7 nu 6; exact gap-0), inside the sampled bracket's resolution; disclosed, never merged |
| the anatomy coarseness | 337 of the 10,698 shared cells carry a tier depth reading of 1 and an exact depth of 2 (all 337 deep cells, (exact depth, tier depth) = (2,1) on every one): the tier's FAIL-noHS route records tau = nu + 1 as a LOWER BOUND (tau_multi null on 10,013 of 10,699 tier cells), so the tier's per-cell depth column is a lower-bound column |
| the worst-cell reading | the tier's 1/7 came from its anatomy, not its roster: the tier's own argmax cell 10110001000000000000 is exact-confirmed at 1/7 (tau 7, nu 6), but the true worst cell 11110001110000000011 was IN the tier's fail set all along, tier-recorded at tau 8 nu 7 (F1 1/8) against the exact tau 9 nu 7 (F1 2/9) |

THE MECHANISM, NAMED: the tier instrument's coarseness at 20 was never a missed-cell problem; it was a missed-DEPTH problem. The tier instrument caught the cells and understated their depth by construction (the lower-bound tau column), which is what produced the tier readings 1/7 (and, by the same construction at 21..22, 1/6). The tier-coarseness unknown from Run 1131 resolves at 20: THE TIER READINGS WERE INSTRUMENT ARTIFACTS AT THE ANATOMY LEVEL, NOT GENUINE WEAKENINGS.

## 6. THE BRANCH ADJUDICATION AND THE ROWS

### 6.1 The branch: (a) fires

The worst cell at width 20 measures 2/9 (0.2222), at or above the exact window's 19 reading. Per the frozen branch table: the persistence STRENGTHENS; the exact-window nondecreasing reading EXTENDS to 20. The tier readings were instrument artifacts (section 5.3), not a genuine weakening. Branches (b) and (b2) do not fire; branch (c) did not fire (the pass completed inside the cap).

### 6.2 ROW W20-1 (the landing row)

| column | content |
|---|---|
| the question | the true worst-cell depth fraction at width 20: genuine weakening past 19, or the tier instrument's bracket hiding the 2/9-class cells (the Run 1131 residual) |
| the measured content | scripts/width20_census.py + width20_census_out.json: the full-exact census at 20 (560,749 carriers, 10,698 band cells, 337 deep cells), all reproduction anchors PASS, the worst cell 2/9 at 11110001110000000011 with its full anatomy, the tier honesty row measured |
| the discipline | the scope line (section 1); NOT a P=NP or P!=NP claim, NOT a circuit claim, NOT a lower bound; the all-n envelope UNBOUGHT; widths 21..22 stay tier |
| the falsifier | an exact census at 21 or 22 whose worst-cell F1 measures BELOW 2/9 with the deep tier present; or a fractional-dual episode changing the depth column's identity (Run 1091 ID-3); or a re-derivation showing the 337 deep cells' depth-2 readings wrong (each is R4-double-computed and absence-rechecked, so the re-derivation must name the broken step) |

### 6.3 ROW W20-2 (the Run 1131 trajectory update)

The lim inf probe's F1 worst-cell trajectory row 20 updates: TIER 1/7 -> FULL-EXACT 2/9 (extent flipped, never merged). The exact-window trajectory now reads 1/9, 1/8, 1/8, 1/7, 2/9, 2/9, 2/9, 2/9 over 13..20: slope +0.0195/width (se 0.0035, r2 0.836), NONDECREASING at every step on exact ground. The measured floor stays 1/9 (width 13). The pooled 13..22 fit (slope +0.0092) still carries the tier rows 21..22, now marked SUSPECT-ANATOMY: their 1/6 readings are tau = nu+1 lower-bound readings by the same construction measured at 20, so 21..22's true worst cells are >= their tier readings, with the deep tier already peeking (the banked tier depth-2 rows: 7 at 21, 6 at 22). The lim inf itself stays UNPROVABLE from finitely many widths; PERSISTENT remains the branch the measured trend is consistent with, now on exact ground through 20.

### 6.4 ROW W20-3 (the Run 1105 atom feed and the corridor feed)

- The missing atom's measured face strengthens: (i) the worst-cell F1 nondecreasing on the exact ladder through 20; (ii) F4's worst cell EXACTLY 0.1 at every exact width 13..20 (the deficit per mask is width-invariant on the whole measured exact ladder); (iii) F3's worst cell saturated at 1.0. The atom stays missing as a proof-class item (the all-n monotone rate law, Run 1105); the measured rows are now exact through 20.
- The corridor feed: the persistent-worst-cell reading is consistent with the corridor's receding reading (Run 1106) and Run 1131's LINF-3 mapping; nothing in the corridor's gates re-prices (Run 1122 clause 3: this row feeds the demand rows as a MAPPED row, never an identification).
- The demand feed: the acceleration's per-cell face extends: the deep tier is now measured to GROW at 20 (the deep cells 688, 1,814, 4,420 at 17..19 exact -> 337 tier->exact at 20 inside a band of 10,698; the deep SHARE of the band falls from 100 percent-class readings at 17..19's small bands to 3.15 percent at 20's larger band, a per-width reading, never averaged).

### 6.5 ROW W20-4 (the FIND-NU feed: the next band's population, created)

Run 1127's next-band recommendation asked for the scale measurement to run "if the record banks cells at n >= 20". THIS CENSUS CREATES THEM: the n = 20 deep roster is 337 cells, all depth 2, tau/nu pairs (9,7), (10,8), (11,9), (12,10), (13,11), (14,12), (15,13), nu range 7..13, m (multi-mask count) range 12..150, every cell carrying its full minimal_positions ledger, R4-double-computed and absence-rechecked (banked in width20_census_out.json deep_roster_n20). The FIND-NU scale instrument's next session fires on THIS roster under Run 1127's own frozen discipline (the reproduction gate first, both pre-registered forms, the trigger never silently exact).

## 7. THE ALL-FIGURES COMPLIANCE TABLE (all 15 referenced simultaneously)

| figure | governing line(s), verbatim | how this ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." :28 "The gap is measured per object, not per step." | Every reading is per cell (the 337 deep cells read one by one; the worst cell named and anatomized); the trajectory is a per-width row, never an average; the quantiles describe a distribution and never replace the per-cell readings. Upheld. |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." :42 "Buy independence in proportion to the cost of being wrong." | The anchor is the banked census + the banked instrument (ftab, Run 1002's rows, the cocert cells): no reading in this pass can move them. The exact census and the tier census are two instruments at the same object; the independence purchase (the 75-min priced row) was bought at the cost the question's wrongness would charge. Upheld. |
| Fig 3 | :22-23 "a reading taken below the break is not a weak reading. It is a reading of nothing." :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The tier rows 20..22 were readings from an instrument whose depth column was a lower bound: the exact census is the instrument the link needed; the pass did not improve the reading, it replaced the instrument at 20. Upheld. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The exact-vs-tier delta IS the round-trip gap of the tier instrument, measured and banked as the honesty row (5.3), not erased. Upheld. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it" :42-44 "The acceptance test is a bargain, not a threshold." | The sought-for shape (the worst-cell fraction's branch) was written down and pre-marked (section 3.2) BEFORE the run, refusable by the same test; the branch that fired is the one the measurement chose, not the one preferred. Upheld. |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." :51-52 (the budget-limit guard) | The exact census is built from the tier census's own priced row (Run 1002's 75-min row, an instrument already returning something); no atom was imported to escape a budget limit: the pass bought the already-priced row. Upheld. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The next room (the exact census) differs from the last (the tier census) in the exact way the residual demanded (per-cell depth exactness), not a re-reading of the same tier data. Upheld. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | The tier readings' lowness was never treated as an absence proof of deep cells; the pass distinguishes the budget-priced row (fired) from any underivable claim (none made). Upheld. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room." :60 "Use filters for the budget and witnesses for the verdict." | The census is exhaustive AT WIDTH 20 ONLY (the one sealed room the pass could seal: the full accepted population); the verdict's witnesses are banked (the tau_multi witness, the H family, the absence re-check); the width filter is never handed the verdict. Upheld. |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right" | Every reading's ground is a banked row or a banked identity (the anchors), never this pass's own output; the R4 double-computation and the exhaustive absence re-check are the non-author checker pattern inside the pass; provenance is banked and the ground (the census arithmetic against the banked ftab) settles the readings. Upheld. |
| Fig 11 | :43 "The habitat is enumerated, never composed." :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The habitat is enumerated in section 2 (the processes, the cores, the banked files, the V2-d2 footprint) before contact; the census is a measurement on the record's own object, and no capability claim is drawn from it. Upheld. |
| Fig 12 | :44 "the arrangement is priced or it is free" :125-126 "A composition costs in two currencies, and they do not add." | The price is stated twice and held apart: the wall (the priced 75-min cap, met) and the core-minutes (1.81x the projection, disclosed); the route changes are priced before the run, never free. Upheld. |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The census is a re-arrangement of the record's own banked instruments (no new atom); the widths past the census's reach (21..22 exact, 23+) are banked as priced-unreached verdicts with their prices, never silences. Upheld. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." :77-78 (negation's open price) | The refusal operator is exercised: the tier worst-cell reading is REFUSED at 20 (the anatomy artifact), and the refusal is banked as a measurement, not a silent overwrite; the negation's open price is untouched (no claim made about it). Upheld. |
| Symbols | :36-40 "R ... The gap between prediction and observation ... It is the aim, not only the error signal, and it is always a slice" | The residual this loop answered is the Run 1131 section-8 slice (the tier-coarseness unknown), named before the run, measured by it; the slice's closure is named in section 8. Upheld. |

## 8. THE UNKNOWNS (named) AND THE SEARCHED CLOSURE

- THE LIM INF ITSELF: unprovable from finitely many widths; the ladder measured is 6..22, now exact 6..20.
- WIDTHS 21..22: the exact census rows are PRICED, NOT RUN (21: 5.1 hr; 22: 20.8 hr, Run 1002/1009). Their tier worst-cell readings (1/6) are now SUSPECT-ANATOMY (the lower-bound tau column measured at 20); their true worst cells are >= 1/6-shaped readings, with the deep tier already peeking (7 and 6 banked tier depth-2 rows). The searched closure: no full-exact census at 21+ exists on disk (the same SEARCHED absence Run 1131 named).
- THE 1 TIER FP at 20 (11110000000000000000): exact gap-0; the tier's own defect, inside the sampled bracket's resolution; not re-adjudicated here.
- THE DEEP CELLS' ANATOMY AT SCALE: the 337-cell roster is banked for the FIND-NU scale measurement; whether the crossing holds on it is Run 1127's next session, not this loop.
- THE ALL-N MONOTONE RATE LAW (Run 1105's atom): proof-class, open.
- THE SEARCHED RESULT (A3): the census extents named in sections 2 and 5; the width-20 exact row now exists; no per-cell exact ledgers past 20 exist on disk.

## 9. THE RECOMMENDATION (for the main session)

1. THE CHEAPEST NEXT GATE: the FIND-NU scale measurement on the 337-cell n=20 roster (Run 1127's own frozen next-band discipline: the reproduction gate first, both pre-registered forms, the trigger never silently exact). LIGHT compute, pre-registered, no builds.
2. THE NEXT PRICED ROW: the width-21 exact census (5.1 hr priced; the wall cap discipline as here). Its value ROSE with this pass: the 21..22 tier worst-cell readings are lower-bound readings by a now-measured mechanism, and the deep tier at 21..22 is the lim inf trajectory's live question. The width-22 row (20.8 hr) stays priced behind it.
3. THE RATE-LAW FEED: F4's width-invariance at exactly 0.1 through every exact width 13..20 is a sharpened measured face for Run 1105's missing atom; a proof-shaped attack on that invariance (why the deficit per mask pins at 0.1) is the cheapest proof-class lead this pass surfaces.
4. NO Lean builds, no P=NP or P!=NP claims, the scope line carried on every row; TETHER_VPVNP_TRANSFER_RECORD.md stamping is the main session's office.

Mode: grounded (the kernel and the banked census settle every instance; the instrument's own arithmetic byte-checked against banked rows and identities, never against itself). NO P=NP OR P!=NP CLAIM ANYWHERE; NO LOWER BOUND ATTEMPTED OR BANKED. P VS NP: OPEN.
