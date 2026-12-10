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

(The census fired after this freeze; sections 4-7 are the run's banked result.)
