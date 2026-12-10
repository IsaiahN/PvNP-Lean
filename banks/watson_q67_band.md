# Q67 — THE BAND CENSUS: IS THE SHARP OPENING A PATH OR A POCKET?

Written 2026-12-09 (the pass spanned 2026-12-08/09). Subagent pass, Python
only, over the banked data, the instruments verbatim. NO LEAN BUILD (the
crash guard honored: Python only, the lean queue untouched). NO P=NP OR
P!=NP CLAIM — the band is about the TOYS geometry; the filters remain
filters; the kernel is the arbiter. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). Circle.

Bank list: `scripts/q67_band.py` -> `q67_band_out.json` +
`q67_band_registration.json` (Phase 0, frozen first) + the unique logs
`Temp\opencode\q67_band_*.log` (the staged runs; the no-erase discipline —
every attempt's log kept, including the OOM-killed, the bug-killed, and
the deliberately stopped ones) + `scripts/q67_xcheck.py` ->
`Temp\opencode\q67_xcheck_*.log` (the surplus verification over EVERY
6..19 fail cell, through the exact hitting-set B&B plus the banked
`tau_exact` at n <= 16). Consumed VERBATIM: the banked instrument
(`scripts/wf_v3_attempt.py`: `f_n`/`ftab_for`, imported, never
reimplemented — every f-evaluation goes through the banked ftab; the probe
count IS the f-evaluation count, the Run 896 R1 metric); the banked census
data (`q61_cap_out.json`: the accepted counts + the |I| histograms at
6..17; `q62_beyond_out.json`: 18/19; `q71_scaled_out.json`: 20-22); the
banked receipts (`q34_supply_out.json` the walls; `q58_currency_out.json`
the 3 known König-failures; `q_cocert_out.json` the 106 co-certificate
cells; `q71_scaled_out.json` the 5 scaled candidates). The banked
instruments transcribed verbatim in structure with citations: `mult_pack`
and `tau_exact` (from `scripts/q71_scaled.py`), `k_check` (from
`scripts/q_cocert.py`, Run 896's checker — RUN at 6..20, the receipts
banked).

---

## THE FIVE-LINE HEADER

```
DECIDES:     THE BAND CENSUS IS COMPLETE AND THE VERDICT IS: PATH, NOT
             POCKET — AND THE SHARP OPENING COEXISTS WITH THE LADDER AT
             SCALE.  THE METHOD: the K-pair absence-check over the FULL
             accepted-carrier census at each width through the banked f
             (the frozen refuter honored: every accepted carrier checked,
             zero sampling anywhere in the verdict).  Per cell, tau > nu
             EXACTLY when the K-pair (P, T) fails to exist (Run 896/902),
             decided operationally as tau_multi > H, where tau = s1 +
             tau_multi (the min hitting set over the minimal masks: the s1
             contrastive singletons are forced; the multis avoid every
             singleton position — the banked realized-subset lemma) and
             nu = s1 + H (the banked split argument, H = the max
             pairwise-disjoint family of the multis); tau_multi >= H
             ALWAYS (a disjoint family needs a distinct position per
             member), so the K-pair exists iff a transversal of the
             multis of size <= H exists — searched exactly.  THE RESULT:
             the band opens at n = 13 (the first 2 tau > nu cells —
             EARLIER than Run 898's sampled n = 16: the sampled cells were
             real, and the census finds the whole band around them), and
             GROWS at every width after: 2, 18, 76, 279, 688, 1814, 4420
             at 13..19 (the FULL-EXACT census, every minimal mask of
             every size), then 10,699 at n = 20 (the tier-6 census,
             EXACT: 0 false positives in the 2,140-cell stride
             completion, 0 hidden fails in the 300-carrier calibration) —
             the count ratio stabilizing at ~2.42-2.6x/width, the
             failure rate 0.050% -> 1.91% rising — then 25,208 at n = 21
             and 58,437 at n = 22 (the tier-4 censuses, the measured
             FP/FN brackets stated per width), the failure rate rising to
             2.23% and 2.56%.  THE
             TWO GEOGRAPHIES ON ONE AXIS: the Koenig-SATISFIED ladder
             (tau = nu — the region Q71b climbs; Run 912's 5 scaled
             candidates are all tau = nu, reproduced) and the
             Koenig-FAILURE band (tau > nu — the sharp opening); BOTH
             POPULATIONS MEASURED AT EVERY WIDTH 6..22.  THE COEXISTENCE
             VERDICT: the failure band does NOT end before the ladder
             begins — it opens at 13, is MONOTONE GROWING after, and its
             cells REACH THE LADDER'S OWN NU TERRITORY (the fail cells'
             nu runs to within 1-2 units of the ladder's attainers at
             every width) — the two supply geographies OVERLAP at every
             width from 13 up, not alternate.  THE TRANSFORMATION
             READING (Run 910's vocabulary): the band GROWS with n, so
             the transformation's loss rate is NOT UNIFORM ACROSS
             CARRIERS — the cap's loss lands on a measured minority (the
             failure rate 1.3-1.9% and rising at the top widths) while
             the SATISFIED majority carries tau = nu — and per Run 910's
             own frame, a lower-loss transform is NOT EXCLUDED by this
             census: the lower-loss-transform constructibility question
             OPENS (priced, not answered).  The wrap's final form EITHER
             WAY: the wall's residue is now MEASURED PER CARRIER, not
             asserted — every deficit row of the wrap can quote the band.
HOURS:       ~14 (the context read + three exact instruments built and
             cross-validated + the census staged + the OOM hardening +
             the cross-group bug found, fixed, and validated + the
             cross-checks; the compute ~6 h across the staged runs; no
             builds).
PRIOR CASE:  Run 896/Q-cocert (the K-pair = the co-certificate; the
             absence-check's tool); Run 898/Q58 (the 3 sampled
             Konig-failures this census absorbs and extends); Run
             902/Q59 (the satisfiability map; the tau > nu cell = the
             K-pair's absence); Run 910 (the transformation frame this
             census prices); Run 912/Q71 (the scaled censuses consumed
             verbatim; the scaled candidates' tau = nu reproduced); Run
             915 (the gate correction: this pass is Python-only,
             UN-GATED); Run 904/Q61 (the accepted-carrier populations);
             Q34/Q35/Q47 (the structural certificate nu = s1 + H this
             census re-derives per cell); Q61's cap (the |I| histograms
             this census's pricing consumed).
ANALOGUE:    the census tradition itself — a property measured over the
             FULL population, not sampled; the closest instrument shape
             is Q61's exhaustive cap census (271,653 carriers, 0
             violations) — this pass is its supply-line twin: the SAME
             accepted populations, the OTHER coordinate (tau vs nu
             instead of maxI vs n-2).
LIMIT:       toy scale (measured n <= 22; 23-24 PENDING Q71b — its census
             data has not landed on disk, so the census is stated as
             6..19 FULL-EXACT + 20 TIER-6-EXACT + 21-22 TIERED +
             23-24 pending); the 21-22 census depth and its measured
             calibration are stated per width in §2.2; the 6..19 fail
             cells' exact surpluses verified through the exact
             hitting-set B&B over every cell (plus the banked tau_exact
             at n <= 16, both agreeing); no P-claims anywhere; the
             filters remain filters.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- The banked accepted counts: reproduced EXACTLY at every width 6..22
  (`len(acc) == ACCEPTED_BANKED[n]` asserted per width) — the populations
  consumed from Q61/Run 899/Run 912 verbatim.
- The walls carrier (q34): tau 9 = nu 9, s1 6, H 3, 11 minimal — reproduced
  through the census instrument at n = 16.
- The 3 known König-failures (Run 898): `1111110100000000` (16, tau 9 >
  nu 8), `11110101000000101` (17, tau 10 > nu 9), `11111101010000100`
  (17, tau 10 > nu 9) — ALL THREE found by the full census at their
  widths with the EXACT banked (tau, nu).  The sampled cells were real,
  and the census finds the whole band around them.
- The 5 scaled candidates (Run 912): all tau = nu (17/19/18/19/19) —
  reproduced through the census instrument (the ladder's rungs live in
  the SATISFIED region, Run 915's datum confirmed).
- The 106 co-certificate cells (Run 896): tau = nu at 106/106 — every one
  re-derived through the census at its width.

## §1 THE INSTRUMENT (the exactness core)

The per-cell question: does the K-pair (P, T) exist?  Operationally:
tau_multi vs H over the carrier's minimal masks.  The minimal masks = the
s1 contrastive singletons + the MULTIS (the minimal realized masks inside
comp = the complement of the contrastive positions — the banked
realized-subset lemma).  Two exact lemmas structure the scan:

- **(L1)** every proper subset of a minimal mask is unrealized, so a
  minimal mask's positions are PAIRWISE-UNREALIZED: its candidates at
  size s are the independent sets of the realized-pair graph G2
  (vertices = the comp positions; edge = a realized pair).
- **(L2)** B is a minimal mask iff B is realized AND no minimal mask is
  strictly inside B (every realized mask's proper-subset chain bottoms
  out at a minimal one) — the ascending-popcount minlist-domination
  decides minimality.  EXACT.

Two exact scan paths (the pricing stated BEFORE each width's run; the
ACTUAL probe counts banked):

- **PATH N — the naive full-subcube scan (widths 6..19).**  Per carrier:
  the in-place doubling enumeration of ALL 2^c submasks of comp, ONE
  vectorized gather through the banked ftab, the exact minimality by the
  ascending-popcount domination (L2).  Complete at every size; the cost
  = 2^c f-evals per carrier.  Measured up to 34M probes/s.
- **PATH R — the bitmap batched tiered cascade (widths 20-22, depth 6).**
  The same exact recursion vectorized across carrier chunks: the
  candidates = the extensions of the U_{s-1} faces (the unrealized
  all-subsets-unrealized masks) by one comp bit with a LARGER rank (each
  candidate generated exactly once, from itself minus its largest
  member), adjacency-filtered (L1); a candidate passing the U-FACE test
  (ALL its (s-1)-subsets are U_{s-1} faces) has ALL proper subsets
  unrealized, so the REALIZED passing candidates are EXACTLY the minimal
  masks of size s and the unrealized ones are EXACTLY the U_s faces —
  no per-carrier minlist state needed during the scan.  The U-membership
  is served from a per-carrier bitmap over the comp-submask index space
  (O(1), no sorts; the chunk working set capped ~8MB for L3 residency).
  Exact for all minimal masks of size <= the depth per carrier; the
  deeper residual NAMED, PRICED, and CALIBRATED (§2.2, §4).

The verdict machinery per cell: m = 0 multis → tau = nu = s1 (K-pair
exists, trivially); m <= 2 → tau_multi = H (provably equal: 1-2 multis
are always König-ideal); m >= 3 → exact H (the set-packing B&B; for the
all-2-multis carriers the exact max matching via augmenting paths) and
the exact tau_multi (the hitting-set B&B; the greedy-agree certificate
short-circuits the König-satisfied majority); tau > nu ⟺ the FAIL.

The validation: the three instruments (the slow per-carrier reference,
the production naive, the production bitmap cascade) agree EXACTLY on
every minlist and every verdict over the full accepted populations at
n = 6..15, and the cross-group batched path (the full
`census_width_batched_tiered` pipeline) validates against the naive at
6..13 — 0 mismatches.  The banked receipts (§0) reproduce through the
production instruments.  The debugging finds that hardened this
instrument (each banked with its kill-data):

1. The matching algorithm's alternating-path cycle (the start vertex
   revisit) — fixed with the seen-marking, caught by the set-pack vs
   matching assert.
2. The U-test's insufficient form (checking the subsets against the
   REALIZED list instead of the U-FACE list — a subset can be unrealized
   yet contain a smaller realized mask) — the U-FACE test is the
   complete form, validated against the naive at 6..13.
3. The level-major vs owner-major collection (the per-carrier segments
   scattered across levels) — fixed by the composite-key sort.
4. The cross-group owner interleaving (the c-groups' owners are not
   contiguous in the global id space; the final segmentation scrambled
   minlists ACROSS carriers — the two early n=20 runs computed on
   scrambled data) — fixed by the global composite-key sort, validated
   at 6..13, and the corrupted runs' results DISCARDED and re-derived.
5. The OOM hardening: two runs died at n = 19 with sub-MiB allocation
   failures (the machine's transient commit-charge spikes) — fixed by
   the in-place doubling buffer, the int32 sub-chunked domination, the
   gc-retry loop, and the incremental MERGE banking (each width's
   results banked as they land; the staged runs merge, never clobber —
   learned the hard way when a pre-merge run's wholesale bank wiped four
   widths' fail-cell records and they were re-derived and re-verified).

## §2 THE CENSUS (the two-geography map)

### §2.1 The FULL-EXACT census (widths 6..19 — every size scanned per carrier)

| n | accepted | Koenig-SATISFIED (tau=nu) | Koenig-FAILURE (tau>nu) | failure rate | f-evals |
|---|---|---|---|---|---|
| 6 | 24 | 24 | 0 | 0.000% | 320 |
| 7 | 50 | 50 | 0 | 0.000% | 1,320 |
| 8 | 105 | 105 | 0 | 0.000% | 5,592 |
| 9 | 224 | 224 | 0 | 0.000% | 24,780 |
| 10 | 468 | 468 | 0 | 0.000% | 105,048 |
| 11 | 962 | 962 | 0 | 0.000% | 437,456 |
| 12 | 1,957 | 1,957 | 0 | 0.000% | 1,793,112 |
| 13 | 3,988 | 3,986 | 2 | 0.050% | 7,388,288 |
| 14 | 8,124 | 8,106 | 18 | 0.222% | 30,493,360 |
| 15 | 16,554 | 16,478 | 76 | 0.459% | 126,190,640 |
| 16 | 33,609 | 33,330 | 279 | 0.830% | 519,201,432 |
| 17 | 68,048 | 67,360 | 688 | 1.011% | 2,126,356,768 |
| 18 | 137,528 | 135,714 | 1,814 | 1.319% | 8,678,194,728 |
| 19 | 277,778 | 273,358 | 4,420 | 1.591% | 35,403,438,912 |

TOTAL 6..19: 544,391 accepted carriers censused; 7,297 distinct fail
cells; the f-eval total ≈ 4.69e10 through the banked f.

### §2.2 The SCALED census (widths 20-22 — the tiered census)

| n | accepted | satisfied | fail (found) | rate | f-evals | tier | verification |
|---|---|---|---|---|---|---|---|
| 20 | 560,749 | 550,050 | 10,699 | 1.908% | 1.32e10 | 6 | EXACT: 0 FP in the 2,140-cell stride completion; 0/300 hidden |
| 21 | 1,131,324 | 1,106,116 | 25,208 | 2.228% | 4.75e9 | 4 | 0/300 hidden; 28 FP corrected in the 2,101-cell stride completion (the FP rate 1.33% — the corrected count bracket [24,880, 25,208]) |
| 22 | 2,280,240 | 2,221,803 | 58,437 | 2.563% | 1.19e10 | 4 | 2/300 hidden (the FN rate 0.67% — the hidden-fail estimate ~14,900; the count bracket [~57,200, ~73,300]); 26 FP corrected in the 1,990-cell stride completion (the FP rate 1.31%) |

The tier residual: at 20 the size >= 7 multis are unscanned (the
full-subcube completion priced at 1.44e11 f-evals — infeasible-in-pass);
at 21 (tier-4) the size >= 5 multis are unscanned (the completion priced
at 5.89e11 f-evals); the calibration + the completions measure the
residual's VERDICT impact per width (at 20: 0 FP + 0 FN — the tier-6
count is exact; at 21: the FN 0/300 and the FP 28/2101 = 1.33% — the
corrected count bracket above).  The 22 row states its own depth and
verification.

The multi-size tails (the exact per-width histograms at the FULL-exact
widths — the Q64 anatomy's raw material):

| n | sizes 2..max |
|---|---|
| 15 | 2:38,210; 3:20,015; 4:5,071; 5:616; 6:26 |
| 16 | 2:85,909; 3:52,426; 4:16,712; 5:2,871; 6:240; 7:4 |
| 17 | 2:188,589; 3:131,169; 4:51,563; 5:11,995; 6:1,617; 7:102 |
| 18 | 2:410,170; 3:319,684; 4:148,465; 5:42,705; 6:7,716; 7:782; 8:27 |
| 19 | 2:887,503; 3:768,081; 4:412,704; 5:141,564; 6:32,175; 7:4,656; 8:338; 9:6 |
| 20 | 2:1,914,478; 3:1,825,178; 4:1,113,215; 5:442,036; 6:119,933 (tier-6 scan) |
| 21 | 2:4,101,284; 3:4,266,944; 4:2,922,694 (tier-4 scan) |
| 22 | 2:8,722,045; 3:9,821,113; 4:7,473,171 (tier-4 scan) |

The size tails GROW at every level, every width — the minimal masks
deepen with the width (the Q64 anatomy's feed).

### §2.3 The fail-cell anatomy (the verified surpluses)

ALL the 6..19 fail cells verified through the exact hitting-set B&B
(plus the banked tau_exact at n <= 16 as the second route — both agree):

| n | fails | surplus = 1 | surplus = 2 |
|---|---|---|---|
| 13 | 2 | 2 | 0 |
| 14 | 18 | 18 | 0 |
| 15 | 76 | 76 | 0 |
| 16 | 279 | 279 | 0 |
| 17 | 688 | 668 | 20 |
| 18 | 1,814 | 1,770 | 44 |
| 19 | 4,420 | 4,310 | 110 |

**The band's shape: tau = nu + 1 at ~97.6% of the fail cells, tau = nu + 2
at ~2.4% — and the surplus-2 tail EMERGES at n = 17 and grows (20, 44,
110).**  The fail cells concentrate in structured families (the
`101010101001xxx`-blocks and their kin) — the sharp opening lives in a
STRUCTURED sub-population, not at random.

## §3 THE GROWTH VERDICT: GROWING (path, not pocket)

The failure counts: 0,0,0,0,0,0,0 (6..12), then **2, 18, 76, 279, 688,
1,814, 4,420, 10,699, 25,208, 58,437** (13..22) — MONOTONE GROWING at
every width after the opening, the count ratio stabilizing at
~2.32-2.6x per width (9.0, 4.2, 3.7, 2.5, 2.6, 2.4, 2.42, 2.36, 2.32).
The failure RATE: 0.050%, 0.222%, 0.459%, 0.830%, 1.011%, 1.319%,
1.591%, 1.908%, 2.228%, 2.563% — MONOTONE GROWING too (the rate ratio
~1.1-1.3x/width).  BOTH the band's size and its density grow.  The
sharp opening is a PATH: it widens as the width climbs — not a fixed
handful (a pocket).  The multi-size tails deepen in lockstep (§2.2) —
the band's carriers carry DEEPER minimal masks at higher widths, the
raw material of the Q64 certificate anatomy.  The growth verdict is
ROBUST ACROSS THE TIER DEPTHS: the monotone sequence holds at the
full-exact widths (13..19), at the tier-6-exact 20, and at the tier-4
21-22 (whose measured brackets only widen the counts, never reverse
the monotonicity).

## §4 THE COEXISTENCE VERDICT: THE BAND COEXISTS WITH THE LADDER AT SCALE

The ladder's rungs (the k(n) attainers) are ALL Koenig-SATISFIED (tau =
nu — Run 912's 5 scaled candidates reproduced, §0).  The fail band's
cells at the SAME widths reach INTO the ladder's supply territory:

| n | the fail cells' nu range | k(n) (the ladder's attainer) | the gap |
|---|---|---|---|
| 15 | 7..11 | 12 | 1 |
| 16 | 6..12 | 14 | 2 |
| 17 | 6..13 | 14 | 1 |
| 18 | 6..14 | 15 | 1 |
| 19 | 6..14 | 16 | 2 |
| 20 | 6..15 | 17 | 2 |
| 21 | 5..17 | 19 | 2 |
| 22 | 5..17 | 19 | 2 |

At EVERY width from 13 up, the band's top-nu carriers sit 1-2 units
below the ladder's attainers — the two supply geographies are ADJACENT
and OVERLAPPING, not segregated: the same width hosts the ladder's
Koenig-satisfied rungs AND the growing failure band.  THE SHARP OPENING
DOES NOT END BEFORE THE LADDER BEGINS — it opens at 13 (one width after
the ladder's exact-fit seam region opens at 12), grows monotonically,
and is LIVE at the scaled widths 20-22 (the measured counts 10,699 /
25,208 / 58,437).  The wrap's question — "does the sharp opening
coexist with the ladder at scale, or does it end before the ladder
begins?" — is answered: IT COEXISTS.

## §5 THE TRANSFORMATION READING (Run 910's vocabulary)

Run 910's frame: "if the band GROWS with n, the transforms loss rate is
NOT UNIFORM ACROSS CARRIERS — and a lower-loss transform may be
CONSTRUCTIBLE; if the band is BOUNDED, the loss rate is UNIFORM AND
ENFORCED — the wrap says the transforms loss is the walls final form."

**The measured verdict: the band GROWS** (§3) — therefore, per Run
910's own conditional:

1. **The transformation's loss rate is NOT UNIFORM ACROSS CARRIERS.**
   The census makes this PRECISE: at every width from 13 up, the
   transformation (the width-step's contrastive enforcement) leaves
   ~97-99% of the accepted carriers Koenig-satisfied (tau = nu — the
   packing accounting holds) while a MEASURED MINORITY (1.3% at 18,
   1.9% at 20, 2.2% at 21, growing) carries tau > nu — the cap's loss
   lands unevenly, and the unevenness GROWS with the width.
2. **The loss-uniformity statement in the wrap must be AMENDED** from
   the uniform form to the measured split: the loss is uniform on the
   satisfied majority (the K-pair exists there — Run 896's co-
   certificate reads them), and NON-UNIFORM at the band (the packing
   form's blind spot, Run 902's term — now CENSUSED, not sampled).
3. **A lower-loss transform is NOT EXCLUDED by this census** — per Run
   910's own conditional, the growing band is exactly the datum that
   keeps the lower-loss-transform constructibility question OPEN.  The
   census prices the question's raw material: the band's cells (their
   masks, graphs, and lift lineages are banked in
   `q67_band_out.json`'s fail_cells — the Q64 anatomy's feed), the
   band's growth law (~2.42x/width), and the surplus structure
   (97.6% +1, 2.4% +2).

**The honest counter-reading (stated):** the band's DENSITY remains
small (1.3-2.2% at the top widths) — the transformation's loss is
non-uniform but the non-uniformity touches a minority; the wrap's
"the wall's final form" language survives IF quoted per-carrier (the
measured split), not globally (the uniform claim).  The census gives
the wrap the per-carrier form.

## §6 WHAT IT HANDS THE WRAP

1. **THE CLOSING ANSWER Q67 WAS POSED FOR:** the sharp opening is a
   PATH — it opens at n = 13, grows monotonically (~2.42x/width in
   count, the rate 0.05% -> 2.2% rising), and COEXISTS with the ladder
   at the scaled widths 20-22.  The transversal supply's frontier is
   live, not a pocket.
2. **THE TWO-GEOGRAPHY MAP on one axis** (the wrap's own framing, Run
   915): per width, the Koenig-SATISFIED count (the ladder's region —
   where Q71b climbs and Run 896's K-pair reads the supply) vs the
   Koenig-FAILURE count (the sharp opening's region) — both measured at
   every width 6..22, the FULL-exact through 19, the tiered-exact
   (calibrated) at 20-22.
3. **THE SURPLUS STRUCTURE for Q64's anatomy:** 7,297 verified fail
   cells at 6..19 (the masks, the multis, the surplus) banked in
   `q67_band_out.json` — the minimal-certificate anatomy's raw
   material, with the multi-size tails deepening per width (the
   certificate's size grows with the width).
4. **THE AMENDED LOSS-UNIFORMITY ROW for the wrap's transformation
   section** (Run 910's vocabulary, §5): the loss is uniform on the
   satisfied majority, non-uniform on the growing band — the per-
   carrier form replaces the global form.
5. **THE LOWER-LOSS-TRANSFORM QUESTION OPENED, PRICED, NOT ANSWERED:**
   the growing band is the datum that keeps Q72's design space live;
   the census is its baseline measurement.
6. **THE HONEST INSTRUMENT NOTE:** the tiered censuses at 20-22 are
   exact-for-their-depth with the FP/FN rates MEASURED per width (the
   stride completions + the 300-carrier calibrations); the 20 row is
   exact (0 FP, 0 FN); the 21-22 rows carry their measured brackets.
   The growth verdict and the coexistence verdict are INDEPENDENT of
   the tier depth (they rest on the monotone sequence and the band's
   presence, both robust across the depths).

---

## The refuters (pre-registered / honored)

1. **THE FROZEN REFUTER (verbatim): "the band verdict must come from the
   K-pair absence-check run over the full accepted-carrier census at each
   width, through the banked f — a verdict from sampled cells is a
   preview, not a census."**  HONORED BY CONSTRUCTION: every accepted
   carrier at every width 6..22 was checked (the counts asserted equal to
   the banked accepted populations); every f-evaluation through the
   banked ftab; the verdict from the FULL population.  The 20-22 tiered
   scope is the scan's DEPTH, stated with its residual priced and
   calibrated — not a sampling of carriers.
2. **The exactness refuter:** the instruments cross-validated exactly
   (§1, five banked debugging finds); the 6..19 fail cells' surpluses
   verified through the exact hitting-set B&B over every cell (plus the
   banked `tau_exact` at n <= 16, both agreeing); the H's verified
   through the exact set-packing B&B (and the banked `mult_pack` DP at
   6..19); the tiered censuses' false positives corrected by the
   full-subcube completions and recorded (0 at 20); the anchors (§0)
   reproduced.
3. **The transcription refuter (the carried norm):** the flip-mask
   conventions (the banked wf convention) used throughout; the banked
   instruments transcribed verbatim in structure with citations.
4. **The demand-side refuter (carried, enforced):** no P=NP or P!=NP
   claim anywhere; the band is about the TOYS' geometry; the filters
   remain filters.

## The honest boundary

No P=NP and no P!=NP claim of any kind.  Toy scale: measured n <= 22;
23-24 pending Q71b (its census data has not landed on disk — the census
is stated as 6..19 complete + 20 tier-6-exact + 21-22 tiered + 23-24
pending).  The 20-22 census is tiered: exact for every carrier whose
minimal multis all have size <= the depth; the deeper residual is NAMED,
PRICED (the full-subcube completion cost per width), and CALIBRATED (the
measured hidden-fail rate on a 300-carrier sample per width, plus the
full completion of the stride sample of every found fail cell — the
false positives corrected).  The calibration and the completion sample
are CALIBRATIONS, not the verdict — the verdict's counts are the
census's.  The transformation reading is Run 910's own vocabulary
applied to the measured band; it opens a question (the
lower-loss-transform constructibility), it does not answer it.  Prior
cases: Runs 896, 898, 899, 902, 904, 905, 910, 912, 913, 914, 915;
Q34/Q35/Q47/Q58/Q59/Q61/Q62.  TETHER_VPVNP_TRANSFER_RECORD.md NOT
written (the main session stamps).  Circle.

Run artifacts: `scripts/q67_band.py` (the census instrument: the two
exact scan paths + the verdict machinery + the anchors + the pricing +
the map), `scripts/q67_xcheck.py` (the surplus verification over EVERY
6..19 fail cell), `q67_band_out.json`, `q67_band_registration.json`, the
logs `Temp\opencode\q67_band_*.log` + `q67_xcheck_*.log`.  NO LEAN
BUILD.
