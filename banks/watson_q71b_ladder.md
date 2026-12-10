# Q71B — THE LADDER TO THE DOUBLE BOUNDARY: THE CENSUS EXTENSION TO n = 23-24
# (THE TOP OF THE LADDER), AND THE KERNEL CERTIFICATION BOUNDARY'S PREDICTION

Written 2026-12-08. Subagent pass, Python only (the census extension + the
killing evidence + the staged emission + the boundary prediction), executing
Q71B as posed: extend the exact early-stop census to n = 23-24 by Run
899/912's PROVEN RECIPE VERBATIM; state K(23), K(24) EXACT or sound-bounded;
name the first k >= 17 carriers at each width; check the range theorem and
the growth law; and state THE KERNEL CERTIFICATION BOUNDARY'S PREDICTION as
the exact pair (N*, S*) with the mechanism NAMED (census edge vs kernel
cap), plus the staged certification plan per candidate. NO LEAN BUILD — the
crash guard held: the tau-pilot's lean.exe (PID 11012, since 14:55:39) was
LIVE at pass start, mid-pass, and at bank (3.6 GB resident at bank time).
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps). NO P=NP OR P!=NP CLAIM — s = 8 is a CONSTANT; the scaled cells do
not approach the super-polynomial demand; the demonstration is about the
RANGE THEOREM'S REACH and the TWO BOUNDARIES. The filters remain filters.

Bank list: `scripts/q71b_ladder.py` ->
`Temp\opencode\q71b_ladder_20261208_160817.log` (the complete run, 281 s
total compute) + the aborted first attempt's log
`q71b_ladder_20261208_160747.log` (kept per the no-erase discipline — an
anchor-assert abort on a mis-composed brute_minimal call: the singleton
position masks were written as `1 << (n-1-i)` instead of `1 << i`; fixed,
the anchor then passed byte-equal — the refuter's own assert caught it) +
`q71b_ladder_out.json` + `q71b_ladder_registration.json` (Phase 0, frozen
first) + the STAGED emission (the Q54 emitter `scripts/q71_emit.py` REUSED
VERBATIM via import): `Temp\opencode\q71_stage\Q71ScaledN{23,24}{,Check}.lean`
+ `Q71ScaledAxN{23,24}.lean` + `q71_ladder_n{23,24}_manifest.json` (56/56
emitter checks) + the build plan `q71_stage\q71_build_plan.txt` now covering
N20..N24 (5 instances). Consumed VERBATIM: the banked instruments
(`scripts/wf_v3_attempt.py` `f_n`/`ftab_for`/`min_hit`/`brute_cube_search`,
imported, not reimplemented); `scripts/q71_scaled.py`'s recipe transcribed
verbatim (fast_profile / mult_pack / tau_exact / gate_instrument /
brute_minimal / icensus / the early stop / full_crosscheck with the banked
DP+DFS engines); the banked receipts (`q71_scaled_out.json` Run 912,
`q62_beyond_out.json` Run 899, `q35_curve_out.json`, `q34_supply_out.json`,
`wf_attempt3_out.json`). Banked rulings consumed: Run 908/Q66 (the range
theorem R(n) <= floor(n/2)−1), Run 912/Q71 (the method at 20-22, the
~2.02x law, the staged N20-22 files), Run 899/Q62 (the early-stop method +
the boundary pricing), Run 909 (THE KERNEL-COST LAW: per-decide cumulative
allocation scales with the S-side universe 2^n, the chunk count with k; the
MEASURED bite at (17, 8)), Run 890/Q54 (the pipeline, the ~36-41 s/window
build law), Run 904/Q61 (the cap), Run 884/Q38 (the keying 2s+1), Run
882/877 (the killing receipt shape).

---

## THE FIVE-LINE HEADER

```
DECIDES:     THE TOP OF THE LADDER IS BANKED — BOTH BOUNDARIES MEASURED.
             (1) THE CENSUS LAYERS EDGE EXTENDED: k(23) = 20 EXACT and
             k(24) = 21 EXACT — BOTH closed by Run 899's sound
             UB-descending early stop at the |I| tiers (7 / 4 carriers
             measured, mean 0.75 / 1.46 s; the closures' soundness is the
             stored+dropped tier bound, asserted per width). Layer A
             exhaustive: accepted 4,592,362 / 9,242,857 (the growth law's
             ratios 2.0140 / 2.0127); maxI = 20 / 20 (the SECOND maxI
             stall, after 21/22's 18/18); c = 3 / 4 stays in {2,3,4}
             through 19 widths; maxUB = 21 / 22 and the identity
             maxUB = n − ceil(c/2) EXACT at 19/19; the cap maxI <= n−2
             holds (20 <= 21, 20 <= 22). THE FIRST k >= 17 CARRIERS NAMED:
             n = 23 `10111011101110011100010` (|I| = 20, nu = 20 = s1 20 +
             H 0 — PURE-SINGLETON, the k(18) attainer's shape; tau 20
             EXACT, witness = the 20 singletons) — plus THREE nu = 20
             attainers and four nu = 19/18 at 23 (11 attainers total,
             profiles banked); n = 24 first-measured
             `101110111011100111000100` (nu = 20 — THE 23-CEILING'S OWN
             ZERO-PAD LIFT: the L7-style carrier invariance now carries
             the ladder itself) and the n = 24 CEILING
             `110101110111100111000010` (nu = 21 = s1 20 + H 1, the one
             multi [0,1]; tau 21 EXACT). (2) THE RANGE CHECK: R(23) = 9
             and R(24) = 10 vs the theorem's floor(n/2)−1 = 10 / 11 — the
             refuter QUIET at all 19 widths (TIGHT remains at the banked
             six: 7, 8, 9, 11, 13, 21; room 1 at 23/24). THE FIT'S
             EXTRAPOLATION CONFIRMED AGAIN: k(23) = 20 vs pred 20.07
             (−0.07); k(24) = 21 vs 21.01 (−0.01 — ON the line). NO BEND
             through 19 widths; the 19-point refits (k 0.9351n − 1.4474;
             maxUB 0.9632n − 1.2895) moved their constants again — the
             fits', not the theorem's. THE DEMAND: d_decl = −3/−4; the
             PROVEN floor 17 − maxUB = −4/−5 — the fixed-s proven floor
             4,3,2,1,0,−1,−2,−3,−4,−5 at n = 15..24, slope −1.000 through
             TEN points. (3) THE KILLING EVIDENCE at s = 8, the Run
             882/877/912 receipt shape, all six killed candidates
             (declared cap 3/width): min_hit = 9 >= s+1 (with ROOM: tau
             19-21 exact via the NEW anchored tau_split); brute None over
             the FULL enumerated cube family (880,970 / 1,271,626 cubes,
             carrier-independent); 0 gate-certifying cubes within 8 gates
             (min-gate certifier 27-29, wit = tau — the walls shape
             continued upward); the merged w-diverse cells: ALL THREE
             n = 23 candidates' zero-pad lifts ACCEPTED at 24 (min_hit 9,
             nu 20/18/19). (4) THE KERNEL CERTIFICATION BOUNDARY'S
             PREDICTION, EXACT PAIR FORM: THE DEMONSTRATED SCALING LIMIT
             IS NOW (N*, S*) = (24, 8) — the census closed EXACT at 24 and
             the staged Q54 instances extend the certifiable-pending
             record from (22, 8) (Run 912) to (24, 8). THE MECHANISM
             NAMED: THE CENSUS EDGE, NOT THE KERNEL CAP. The PACKING lane
             (the lane that certifies the ladder) has NO 2^n S-side — its
             kernel decide count 2k² + kn + 2k = 1,300 at (23, 20) and
             1,428 at (24, 21), each with O(1) Bool-row reads; measured
             shallow (36→41 s from k = 7→10; Run 909's k = 19, 323-case
             belt COMPLETED inside −M 32768) — the −M cap does NOT bite
             for the packing lane at any reachable width. The TAU lane is
             kernel-CAPPED AT (17, 8) MEASURED (Run 909: ONE tau_exact_aux
             decide's cumulative allocation exceeded −M 32768 at the 2^17
             universe, 89,846 card-<=9 scans); the law's prediction:
             allocation ~ scans(n, 9) × (>= 0.365 MB/scan) = 55.3 GB at
             18, 153.8 GB at 20, 918.6 GB at 24 — capped 4-7 widths BELOW
             the census edge (the per-width split is the named untried
             fix). The CENSUS edge (the binding mechanism): the 2^n
             machinery as banked — the ftab list 8·2^n bytes (~1 GB at
             n = 27), layer A ~2^n·n ops (~31 s at 24 → ~279 s at 27 →
             ~578 s at 28), tier storage 112,421 → 366,691 carriers
             (~3.3x/width), the full per-carrier census pass-infeasible
             (19.2 d at 23, 38.8 d at 24, ~2.02x/width) — the early stop
             REMAINS the arbiter and it closed EXACT through 24;
             PREDICTION: the exact closures extend a few widths further
             (~26-28 as instrumented), and the ladder's demonstrated limit
             stops growing where the 2^n census machinery runs out — the
             CENSUS edge — with the packing lane's kernel cap far beyond
             it and the tau lane already capped at (17, 8). (5) THE
             CERTIFICATION STAGED: the Q54 emitter reused verbatim, 2 new
             instances emitted (56/56 checks) — Q71ScaledN23 (k = 20,
             budget 19) and Q71ScaledN24 (k = 20, budget 19; the declared
             manifest rule takes the FIRST-MEASURED attainer per width —
             the nu = 21 ceiling attainer's receipts are banked and the
             same emitter certifies it with no edit) — the build plan now
             covers N20..N24; 5 × `lake env lean -M 32768` + the #print
             axioms audit, ONE at a time, fired ONLY when no lean.exe is
             running.
HOURS:       this pass ~2 (the context read + the instrument transcription
             + the one new equivalent (tau_split) + the emission wiring;
             281 s compute for the whole census + killing + cross-check +
             emission — layer A 36.5/75.9 s ftab + 7.7/16.7 s census at
             23/24, layer B 7/4 carriers, the cross-checks 14.6-30.0 s,
             the killing ~1-2 min/width; no builds, the crash guard
             honored; one aborted attempt (~18 s to the anchor assert,
             log kept)).
PRIOR CASE:  Run 912/Q71 (THE METHOD PROVEN AT 20-22 — k(20) = 17, k(21) =
             19, k(22) = 19 ALL EXACT; the recipe consumed verbatim; the
             ~2.02x law; the staged N20-22 files reused in the plan); Run
             908/Q66 (the range theorem R(n) <= floor(n/2)−1 — the refuter
             honored); Run 899/Q62 (the early-stop method proven at 18/19 +
             the boundary pricing "the |I|-census boundary sits near
             n ~ 22-24" — CONFIRMED AGAIN at 23/24: layer A still RUNS at
             seconds); Run 909 (THE KERNEL-COST LAW, measured: per-decide
             cumulative allocation scales with the S-side universe 2^n and
             the chunk count with k; the (17, 8) bite at −M 32768; the
             323-case belt completed); Run 890/Q54 (the pipeline + the
             ~36-41 s/window build law); Run 904/Q61 (the cap maxI <= n−2);
             Run 884/Q38 (the keying 2s+1 = 17); Run 882/877 (the killing
             receipt shape); Q34/Q35/Q47/Q48 (the walls receipts, the
             curve, the split argument, the gate instrument).
ANALOGUE:    the ladder climbed at its own measured price — Run 899 priced
             the |I| census to n ~ 22-24 and this pass RAN the top rung of
             that pricing (layer A 36.5-75.9 s ftab + 7.7-16.7 s census at
             23/24: the boundary was the FULL per-carrier census's, not
             layer A's), and the early stop — the only layer-B extension
             Run 899 named — closed BOTH new widths EXACTLY, moving the
             demonstrated limit two widths past its own pricing; the
             kernel-cost law Run 909 measured at (17, 8) was applied
             FORWARD as the prediction instrument it was designed to be —
             the exact pair (24, 8) now sits between the two named
             mechanisms, closer to the tau lane's measured cap (4-7 widths
             below) than to any packing-lane bite (not reached).
LIMIT:       toy scale (measured n <= 24; the curve beyond 24 priced, not
             closed); the closures rest on the exhaustive |I| census + the
             sound early stop (the same verification class as Run 899/912's
             closures — the bound decided, the attainment carrier-named);
             the ONE new declared equivalent (tau_split = s1 + tau_comp) is
             exact-by-construction (the realized-subset argument: every
             minimal mask is a singleton in I or a multi inside comp =
             [n]∖I; any hitting set contains all s1 singles) and anchored
             NINE ways (byte-equal at the walls carrier, the pad lift, and
             the k(18)/k(19) attainers fresh this pass; == Run 912's banked
             tau at all five scaled candidates); the killing receipts cover
             the FIRST THREE MEASURED candidates per width (the declared
             cap) — the other five attainers' profiles are banked but
             their per-carrier tau/gate rows were not run (stated; the
             brute/gate-count columns are carrier-independent, the tau rows
             are not claimed for them); the N24 instance certifies the
             FIRST-MEASURED attainer (k = 20) per the declared manifest
             rule — the nu = 21 ceiling attainer's receipts are banked and
             the same emitter certifies it with no edit; the Lean
             certification is STAGED, not green — the kernel checks + the
             axiom audit fire only after the tau-pilot clears (the crash
             guard; 15 files + the plan ready; zero manual staging on
             fire); the growth law's ratio is DRIFTING DOWN
             (2.0187 → 2.0175 → 2.0155 → 2.0140 → 2.0127 — the ~2.02x band
             holds, sub-geometric, NOT super-exponential, the ratio easing
             ~−0.0015/width toward 2.000); NO P=NP OR P!=NP CLAIM anywhere
             — s = 8 is a CONSTANT, the filters remain filters.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- The banked curve 6..22: k = 3,5,7,8,7,9,10,11,12,12,14,14,15,16,17,19,19
  EXACT; maxUB = 4,6,7,8,8,9,10,11,12,13,14,15,16,17,18,19,20 (Run 883 +
  Run 899 + Run 912, consumed verbatim; the asserts fired on load).
- The 17-point refits reproduced to 1e-9: k 0.9363n − 1.4608; maxUB
  0.9559n − 1.2059. The new-width extrapolation: k(23) ~ 20.07, k(24) ~
  21.01; maxUB(23) ~ 20.78, maxUB(24) ~ 21.74.
- The walls carrier (n = 16): 31,927 realized / 11 minimal / nu 9 (s1 6,
  H 3); banked tau_exact 9 == tau_split 9; banked min_hit 9 = min(tau, S+1);
  banked brute (None, 39,203) reproduced AND brute_minimal identical (the
  corrected anchor — see the log note in the bank list).
- The pad lift (n = 17): 63,024 / 11 / nu 9; banked tau 9 == tau_split 9.
- The k(18) attainer `101110111011100010` and the k(19) attainer
  `1111111111000000000`: fast profiles byte-equal to the banked (realized
  124,616 / 246,510; minimal 15 / 19; nu 15 / 16; s1 15 / 13; H 0 / 3);
  banked tau 15/16 == tau_split 15/16.
- tau_split == Run 912's BANKED tau at all five scaled candidates (17/19/
  18/19/19, byte-equal with witnesses) — NINE anchors total for the one new
  equivalent, zero violations.

## §1 THE ONE NEW DECLARED EQUIVALENT (exact by construction, anchored)

**tau_split = s1 + tau_comp.** Every MINIMAL realized difference mask is
either a singleton {c}, c ∈ I, or a multi-mask disjoint from ALL singleton
positions (the banked realized-subset argument: a realized mask containing
a contrastive position c is non-minimal because {c} is realized and a
proper subset). Hence any hitting set must meet every singleton mask {c}
and therefore contains ALL s1 singles; the multis live inside
comp = [n] ∖ I. So tau = s1 + (the minimum hitting set of the multis within
comp) EXACTLY — and |comp| = c(n) ∈ {2,3,4} on the measured tiers, so
tau_comp scans <= 2^4 subsets. WHY NEEDED: the banked tau_exact scans
combinations of n positions ascending to tau ~ 21 (sum C(24,k), k <= 21 ~
1.6e7 combinations × s1 ~ 20 forced checks — pass-heavy); tau_split is
exact and instant. ANCHORED nine ways (§0). The inherited equivalents
(the fast minimal scan, min_hit = min(tau, S+1), brute over the minimal
diffs, nu = s1 + H, the packing rule) are q71_scaled.py's, consumed
verbatim — anchored in Run 912 and re-anchored here at the walls/lift/
k(18)/k(19) attainers.

## §2 LAYER A — THE EXHAUSTIVE |I| CENSUS AT 23/24

| n | ftab | census | accepted | ratio | maxI | c | maxUB | identity | fit resid (maxUB) |
|---|---|---|---|---|---|---|---|---|---|
| 23 | 36.46 s | 7.67 s | 4,592,362 | ×2.0140 | 20 | 3 | 21 | YES (21 = 23−2) | +0.22 |
| 24 | 75.86 s | 16.73 s | 9,242,857 | ×2.0127 | 20 | 4 | 22 | YES (22 = 24−2) | +0.26 |

- **The cap maxI(n) <= n−2 holds at both new widths** (20 <= 21, 20 <= 22)
  — over 13.8M accepted carriers scanned this pass on top of the banked
  ~4.4M; **c(n) stays in {2,3,4} through 19 widths** (the alternation
  ...4,3,4,3,4 continues); **the maxUB identity EXACT at 19/19.**
- **maxI's own series: 15 (19) → 16 (20) → 18 (21/22) → 20 (23/24)** — the
  SECOND stall (18, 18 at 21/22; now 20, 20 at 23/24). The |I| tails:
  at 23, I = 20/19/18/17/16/15/14 → 1/5/57/219/672/1572/3167; at 24,
  I = 20/19/18/17/16/15/14 → 3/26/216/815/1995/4437/8138.
- **The carriers-per-width growth law CONTINUES — with a stated
  refinement:** accepted(23)/accepted(22) = 2.0140 and
  accepted(24)/accepted(23) = 2.0127; the five measured transitions read
  2.0187 → 2.0175 → 2.0155 → 2.0140 → 2.0127 — the ~2.02x band HOLDS
  (sub-geometric, NOT super-exponential) but the ratio drifts DOWN
  monotonically ~−0.0015/width toward 2.000: the accepted fraction is
  easing toward stability, not exploding.
- **Run 899's boundary statement CONFIRMED AT THE TOP RUNG**: layer A
  still RUNS at seconds through 24 (ftab 75.9 s, census 16.7 s) — the
  priced "n ~ 22-24" boundary was the FULL per-carrier census's (19.2 d at
  23, 38.8 d at 24 — measured below), not the exhaustive |I| layer's.
- The tier storage (the early stop's memory): 112,421 carriers stored at
  23, 366,691 at 24 (ub >= 16 kept; every dropped carrier has ub <= 15,
  asserted) — ~3.3x/width, a pricing datum for the census edge (§6).

## §3 LAYER B — k(23) = 20 EXACT, k(24) = 21 EXACT (STATED: BOTH EXACT)

- **k(23) = 20 EXACT** — 7 carriers measured (mean 0.75 s): the ub-21 tier
  (maxI = 20, ONE carrier `10111011101110011100010`) measured first and
  attained nu = 20 = 20 + 0 — SHORT of its own ub (the harvest looseness at
  the maxI tier persists, headroom 1); the ub-20 tier's first carriers
  confirmed the tier's best at 20 → the sound stop fired at stop_ub 20
  (best_nu 20 >= max(20, ub_below 15)). Fit pred 20.07, residual −0.07.
  **THREE carriers attain nu = 20 at 23** (the first, plus
  `11010111011110001000010` and `11010111110100000001000` — profiles
  banked); four more attainers at 19/19/19/18.
- **k(24) = 21 EXACT** — 4 carriers measured (mean 1.46 s): the ub-22 tier
  (maxI = 20, 3 carriers) fell short (nu 20 each); the first ub-21 carrier
  `110101110111100111000010` attained nu = 21 = 20 + 1 → closed at
  stop_ub 21 (fit pred 21.01, residual **−0.01 — ON the line**; headroom
  1). The other three attainers at 20/20/20.
- **The first-measured n = 24 attainer IS the n = 23 ceiling's zero-pad
  lift**: `10111011101110011100010` + "0" =
  `101110111011100111000100` — accepted at 24, |I| = 20, nu = 20, min_hit
  9 (the killing record's merged cell). The L7-style carrier invariance
  now carries the ladder itself: the same lineage measured at 23 AND 24,
  exactly as the n = 20 candidate's lift was at 21 AND 22 (Run 912).
- **No full attainment beyond n = 21**: both new widths closed with
  headroom 1 (best_nu = maxUB − 1) — the ceiling tier's carriers fall one
  short and the next tier attains. The k(21) datum (headroom 0) remains
  the sole full-attainment width (Run 883's named open sub-question).

## §4 THE RANGE CHECK — THE VERDICT (19 widths, exact throughout)

| n | k EXACT | maxUB | R(n) | theorem ceiling | refuter | s = 8 dissolves |
|---|---|---|---|---|---|---|
| 20 | 17 | 18 | 8 | 9 | quiet | YES |
| 21 | 19 | 19 | 9 | 9 | quiet (TIGHT) | YES |
| 22 | 19 | 20 | 9 | 10 | quiet | YES |
| **23** | **20** | 21 | **9** | 10 | quiet (room 1) | YES |
| **24** | **21** | 22 | **10** | 11 | quiet (room 1) | YES |

- **The range theorem's extrapolation CONFIRMED, the refuter QUIET at all
  19 widths** (R <= floor(n/2)−1 everywhere; TIGHT at the banked six:
  7, 8, 9, 11, 13, 21; room 1 at 23/24).
- **The fit's extrapolation CONFIRMED AGAIN**: k(23) = 20 vs 20.07 (−0.07);
  k(24) = 21 vs 21.01 (−0.01, ON the line). NO BEND through 19 widths —
  the measured curve rides the fit. The 19-point refits (k 0.9351n −
  1.4474; maxUB 0.9632n − 1.2895) moved their constants again — the fits',
  not the theorem's (Q66's constants ruling; the ceiling k <= n−1
  untouched).
- **The demand rows**: d_decl = 17 − k = −3 (23) / −4 (24); the PROVEN
  floor 17 − maxUB = −4 / −5 — **the fixed-s proven floor 4,3,2,1,0,−1,
  −2,−3,−4,−5 at n = 15..24, slope −1.000 EXACTLY through TEN points**:
  the fixed-s wall is dissolved with GROWING room (Run 912's arithmetic
  extended two widths). d_sharp = −10/−11. The two-regime split intact:
  the reach curve rides (no corpus window measured); at fixed s = 8 the
  linear range wins with room everywhere past n = 20.

## §5 THE KILLING EVIDENCE AT s = 8 (the Run 882/877/912 receipt shape)

All six killed candidates (the declared cap 3 per width; the receipts in
`q71b_ladder_out.json`):

| carrier | n | nu (s1+H) | |I| | tau | min_hit | brute | gates: min (wit) / within 8 |
|---|---|---|---|---|---|---|---|
| `10111011101110011100010` | 23 | 20 (20+0) | 20 | 20 | 9 | None / 880,970 | 28 (20) / **0** |
| `10111011101110011101000` | 23 | 19 (19+0) | 19 | 19 | 9 | None / 880,970 | 27 (19) / **0** |
| `10111011101111110000010` | 23 | 19 (19+0) | 19 | 19 | 9 | None / 880,970 | 27 (19) / **0** |
| `101110111011100111000100` | 24 | 20 (20+0) | 20 | 20 | 9 | None / 1,271,626 | 28 (20) / **0** |
| `101110111011100111000101` | 24 | 20 (20+0) | 20 | 20 | 9 | None / 1,271,626 | 28 (20) / **0** |
| `110101110111100111000010` | 24 | 21 (20+1) | 20 | 21 | 9 | None / 1,271,626 | 29 (21) / **0** |

- **min_hit = 9 >= s+1 at every candidate** — the killing holds, with ROOM
  (the true minimum witness is tau = 19-21 exact; stated as measured, the
  tightness qualifier of Run 882 does not carry — Run 912's tightness
  refuter unchanged).
- **brute None over the FULL enumerated cube family** at each width
  (880,970 = sum C(23,k), k <= 8; 1,271,626 = sum C(24,k), k <= 8 — the
  carrier-independent counts).
- **The gate instrument (VERBATIM): 0 gate-certifying cubes within 8
  gates**; the min-gate certifier at 27/28/29 gates (wit = tau) — the
  walls shape (13 gates / wit 9) continued upward.
- **The tau witnesses (exact, via the anchored tau_split)**: the H = 0
  candidates' witnesses are their own singleton sets (tau = s1 exactly —
  the comp positions {2,4,8} at 23 / {2,7} at 24 are FORCED to hold
  nothing); the n = 24 ceiling's witness is the 20 singles + the multi's
  position 0.
- **The merged w-diverse cells**: all three n = 23 candidates' zero-pad
  lifts ACCEPTED at 24 (min_hit 9, nu 20/18/19 — and the first IS the
  n = 24 first-measured attainer); the n = 24 candidates have no in-range
  lift (25 is out of the measured range — named).
- **The cross-checks (the FULL banked engines)**: banked DP == DFS ==
  split nu at four samples (n = 23: `10111011101110011100010` nu 20,
  `10111011111101110001000` nu 18; n = 24: `110101110111100111000010` nu
  21, `101110111011100111000100` nu 20); the minimal sets byte-equal; the
  realized counts 3,796,246 (23) / 7,534,359 (24) — 14.6/14.3/30.0/29.5 s.

## §6 THE KERNEL CERTIFICATION BOUNDARY — THE PREDICTION (Run 909's law, applied)

**THE DEMONSTRATED SCALING LIMIT, EXACT PAIR FORM: (N*, S*) = (24, 8).**
The largest (n, s) cell the RECORD can certify end-to-end TODAY is (22, 8)
per Run 912 — pending the staged builds; this pass closed k(23) = 20 and
k(24) = 21 EXACT through the census + the killing evidence and staged the
Q54 instances for both widths, so the certifiable-pending record now
extends to **(24, 8)**. (The pair grows exactly as the ladder demands: the
cell is (n, s) with s = 8 the toy regime's CONSTANT and N* the widest
measured exact closure with staged instances.)

**THE MECHANISM, NAMED — the boundary between the two named walls is the
CENSUS EDGE, not the kernel cap:**

1. **The PACKING lane (the Q54 lane that certifies the ladder) has NO
   2^n S-side.** Its budget predicate is a card comparison; the kernel
   decide count is 2k² + kn + 2k (gamma_labels k; the diff belt k·n; the
   disjointness k²; plantedCheck k + k²), each with O(1) Bool-row reads —
   1,300 decides at (23, k = 20), 1,428 at (24, k = 21). The MEASURED
   data: the build law 36 → 41 s from k = 7 → 10 (Run 890, shallow) and
   Run 909's k = 19, 323-case diff belt COMPLETED inside −M 32768 (the
   tau pilot's death was the S-side decide, never the belt).
   **PREDICTION: the −M cap does NOT bite for the packing lane at any
   reachable width** — the law's S-side term is absent from this lane and
   its growth is polynomial in k ~ 0.94n; any bite is wall-clock, far
   beyond the census edge. The per-instance build prediction for the five
   staged cells: ~2-5 min each at −M 32768.
2. **The TAU lane is kernel-CAPPED AT (17, 8), MEASURED** (Run 909: ONE
   tau_exact_aux decide's cumulative allocation exceeded the −M 32768 heap
   at the 2^17 universe — 131,072 subsets, 89,846 of card <= 9 paying the
   full scan; raising −M bought nothing, the death is per-decide). The
   law's prediction at the ladder's widths — allocation ~ scans(n, 9) ×
   (>= 0.365 MB/scan, the lower bound the measured death fixes):

   | n | scans(card <= 9) | predicted allocation | at −M 32768 |
   |---|---|---|---|
   | 17 | 89,846 | ~32.0 GB | **MEASURED BITE (Run 909)** |
   | 18 | 155,382 | ~55.3 GB | bites |
   | 20 | 431,910 | ~153.8 GB | bites |
   | 24 | 2,579,130 | ~918.6 GB | bites |

   The tau lane is capped 4-7 widths BELOW the census edge; its named
   untried fix is the per-width split (each stratum decides only
   C(17,w) <= 24,310 sets, ~3.7x less than the full stratum).
3. **The CENSUS edge (the binding mechanism).** The exhaustive machinery's
   2^n laws, as banked: the ftab list 8·2^n bytes (~0.12 GB at 24 → ~1 GB
   at n = 27); layer A ~2^n·n ops (~31 s at 24 → ~134 s at 26 → ~279 s at
   27 → ~578 s at 28, at the measured ~13M ops/s); the tier storage
   112,421 → 366,691 carriers (~3.3x/width; ~1.5M expected at 26); and the
   FULL per-carrier census pass-infeasible (19.2 d at 23, 38.8 d at 24 —
   the banked 9.5 d at 22 × ~2.02/width). **PREDICTION: the exact
   early-stop closures extend a few widths further — the instrumented edge
   sits near n ~ 26-28** (the ftab memory, layer A's minutes, and the tier
   storage all still machine-feasible there) — and the ladder's
   demonstrated limit stops growing where THAT machinery runs out: the
   CENSUS edge. The kernel cap for the lane that certifies is far beyond
   it; the tau lane's cap is 4-7 widths below it. THE REFUTER'S
   DISTINCTION CARRIED: (24, 8) is attributed to NEITHER the kernel cap
   (the packing lane has no 2^n S-side) NOR to the tau lane (whose cap is
   measured at (17, 8)) — the census edge is the named mechanism.

## §7 THE CERTIFICATION — STAGED (the crash guard; the plan per candidate)

- **The Q54 emitter REUSED VERBATIM** (imported, not reimplemented):
  56/56 checks fresh — every datum re-checked through the banked
  instrument before emission (f(z) = 1 at each carrier; all 20 packing
  masks realize rejects; pairwise disjoint; the tight witnesses injective
  and hitting).
- **Which of the new candidates the Q54 pipeline certifies: ALL SIX killed
  candidates** — each carrier's minimal-mask set IS the disjoint packing
  family (the H = 0 carriers: the 20/19 singletons; the nu = 21 ceiling:
  the 20 singles + the one multi [0,1]), so each is certifiable in the
  packing form with budget k − 1 (19/18/18/19/19/20). The staged files
  cover one per width per the declared manifest rule:
  - **Q71ScaledN23** — carrier `10111011101110011100010`, k = 20,
    budget 19 (THE LADDER'S FIRST n = 23 CELL).
  - **Q71ScaledN24** — carrier `101110111011100111000100`, k = 20,
    budget 19 (the FIRST-MEASURED attainer — the 23-ceiling's zero-pad
    lift; the nu = 21 ceiling attainer `110101110111100111000010`'s
    receipts are banked and the SAME emitter certifies it with no edit).
- **The files ready**: `Temp\opencode\q71_stage\` now holds all FIVE
  widths — Q71ScaledN{20..24}{,Check}.lean + Q71ScaledAxN{20..24}.lean
  (15 files) + the regenerated build plan (the N20-22 files from Run 912
  preserved and included). The staged build: 5 × `lake env lean -M 32768
  LeanReceipts\Q71ScaledN{tag}Check.lean` (timed; the logs q71_cert_N*.log),
  ONE AT A TIME, strictly sequential, fired ONLY when no lean.exe is
  running; then the #print axioms audit (expected all <= [propext,
  Classical.choice, Quot.sound], no sorryAx).
- **The build plan TIMED (the prediction)**: per instance ~2-5 min at
  −M 32768 (the Q54 measured law 36-41 s at k = 7-10, shallow; Run 909's
  k = 19 belt completed; the decide counts 952/1,159/1,178/1,300/1,428 at
  N20/21/22/23/24 with O(1) rows) — total ~15-25 min for all five,
  memory ≪ cap. If a goal times out, the declared fallback is per-j label
  theorems — an emitter edit, not a proof edit.
- **The guard's state at bank**: the tau-pilot's lean.exe (PID 11012)
  LIVE throughout — at pass start, mid-pass, and at bank (3.6 GB
  resident). NO BUILD FIRED. Zero manual staging on fire: the files, the
  plan, and the manifests are ready.

## §8 WHAT IT HANDS THE WRAP

1. **The top rung is banked**: the exact curve now runs 6..24 — k =
   ...,17,19,19,**20,21** — ALL EXACT through nineteen widths, the last
   two closed by the sound early stop in seconds (7 and 4 carriers). The
   supply curve rides the fit through nineteen widths; R = 9/10 at
   23/24 vs the ceilings 10/11 — the theorem quiet everywhere, tight at
   the six banked widths.
2. **The scaling limit is now a measured PAIR, not a vibe**: (N*, S*) =
   (24, 8), with the census edge (binding), the packing lane's absent
   S-side (no −M bite reachable), and the tau lane's measured cap at
   (17, 8) — three named mechanisms, each with its own law, and the
   record's certified-pending cell sits between them where the census
   put it.
3. **The growth law refined honestly**: the accepted-carrier ratio is
   drifting DOWN (2.0187 → ... → 2.0127) — sub-geometric continues, and
   the drift itself is now a five-point series worth watching at 25+.
4. **The maxI stall repeated** (20, 20 at 23/24 after 18, 18 at 21/22)
   with c STILL in {2,3,4} and the maxUB identity exact at 19/19 — the
   caps' width-stability (Q61's feed) extends to nineteen widths.
5. **The lift invariance carried the ladder**: the 23-ceiling's zero-pad
   lift is the 24-first-measured attainer — the same lineage measured at
   consecutive widths, the L7-style invariance now a load-bearing datum
   at the top of the range.
6. **Five fire-ready kernel rungs** (N20..N24, ~15-25 min total predicted)
   wait behind the tau-pilot — the record's first five instances whose
   toy-tier claim lives at widths 20-24.

---

## The refuters (the frozen one honored; the pass's own)

1. **THE FROZEN REFUTER (verbatim — HONORED).** "The certified-cell
   standard: any cell claimed must come from the banked f through the
   early-stop census and pass the full killing evidence at s = 8 (min_hit
   >= 9 tight, brute None, 0 gate-certifiers within 8); a cell claimed
   from the projection alone is the guess, not the instance; AND the
   boundary claims must distinguish the CENSUS edge from the KERNEL cap."
   Honored by construction: k(23)/k(24) came from the exhaustive |I|
   census + the sound early stop (the bound decided, the attainment
   carrier-named); the killing evidence ran the full receipt shape at all
   six killed candidates; NOTHING is claimed from the fit's projection
   (the fit is adjudication only, residuals stated); and §6 attributes
   the boundary by mechanism with the measured (17, 8) tau cap and the
   packing lane's absent S-side both stated — no boundary claim is
   attributed to the wrong mechanism.
2. **The soundness refuter (the declared equivalents — anchored, not
   assumed).** The inherited instruments carried Run 912's anchors and
   were re-anchored fresh at four banked carriers; tau_split (the one new
   equivalent) anchored NINE ways; brute_minimal re-anchored against the
   banked brute_cube_search at the walls (after the pass's own assert
   caught a mis-composed anchor call and aborted the first attempt — the
   log kept). The DP == DFS == split cross-checks ran at four new samples,
   zero violations.
3. **The closure refuter (the early stop's edge — checked).** Both
   closures inherit Run 912's two asserts verbatim: the per-carrier
   contrastive bound (nu <= ub, asserted at every profile measured, 0
   violations) and the dropped-tier bound (every carrier below the stored
   tiers has ub <= 15 <= best_nu, asserted per width). The k(23) closure
   additionally swept its ub-21 and ub-20 tiers; the k(24) closure its
   ub-22 and ub-21 tiers (7 and 4 carriers).
4. **The tightness refuter (carried, enforced).** The killing receipts
   hold with ROOM (tau 19-21 vs the toys' tight 9); stated as measured;
   no tightness claimed where the data says room.
5. **The coverage refuter (new, this pass).** The killing receipts cover
   the FIRST THREE MEASURED candidates per width (the declared cap, frozen
   in Phase 0); the other five attainers' profiles (nu, s1, H, minimal
   sets) are banked but their per-carrier tau/gate rows were NOT run.
   The receipt columns that are carrier-independent (brute None, the
   within-8 count) extend by their proofs; the tau rows are claimed only
   for the six killed candidates. Stated, not papered over.
6. **The demand-side refuter (carried, enforced).** No statement reads
   the demand side as a theorem: s = 8 is the toy regime's CONSTANT; the
   corpus-reach side stays Run 884's keying + Run 886/901's classification.
   The dissolution demonstrated here is the FIXED-s reading only.
7. **The co-residency refuter (the crash guard — enforced).** No Lean
   build was launched at any point; the tau-pilot's lean.exe (PID 11012)
   was live at start, mid-pass, and at bank. The certification is STAGED
   with fire-ready files; the guard's cost is one session's delay, not a
   correctness cost.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters; s = 8 is a
CONSTANT and the scaled cells do not approach the super-polynomial demand.
Toy scale: measured n <= 24; the curve beyond 24 is priced by the boundary
statement (§6), not closed. The exact closures rest on the exhaustive |I|
census + Run 899's sound early stop (the same verification class as the
18/19/20/21/22 closures), with the declared equivalents anchored and
cross-checked as listed (tau_split: nine anchors; the inherited
instruments: Run 912's anchors re-freshened). The Lean certification is
STAGED, not green: the kernel checks + the axiom audit are the staged
build's, and until it fires the instances are emitted-and-checked (Python)
but not kernel-certified — stated as such everywhere. The killing receipts
at the scaled cells hold with room (tau 19-21), not with the toys'
tightness; the receipts cover the declared cap of candidates per width.
The N24 instance certifies the first-measured attainer (k = 20) per the
declared manifest rule; the nu = 21 attainer's receipts are banked. The
boundary claims name their mechanisms (§6): the census edge is binding,
the packing lane's kernel cap is not reachable, the tau lane is capped at
(17, 8) measured — no attribution by vibes. The demand side is Run 884's
keying + Run 886/901's classification, never a theorem; the corpus windows
are untouched. The completion-class mechanism, the lift lineages, the
A_max lane, and the seam question are untouched (out of Q71B's scope).
Prior cases: Runs 874b-908 per Run 912's list, plus 909, 912. This file
adds: the census extension to NINETEEN exact widths (k(23) = 20, k(24) =
21 — the first k >= 17 carriers at each new width named, with masks and
tau witnesses), the range table to 19 widths (the refuter quiet
throughout; room 1 at 23/24), the growth law's continuation WITH its
downward drift stated (2.0140 / 2.0127), the killing evidence at six
candidates in the banked receipt shape (with room; the zero-pad lift
lineage measured at 23→24), THE KERNEL CERTIFICATION BOUNDARY'S
PREDICTION in exact-pair form — (N*, S*) = (24, 8), the mechanism the
CENSUS edge, the packing lane's absent S-side, the tau lane's measured
(17, 8) cap — and the STAGED certification extended to five fire-ready
rungs (N20..N24, 56/56 fresh checks, the build plan timed, NO build
fired). TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session
stamps). Circle.

---

## THE SUMMARY (the deliverables)

- **K(23) = 20 EXACT, K(24) = 21 EXACT** (STATED: both EXACT — the sound
  UB-descending early stop closed both; 7/4 carriers measured, mean
  0.75/1.46 s; the tier asserts per width; the DP == DFS == split
  cross-checks green at four samples).
- **THE FIRST k >= 17 CARRIERS NAMED**: n = 23
  `10111011101110011100010` (|I| = 20, nu = 20 = 20+0, tau 20 exact,
  witness = the 20 singletons; two more nu = 20 attainers banked) —
  n = 24 `110101110111100111000010` (|I| = 20, nu = 21 = 20+1, the one
  multi [0,1], tau 21 exact, witness = the 20 singles + {0}) and the
  first-measured `101110111011100111000100` (nu = 20 — the 23-ceiling's
  zero-pad lift). Full receipts in `q71b_ladder_out.json`.
- **THE R(n) CHECK**: R(23) = 9, R(24) = 10 vs the ceilings 10/11 — the
  refuter QUIET at all 19 widths; the fit's extrapolation CONFIRMED
  (residuals −0.07/−0.01, no bend); the fixed-s proven floor −4/−5
  (slope −1.000 through ten points).
- **THE GROWTH LAW**: the ~2.02x law CONTINUES (accepted 4,592,362 /
  9,242,857) — with the ratio's downward drift stated (2.0187 → 2.0127
  over five transitions, ~−0.0015/width): sub-geometric holds, the
  accepted fraction easing toward stability.
- **THE KERNEL CERTIFICATION BOUNDARY'S PREDICTION**: (N*, S*) = (24, 8)
  demonstrated (pending the staged builds); the mechanism NAMED — the
  CENSUS edge (the 2^n machinery as instrumented: ftab ~1 GB and layer A
  ~279 s at n = 27; the full per-carrier census 19.2 d / 38.8 d at
  23/24; the exact closures predicted to extend to ~n = 26-28), NOT the
  kernel cap: the packing lane has no 2^n S-side (1,300/1,428 decides,
  O(1) rows, measured shallow) and the tau lane's cap is MEASURED at
  (17, 8) (allocation law: ~55.3 GB at 18 → ~918.6 GB at 24 vs the
  −M 32768 bite).
- **THE STAGED CERTIFICATION PLAN PER CANDIDATE**: all six killed
  candidates are Q54-certifiable in the packing form (their minimal-mask
  sets ARE the disjoint packing families; budgets 18-20); staged files
  Q71ScaledN23 (k = 20, budget 19) + Q71ScaledN24 (k = 20, budget 19,
  first-measured; the nu = 21 receipts banked, certifiable with no edit);
  the plan covers N20..N24 (5 × `lake env lean -M 32768`, ~15-25 min
  total predicted, one at a time, fired ONLY when no lean.exe runs).

Run artifacts: `scripts/q71b_ladder.py` (the census + killing + boundary +
staged emission), `scripts/q71_emit.py` (the banked emitter, reused
verbatim via import), `q71b_ladder_out.json`,
`q71b_ladder_registration.json`, `q71_ladder_n{23,24}_manifest.json`,
`Temp\opencode\q71b_ladder_20261208_160747.log` (the aborted first
attempt, kept) and `Temp\opencode\q71b_ladder_20261208_160817.log` (the
complete run, 281 s), `Temp\opencode\q71_stage\` (15 staged Lean files +
the N20..N24 build plan). NO LEAN BUILD FIRED (the crash guard: the
tau-pilot's lean.exe PID 11012 live throughout). NO P=NP OR P!=NP CLAIM —
the filters remain filters; the kernel is the arbiter; the circle turns.
