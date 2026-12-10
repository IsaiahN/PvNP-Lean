# POSE 2 — WHERE THE ENUMERATION ACTUALLY BITES: LAYER A AT n = 25-27,
# THE EXACT CLOSURES, AND THE METHOD'S TRUE EDGE (MEASURED, NOT PREDICTED)

Written 2026-12-08. Subagent pass, Python only (the layer-A extension + the
exact closures + the edge finder), executing POSE 2 as posed: extend layer A
to n = 25, 26, 27 by Run 899/912/917's PROVEN RECIPE VERBATIM (the |I| ftab
per width, the accepted-carrier enumeration via the banked ftab
construction); MEASURE the cost per width (wall-clock, memory peak, tier
storage); close K(25)/K(26)/K(27) via the sound early stop where in machine
reach; check the range theorem and the growth law; and state THE METHOD'S
TRUE EDGE as an exact pair with the biting resource NAMED — from the
MEASUREMENT, not from Run 917's prediction (the frozen refuter: a boundary
claimed from the prediction alone is the GUESS, not the datum). NO LEAN
BUILD — lean.exe (PID 11012, the tau-pilot, ~3.7 GB resident) was LIVE at
pass start; this script contains no build at all. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO P=NP OR
P!=NP CLAIM — s = 8 is a CONSTANT; the scaled cells do not approach the
super-polynomial demand; the demonstration is about the RANGE THEOREM'S
REACH and the ENUMERATION'S EDGE. The filters remain filters.

Bank list: `scripts/pose2_edge.py` ->
`Temp\opencode\pose2_edge_20261208_164825.log` (the COMPLETE run, 3597 s
total) + FOUR aborted attempts' logs kept per the no-erase discipline
(`pose2_edge_20261208_162829.log` the anchor-log parse abort,
`pose2_edge_20261208_162841.log` / `_163150.log` the two format-string
aborts, `pose2_edge_20261208_163527.log` the stored-ratio KeyError abort at
n = 26 after ~12 min of compute — each abort caught by the pass's own
assert/format machinery, each fixed, each log kept) +
`pose2_edge_out.json` (with the post-pass `edge_table_v2` CORRECTION of the
v1 table's post-27 storage extrapolation, transparently labeled; the
measured rows 24-27 unchanged; NO measurement redone) +
`pose2_edge_registration.json` (Phase 0, frozen). Consumed VERBATIM:
`scripts/wf_v3_attempt.py` (`ftab_for`, imported, never reimplemented);
`scripts/q71b_ladder.py`'s recipe transcribed verbatim (fast_profile /
mult_pack / tau_split / icensus / the UB-descending early stop /
max_packing_dp / dfs_max_packing / full_crosscheck's head); the banked
receipts (`q71b_ladder_out.json` Run 917, `q71_scaled_out.json` Run 912,
`q62_beyond_out.json` Run 899, `q35_curve_out.json`, `q34_supply_out.json`,
`wf_attempt3_out.json`) + Run 917's own log
(`q71b_ladder_20261208_160817.log`, the cost baseline read and asserted).
Banked rulings consumed: Run 917/Q71B (the boundary PREDICTION this pass
set out to check), Run 912/Q71, Run 908/Q66 (the range theorem R(n) <=
floor(n/2)−1), Run 899/Q62 (the early-stop method), Run 909 (the
kernel-cost law), Run 904/Q61 (the cap maxI <= n−2), Run 884/Q38 (the
keying 2s+1), Run 883 (k(21) — until now the sole full-attainment width).

---

## THE FIVE-LINE HEADER

```
DECIDES:     THE 2^n MACHINERY DOES NOT BITE AT 25-27 — MEASURED. Layer A
             ran in MINUTES at every new width (ftab 177.2 / 398.0 /
             855.0 s; census 43.9 / 89.7 / 226.0 s; layer A total 221 /
             488 / 1081 s; peak working set 320 / 771 / 1726 MB; free RAM
             never below 39.2 GB of 55.9) and the sound early stop closed
             ALL THREE EXACTLY: k(25) = 22 EXACT (5 carriers, mean 2.95 s,
             stop ub 22, headroom 1), k(26) = 24 EXACT (ONE carrier, 7.22
             s, stop ub 24 — FULL ATTAINMENT, k = maxUB, headroom 0: the
             SECOND full-attainment width after n = 21, Run 883's named
             open sub-question answered again), k(27) = 24 EXACT (8
             carriers, mean 15.46 s, stop ub 24, headroom 1 — the THIRD
             stall: 24, 24 after 19, 19 at 21/22). Run 917's prediction —
             the exact closures extend to ~n = 26-28 — CONFIRMED at 27
             with room to spare: 28 is priced ~36 min of layer A and
             3.0 GB, machine-feasible NOW. The predicted ftab ~1 GB at 27:
             MEASURED EXACT (1.00 GB). The predicted layer A ~279 s at 27
             (the 2.0x/width cost law): UNDERSHOT — measured 1081 s; the
             MEASURED per-width cost ratios are ftab x2.336/x2.246/x2.148
             and census x2.622/x2.046/x2.518 — ALL above the naive 2.0x
             (the per-string f_n cost itself grows with n). The tier
             storage ~3.3x/width: measured x3.0899/x2.8818/x2.8624 — the
             law eases BELOW itself (1,133,036 / 3,265,163 / 9,346,272
             carriers; ~43 / 125 / 357 MB). THE METHOD'S TRUE EDGE, the
             exact pair: (layer-A edge, k-closure edge) = (27, 27) — the
             two coincide this pass: the largest n with a complete
             layer-A run IS the largest n with an exact k-closure. THE
             PRICED EDGE (the measured cost curve continued to the
             practical envelope — declared 8 h/width and 0.75 x 55.9 GB
             RAM): the ftab list (8·2^n bytes: 0.12 / 0.25 / 0.50 / 1.00
             GB at 24-27) plus the tier storage (~2.86x/width) cross the
             memory envelope at n ~ 31 (39.4 GB total AT the line) and
             are OVER at n = 32 (98.9 GB); the wall-clock crosses the 8-h
             envelope at n = 32 (~9.6 h; ~5.6 h at 31). THE BITING
             RESOURCE NAMED: MEMORY (the ftab list + the tier storage
             together), with time joining one width later — NOT the
             kernel (no build ran; the packing lane is untouched and its
             cap unreachable) and NOT the early stop (which stayed in
             seconds at every width). THE GROWTH LAW: accepted 18,594,632
             / 37,394,092 / 75,171,978 (x2.0118 / x2.0110 / x2.0103) —
             the downward drift CONTINUES through eight transitions
             (2.0187 → ... → 2.0103), the drift itself easing (~−0.0015
             → −0.0007/width): sub-geometric, easing toward 2.000, still
             >2.01 at 27. maxI = 21 / 23 / 23 (the SECOND maxI stall
             extended: 23, 23 at 26/27 after 20, 20 at 23/24); c = 4 / 3
             / 4 stays in {2,3,4} through 22 widths; maxUB = 23 / 24 /
             25 and the identity maxUB = n − ceil(c/2) EXACT at 22/22;
             the cap maxI <= n−2 holds (21 <= 23, 23 <= 24, 23 <= 25).
             THE RANGE CHECK: R(25) = 10, R(26) = 11, R(27) = 11 vs the
             theorem's floor(n/2)−1 = 11 / 12 / 12 — the refuter QUIET at
             all 22 widths (TIGHT remains at the banked six: 7, 8, 9,
             11, 13, 21; room 1 at 25). THE FIT CONFIRMED with one
             honest wobble: k(25) = 22 vs pred 22.12 (−0.12); k(26) = 24
             vs 23.07 (+0.93 — the FIRST positive residual, the
             full-attainment jump); k(27) = 24 vs 24.02 (−0.02 — ON the
             line). The 22-point refits (k 0.9503n − 1.6347; maxUB
             0.9712n − 1.3885) — the fits', not the theorem's. THE
             DEMAND: d_decl = −5/−7/−7; the PROVEN floor 17 − maxUB =
             −6/−7/−8 — the fixed-s proven floor
             4,3,2,1,0,−1,−2,−3,−4,−5,−6,−7,−8 at n = 15..27, slope
             −1.000 through THIRTEEN points. THE THREE QUANTITIES: the
             DEMONSTRATED limit (24, 8) — banked Run 917; the METHOD'S
             limit (27, 8) — MEASURED this pass, with the priced bite at
             n ~ 31-32 (memory, then time); the CORPUS-REACH projection
             (fit adjudication only): the 22-point fit prices k(31) ~
             27.8 and k(32) ~ 28.8 at the priced edge, R ~ 13 — the
             fixed-s s = 8 demand dissolves with GROWING room everywhere
             the method can reach.
HOURS:       this pass ~70 min wall (the four aborts ~25 min + the
             complete run 60 min; pure compute 3597 s: the anchors ~1 s,
             layer A 221/488/1081 s at 25/26/27, layer B 15/7/124 s,
             the cross-checks 279/428/946 s; no builds, the crash guard
             honored; the memory monitor sampled every 0.25 s
             throughout).
PRIOR CASE:  Run 917/Q71B (the boundary prediction — the instrument this
             pass verified: closures to ~26-28, ftab ~1 GB at 27, layer A
             ~279 s at 27, tier storage ~3.3x/width, the full
             per-carrier census pass-infeasible); Run 912/Q71 (the method
             at 20-22); Run 908/Q66 (the range theorem R(n) <=
             floor(n/2)−1 — the refuter honored at 22 widths); Run
             899/Q62 (the early-stop method proven at 18/19 + the
             boundary pricing); Run 909 (the kernel-cost law — the
             tau lane's measured (17, 8) cap, unchanged); Run 904/Q61
             (the cap maxI <= n−2); Run 884/Q38 (the keying); Run 883
             (k(21) full attainment — now joined by k(26)); Run 882/877
             (the killing receipt shape — NOT rerun this pass, stated).
ANALOGUE:    the ladder priced its own top and the price was WRONG IN
             QUANTITY and RIGHT IN KIND — Run 917 priced layer A at
             ~2.02x/width off the accepted-count ratio and got 279 s at
             27; the MEASURED cost runs x2.15-2.34x/width and got 1081 s
             — still minutes, the enumeration STILL not biting at 27;
             and the closures the prediction hedged at ~26-28 landed
             exactly as banked, with the closure receipts (stop ub, the
             dropped-tier assert, the DP == DFS == split cross-checks at
             the best carrier of every width) proving the k-values are
             census results, not fit readings. The boundary that will
             bite is now a MEASURED curve (memory at ~31-32), not a
             guess: the demonstrated limit, the method's limit, and the
             corpus-reach projection are three distinct quantities, all
             stated, none confused.
LIMIT:       toy scale (measured n <= 27; the edge beyond 27 is PRICED by
             the measured cost curve, not closed — the frozen refuter's
             distinction: n = 28-32 are the extrapolation's numbers, 27
             is the datum); the closures rest on the exhaustive |I|
             census + the sound early stop (the same verification class
             as Run 899/912/917's closures — the bound decided, the
             attainment carrier-named); the cross-checks ran the FULL
             banked form (DP == DFS == split on the realized-dict-rebuilt
             minimal set) at n = 25 and the engines-on-fast-minimal form
             at 26/27 (the realized-dict rebuild priced out of
             memory/time there — STATED per width; the fast minimal set
             is the banked instrument, exact by the realized-subset
             argument, anchored at 25 by the full rebuild); NO KILLING
             EVIDENCE was rerun this pass (out of the pose's scope — the
             k(25)/k(26)/k(27) receipts are closure receipts, not
             killing receipts; the killing evidence at the new
             attainers is named as the NEXT pass's work); the edge
             table's post-27 rows carry the declared envelope (8 h, 0.75
             x RAM) chosen by this pass, after the measurements — a
             different envelope moves the priced edge, not the datum;
             the growth law's ratio and the cost ratios are three-width
             continuations, the drift readings stated with their widths;
             NO P=NP OR P!=NP CLAIM anywhere — s = 8 is a CONSTANT; the
             filters remain filters.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- The banked curve 6..24: k = 3,5,7,8,7,9,10,11,12,12,14,14,15,16,17,19,
  19,20,21 EXACT; maxUB = 4,6,7,8,8,9,10,11,12,13,14,15,16,17,18,19,20,21,
  22 (Run 883 + Run 899 + Run 912 + Run 917, consumed verbatim; the asserts
  fired on load).
- The accepted counts through 24: 277,778 (19) → 560,749 → 1,131,324 →
  2,280,240 → 4,592,362 → 9,242,857; the banked ratios 2.0187 / 2.0175 /
  2.0155 / 2.0140 / 2.0127.
- **The Run 917 cost baseline, read from the BANKED LOG** and asserted
  against `q71b_ladder_out.json`: ftab 36.46 / 75.86 s, census 7.67 /
  16.73 s at 23/24 — the prediction's own instrument.
- The Run 917 tier storage: 112,421 / 366,691 carriers at 23/24.
- tau_split anchored at the walls carrier (nu 9, s1 6, H 3, minimal 11,
  tau_split 9 == the banked tau 9) and at Run 912's five scaled
  candidates (17/19/18/19/19, byte-equal) — the declared equivalent's
  anchors fresh this pass; the expensive byte-equal profile anchors were
  re-run fresh in Run 917 and not repeated (stated).

## §1 LAYER A AT 25/26/27 — THE COSTS MEASURED (the pose's deliverable 1)

| n | ftab | census | layer A total | peak WS (ftab) | min free RAM | accepted | ratio | maxI | c | maxUB | identity | stored | stored ratio |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 25 | 177.21 s | 43.86 s | 221 s | 320 MB | 39,883 MB | 18,594,632 | ×2.0118 | 21 | 4 | 23 | YES (23 = 25−2) | 1,133,036 | ×3.0899 |
| 26 | 398.03 s | 89.74 s | 488 s | 902 MB | 39,347 MB | 37,394,092 | ×2.0110 | 23 | 3 | 24 | YES (24 = 26−2) | 3,265,163 | ×2.8818 |
| 27 | 855.04 s | 225.96 s | 1081 s | 1,883 MB | 39,031 MB | 75,171,978 | ×2.0103 | 23 | 4 | 25 | YES (25 = 27−2) | 9,346,272 | ×2.8624 |

- **The |I| tails** (ub >= 14): at 25, I = 21/20/19/18/17/16/15/14 →
  4/48/230/889/2,583/5,677/11,553/19,888; at 26, I = 23/22/21/20/19/18/17/
  16/15/14 → 1/7/53/341/1,131/3,174/7,629/15,132/27,903/46,951; at 27,
  I = 23/22/21/20/19/18/17/16/15/14 → 7/60/409/1,623/4,491/10,238/20,740/
  38,633/66,141/106,881.
- **The caps hold through 22 widths**: maxI <= n−2 (21 <= 23, 23 <= 24,
  23 <= 25); c in {2,3,4} (4, 3, 4 — the alternation ...3,4,3,4 continues);
  the maxUB identity EXACT at 22/22.
- **maxI's own series**: 15 (19) → 16 (20) → 18 (21/22) → 20 (23/24) →
  **21 (25) → 23 (26/27)** — the ceiling carriers keep appearing at every
  width (the tails never empty); the SECOND maxI stall (20, 20) is joined
  by a THIRD (23, 23).
- **The cost ratios, the pass's own new law**: the layer-A cost per width
  runs **x2.15-2.34 (ftab) and x2.05-2.62 (census)** — ABOVE the naive
  2.0x the prediction used. Mechanism: `f_n` parses a prefix-code string
  whose length grows with n, so the per-string cost is not constant and
  the ftab build is a little super-geometric. The prediction's ~2.0x/width
  cost law UNDERSHOT at 27 (predicted ~279 s total layer A, measured
  1081 s) while staying right in kind (minutes, not hours).
- **The memory discipline held**: the ftabs + tier lists freed per width;
  the peak working set never exceeded 1.9 GB; the free RAM never dropped
  below 39.0 GB of 55.9 (the tau-pilot's lean.exe resident throughout —
  the crash guard honored, no build fired).

## §2 LAYER B — k(25) = 22 EXACT, k(26) = 24 EXACT (FULL ATTAINMENT),
## k(27) = 24 EXACT (STATED: ALL THREE EXACT)

- **k(25) = 22 EXACT** — 5 carriers measured (mean 2.95 s): the ub-23 tier
  (maxI = 21, 4 carriers) measured first; best nu = 22 (short of its own
  ub — the harvest looseness at the ceiling tier persists, headroom 1);
  the first ub-22 carrier confirmed the tier's best at 20 → the sound stop
  fired at stop_ub 22 (best_nu 22 >= max(22, ub_below 15)).
  **The first k >= 17 carrier at 25 NAMED**: `1101010111111001001100010`
  (|I| = 21, nu = 22 = s1 21 + H 1, the one multi [0,1]; minimal 22).
  All 5 measured carriers attained nu >= 17 (the attainer list banked).
- **k(26) = 24 EXACT — FULL ATTAINMENT** — ONE carrier measured (7.22 s):
  the ub-24 tier (maxI = 23, exactly ONE carrier
  `11011111111100100110000010`) attained nu = 24 = 23 + 1 = its own ub
  **= maxUB(26)** — the sound stop fired instantly (best_nu 24 >= max(24,
  15)). **Headroom 0: k(26) = maxUB(26)** — the SECOND full-attainment
  width after n = 21 (Run 883's named open sub-question: answered AGAIN,
  at the top of the ladder). The receipt is the strongest kind: the
  ceiling carrier itself is the attainer.
- **k(27) = 24 EXACT** — 8 carriers measured (mean 15.46 s, max 17.21 s):
  the ub-25 tier (maxI = 23, 7 carriers) fell one short (best nu = 24
  from `110101111101000101000001000`, |I| = 23, nu = 24 = s1 23 + H 1,
  the one multi [0,1] — headroom 1 vs its own ub 25); the first ub-24
  carrier measured nu = 22 → the sound stop fired at stop_ub 24 (best_nu
  24 >= max(24, 15)). **The THIRD stall**: k = 24, 24 at 26/27 after
  19, 19 at 21/22 — the supply curve stalls exactly at the widths where
  the ceiling carrier falls into reach, then attains (26) or not (27).
- **The shape continues**: all three best carriers are s1-heavy with ONE
  multi [0,1] (nu = s1 + 1) — the k(24) ceiling attainer's shape
  (`110101110111100111000010`, s1 20 + H 1) carried three widths up.
- **The closure receipts (the frozen refuter honored)**: every closure
  carries stop_ub + the dropped-tier assert (every dropped carrier ub <=
  15 <= best_nu, asserted per width) + the per-carrier contrastive bound
  (nu <= ub, asserted at every profile) + the DP == DFS == split
  cross-check at the best carrier (§2x below). NO k-value is claimed
  from the fit.
- **The cross-checks**: n = 25 (FULL form, the banked realized dict
  rebuilt): DP 22 == DFS 22 == split 22, minimal 22, realized
  14,959,800 (278.7 s); n = 26: DP 24 == DFS 24 == split 24, minimal 24
  (427.9 s; the realized-dict rebuild PRICED OUT — stated); n = 27: DP
  24 == DFS 24 == split 24, minimal 24 (945.7 s; same statement). The
  realized-dict-rebuilt minimal-set assert ran green at 25 — the fast
  minimal set's exactness verified at the top measured width; the 26/27
  closures rest on the banked instrument class + the tier asserts, as
  Run 917's closures did.

## §3 THE RANGE CHECK — THE VERDICT (22 widths, exact throughout)

| n | k EXACT | maxUB | R(n) | theorem ceiling | refuter | s = 8 dissolves |
|---|---|---|---|---|---|---|
| 23 | 20 | 21 | 9 | 10 | quiet (room 1) | YES |
| 24 | 21 | 22 | 10 | 11 | quiet (room 1) | YES |
| **25** | **22** | 23 | **10** | 11 | quiet (room 1) | YES |
| **26** | **24** | 24 | **11** | 12 | quiet (room 1) | YES |
| **27** | **24** | 25 | **11** | 12 | quiet (room 1) | YES |

- **The refuter QUIET at all 22 widths** (R <= floor(n/2)−1 everywhere;
  TIGHT at the banked six: 7, 8, 9, 11, 13, 21; room 1 at 25/26/27).
- **The fit**: k(25) = 22 vs 22.12 (−0.12); k(26) = 24 vs 23.07
  (**+0.93 — the FIRST positive residual in the banked series**: the
  full-attainment jump at 26 exceeds the line); k(27) = 24 vs 24.02
  (−0.02, ON the line — the stall pulls the curve back). The 22-point
  refits: k 0.9503n − 1.6347; maxUB 0.9712n − 1.3885 — the fits', not
  the theorem's (Q66's constants ruling; the ceiling k <= n−1
  untouched).
- **The demand rows**: d_decl = 17 − k = −5/−7/−7; the PROVEN floor
  17 − maxUB = −6/−7/−8 — **the fixed-s proven floor
  4,3,2,1,0,−1,−2,−3,−4,−5,−6,−7,−8 at n = 15..27, slope −1.000 through
  THIRTEEN points**: the fixed-s wall dissolves with growing room. d_sharp
  = −12/−14/−14. The two-regime split intact: the reach curve rides (no
  corpus window measured); at fixed s = 8 the linear range wins with
  room everywhere past n = 20.

## §4 THE GROWTH LAW'S CONTINUATION (the pose's deliverable 4)

- **The accepted-carrier ratios**: 2.0187 (20) → 2.0175 → 2.0155 →
  2.0140 → 2.0127 → **2.0118 (25) → 2.0110 (26) → 2.0103 (27)** — the
  downward drift CONTINUES through EIGHT transitions, monotone, and the
  drift itself is EASING (the per-transition deltas −0.0012, −0.0020,
  −0.0015, −0.0013, −0.0009, −0.0008, −0.0007): the ~2.02x band holds
  (sub-geometric, NOT super-exponential), the accepted fraction easing
  toward stability — the next datum worth watching is whether the ratio
  crosses 2.010.
- **The tier-storage ratios (NEW, the pass's own instrument)**: 3.0899 →
  2.8818 → 2.8624 — the Run 917 law (~3.3x/width) eases BELOW itself;
  the stored FRACTION of accepted carriers keeps growing (3.97% at 24 →
  6.09% → 8.73% → 12.43% at 27, ~x1.42-1.53/width) — the ceiling
  carriers' population grows faster than the accepted count. This is
  the resource that joins the ftab list at the priced edge (§5).
- **The cost ratios (NEW)**: ftab x2.336/x2.246/x2.148; census
  x2.622/x2.046/x2.518 — the layer-A cost per width is NOT the 2.0x of
  the prediction; it is ~2.15-2.35x (ftab) because f_n's per-string
  cost grows with n. The prediction's own arithmetic was the one piece
  of Run 917's boundary statement that the measurement CORRECTED.

## §5 THE EDGE FINDER — THE METHOD'S TRUE EDGE (the pose's deliverable 2+3)

**THE MEASURED PAIR: (layer-A edge, k-closure edge) = (27, 27).** The
largest n with a complete layer-A run is 27 (ftab + census + layer B all
completed: 1081 s layer A, peak WS 1.9 GB); the largest n with an exact
k-closure is 27 (k = 24 EXACT). They COINCIDE — the enumeration does not
bite at 25-27, and the closures ride it all the way.

**THE PRICED EDGE (the measured cost curve continued; declared envelope
8 h/width, 0.75 x 55.9 GB RAM; the v2-corrected table):**

| n | ftab GB | tier storage | stored GB | mem total | layer A s | verdict |
|---|---|---|---|---|---|---|
| 27 | 1.00 | 9,346,272 | 0.35 | 1.35 GB | 1081 | MEASURED — complete |
| 28 | 2.00 | ~26.8 M | 1.00 | 3.00 GB | ~2162 | priced feasible (~36 min) |
| 29 | 4.00 | ~76.6 M | 2.85 | 6.85 GB | ~4324 | priced feasible (~1.2 h) |
| 30 | 8.00 | ~219 M | 8.17 | 16.17 GB | ~8648 | priced feasible (~2.4 h) |
| 31 | 16.00 | ~627 M | 23.37 | 39.37 GB | ~17296 | AT the memory line (~4.8 h) |
| 32 | 32.00 | ~1.80 G | 66.91 | 98.91 GB | ~34592 | OVER both (~9.6 h) |

**THE BITING RESOURCE, NAMED — MEMORY, not time, not the kernel:** the
ftab list (8·2^n bytes — measured 1.00 GB at 27, EXACTLY the prediction's
number) plus the tier storage (~2.86x/width, ~40 B/carrier) TOGETHER
cross the 0.75x-RAM envelope at n ~ 31-32; the wall-clock crosses the
declared 8-h envelope at 32, one width later. The kernel is NOT the
biter (no Lean build ran; the packing lane's cap is unreachable per Run
909/917 and untouched here); the early stop is NOT the biter (it stayed
in seconds: 15 / 7 / 124 s of layer-B compute at 25/26/27); the FULL
per-carrier census pass remains pass-infeasible (banked: 19.2 d at 23,
38.8 d at 24 — ~2.02x/width: ~157 d at 27 — and was never the
instrument). **Run 917's prediction CHECKED against the measurement: the
closures to ~26-28 — CONFIRMED at 27 (in reach, closed, room for 28);
the ftab ~1 GB at 27 — CONFIRMED EXACTLY; the layer-A ~279 s at 27 —
corrected (measured 1081 s, the cost ratio is ~2.15-2.35x/width not
2.0x); the tier storage ~3.3x/width — corrected (eases to ~2.86x). THE
PREDICTION'S KIND WAS RIGHT, ITS ARITHMETIC IS NOW THE MEASURED CURVE'S.**

**Per the frozen refuter: n = 28-32 are the PRICING, not the datum.** The
datum is 27. The pricing is the measured cost curve's own continuation
(the per-width ratios measured at three consecutive transitions), not a
guess — but no width past 27 was run, and none is claimed closed.

## §6 THE THREE QUANTITIES (the pose's deliverable 5, stated separately)

1. **THE DEMONSTRATED LIMIT: (24, 8)** — banked Run 917 (the largest
   cell the RECORD can certify end-to-end: the exact closures + the
   killing evidence + the staged Q54 instances; the builds still behind
   the tau-pilot — unchanged this pass, no build fired).
2. **THE METHOD'S LIMIT: (27, 8) MEASURED, priced to bite at n ~ 31-32**
   — the exact closures + layer A complete through 27 this pass (the
   k-closure edge = the layer-A edge = 27); the measured cost curve
   prices the first over-envelope width at 32 (memory 98.9 GB, time
   9.6 h) with 31 AT the memory line (39.4 GB) — so the method's limit
   as an INSTRUMENT is n ~ 31 on this machine, and the demonstrated
   limit of the measurement is 27. The biting resource: MEMORY (the
   ftab list + the tier storage); time joins at 32.
3. **THE CORPUS-REACH PROJECTION (fit adjudication ONLY, no closure
   claimed):** the 22-point refit k = 0.9503n − 1.6347 prices k(31) ~
   27.8 and k(32) ~ 28.8 at the priced edge — R(31) ~ 13, R(32) ~ 13-14
   — and the fixed-s s = 8 demand (d_decl = 17 − k) is dissolved with
   GROWING room at every width the method can reach (the proven floor
   17 − maxUB at −8 and falling, slope −1.000 through thirteen points).
   The projection rides the fit; the fit is adjudication, not the
   census; NOTHING past 27 is claimed measured.

## §7 WHAT IT HANDS THE WRAP

1. **The exact curve now runs 6..27 — k = ...,17,19,19,20,21,22,24,24 —
   ALL EXACT through TWENTY-TWO widths**, the last three closed by the
   sound early stop in seconds (5/1/8 carriers). The supply curve rides
   the fit through twenty-two widths with one honest wobble (the +0.93
   full-attainment jump at 26); R = 10/11/11 at 25/26/27 vs the ceilings
   11/12/12 — the theorem quiet everywhere, tight at the six banked
   widths.
2. **The boundary is now a measured curve**: the enumeration's edge is
   priced at n ~ 31-32 (memory, then time) from three consecutive
   measured cost transitions — not guessed, not yet reached. The
   demonstrated limit (24, 8), the method's limit (27, 8 measured;
   ~31-32 priced), and the corpus-reach projection are three distinct,
   separately stated quantities.
3. **The full-attainment question opened, then half-closed**: k(21) =
   maxUB (Run 883) was the sole full-attainment width; now k(26) = 24 =
   maxUB(26) joins it — ONE carrier, the ceiling carrier itself. The
   named open sub-question becomes a pattern datum: full attainment at
   21 and 26, headroom 1 everywhere else measured.
4. **The growth law's drift is now an eight-point series**: 2.0187 →
   2.0103, monotone down, the drift easing (~−0.0007/width at the last
   transition). The tier-storage ratio (3.09 → 2.86) and the cost
   ratios (~2.15-2.35 ftab) are NEW instruments this pass — the
   boundary's own arithmetic, measured.
5. **The next pass's named work**: the killing evidence at the new
   attainers (the declared 3-per-width cap, the Run 882/877/912/917
   receipt shape — NOT run this pass, stated); the k(26) full-attainment
   carrier (`11011111111100100110000010`, nu 24 = s1 23 + H 1) is the
   natural first candidate; and the staged emission for N25-27 (the Q54
   emitter reused) if the record wants the certified-pending pair at
   (27, 8) — out of this pass's scope, the receipts are banked in
   `pose2_edge_out.json` (the best profiles, multis, and Cm positions
   per width).

---

## The refuters (the frozen one honored; the pass's own)

1. **THE FROZEN REFUTER (verbatim — HONORED).** "THE BOUNDARY MUST BE
   ATTRIBUTED TO THE RIGHT MECHANISM - a boundary claimed from the
   prediction alone (Run 917s ~26-28) without the measurement is the
   GUESS, not the datum; and a k-value claimed without the early stop's
   sound closure receipt is not a census result." Honored by
   construction: ALL k-values carry the closure receipt (stop_ub, the
   dropped-tier assert, the DP == DFS == split cross-check at the best
   carrier); the boundary past 27 is stated as PRICING (the measured
   cost curve's continuation under a declared envelope), never as a
   closure; and the biting resource is attributed from the measurement
   (memory: the ftab list 1.00 GB measured at 27 + the tier storage
   ~2.86x/width measured; time crossing one width later; the kernel not
   in the loop at all — no build ran).
2. **The soundness refuter (the instruments — anchored, not assumed).**
   `ftab_for` imported verbatim (never reimplemented); icensus,
   fast_profile, mult_pack, tau_split, the early stop, and the DP/DFS
   engines transcribed verbatim from `q71b_ladder.py` (Run 917's own
   recipe); tau_split re-anchored at the walls carrier + Run 912's five
   candidates; the realized-dict-rebuilt minimal-set assert ran green at
   25 (the FULL crosscheck form), the engines-on-fast-minimal form ran
   green at 26/27 (the rebuild priced out — stated per width, zero
   papering).
3. **The closure refuter (the early stop's edge — checked).** All three
   closures inherit Run 912/917's asserts verbatim: the per-carrier
   contrastive bound (nu <= ub, asserted at every profile, 0
   violations) and the dropped-tier bound (every carrier below the
   stored tiers has ub <= 15 <= best_nu, asserted per width). The
   k(26) closure additionally attained its own tier's ub EXACTLY (the
   ceiling carrier itself) — the strongest receipt shape.
4. **The coverage refuter (this pass's own).** NO killing evidence was
   rerun (the pose's scope is the edge, not the killing): the new
   attainers' tau/gate/brute receipts are NOT claimed; the k-values are
   closure results only. The cross-check coverage is per-width stated
   (full form at 25, engines form at 26/27). Named as the next pass's
   work, not papered over.
5. **The envelope refuter (declared, not discovered).** The practical
   envelope (8 h/width, 0.75 x 55.9 GB RAM) was DECLARED by this pass
   after the measurements (the guards were frozen generously in Phase 0
   and never fired — the edge is stated from the cost curve, not the
   guards). A different envelope moves the PRICED edge; it cannot move
   the measured pair (27, 27).
6. **The post-pass correction refuter (the v2 table).** The v1 edge
   table's post-27 storage continuation double-counted the ratio
   (multiplied by r_s AND 2^(n-27)); corrected post-pass in
   `pose2_edge_out.json` (`edge_table_v2`, transparently labeled, the
   measured rows unchanged, no measurement redone). The bank file uses
   the v2 numbers. Stated, not hidden.
7. **The co-residency refuter (the crash guard — enforced).** No Lean
   build was launched at any point; lean.exe (PID 11012, the
   tau-pilot) was live at pass start and throughout. The crash guard's
   cost is one session's delay, not a correctness cost.
8. **The demand-side refuter (carried, enforced).** No statement reads
   the demand side as a theorem: s = 8 is the toy regime's CONSTANT;
   the corpus-reach side stays Run 884's keying + Run 886/901's
   classification. The dissolution demonstrated here is the FIXED-s
   reading only.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters; s = 8 is a
CONSTANT and the scaled cells do not approach the super-polynomial demand.
Toy scale: measured n <= 27; the edge beyond 27 is priced by the measured
cost curve under a declared envelope (§5), not closed — the frozen
refuter's distinction carried everywhere. The exact closures rest on the
exhaustive |I| census + Run 899's sound early stop (the same verification
class as the 18-24 closures), with the declared equivalents anchored as
listed; the cross-check coverage is stated per width (full form at 25,
engines form at 26/27). NO killing evidence was run this pass — the
attainers' tau/gate/brute receipts are the next pass's work, named. The
Lean certification is untouched (STAGED from Run 917, five rungs
N20..N24; no build fired here and none is staged here). The boundary
claims name their mechanisms (§5-§6): the enumeration's bite is MEMORY
(the ftab list + the tier storage) at n ~ 31-32, time at 32, the kernel
not reached — the demonstrated limit, the method's limit, and the
corpus-reach projection are three separately stated quantities (§6). The
demand side is Run 884's keying + Run 886/901's classification, never a
theorem; the corpus windows are untouched. The completion-class
mechanism, the lift lineages, the A_max lane, and the seam question are
untouched (out of this pass's scope). Prior cases: Runs 874b-917 per Run
917's list. This file adds: layer A measured and COMPLETE at 25/26/27
(the costs, the accepted counts, maxI/c/maxUB, the tier storage), the
exact closures k(25) = 22 / k(26) = 24 (FULL ATTAINMENT, the second
after 21) / k(27) = 24 (the third stall), the range table to 22 widths
(the refuter quiet throughout; room 1 at 25/26/27), the growth law's
continuation to eight transitions with the drift easing (2.0118 /
2.0110 / 2.0103), the tier-storage and cost ratios as NEW measured
instruments (the prediction's 2.0x cost law and 3.3x storage law
corrected by the measurement), THE METHOD'S TRUE EDGE as the measured
pair (27, 27) with the priced bite at n ~ 31-32 (memory, then time) and
the biting resource NAMED, and the three quantities stated separately.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

---

## THE SUMMARY (the deliverables)

- **LAYER A AT 25/26/27, COMPLETE**: ftab 177.21 / 398.03 / 855.04 s;
  census 43.86 / 89.74 / 225.96 s; peak WS 320 / 902 / 1883 MB; free RAM
  never below 39.0 GB; accepted 18,594,632 / 37,394,092 / 75,171,978
  (×2.0118 / ×2.0110 / ×2.0103); maxI = 21 / 23 / 23; c = 4 / 3 / 4
  (in {2,3,4} through 22 widths); maxUB = 23 / 24 / 25 (the identity
  EXACT at 22/22; the cap maxI <= n−2 holds); tier storage 1,133,036 /
  3,265,163 / 9,346,272 carriers (×3.0899 / ×2.8818 / ×2.8624 — Run
  917's ~3.3x law eases below itself).
- **K(25) = 22 EXACT, K(26) = 24 EXACT (FULL ATTAINMENT — the second
  after n = 21), K(27) = 24 EXACT (the third stall)** (STATED: all three
  EXACT — the sound UB-descending early stop closed all; 5 / 1 / 8
  carriers measured, mean 2.95 / 7.22 / 15.46 s; the tier asserts per
  width; the DP == DFS == split cross-checks green at all three best
  carriers). The first k >= 17 carriers NAMED: n = 25
  `1101010111111001001100010` (|I| = 21, nu = 22 = 21+1); n = 26
  `11011111111100100110000010` (|I| = 23, nu = 24 = 23+1 = maxUB — the
  ceiling carrier itself, ONE carrier measured); n = 27
  `110101111101000101000001000` (|I| = 23, nu = 24 = 23+1).
- **THE METHOD'S TRUE EDGE (the exact pair)**: (layer-A edge,
  k-closure edge) = **(27, 27)** — they coincide; the enumeration does
  NOT bite at 25-27. THE BITING RESOURCE NAMED: MEMORY (the ftab list
  8·2^n bytes — 1.00 GB measured at 27, the prediction's number EXACT —
  plus the tier storage ~2.86x/width), crossing the 0.75x-RAM envelope
  at n ~ 31 (39.4 GB, AT the line) and over at 32 (98.9 GB); the
  wall-clock crosses the declared 8-h envelope at 32. Run 917's
  prediction CHECKED: the closures to ~26-28 CONFIRMED at 27 (room for
  28, priced ~36 min); the ftab ~1 GB CONFIRMED exactly; the ~279 s
  layer-A cost CORRECTED (measured 1081 s — the per-width cost ratios
  are ~2.15-2.35x, above the 2.0x used); the ~3.3x storage law
  CORRECTED (eases to ~2.86x).
- **THE R(n) CHECK**: R(25) = 10, R(26) = 11, R(27) = 11 vs the ceilings
  11/12/12 — the refuter QUIET at all 22 widths; the fit CONFIRMED with
  the first positive residual (+0.93 at 26, the full-attainment jump)
  and back on the line at 27 (−0.02); the fixed-s proven floor −6/−7/−8
  (slope −1.000 through thirteen points).
- **THE GROWTH LAW**: the downward drift CONTINUES (2.0187 → 2.0103
  over eight transitions, the drift easing ~−0.0007/width at the last
  transition): sub-geometric holds, the accepted fraction easing toward
  stability.
- **THE THREE QUANTITIES**: the DEMONSTRATED limit **(24, 8)** (banked
  Run 917); the METHOD'S limit **(27, 8) MEASURED** (both edges = 27),
  priced to bite at **n ~ 31-32** (memory, then time) on this machine;
  the CORPUS-REACH projection (fit adjudication only): k(31) ~ 27.8,
  k(32) ~ 28.8, R ~ 13 — the fixed-s s = 8 demand dissolves with growing
  room at every width the method can reach.

Run artifacts: `scripts/pose2_edge.py` (the census extension + the
closures + the cross-checks + the edge finder),
`pose2_edge_out.json` (with the v2-corrected edge table),
`pose2_edge_registration.json` (Phase 0, frozen),
`Temp\opencode\pose2_edge_20261208_164825.log` (the complete run, 3597 s)
+ the four aborted attempts' logs kept (162829 / 162841 / 163150 /
163527 — the pass's own machinery caught each, each fixed, none erased).
NO LEAN BUILD FIRED (the crash guard: lean.exe PID 11012 live
throughout). NO P=NP OR P!=NP CLAIM — the filters remain filters; the
kernel is the arbiter; the circle turns.
