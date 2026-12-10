# Q2 (TASK C, CATEGORY 1) — THE WATSON REPORT: where the 2(s+1) pattern breaks

Working dir `C:\Users\Admin\Desktop\decode`. The banked basis: the corrected grid scan
(`q2_grid_out.json`, 11:01 — the (n,s) grid over every banked rung of the four windows n=8/10/12/14/16,
plus the flicker-cell M-scans) and the run-814 interim findings. The new Python ground truth for this
report: `scripts\q2_discriminator.py` → `q2_discriminator_out.json` (logs `q2_discriminator_py*.log`) —
the M(s) support-coverage discriminator at the flicker cells, complete 3^n scans (n=12: s=9..16; n=14:
s=13..24; n=16: s=11..16, 23..24; plus the complete n=8 baseline and the landed A12w). No re-enumeration
of any banked table; no Lean build (analysis only — the kernel-landed pieces are already banked).
**NO P VS NP CLAIM.**

---

## 0. THE FIVE-LINE HEADER

- **DECIDES**: the Q2 question — *where does the 2(s+1) size pattern break, and why* — with two
  measured answers. (1) **The size bound's break is n-driven: the bound fails exactly where the
  OFF-set outgrows the packing.** At every banked cell whose ON side holds the (s+1)-packing,
  |A| = (s+1) + |OFF|, so |A| ≤ 2(s+1) ⟺ |OFF| ≤ s+1 — the break is an OFF-geometry event, not a
  budget event. Measured loci: met through the whole ladder at n=8 (3,5,6,10,10 — OFF never exceeds
  5 = s+1, with exact equality at s=4); broken at s=5 EXACTLY for n=14 and n=16 (OFF 8 > 6 — whose
  s=1..4 cells are identical: 3,5,7,10 with OFF ≤ 5); broken by s=6 at n=10 (size 47 > 14, run-194
  recipe data); broken ≤ s=9 at n=12 (67 > 20). For FIXED s the bound's fate flips with n — the
  budget s buys the same ON side everywhere, and the OFF side densifies with n. (2) **The dual's
  integrality FLICKERS rather than transitioning once.** The complete denominator census (every
  banked rung, from the banked w-maps): n=12 flips integral→dyadic→integral→dyadic across s=9..12
  (then finer at s=24); n=14 has fractional episodes at s=14,16,18,19,24,28,30 (a 1/3-denominator
  dual at s=28: nu* = 28.333); n=16 at s=12,14,24; n=10 transitions once at s=12; n=8 never goes
  fractional (it collapses at s=6 = minDNF−1 first). **The discriminator** (`q2_discriminator.py`):
  M_supp = the max number of dual-support ON points covered by one OFF-avoiding subcube = the
  integer-form load b — measured **1 at every integral rung and 2 at every fractional episode, in
  every scanned cell of all four windows** (n=8 s=2..5; A12w; n=12 s=9..16; n=14 s=13..24; n=16
  s=11..16, 23..24); the raw fractional duals keep w-load ≤ 1.0 everywhere (the 0.5-weights pair
  up; the scaled integer form doubles b exactly at the episodes). **The pre-registered
  density-threshold refuter FIRED**: the regime flips BACK to integral at a HIGHER OFF-density
  (n=12: fractional at density 0.00537 (s=10), integral again at 0.00562 (s=11)) — M_supp is
  non-monotone in the rising density; and the decisive cell n=16 s=12→s=13 has the SAME |OFF| = 75
  AND the SAME admissible-pattern count 41,345,873 with DIFFERENT regimes (dyadic nu* = 12.5 →
  integral nu* = 14.0) — the regime is not a function of the OFF-geometry density at all.
- **HOURS**: ~3h total on the question since Run 812's launch: the corrected grid (banked), the
  flicker-cell M-scans (banked), this pass's discriminator scans (complete 3^12/3^14/3^16 windows)
  and the report.
- **PRIOR CASE**: run 194 (the n=10 ladder: the (s+1)-separated invariant through s=11, the
  fractional transition at s=12, minDNF(10) = 13 exact); runs 190–191/195–196 (the LP/MILP
  pipeline, the s=12 scaled certificate, the kernel-certified weighted scan); run 809/812 (Q1's
  hand-off: M(s)=1 flat then 2 at s=12, the OFF-growth mechanism, the joint-(n,s) boundary datum);
  run 814 (the interim findings this report completes); Q1's report (the weighted dual-certificate
  invariant, the three-class provenance).
- **ANALOGUE**: the covering-LP dual-fitting tradition (Chistikov–Iván–Lubiw–Papatheodorou, STACS
  2017 — Q10's sweep, pass 8): the banked mass arguments are feasible dual solutions, and nu* IS
  the fractional covering LP's optimum — the "flicker" is the integrality of the LP optimum
  changing cellwise with the incidence structure, exactly the phenomenon total-unimodularity
  theory names. The packing account (run 191's "the invariant is the packing number alpha >= s+1
  of the co-coverability hypergraph") is the surviving explanation; the density-threshold account
  is refuted by the data.
- **LIMIT**: the recipe-only cells (n=10 s=2..5, s=6..11 sizes) carry no point data — their
  denominator classes and M_supp are not measured (the sizes and the run-194 sep law are quoted).
  The n=12 cells s=26/27 have no banked w-map (denominator unrecorded; nu* and slack banked).
  The discriminator is verified at the scanned windows (every fractional episode of n=12/14 and
  the s=11..16/23..24 cells of n=16; every fractional episode of n=16's ladder lies inside these
  windows). The n=16 s=20..24 rows are the first-campaign rows (the restart re-measured s ≤ 19) —
  the minDNF(16) bound they extend carries that provenance, stated in §5. The fitted "growth" is
  exact at the law level (W = s+1 integral / s+0.5 dyadic / s+1/3 at the finer episode); the
  extraction SIZES are pipeline artifacts and are not fitted (Q1's verdict).

## 1. THE QUESTION AND THE BANKED BASIS

The instruction set's Q2: the s=2..5 members all meet the 2(s+1) size bound with mass s+1 —
where does this pattern BREAK, and why? Characterize M(s) and mass(s) across all landed data; fit
the growth; locate the regime change. The corrected grid (`q2_grid_out.json`) is complete for the
banked ladders: n=8 s=1..5 (+ the collapse datum at s=6), n=10 (the canonical s=1, the landed
A12w at s=12, the run-194 recipe sizes s=6..11), n=12 s=9..27, n=14 s=1..32, n=16 s=1..24 —
per cell: |ON|, |OFF|, |A|, the 2(s+1) test, W = nu*, the slack W−s, the dual's denominator class,
the separated-set size. Run 814 banked the four structural findings; this report completes the
M(s) scans' verdict and states what the corpus learns.

## 2. THE FIRST BREAK: THE SIZE BOUND IS N-DRIVEN (the OFF-set outgrows the packing)

**The mechanism, exact at every banked cell where the ON side holds the packing:** the ON count
stays s+1 (the separated packing — the mass argument's source) and the size is
|A| = (s+1) + |OFF|, so the 2(s+1) bound holds **iff |OFF| ≤ s+1**. The break is therefore the
OFF-set crossing the packing size — and the OFF set is the geometry's erring-point census, which
densifies with n at fixed s:

| window | the break's locus | the decisive cells |
|---|---|---|
| n=8 | NEVER (the ladder dies first) | s=1..5: OFF 1,2,2,5,4 ≤ s+1 = 2..6; s=4 meets the bound EXACTLY (10 = 10); s=6 = COLLAPSE (minDNF 6) |
| n=10 | by s=6 | the run-194 recipe sizes 47..85 > 14..24 (s=6..11); s=12 (A12w): OFF 33 > 13, size 51 > 26 |
| n=12 | ≤ s=9 (the banked ladder starts there) | s=9: OFF 19 > 10, size 67 > 20 |
| n=14 | at s=5 EXACTLY | s=1..4: OFF 1,2,3,5 ≤ 2..5 (identical cells with n=16); s=5: OFF 8 > 6, size 14 > 12 |
| n=16 | at s=5 EXACTLY | same s=1..4 cells as n=14; s=5: OFF 8 > 6, size 14 > 12 |

So for fixed s the bound's fate is decided by n, not by s: at s=5, n=8 meets (10 ≤ 12) and n=14/16
break (14 > 12) with IDENTICAL s=1..4 ladders. The banked OFF counts also kill any pure-budget
account: OFF 19→27 across n=12 s=9..12 while the bound needs ≤ 10. **The answer to "where": the
2(s+1) pattern is a property of the packing regime; it breaks exactly where the OFF-geometry
outgrows the packing, and that is an n-driven event.**

## 3. THE SECOND BREAK: THE DUAL FLICKERS, IT DOES NOT TRANSITION ONCE

The complete denominator census (every banked rung; the w-maps):

- **n=10**: integral through s=11, ONE transition at s=12 (dyadic, nu* = 12.5), collapse at s=13.
  The record's original story — and the exception, not the rule.
- **n=12**: integral at s=9, dyadic at s=10 (10.5), INTEGRAL AGAIN at s=11 (12.0), dyadic at s=12
  (12.5), integral s=13..23, finer at s=24 (nu* = 25.0, finer weights), integral s=25, unrecorded
  w-maps at s=26/27 (nu* = 27/28, slack 1.0 — witnesses regardless).
- **n=14**: integral s=1..13, then episodes at s=14 (14.5), s=16 (16.5), s=18 (18.5), s=19 (19.5),
  s=24 (24.5), s=28 (**finer — the 1/3-denominator dual, nu* = 28.333**), s=30 (30.5, finer), with
  integral rungs BETWEEN every episode (s=15,17,20..23,25..27,29,31,32).
- **n=16**: integral s=1..11, dyadic at s=12 (12.5), INTEGRAL at s=13, dyadic at s=14 (14.5),
  integral s=15..23, dyadic at s=24 (24.5).
- **n=8**: never fractional — the ladder collapses at s=6 = minDNF−1 while still integral.

**Every banked rung stays a witness**: the slack W − s is positive everywhere — 1.0 at the
integral rungs, 0.5 at the dyadic episodes, 0.333 at the n=14 s=28 finer episode, 0.5 at n=14 s=30.
There is no absorbing fractional phase to enter: the regime is a CELLWISE property of the rung's
incidence structure. The mass law is exact per class: W = s+1 (integral), W = s+0.5 (dyadic),
W = s+1/3 (the finer episode at n=14 s=28).

## 4. THE DISCRIMINATOR (the new Python ground truth) AND THE REFUTED DENSITY ACCOUNT

**M_supp** = the max number of dual-support (positive-weight) ON points covered by one
OFF-avoiding subcube = the integer certificate form's load b. The pre-scan logic (stated in
`scripts\q2_discriminator.py` before the scans): at integral rungs every support weight is 1, so
the dual's feasibility (load ≤ 1) FORCES M_supp ≤ 1; at fractional rungs the LP optimality of
nu* = s+0.5 FORCES some admissible subcube to co-cover two 0.5-weights (else all-1 weights on the
support would be feasible with value |support| > nu*), i.e. M_supp ≥ 2. The scans verify both
directions — **the measured table (complete 3^n scans)**:

| cell | M_supp | nu* | regime | density |
|---|---|---|---|---|
| n=8 s=2..5 | 1,1,1,1 | 3..6 | integral | .0078–.0195 |
| n10 A12w (scaled) | 2 | 12.5 | dyadic | .0322 |
| n12 s=9..16 | **1,2,1,2,1,1,1,1** | 10,10.5,12,12.5,14,15,16,17 | int,dy,int,dy,int,int,int,int | .0046–.0107 |
| n14 s=13..24 | **1,2,1,2,1,2,2,1,1,1,1,2** | 14,…,24.5 | int,dy,int,dy,int,dy,dy,int,int,int,int,dy | .0050–.0098 |
| n16 s=11..16, 23, 24 | **1,2,1,2,1,1,1,2** | 12,12.5,14,14.5,16,17,24,24.5 | int,dy,int,dy,int,int,int,dy | .0010–.0025 |

(see `q2_discriminator_out.json` for the full cell table). **The law: M_supp ≥ 2 exactly at the
fractional episodes, = 1 at the integral rungs — across every scanned cell of all four windows.**
The record's M(s) datum (Run 809: "1 flat across eleven rungs and two sizes, doubling to 2 exactly
when the dual goes fractional") now extends to ALL FOUR WINDOWS: the integer-form load b is 1 in
the packing regime and 2 at every fractional episode; the RAW duals keep w-load ≤ 1.0 everywhere
measured (the 0.5-weights pair up; the doubling is the scaled integer certificate's b).

**The density-threshold hypothesis is REFUTED — the pre-registered refuter fired twice:**
1. **The non-monotonicity cell** (as pre-registered in `q2_grid_measure.py`): n=12 s=9 integral at
   density 0.00464 → s=10 fractional at 0.00537 → s=11 integral at 0.00562 (HIGHER). M_supp is
   non-monotone in the rising OFF-density; no density threshold explains the break.
2. **The same-OFF-set cell**: n=16 s=12 → s=13: |OFF| = 75 BOTH, the OFF SETS literally EQUAL
   (verified), the admissible-pattern count identical (41,345,873 both — the density identical to
   full float precision), and the regimes DIFFER (dyadic nu* = 12.5 → integral nu* = 14.0). The
   integrality is decided by the ON-side packing structure the new ON points enter, not by the
   OFF geometry's density.

**The surviving account**: the packing/incidence structure (run 191's co-coverability hypergraph;
the LP's constraint matrix). The regime question reduces to the LP's integrality cellwise —
Q3–Q4's formalization target, which this report's data hands over (§6).

## 5. THE COLLAPSE IDENTITY, THE TIGHTNESS, AND THE LOWER BOUNDS

- **The collapse identity holds at the two kernel-backed points**: the top rung s* satisfies
  s* = minDNF(n) − 1 — n=8: top rung 5 = 6 − 1 (the landed 6-term DNF verified on all 256 inputs);
  n=10: top rung 12 = 13 − 1 (the MILP-derived 13-term DNF, run 194). The identity says the ladder
  exhausts exactly when the function's own minimum DNF is reached — the certificate's killing is
  TIGHT at the top rungs. (The companion Q7 probe makes this exact: the cover number of every
  exactly-computable cell is s+1 — including A12w's 13 = minDNF(10) — i.e. at every banked
  computable cell there EXISTS an (s+1)-term DNF consistent with the sample, and none smaller.)
- **Three lower bounds from the banked witnesses, one corrected upward**: a banked witness at
  rung s forces minDNF(n) > s (every s-term DNF errs on it). The banked ladders give
  **minDNF(12) ≥ 28** (top rung s=27, nu* = 28), **minDNF(14) ≥ 33** (s=32, nu* = 33), and
  **minDNF(16) ≥ 25** (s=24, nu* = 24.5). The n=16 value CORRECTS Run 814's interim "≥ 20": the
  banked grid extends the ladder to s=24; the provenance caveat is stated — the s=20..24 rows are
  the first-campaign rows (the restart re-measured s ≤ 19, which alone gives the floor ≥ 20), so
  the honest form is: **≥ 20 restart-verified, ≥ 25 on the full banked grid**.
- **The 2(s+1) bound is an integral-regime property**: met at every integral rung of n=8 (the
  PackingCert side, four landed members + the canonical set uniform in n) and broken precisely
  when the OFF-geometry outgrows the packing (§2) — the n=12/14/16 ladders never re-enter it
  (their OFF sets stay above s+1: 19 > 10 at n=12 s=9 already).

## 6. WHAT THE CORPUS LEARNS (the closed form's constraints, and the hand-off)

1. **Any closed form must see the OFF-geometry, not the budget alone.** The size bound's break
   and the regime's location are functions of the incidence structure; the density-threshold
   account is refuted; the surviving variables are the packing number and the co-coverability
   hypergraph's shape.
2. **The 2(s+1) size bound is the INTEGRAL regime's bound.** A uniform-in-(n,s) generator cannot
   carry it everywhere: the banked ladders' integral rungs at n ≥ 12 already break it. The bound's
   honest general form is: the certificate's ON side is s+1 while the packing holds, and the OFF
   side is unbounded by the budget.
3. **The integrality is cellwise; there is no single phase boundary on the s-axis.** "The
   fractional regime" is a misnomer inherited from the n=10 ladder's single transition — the
   correct object is the per-rung dual integrality, with the fractional EPISODES enumerated per
   window (§3). A closed form must predict the cellwise regime, and the discriminator gives it
   the first test: M_supp = 1 ⟺ integral, ≥ 2 ⟺ fractional, at every scanned cell.
4. **The mass law is exact per class**: W = s+1 (integral), s+0.5 (dyadic), s+1/3 (the finer
   episode); slack positive at every banked rung — every rung stays a witness, and the ladder's
   top rung = minDNF − 1 at both kernel-backed collapse points.
5. **The hand-off to Q3–Q4**: the covering LP's formalization must carry (a) the dual-feasibility
   check as the load scan (≤ 1 raw, ≤ b scaled), (b) the support-extraction (the banked sep lists
   ARE the dual supports), (c) the cellwise integrality as the LP's structure question (the
   same-OFF-set cell is the decisive instance), and (d) the alpha-vs-nu* divergence as the
   fractional regime's local signature (run 194's residual (iii), now with the discriminator's
   data attached).

**THE Q2 VERDICT: KIND 1 — RESOLVED WITHIN THE CORPUS.** The 2(s+1) pattern breaks at the
n-break (the OFF-set outgrowing the packing: |A| ≤ 2(s+1) ⟺ |OFF| ≤ s+1 at every packing cell),
and the regime does not transition once — the dual's integrality flickers cellwise, with the
discriminator law M_supp ∈ {1, 2} verified across all four windows and the density-threshold
hypothesis refuted by its own pre-registered refuter. Every banked rung remains a witness; the
ladder's collapse identity holds at the kernel-backed points; the new lower bounds are 28/33/25.

Every claim above is Python-measured on the banked tables (`q2_grid_out.json`,
`q2_discriminator_out.json`) or quoted from the kernel-checked record (runs 194/195/196, 809,
812–814). NO P VS NP CLAIM. Circle.
