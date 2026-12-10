# POSE A — THE RECIPE'S OWN SCALING LAW: THE CAPACITY QUESTION'S EMPIRICAL HALF
# THE RECIPE'S PER-CARRIER YIELD ACROSS THE BANKED WIDTHS: GROW, FLATTEN, OR SHRINK?

Written 2026-12-08. Subagent pass, Python only, over the banked data, the
instruments verbatim. NO LEAN BUILD (the crash guard honored). NO P=NP OR
P!=NP CLAIM anywhere — the yield law is about the TOYS recipe (the
grammar's completion and its band); the filters remain filters; the kernel
is the arbiter. This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md
(the main session stamps). Circle.

Bank list: `scripts/poseA_yield.py` -> log
`Temp\opencode\poseA_yield_1.log` (the full pass, 95.6 s, zero f-evals).
Consumed VERBATIM: the banked census data
(`q67_band_out_full_census_5to19.json`: the 7,297 band cells with their
per-cell minimal families, the per-width rows, the surplus histograms; the
5..12 widths bank zero band cells); the banked depth-2 receipts
(`q67_depth2_receipts.json`, 174 cells); the banked instrument IMPORTED,
not reimplemented (`scripts/q67_run927_test.py`: `components` /
`exact_nu` / `exact_tau` / `point_free_triples` / `unbridged` — the Run
927 two-conditions test's own exact machinery, whose `exact_tau` is the
corrected census B&B form with the admissible bounds). Nothing minted:
every column is computed from the banked per-cell data; no new carrier
enumeration anywhere; every banked anchor reproduced before use.

---

## The header

```
DECIDES:     THE RECIPE'S PER-CARRIER YIELD ACROSS THE BANKED WIDTHS,
             MEASURED PER WIDTH n = 13..19 OVER ALL 7,297 BAND CELLS
             (FREE — the banked minimal families, zero f-evals). THE
             VERDICT: MIXED, WITH A CLEAN DECOMPOSITION. RISING: (1) the
             YIELD RATE (the recipe's occurrences per accepted carrier:
             0.0502% -> 0.2216% -> 0.4591% -> 0.8301% -> 1.0111% ->
             1.3190% -> 1.5912%, monotone, Spearman(n, rate) = 1.0 —
             sub-geometric, the per-step rate ratio DECELERATING x4.42 ->
             x2.07 -> x1.81 -> x1.22 -> x1.31 -> x1.21 toward ~1.2x/width
             while carriers grow 2.02x/width); (2) the CAPACITY side —
             the unit material per carrier (mean point-free triples per
             band cell 2.0 -> 243.5 across the band, x122; the
             capacity>=2 fraction 0% -> 9.2% -> 30.8% -> 43.5% -> 53.5%
             -> 59.5%, monotone, Spearman 1.0). WIDTH-INVARIANT (the
             pocket's per-carrier signature): (3) the DEPTH (max constant
             2 from its n=17 onset; the depth-2 fraction of the band
             FLAT at 2.91% / 2.43% / 2.49% at 17/18/19); (4) the SURPLUS
             SIZE per cell (mean 1.0000 flat through 16, then 1.0291 /
             1.0243 / 1.0249 — the band mean sits at one unit plus a
             constant ~2.5% deep-cell tail; max constant 2); (5) the
             UNBRIDGED-UNIT COUNT — EXACTLY ONE surviving unit per band
             cell at EVERY measured width (the survivors column = 1.0000
             at all seven widths, a consequence of the verified
             decomposition law: all gaps are >= 0, so exactly one
             intersect-component carries the whole surplus at 7,297/
             7,297 cells). RUN 927'S LAW READ PER WIDTH: depth = units-
             that-fit - units-bridged — the units-that-fit RISES STEEPLY
             while the units-bridged RISES IN STEP, the consumption
             ratio (cap2 - d2)/cap2 TIGHTENING 0.933 -> 0.955 -> 0.958:
             the completion keeps pace with the material. THE RACE
             READING (Run 910's frame, priced not answered): the
             recipe's yield per carrier is a POCKET signature — the band
             grows by CARRIER COUNT, not by DEPTH, and width alone does
             not open the depth axis; but the population-level
             occurrence rate rises monotonically and the capacity
             material a lower-loss transform would need is ABUNDANT AND
             GROWING (59.5% of n=19 band cells already host two
             position-disjoint König units). The first capacity-curve
             datapoints are at the POPULATION level, not the per-carrier
             level.
HOURS:       ~2 (the context read + the instrument + the 95.6 s FREE
             pass + the assembly; zero f-evals, no builds).
PRIOR CASE:  Run 933 (the pose: the census counted OCCURRENCES per
             width, nobody had asked for YIELD PER CARRIER); Run 927
             (the law depth = units-that-fit - units-bridged; the
             two-conditions machinery imported verbatim; the exact
             decomposition law); Run 930 (the (P,C) certificate; the
             recipe RUNNING on 146 carriers, the fraction growing);
             Run 910 (the transformation frame); Run 918 #1 (the depth
             law's routing); Q64 (watson_q64_underconsumption.md — the
             surplus's localization, the bridge anatomy, the depth
             capacities 1/2/2/0, the width gate); Q67
             (watson_q67_band.md — the census this pass reads: the band
             GROWING ~2.4-2.7x/width, the rate rising, the depth
             bounded at 2, the 174 deep cells single-deep-component);
             Run 898/896/902 (the cells, the K-pair, the witness).
ANALOGUE:    a seam mine worked width by width: the QUESTION was whether
             each new shaft yields MORE per shaft (a capacity curve —
             the seam deepens with width) or the SAME (a pocket — a
             fixed-size ore body found in more places). MEASURED: the
             same per-shaft yield (one surviving unit per band cell, a
             ~1.02-unit mean surplus, max 2) in MORE shafts every width,
             with the unmined ore the shafts COULD hold growing every
             width (59.5% of shafts at n=19 hold a second seam) — the
             mine's existing extraction method takes exactly one unit
             per shaft regardless of what the shaft contains. (actors:
             the completion moves; currency: contrast units — one unit
             = one point-free intersecting family's worth; anchor: the
             banked census's minimal families, zero f-evals.)
LIMIT:       toy scale (n = 13..19, the full-exact census band; 20-22
             tiered pending, 23-24 pending Q71b); the capacity flag is
             the Run 927 two-disjoint-triples test — the Q64 capacity
             sense (max gap over all sub-families) can also reach 2
             through a single deep component (the deep cells do), and
             the greedy disjoint-triple count is a LOWER bound (marked);
             the survivors column's exactness rests on the verified
             decomposition law (gap components are position-disjoint,
             nu <= tau per component, so sum(gaps) = 1 or 2 forces
             exactly one positive-gap component); the depth-2 fraction
             of the band is measured over 17/18/19 only (three widths —
             a flat reading, not a proven asymptote); the rate curve's
             deceleration is measured over six steps; the lower-loss-
             transform constructibility question remains OPEN (Run
             910's frame — priced, not answered); no P=NP or P!=NP
             claim anywhere — the filters remain filters.
```

---

## §0 THE ANCHORS (reproduced before any new number)

- **The banked census rows:** per width, `len(band_cells[n])` asserted
  equal to the banked `band_count` (2 / 18 / 76 / 279 / 688 / 1,814 /
  4,420 at 13..19); the accepted populations and the banked `band_frac`
  consumed verbatim from the census JSON's `width_rows`.
- **The depth-2 receipts:** `q67_depth2_receipts.json` n_cells = 174,
  per-width {17: 20, 18: 44, 19: 110} — reproduced exactly by the pass's
  fresh surplus>=2 counts AND by its deep-component counts (the cells
  whose max per-component gap >= 2 number exactly 20 / 44 / 110 — the
  single-deep-component anatomy re-confirmed).
- **The decomposition law:** tau_full − nu = sum over intersect-
  components of (tau_C − nu_C) — re-verified EXACTLY at **7,297/7,297
  band cells, 0 mismatches** (the instrument's `exact_tau`/`exact_nu`
  are the Run 927 machinery verbatim, the corrected-B&B form).
- **The Run 927 classification cross-check (independent):** the pass's
  capacity>=2 counts reproduce the banked per-width Run 927 breakdown
  EXACTLY under the identity cap2(n) = d1_cap2_bridged + d1_firing +
  d2_satisfy + (d2_other with disjoint triple pairs): 86 = 82+4 at 16;
  299 = 272+7+3+17 at 17; 970 = 911+15+6+38 at 18; 2,629 =
  2,484+35+12+98 at 19; and 7 = 7 at 15. Two instruments, one datum.
- **The multis-storage convention:** the census's `minimal_positions`
  banks ONLY the multis (verified: zero size-<2 entries across all
  7,297 cells; the s1 singletons are the separate banked field) — so
  the component scan is the Run 927 instrument's filtered path, and a
  1-point mask can never bridge two position-disjoint units anyway.

---

## §1 THE SIGNATURE COLUMNS PER WIDTH (the pass's trend table, verbatim)

```
n   cells  band%    maxdep meanSur d2   d2/band | surv  comps  multis | triples tr/mult cap2%  gdt   deepcomp
13      2  0.0502     1  1.0000    0  0.0000 | 1.000  1.000   5.00 |   2.000 0.40000 0.000 1.000 0.0000
14     18  0.2216     1  1.0000    0  0.0000 | 1.000  1.000   6.06 |   2.611 0.43119 0.000 0.889 0.0000
15     76  0.4591     1  1.0000    0  0.0000 | 1.000  1.184   7.83 |   4.211 0.53782 9.211 0.947 0.0000
16    279  0.8301     1  1.0000    0  0.0000 | 1.000  1.204  11.11 |  12.348 1.11165 30.824 1.143 0.0000
17    688  1.0111     2  1.0291   20  0.0291 | 1.000  1.160  14.43 |  50.724 3.51440 43.459 1.249 0.0291
18   1814  1.3190     2  1.0243   44  0.0243 | 1.000  1.135  17.74 | 103.529 5.83744 53.473 1.343 0.0243
19   4420  1.5912     2  1.0249  110  0.0249 | 1.000  1.117  21.11 | 243.450 11.53432 59.480 1.426 0.0249
```

Column key: `band%` = the yield rate (band cells per accepted carrier,
banked); `maxdep`/`meanSur` = the max/mean surplus (tau − nu) per band
cell; `d2`/`d2/band` = the depth-2 count and its fraction OF THE BAND;
`surv` = the mean number of positive-gap (unbridged-surviving)
intersect-components per band cell; `comps`/`multis` = the mean
component count / multi-mask count per band cell; `triples` = the mean
number of point-free intersecting triples per band cell (the raw König-
unit material); `tr/mult` = triples per multi-mask; `cap2%` = the
fraction of band cells hosting TWO position-disjoint point-free triples
(the Run 927 capacity flag); `gdt` = the mean greedy max disjoint-triple
count (a LOWER bound on the Q64 capacity sense — marked); `deepcomp` =
the fraction of band cells whose surplus sits in ONE component of gap 2
(the single-deep-component anatomy).

The 5..12 widths bank ZERO band cells (the band opens at 13) — the
yield columns exist only at 13..19.

## §2 THE FOUR READINGS, PER COLUMN

### §2.1 The depth column — WIDTH-INVARIANT after onset

Max depth: 1, 1, 1, 1, **2**, 2, 2 — the depth-2 anatomy ONSETS at
n = 17 (Q67's banked datum re-confirmed) and then HOLDS: no depth >= 3
anywhere in 7,297 cells. The depth-2 FRACTION of the band: 2.91% →
2.43% → 2.49% at 17/18/19 — flat (the three-width reading is marked
LIMIT; Spearman(n, d2_frac_band) = 0.8929 over the seven widths is
carried entirely by the 0→onset step). The deep cells do not
proliferate with width: the band adds depth-2 cells at ~2.5 cells per
100 band cells, a constant rate, not a growing one.

### §2.2 The surplus-size column — WIDTH-INVARIANT

Mean surplus per band cell: 1.0000 flat through n = 16, then 1.0291 /
1.0243 / 1.0249 — the band mean sits at EXACTLY one unit plus the
constant ~2.5% deep-cell tail (meanSur − 1 = d2/band to within
rounding, an arithmetic identity of the histogram). Max surplus
constant at 2. The recipe does not extract MORE per carrier as width
grows: it extracts one unit, with the same small deep-cell exception,
at every width.

### §2.3 The unbridged-unit count — the survivors WIDTH-INVARIANT; the capacity side RISING

- **Survivors: EXACTLY 1.0000 at every measured width.** Every band
  cell's entire surplus is carried by ONE positive-gap intersect-
  component — not a trend but a law (all per-component gaps are >= 0
  since nu <= tau, so a surplus of 1 or 2 forces exactly one positive
  component; verified via the decomposition law at 7,297/7,297). The
  recipe's per-carrier yield in SURVIVING UNITS is one unit, full stop.
- **The capacity side rises steeply, on every measure:**
  - mean point-free triples per band cell: 2.0 → 2.6 → 4.2 → 12.3 →
    50.7 → 103.5 → **243.5** (×122 across the band; Spearman 1.0);
  - triples per multi-mask: 0.40 → 11.53 (×29 — the material grows
    FASTER than the families it lives in);
  - the capacity>=2 fraction: 0% → 0% → 9.2% → 30.8% → 43.5% → 53.5%
    → **59.5%** (monotone, Spearman 1.0);
  - the greedy disjoint-triple count (lower bound): 1.00 → 1.43.

### §2.4 The yield-rate column — RISING, sub-geometric, decelerating

```
n=14: count     2 ->    18 (x9.00) | rate 0.0502% -> 0.2216% (x4.418, +0.1714 pp)
n=15: count    18 ->    76 (x4.22) | rate 0.2216% -> 0.4591% (x2.072, +0.2375 pp)
n=16: count    76 ->   279 (x3.67) | rate 0.4591% -> 0.8301% (x1.808, +0.3710 pp)
n=17: count   279 ->   688 (x2.47) | rate 0.8301% -> 1.0111% (x1.218, +0.1809 pp)
n=18: count   688 ->  1814 (x2.64) | rate 1.0111% -> 1.3190% (x1.305, +0.3080 pp)
n=19: count  1814 ->  4420 (x2.44) | rate 1.3190% -> 1.5912% (x1.206, +0.2722 pp)
```

The COUNT is geometric (~2.44x/width at the top, chasing the 2.02x/width
carrier growth — Q67's law). The RATE is monotone rising (Spearman 1.0)
but its per-step ratio DECELERATES: ×4.42 → ×2.07 → ×1.81 → ×1.22 →
×1.31 → ×1.21 — settling toward ~1.2x/width, above the 1.0x a
width-invariant rate would hold but far below the count's 2.44x. The
increments (+0.17, +0.24, +0.37, +0.18, +0.31, +0.27 pp) show no
acceleration. Shape: sub-geometric, decelerating — a rising fraction,
not an exploding one.

## §3 THE VERDICT: MIXED — AND THE DECOMPOSITION

**The recipe's per-carrier yield is WIDTH-INVARIANT on the DEPTH column;
the recipe's YIELD RATE rises with width; and the recipe's raw CAPACITY
material rises fastest of all.** Decomposed:

| signature quantity | trend | reading |
|---|---|---|
| max depth | 1 → 2 at onset (n=17), then CONSTANT 2 | width-invariant after onset |
| depth-2 fraction of band | 0 → flat ~2.4-2.9% (17/18/19) | width-invariant |
| mean surplus per cell | 1.0000 → 1.0243-1.0291 (flat) | width-invariant |
| survivors (unbridged units) per cell | EXACTLY 1 at every width | width-invariant (a law, not a trend) |
| unit material per cell (triples) | 2.0 → 243.5 (×122) | RISING steeply |
| capacity>=2 fraction | 0% → 59.5% | RISING steeply |
| yield rate (occurrences per carrier) | 0.0502% → 1.5912%, decelerating | RISING, sub-geometric |

**Run 927's law read per width — the ledger:**

```
n   cap2 cells (two disjoint triples fit)  d2 cells (a unit SURVIVES at depth 2)  consumption ratio (cap2 - d2)/cap2
13       0 (0.0% of band)     0 (0.00% of band)  n/a
14       0 (0.0% of band)     0 (0.00% of band)  n/a
15       7 (9.2% of band)     0 (0.00% of band)  1.0000
16      86 (30.8% of band)     0 (0.00% of band)  1.0000
17     299 (43.5% of band)    20 (2.91% of band)  0.9331
18     970 (53.5% of band)    44 (2.43% of band)  0.9546
19    2629 (59.5% of band)   110 (2.49% of band)  0.9582
```

The units-that-fit RISES (9.2% → 59.5% of band cells could host two
disjoint König units); the units-bridged/consumed RISES IN STEP — the
consumption ratio TIGHTENS 0.933 → 0.955 → 0.958. The completion keeps
pace with the material: as the residues grow richer in unit pairs, the
grammar's own moves consume the second unit proportionally MORE often,
not less. The pocket is not eroding with width; it is being maintained
by the completion against rising material pressure.

**This is verdict shape (c), with the decomposition stated: the growth
is carried by the OCCURRENCE COLUMN (the rate) and the CAPACITY COLUMN
(material), while the DEPTH/SURPLUS/SURVIVORS columns are
width-invariant.** On the pose's two shapes: the per-carrier half is
the POCKET's signature (the band grows by carrier count, not by depth
— shape (a) at the per-carrier level); the population half is the
capacity curve's first datapoints (shape (b) at the population level).

## §4 WHAT IT MEANS FOR THE RACE (Run 910's frame — priced, not answered)

- **Width alone does not open the depth axis.** The recipe's per-carrier
  yield (one surviving unit per band cell; max 2; ~2.5% deep-cell rate)
  is width-invariant across the measured band. If the new transform's
  capacity curve is to be non-linear, width alone will not be the
  mechanism — the completion's consumption RISES to meet the material
  (the consumption ratio tightens with width). The hard-race reading
  survives at the per-carrier level.
- **The first capacity-curve datapoints are at the POPULATION level.**
  The rate rises monotonically 0.05% → 1.59% (the loss is SPREADING
  across carriers — Q67's measured minority widening), and the material
  a lower-loss transform would convert is ABUNDANT and GROWING: at
  n = 19, 2,629 band cells (59.5%) already host two position-disjoint
  point-free triples, and the completion consumes the second unit in
  ~95.8% of them. The transform does not lack material; it lacks a
  completion that leaves the material un-consumed.
- **The honest scoping (carried, not new):** this prices the
  lower-loss-transform constructibility question (Run 910/Q67's frame);
  it does not answer it, and it makes no P=NP or P!=NP claim of any
  kind — the yield law is the TOYS recipe's; the filters remain
  filters.

## §5 WHAT IT HANDS POSE B (the prototype's design target)

- **THE QUANTITY TO MOVE FIRST: the DEPTH column, via the
  unbridged-unit count — and the design surface is named exactly: the
  cap2 population.** At n = 19: 2,629 band cells host two position-
  disjoint König units; only 110 bank depth 2. The prototype's first
  move is a completion variant that leaves ONE more unit un-consumed on
  THIS population — converting cap2-and-consumed cells into depth-2
  cells. The readout metric is the consumption ratio (cap2 − d2)/cap2
  (0.958 at n = 19, tightening with width); the target is to drive it
  down on the existing population, at fixed width, before asking
  whether it can be driven down AS WIDTH GROWS.
- **The two mechanisms the prototype must defeat are both measured**
  (Q67's census law): the completion's BRIDGES (Q64's mechanism #1 —
  the 4-bridge anatomy at the n = 17 exemplars) and the WITHIN-
  COMPONENT packing rise (mechanism #2 — the second consumption
  mechanism the two-conditions test exposed: a unit consumed inside its
  own component with no bridge mask needed). The cap2-and-consumed
  cells split across both mechanisms (Run 927's classification: the
  d1_cap2_bridged class dominates — 2,484 of the 2,519 consumed cap2
  depth-1 cells at n = 19 are bridge-consumable in the literal test's
  sense), so the bridge rule is the first knob, the component-internal
  packing the second.
- **The pocket law is the prototype's baseline to beat:** per-carrier
  yield = 1 surviving unit at EVERY width. A prototype that holds
  yield 1 while width grows has reproduced the grammar; the first
  width where its per-carrier yield exceeds the grammar's at the same
  width is the first non-linear datapoint of its capacity curve.
- **The supply columns it can bank for free:** the per-width cap2
  counts (7 / 86 / 299 / 970 / 2,629 at 15..19) are the prototype's
  per-width population denominators — the named cells are already in
  the census JSON, retrievable by the cap2 flag without new
  enumeration.

---

## The refuters (pre-registered / honored)

1. **The frozen refuter (carried verbatim — HONORED):** every number
   comes from the banked census data through the banked Run 927
   instrument (imported, not reimplemented); zero f-evals; no new
   carrier enumeration; the banked anchors reproduced before use (§0).
2. **The cross-instrument refuter (this pass's own — HONORED):** the
   decomposition law re-verified 7,297/7,297 (0 mismatches); the cap2
   counts reproduce the independent banked Run 927 per-width
   classification EXACTLY at every width; the depth-2 counts reproduce
   the banked receipts (20/44/110) twice over.
3. **The over-claiming refuter (pre-registered — HONORED):** no
   capacity curve is CLAIMED for any transform — the rate's rise is
   the CURRENT grammar's measured occurrence law; the "winnable race"
   reading is stated as pricing, not as a result. The depth-2
   fraction's flatness is measured over three widths and is marked as
   such (not an asymptote claim).
4. **The capacity-sense refuter (this pass's own — HONORED as a
   marking):** the cap2 flag is the two-disjoint-triples test; the Q64
   capacity sense (max gap over all sub-families) can also reach 2
   through a single deep component — the deepcomp column carries that
   anatomy separately; the greedy disjoint-triple count is a lower
   bound, marked.
5. **The transcription refuter (the carried norm) — QUIET:** carrier
   strings verbatim from the banked census; the minimal-mask
   conventions the census's own (the multis-only `minimal_positions`,
   verified); positions as banked.
6. **The demand-side refuter (carried, enforced):** no P=NP or P!=NP
   claim anywhere; the yield law is about the toys recipe; the filters
   remain filters.

## The honest boundary

Toy scale: the band exists at n = 13..19 only (the full-exact census);
20-22 tiered and 23-24 pending — every trend column is measured over at
most seven widths, and the depth-2 fraction over three. The survivors
column's exactness is a consequence of the verified decomposition law
plus nu <= tau, not an independent discovery. The capacity flag's sense
is the Run 927 test's; the Q64 sub-family-gap sense is only sampled
through the deepcomp column and the marked lower bound. The rate
curve's deceleration is measured over six steps. The lower-loss-
transform constructibility question is NOT answered here — this pass
measures the current recipe's yield columns and names the design
surface for the next one. No P=NP and no P!=NP claim of any kind; the
filters remain filters; the kernel is the arbiter. TETHER_VPVNP_TRANSFER_RECORD.md
NOT written (the main session stamps). Two aborted instrument attempts
preceded the banked pass (an empty-list guard at the zero-band widths;
the multis-only storage convention discovered and verified) — both
failed in seconds, their partial logs overwritten by the final run's
log, which is complete and unique (`poseA_yield_1.log`). Prior cases:
Runs 896, 898, 902, 910, 918, 927, 930, 933; Q64, Q67. Circle.

Run artifacts: `scripts/poseA_yield.py` (the FREE instrument: the
signature columns + the anchors + the cross-checks + the ledger), log
`Temp\opencode\poseA_yield_1.log` (95.6 s, zero f-evals, the full pass).
