# ROOM GM - REMAINDER EXTRAPOLATION ON THE HANDED-OFF STRATA

NO P=NP OR P!=NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED.
THE KERNEL IS THE ARBITER. P VS NP: OPEN.

## 0. The question

Fig 13 :31-32: "each turn leaves a remainder (the residual) that re-enters
the next... a remainder compounding through a chain that amplifies is
chaos, and the detail a crossing discards reappears above it as noise."

Test literally on the one ladder whose ground truth is fully banked:
the n = 10 strata s = 1..11 (`n10_strata.json`, Run 816; reproduced in
`papers/strata_611_feasibility.md` section 1). If the per-stratum
remainder (certificate size growth) compounds by a simple law, a fit on
s = 1..5 should predict s = 6..11. The s = 6..11 builds are the batch
handed off at Runs 806/809b (one chunk of s = 6 has since landed,
2026-12-14, per the feasibility note section 3).

## 1. The data (banked, read this pass)

| s | ON | OFF | A size | sep |
|---|---|---|---|---|
| 1 | 10 | 1 | 11 | 2 |
| 2 | 18 | 2 | 20 | 3 |
| 3 | 23 | 3 | 26 | 4 |
| 4 | 27 | 4 | 31 | 5 |
| 5 | 30 | 6 | 36 | 6 |
| 6 | 34 | 13 | 47 | 7 |
| 7 | 37 | 15 | 52 | 8 |
| 8 | 40 | 21 | 61 | 9 |
| 9 | 42 | 24 | 66 | 10 |
| 10 | 46 | 27 | 73 | 11 |
| 11 | 54 | 31 | 85 | 12 |

sep = s+1 at every stratum (the packing invariant, tautological by
construction of the witness). The nontrivial sequence is A size,
driven by ON and OFF growth. A-size differences:
9, 6, 5, 5, 11, 5, 9, 5, 7, 12.

## 2. The fit and its failure

Least-squares linear fit on s = 1..5: A = 6.100*s + 6.500.
Predictions for s = 6..11 against banked actuals:

| s | predicted | actual | error |
|---|---|---|---|
| 6 | 43.1 | 47 | +3.9 |
| 7 | 49.2 | 52 | +2.8 |
| 8 | 55.3 | 61 | +5.7 |
| 9 | 61.4 | 66 | +4.6 |
| 10 | 67.5 | 73 | +5.5 |
| 11 | 73.6 | 85 | +11.4 |

Every error is positive and the trend grows: the linear remainder law
systematically under-predicts. The break is localized, not diffuse:
OFF sizes run 1, 2, 3, 4, 6 then jump to 13 at s = 6 and accelerate
(15, 21, 24, 27, 31), while ON differences decay 8, 5, 4, 3, 4, 3, 3,
2, 4 then jump to 8 at s = 11. The remainder does not compound linearly;
it changes regime at s = 6, driven by the OFF side.

## 3. Verdict

CLOSED - LINEAR REMAINDER LAW REFUTED on banked data, with a named
regime break at s = 6 (OFF-driven). Two honest bounds on the claim:

- The s = 12 weighted certificate (A12w, 51 points, total weight 25)
  is a different kind (weighted, fractional regime) and is NOT pooled
  into this sequence. Pooling it would be the aggregation error the
  corridor bans (Fig 1 :22).
- A two-regime or OFF-driven law is REGISTERED-NOT-RUN. Fitting it now,
  on the same data that would test it, would be curve-fitting dressed
  as prediction. The honest next piece is a pre-registered break-fit
  scored against a held-out stratum build (the remaining s = 6-11
  kernel chunks), not against the table that named the break.

Strain test: Fig 13 :31-32 speaks of remainders in composition chains;
the strata sequence is a chain of witness constructions across s, each
reset independently (rung_n10 resets A per rung). The mapping is
analogy-grade, stated as such. The numbers above stand regardless of
the metaphor: the fit fails on banked data.

## 4. Falsifier and reverser

FALSIFIER FIRED: linear-law prediction errors are one-signed and
growing (registered in section 2 before scoring).
REVERSED BY: a pre-registered two-regime law, fit on s <= 5 plus the
named break, predicting a not-yet-built stratum chunk's A size within
its stated tolerance. Until then the strata remain mechanical builds,
feasible per the feasibility note (s = 6 chunk 0 landed: 91 s, 2.43 GB
peak), not extrapolations.

No P=NP or P!=NP claim. The kernel is the arbiter. P VS NP: OPEN.
