# Tier-3 relocation loop — cycle 14 (dial_60: the ORDER PARAMETER is chi, the read-layer exchangeability defect)

Date: 2026-12-23. HEAD ~6250e00e. Carried-blocker (Tier B is a MILESTONE toward
Tier C; full done-when governs). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 14 answer consumed

dial_60 `papers/loop_settlement_dial_60.md` (commits 7489bd45 + 6250e00e): the
depth-stratum sweep (the n=# method applied to depth).

d=1->d=2 SHIFT TABLE (measured, IRM, n=12):
- INVARIANT: top gate = a single symmetric count THR; acceptance = f(top-input
  count distribution); count-recursion base Bin(n,1/2) EXACT; boundary band form
  ~1/sqrt(n).
- CHANGED: a hidden layer appears; the top's inputs go from i.i.d. raw bits
  (corr 0.00) to correlated threshold outputs (corr +0.42 at d=2, +0.82 at d=3).
- COVER at d=2: the count / weight-histogram state (exact residualization /
  scalar collapse). It holds because the recursion step still reads the RAW INPUT
  x (chi_0 = 0 exactly) -> count sufficient -> residual EXACTLY 0 (measured
  tv_l1=0, gap=0).

THE ONE QUANTITY THAT CHANGES AT d=3 = chi, the EXCHANGEABILITY DEFECT of the
layer the recursion step READS -- NOT the correlation (a corr=1, chi=0 family is
EXACT at d=3).
- d=2: reads raw input x, chi_0 = 0 -> exchangeable -> count sufficient -> exact.
- d=3: must read hidden L1, chi_1 = 0.436 > 0 -> NOT exchangeable -> count
  insufficient -> FAILS (residual after cover 1.14e-2).
- chi_1 is present at d=2 TOO (steer #2 confirmed: the change is present, a cover
  absorbs it).

STRATUM BOUNDARY OR CROSSING: a CROSSING through chi* = 0 (gap = 0 iff chi = 0,
verified over corr in {0..1}); the stratum boundary (count-state vs joint-state
recursion) COINCIDES with it.

RECURSION / CAP: the cover = the count state (exact at d=2, fails at d=3); the
recursion that reproduces exact d=3/d=4 uses the JOINT per-level state
D_res = 2^{Theta(n)} -- NO poly-size count-state recursion.

n=# ANALOGUE: a PERSISTENT stratum change (chi 0.36->0.45 IRM, ->0.87 BLOCK;
D_res exponential), NOT a small-depth artifact. Acceptance-gap magnitude is
family-dependent (vanishes ~n^{-1.5} for the exchangeable ensemble; persists
~0.03-0.09 for structured BLOCK/NEST/CYCLIC).

MATCH vs banked depth-3 work: MATCH (C2 MidWireRestrictionHyp = the count-recursion
step; C8 MiddleDecorrelationHyp = read-layer exchangeability chi=0 holds d=2 fails
d=3; dial_48 scalar collapse <=2.4e-6; dial_49 NULL coupling; dial_54 D_res=2^{n-k};
dial_55/56 band; dial_57 histogram; dial_58 variance).

## Build-out / disposition (cycle 15)

- The order parameter is chi (exchangeability defect of the read layer). The cover
  (count state) works iff chi = 0.
- Residual: a per-level cover for chi > 0 -- either (a) a SYMMETRIZATION that
  restores chi = 0 at each level, or (b) a POLY-SIZE sufficient statistic for
  non-exchangeable read layers.
- dial_61: test symmetrization / poly-size state for chi>0; check the d=3->d=4
  shift.
- WATSON-9: symmetrization / exchangeability / de-symmetrization frame.
- dial_59 still pending.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED. LITERAL/BIG wire route: capped 7/2 (both axes).
- DEPTH STRATUM: the boundary is chi* = 0 (read-layer exchangeability). The cover
  = the count state (works iff chi=0). d=3 fails because the read layer is
  non-exchangeable (chi>0). Residual = a cover for chi>0.
