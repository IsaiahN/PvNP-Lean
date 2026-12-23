# Tier-3 relocation loop — cycle 16 (dial_59: EXCH recursion explicit; confirms dial_60; missing object = exchangeability-restoring T = C8)

Date: 2026-12-23. HEAD ~a3ecadad. Carried-blocker (Tier B is a MILESTONE toward
Tier C; full done-when governs). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 16 answer consumed

dial_59 `papers/loop_settlement_dial_59.md` (commit a3ecadad): the data-driven
recursion derivation -- an INDEPENDENT confirmation of dial_60 (same sweep, same
numbers), plus the explicit recursion and a sharper invariant.

- EXACT DATA TABLE (d=2/3; families D1, SYM, IRM): five facts -- (i) tv_l1 = 0 at
  every d,n; (ii) tv_l2 > 0; (iii) corr1 > 0 AND nonexch_l1 > 0 AT d=2 TOO;
  (iv) log2 D_res ~ 0.85n (D_res = 2^{Theta(n)}); (v) SYM exact at all d despite
  corr1 = +1 (because D_res = 2).
- THE RECURSION (state/step/base/top): STATE nu_ell = distribution of the layer-ell
  output COUNT (weight distribution); BASE nu_0 = Bin(n,1/2); STEP
  nu_{ell+1} = EXCH(nu_ell) -- assume layer-ell outputs are uniform over weight-w
  vectors (exchangeable given count); TOP P[nu_{d-1} >= theta]. Self-similar (same
  EXCH every layer; c = 3/2).
- TEST: EXCH EXACT at d=2 (tv_l1=0, gap=0 every n), INEXACT at d=3
  (tv_l2 = 5e-3..3e-2). CAPS. Failing step: layer 1->2 (the SECOND hidden layer).
  Exact term: read-layer non-exchangeability chi_1, kernel = the boundary band,
  cost = D_res. DISJOINT-MIDDLE-GATE CONTROL: gap PERSISTS (the cause is the read
  layer's non-exchangeability, NOT middle-gate overlap).
- VERDICT: (b) caps at the SAME term as the flat route -- C8 decorrelation /
  boundary band (c=3/2) / D_res=2^{Theta(n)}, at the second hidden layer; no
  poly-size count recursion reproduces d=3. (c) NEW PATTERN: the invariant is
  EXCHANGEABILITY-GIVEN-COUNT (a one-step fixed point of the cover operator K),
  SHARPER than "decorrelation"; the CHANGE is present at d=2 (corr1>0) but
  COVERED; it bites at d=3. The missing object = an EXCHANGEABILITY-RESTORING
  TRANSFORM T = the C8 import.
- COLLISION: dial_59 and dial_60 independently did the same sweep; dial_59
  CONFIRMS dial_60 (same tv_l2=1.14e-2 at n=12, same chi/D_res), adding the
  disjoint-middle-gate control. Independent confirmation.

## Build-out / disposition

- The recursion is C2∘C8 (EXCH). The cover is C8. Failing layer = the second
  hidden layer. Exact term = D_res=2^{Theta(n)}.
- Residual: an exchangeability-restoring transform T (the C8 import).
- dial_61 (the fork test: count-measurable read map = exact even for chi>0 vs
  asymmetric = C8) still running -- it is the live test of the residual.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED. LITERAL/BIG wire route: capped 7/2.
- DEPTH STRATUM: recursion EXCH (count state); exact at d=2, caps at d=3 (second
  hidden layer); order parameter chi (read-layer exchangeability defect); missing
  object = exchangeability-restoring T = C8.
