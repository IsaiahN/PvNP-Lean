# Tier-3 relocation loop — cycle 05 (dial_52 plateau; moment/tail route CLOSED)

Date: 2026-12-23. HEAD ~cda261d9. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 05 answer consumed

dial_52 `papers/loop_settlement_dial_52.md` (commit cda261d9): the instrumented
equidistant-candidate / ground-selection / delta-descent loop. 1512-point theta
grid (9 delta x 8 r x 7 method x 3 rtype), delta halved + r zoomed r0+-2 per round.

- delta-descent closes in ONE step, then FIVE rounds of ZERO net shift with 525
  candidates left => PLATEAU (zoom problem), instrumented not asserted.
- Per-method floors: LP 0.1356 (random-only 0.2520 = dial_49 fundamental
  half-width, ident|80); Edgeworth 0.022158 (shared|80); Cramer 0.0253; LO 0.5.
- HYBRID crux: the COMPUTABLE support-spread proxy floor = 0.022158 = EXACTLY
  Edgeworth's floor (does NOT lower it; hard family `shared` routes to Edgeworth
  anyway). The computable |lambda4| proxy is WORSE (0.131687; misroutes). Only the
  NON-COMPUTABLE ORACLE lowers the floor, to 0.010840 (expOff), and it is
  Theta(1), n-independent (log-log slope +0.38; Edgeworth diverges r>=10).
- Verdict (b) PLATEAU: scoped genuine-absence/import, NOT an absence proof.
  Floor X = 0.022158 computable / 0.010840 oracle. Axis Y = the
  family-selective/order axis (computable proxies cannot realise the oracle
  partition; raising r does not lower the max-family floor).
- Import statement: a computable family-selective AND non-moment tau (arity
  m=n correlated; symmetric count-vector top; n->inf) that (1) realises the
  oracle partition (closing 0.0222->0.0108) AND (2) beats the Theta(1) shape
  residual phi(z) Sum_{k>=3} lambda_k He_{k-1}(z)/k!.
- §7 caveat (dial_52's own): the death families are degenerate for the
  literal/big-split instrument (dial_51) but NON-degenerate for the moment/tail
  estimator dial_52 tests. So dial_52's plateau is a valid result for the
  moment/tail route specifically.

## Build-out / disposition (deliberate non-action)

- dial_52 CLOSES the moment/tail route DEFINITIVELY: even the ORACLE (perfect
  family selection) floors at Theta(1). Not just plateaued -- closed.
- The live residual is the Theta(1) shape residual = the general wall = the
  literal/big route (dial_51 -> dial_53, WATSON-4), already in flight.
- Per strict WATSON five-failure rule ("rooms that rename a closure"), NO new
  room is spawned for dial_52: its residual lives inside the route it just
  closed; a room there would rename a closure. The live route is already worked.

## Route ledger (carried blocker)

- MOMENT/TAIL route: CLOSED (dial_48/49/50/52; floor Theta(1) even at oracle).
- LITERAL/BIG route: LIVE (dial_51 reopened with corrected instrument; the core
  is thin high-multiplicity f~4; dial_53 + WATSON-4 in flight).
