# Tier-3 relocation loop — cycle 17 (dial_61: PARTIAL cover on a NEW boundary; general circuit on the C8 side)

Date: 2026-12-23. HEAD ~41601e85. Carried-blocker (Tier B is a MILESTONE toward
Tier C; full done-when governs). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 17 answer consumed

dial_61 `papers/loop_settlement_dial_61.md` (commit 41601e85): the chi>0 cover test.

- chi table + cover condition reproduce (tv_l = 0 <=> chi_{l-1} = 0). IRM chi:
  L1 0.436, L2 0.175, L3 0.057, L4 0.016; tv_l1 = 0 at every depth (first step
  reads x).
- COVER (a) SYMMETRIZATION: NO. The symmetrization gap
  R_T = TV(law phi|P, law phi|P^unif) EQUALS the count-recursion residual AND the
  function change (slice-average change Delta_B ~ 0.12-0.21). Only the full m!
  Reynolds average is function-preserving, and it needs phi S_m-invariant. The
  symmetrization IS the count cover re-expressed.
- COVER (b) POLY-SIZE STATE: NO. res_model = 0 IFF the state size reaches
  D_loc = 2^{Theta(n)} (102@n8, 1020@n12, 12154@n16, log2 ~ n-2). Every poly state
  (count, block, hash, low-rank, adjacent, boundary) leaves res ~ 1e-2 (persistent
  ~0.23 for BLOCK), with H(W_2|S) = Theta(0.5) nats unfixed.
- WATSON-9 COUNT-MEASURABLE DIAL CONFIRMED EXACTLY: a d=3 family with phi = f(W)
  count-measurable AND chi>0 has residual = 0.000e+00 at every n=8..16 (chi up to
  0.86). The general circuit's random wiring is ASYMMETRIC (#W_2/slice = 4-10 > 1)
  -> C8 side.
- d=3->d=4 SHIFT: the read layer's chi SHRINKS (0.436->0.175->0.057->0.016), but
  the residual PERSISTS > 0 at every level >= 3. The cover does not extend.
- VERDICT (c) PARTIAL COVER on a NEW boundary: exact on {chi=0} UNION {phi
  count-measurable}; the split is the READ MAP'S SYMMETRY (S_m-invariance of phi),
  ORTHOGONAL to chi*=0 (they coincide only for the standard family, where
  count-measurable <=> s=n implies chi=0). The GENERAL depth-3 THR∘THR∘THR circuit
  (asymmetric phi, chi>0) is OUTSIDE the cover region -> count-state recursion
  EXHAUSTED at d=2; exact state = the joint D_res = 2^{Theta(n)}; residual IS C8
  (MissingLemma_MiddleDecorrelationHyp).

## Build-out / disposition (TERMINUS for the depth stratum)

- The cover split is a NEW dial -- the READ MAP'S SYMMETRY -- not the chi*=0
  crossing.
- The COUNT-MEASURABLE stratum is an exact, cheap (n+1) cover that survives chi>0
  -- a genuine RESTRICTED algorithm.
- The GENERAL circuit is on the ASYMMETRIC/C8 side -> no poly-size count recursion;
  the wall is C8.
- TERMINUS: the recursion EXCH is exact on {chi=0} UNION {phi count-measurable};
  the general case IS C8. The "underlying recursive algorithm" exists in form
  (EXCH) with ONE missing component: an exchangeability-restoring / symmetrizing
  transform T for asymmetric read maps = C8 = the depth-3 wall (fenced by natural
  proofs).
- NO new room: the residual is C8; a further search on the same closure would
  RENAME (strict WATSON five-failure rule). Reopen only on a genuinely new object.

## Route ledger (carried blocker, FINAL for this track)

- MOMENT/TAIL: CLOSED. LITERAL/BIG wire route: capped 7/2.
- DEPTH STRATUM: recursion EXCH (count state) EXACT on {chi=0} UNION {count-measurable
  phi}; general asymmetric circuit = C8 (the wall). Order parameter chi (read-layer
  distance-to-exchangeability); new boundary = the read map's symmetry.
