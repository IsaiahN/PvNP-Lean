# Tier-3 relocation loop — cycle 09 (dial_55: star/affine family HARD-capped at 7/2)

Date: 2026-12-23. HEAD ~79d43f6b. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 09 answer consumed (part 1)

dial_55 `papers/loop_settlement_dial_55.md` (commit 79d43f6b): the (s,h) ledger --
does the star-cell / trace-moment cap extend past 7/2?

- E = 7/2 for EVERY (s,h) cell. h is ORTHOGONAL: enters only the one-time sampler
  Q (log2 Q = k(1/2+1/h)), NEVER a q-power in the cap; h>=4 only for feasibility.
  s enters only via b=2^s-1, whose exponent in the star-cell probability is fixed
  at 3/2 for every b; raising s walks E(beta)=2+(3/2)beta UP TO the ceiling 7/2
  at beta=1 (b<=q), never past it.
- CAP MECHANISM (exact): (a) the star-cell probability exponent c=3/2=1+1/2 --
  1 from the one-coordinate-flip-per-block selection probability 1/(b+1); 1/2 from
  the influence/right-hit balancing step min{1,f_R/(b+1)} <= (f_R/(b+1))^{1/2}
  with I_L <= sqrt(f). (b) trace-moment dimension cost RULED OUT (orthogonal).
  (c) prob-vs-sampler tradeoff RULED OUT (no tradeoff; sampler orthogonal).
  (d) external barrier = Nag App I Thm I.2 (affine cells).
- Exact python: Nag theorem A.4 inequality, 0 violations (tight); fixed-thin-fan-in
  exponent 2 in (b+1) confirms 3/2 is the crossover fixed by geometry, not by s.
- VERDICT: (a) NO extension (no (s,h) gives E>7/2); (b) HARD CAP within the
  star/affine family (fixed point E=7/2) AND a chosen point in WATSON-5's sense;
  (c) residual = a NONLINEAR NON-COSET LEAF PARTITION with mixed-difference
  exponent c>3/2 (alpha>1/2), exact one-sided absorption; arity = the cell leaf
  (not gate fan-in, not block count r); symmetry = the two-half a(x)b
  rank-one-selector absorption; scale unchanged (Q's one-time dimension factor and
  the sqrt(mu) load are inert; only the leaf's q-exponent moves).

## Build-out / disposition

- Consistent with WATSON-5: c = 3/2 = 1+alpha, alpha = 1/2; E = 2+(1+alpha).
- The STAR/AFFINE family is CLOSED: hard-capped at 7/2 (no (s,h) extension).
- Residual = nonlinear non-coset leaf partition with c>3/2 -> dial_56 (RUNNING).
- No new WATSON this cycle: WATSON-5 already surveyed the beyond-3.5 closure;
  a further search on the specific leaf class would rename the same closure
  (strict WATSON five-failure rule). dial_56 is the concrete ground test.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED.
- LITERAL/BIG (wire-charged restriction): reaches 3.5; STAR/AFFINE family
  HARD-capped at 7/2 (dial_55).
- RESIDUAL: nonlinear non-coset leaf partition c>3/2 (genuine next stratum) OR
  full depth-3 arbitrary poly (unbounded open).
