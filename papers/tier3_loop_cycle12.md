# Tier-3 relocation loop — cycle 12 (COMPLETE) + TERMINATION: wire paradigm exhausted at 7/2

Date: 2026-12-23. HEAD ~e2c82b25. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 12 answer consumed (part 2)

dial_58 `papers/loop_settlement_dial_58.md` (commit e2c82b25): the residual-charge
contraction test.

- Charge functional Ch(C) = (E ||C({X_i})||^2)^{1/2} over N=B independent
  mean-zero residual atoms; ledger E = (1+alpha) + 1/beta, c = 1+alpha = 3/2;
  beta = 1/2 is the "sqrt"; cheaper than sqrt <=> beta < 1/2 <=> E > 7/2.
- CONTRACTION CHARGE TABLE (exact): (a) simple sum (Pythagoras/variance) beta=1/2,
  E=7/2; (b) grouped/blocked beta=1/2+g/2, E=7/2-g (WORSE); (c) orthogonal/
  decoupled beta=0 but INAPPLICABLE (needs disjoint ranges -- absent); (d)
  non-comm Khintchine / matrix-Bernstein beta=1/2+o(1), E=7/2; (e) chaining/Dudley
  beta=1/2, E=7/2; (f) entropy method beta=1/2+o(1), E<=7/2; (g) rank-1
  exploitation beta=1/2, E=7/2. 7/7 APPLICABLE families have beta >= 1/2.
- VERDICT: (a) NO concrete contraction beats the sqrt; (b) the sqrt is a HARD
  FLOOR on this axis -- capping term = the VARIANCE/PYTHAGORAS IDENTITY: for
  independent mean-zero residuals E||Sum X_i||_F^2 = Sum E||X_i||_F^2 = B EXACTLY,
  so the RMS charge is exactly B^{1/2}. Genuineness: S1 orthogonality ABSENT, S2
  negative correlation ABSENT, S3 high-rank/whitening ABSENT. Hypothetical cheaper
  charges need absent structure. (c) residual object for beta<1/2 = a contraction
  with exploitable correlation / orthogonality / high rank.
- CONFIRMS WATSON-7 5b8d207e with exact numbers. With dial_57 (partition
  terminal), E = 7/2 is a HARD CAP of the depth-2 wire paradigm; alpha -> infinity
  lives PAST it.

## TERMINATION (scoped exhaustion of the wire-charged route)

- BOTH axes of the wire-charged restriction route are now TERMINAL:
  - PARTITION axis: terminal (dial_57, weight-histogram reduction, product-breaking
    inert, 14 leaves all band-bound).
  - RESIDUAL-CHARGE axis: hard floor sqrt (dial_58, variance/Pythagoras identity,
    7/7 contractions beta>=1/2).
- => E = 7/2 is a HARD CAP of the depth-2 wire paradigm. This is a SCOPED hard cap,
  NOT an absence proof (Tether Fig 8:39; the sqrt/band is a filter, not the verdict).
- The full depth-3 TC0 CAPP at arbitrary poly size (alpha -> infinity) lives PAST
  the wire paradigm, fenced by the NATURAL-PROOFS barrier at threshold depth 3
  (Werby 2026 / Naor-Reingold in TC0) -- a different target.
- ACTION: TERMINATE the depth-3 wire-charged relocation track as a scoped
  EXHAUSTION result at E = 7/2. Reopen only on a genuinely new object (exploitable
  correlation / orthogonality / high-rank structure the adversary denies, or a
  new axis). The track reached its natural end: the delta closed.

## Route ledger (FINAL, carried blocker)

- MOMENT/TAIL route: CLOSED (dial_48/49/50/52; Theta(1) floor even at oracle).
- LITERAL/BIG wire-charged route: reaches 3.5; HARD-CAPPED at 7/2 (dial_55 star/
  affine; dial_56 nonlinear count-move; WATSON-6 band known; dial_57 partition
  terminal; WATSON-7 + dial_58 charge axis hard floor).
- FULL depth-3 arbitrary poly: PAST the wire paradigm; natural-proofs fence at
  depth 3; the single open import named (C8 non-natural non-moment decorrelation
  object).

## Honest summary of the track

Nine-plus cycles relocated the residual cleanly and produced exact, falsifiable
results at every step: instrument correction (dial_51), S5 isolation and
supersession (dial_53/54), star/affine cap 7/2 (dial_55), nonlinear cap with the
band mechanism (dial_56, corrected by WATSON-6), partition-axis terminality
(dial_57), and the charge-axis hard floor (WATSON-7 + dial_58). The depth-2 wire
paradigm is exhausted at 7/2 as a scoped result; the full problem is fenced past
it. No frontier jump; no P=NP/P!=NP claim.
