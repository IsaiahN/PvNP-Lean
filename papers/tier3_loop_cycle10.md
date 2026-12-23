# Tier-3 relocation loop — cycle 10 (dial_56: nonlinear partitions capped at 7/2; NEW obstruction)

Date: 2026-12-23. HEAD ~49648fff. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 10 answer consumed

dial_56 `papers/loop_settlement_dial_56.md` (commit 49648fff): exact mixed-decay
exponent alpha over 12 nonlinear partition families (faithful r=2 two-block cell;
adversarial full-support threshold T=1[ones>=theta]; native q=2L; p=Pr[Delta!=0];
c=1+alpha; p computed exactly from the factorised joint law over 2^L configs,
brute-validated).

- NO concrete nonlinear partition achieves alpha > 1/2 (12/12 families c <= 3/2).
  Nonlinearity does NOT move the exponent -- only the constant. Partial-support
  scan (fraction 1, 1/2, 1/4): exponent INVARIANT.
- CAPPING TERM = the THRESHOLD BOUNDARY BAND: Delta!=0 forces ones(z) within +-2K
  of theta; ones(z) ~ Binomial(2L,1/2); so p = Theta(K/sqrt L) for O(1) K
  (-> c = 3/2) and p = Theta(1) for K ~ L (-> c <= 1).
- This is NOT Nag App. I's affine barrier (App. I is the affine-FLAT regime; here
  the subcube gives c->1, its worst case). It is the star's own theorem-A.4
  influence/right-hit 1/2 (dial_55's c = 1+1/2) GENERALISED -- a NEW OBSTRUCTION
  in scope, binding EVERY nonlinear non-coset count-move cell.
- Verdict: (a) no alpha > 1/2; (b) capping = the threshold boundary band;
  (c) residual = a THRESHOLD-TRANSVERSE, NON-PRODUCT LEAF PARTITION (arity = the
  leaf's K dial / non-count geometry; symmetry = two-half a(x)b absorption with
  the product BROKEN; scale unchanged -- only the leaf q-exponent c moves).
- HARD CAP within the tested class -- family-spanning, not a single-family
  accident: alpha = 1/2 is fixed by the gate's BOUNDARY MEASURE (a property of the
  threshold, not the cell); cells that widen moves do strictly worse.

## Build-out / disposition (cycle 11)

- Residual relocated to: a THRESHOLD-TRANSVERSE NON-PRODUCT LEAF PARTITION (the
  product broken) -- a leaf whose live variety makes EVERY adversarial threshold
  cut it in measure < c L^{-1/2}.
- WATSON-6: is the threshold-boundary-band obstruction KNOWN (verify the "new
  obstruction" claim); does a non-product leaf escape; is this the right stratum.
- dial_57: test concrete NON-PRODUCT leaves (affine subspaces, error-correcting
  codes, low-degree varieties) for the boundary-measure bound.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED.
- LITERAL/BIG star/affine: capped 7/2 (dial_55).
- NONLINEAR partition (count-move): capped 7/2, NEW obstruction = threshold
  boundary band (dial_56).
- RESIDUAL: threshold-transverse non-product leaf partition (genuine next stratum)
  OR full depth-3 arbitrary poly (unbounded open).
