# Tier-3 relocation loop — cycle 08 (WATSON-5: 7/2 chosen not hard cap; target = nonlinear partition)

Date: 2026-12-23. HEAD ~203fbc9e. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 08 answer consumed

WATSON-5 `papers/watson_tier3_beyond35.md` (commit 203fbc9e).

- LEDGER: e = 2 + (1+alpha). 7/2 = the alpha=1/2 point of the explicit ledger
  (Nag 22774131 section 7 Open target 4, verbatim: a partition whose mixed
  dependence decays with a higher power of the length raises the wire exponent by
  the same amount through the identical ledger). So 7/2 is a CHOSEN POINT, not a
  hard cap.
- ONLY NAMED BARRIER IS PARTIAL: Nag Appendix I, Theorem I.2 -- AFFINE cells
  cannot make the square-root cost sublinear for a square-root-charge compiler;
  "other nonlinear partitions remain open".
- OBJECT BEYOND: a HIGHER-ORDER NONLINEAR PARTITION (mixed-decay q^{-(1+alpha)},
  alpha > 1/2), equivalently a RESIDUAL CHARGE CHEAPER THAN THE SQUARE ROOT.
  Frame NAMED (the star/trace-moment frame generalised, an import); the AFFINE
  route is where "import unavailable here" applies.
- TWO AXES: (a) depth-2 wire exponent beyond 3.5 = a GENUINE NEXT STRATUM
  (explicit ledger, named object, named PARTIAL barrier, concrete falsifiers);
  (b) full depth-3 TC0 CAPP at arbitrary poly size = the UNBOUNDED OPEN PROBLEM
  (ledger needs alpha -> infinity; fenced by the natural-proofs barrier at
  depth 3, a different target).
- REVERSED BY: a proof that every partition (nonlinear included) has alpha <= 1/2
  (would make 7/2 a hard cap); or an explicit nonlinear partition with alpha > 1/2;
  or a proof the square-root cost is unavoidable for every partition class.
- Context: CTW 2026 (ECCC TR26-039) is the SIZE/gate axis n^{2.5-eps} -- a
  DIFFERENT axis from the wire exponent; HHTT FOCS2021 is a filter, not a verdict.

## Build-out / disposition (cycle 09)

- Residual relocated to a WELL-POSED target: a NONLINEAR partition with
  alpha > 1/2 (mixed-decay q^{-(1+alpha)}), or a proof alpha <= 1/2 is a hard cap.
- dial_55 (running): does the star-cell (s,h) ledger extend past 7/2.
- dial_56 (new): test concrete NONLINEAR partition families for alpha > 1/2
  (python-exact, small n); falsifier = fit the mixed-decay exponent.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED.
- LITERAL/BIG (wire-charged restriction): reaches 3.5, CAPPED at the alpha=1/2
  point; affine route blocked (Nag App. I).
- RESIDUAL: nonlinear partition alpha > 1/2 (genuine next stratum) OR full
  depth-3 arbitrary poly (unbounded open).
