# Tier-3 relocation loop — cycle 15 (WATSON-9: symmetrization cannot cover chi>0; one genuine dial)

Date: 2026-12-23. HEAD ~e348f7d8. Carried-blocker (Tier B is a MILESTONE toward
Tier C; full done-when governs). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 15 answer consumed

WATSON-9 `papers/watson_tier3_symmetrization.md` (commit e348f7d8): can a per-level
cover for chi>0 exist (symmetrization or poly-size sufficient statistic)?

- NO function-preserving SYMMETRIZATION for chi>0 with an ASYMMETRIC read map. A
  function-preserving symmetrization IS the count cover re-expressed: it exists
  iff the read map phi is COUNT-MEASURABLE (S_m-invariant) OR the read layer is
  exchangeable -- i.e. EXACTLY the chi=0 stratum. Symmetrization = the Reynolds
  projection P -> P^unif, which DROPS the arrangement the function reads (Fig 12
  :5/:46-47/:94); the only function-preserving symmetrization is the full m!
  Reynolds average, and even that needs phi S_m-invariant.
- Route (b) = de Finetti PARTIAL EXCHANGEABILITY w.r.t. a statistic T; the minimal
  |T| for the GENERAL read layer is D_res = 2^{Theta(n)}.
- chi is KNOWN IN STRUCTURE (not a single named scalar): it is the
  DISTANCE-TO-EXCHANGEABILITY defect (weighted conditional TV distance to the
  uniform-on-the-type-class). Nearest named objects: finite de Finetti bound 4k/n;
  the microcanonical-canonical relative entropy; the RSB overlap-distribution
  order parameter P(q) (a distributional defect, not the correlation).
- The residual "cover for chi>0" IS C8 (MissingLemma_MiddleDecorrelationHyp)
  re-identified.
- ONE GENUINE DIAL: for a COUNT-MEASURABLE read map phi = f(W), the count cover is
  EXACT even for chi>0.
- (iii) BOTH, and the split is the finding: count-measurable read map = a genuine
  cheap exact DIAL; general asymmetric read map = the UNBOUNDED OPEN PROBLEM (=
  C8, D_res=2^{Theta(n)}, fenced by natural proofs).

## Build-out / disposition (cycle 15)

- dial_61 STEERED: test the COUNT-MEASURABLE case (cover exact even for chi>0) vs
  the ASYMMETRIC case (C8 wall); determine WHICH SIDE the general depth-3
  THR∘THR∘THR circuit falls on; report whether the split is the same chi*=0
  boundary or a NEW boundary.
- No new room (dial_61 is the test). dial_59 still pending.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED. LITERAL/BIG wire route: capped 7/2.
- DEPTH STRATUM: order parameter chi (read-layer distance-to-exchangeability);
  the cover (count state) is exact iff chi=0 OR the read map is count-measurable.
  The general asymmetric case is C8 = the wall.
