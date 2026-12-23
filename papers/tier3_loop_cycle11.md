# Tier-3 relocation loop — cycle 11 (WATSON-6: band known mechanism; partition axis terminal; escape -> residual-charge axis)

Date: 2026-12-23. HEAD ~5e1f280f. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 11 answer consumed

WATSON-6 `papers/watson_tier3_boundaryband.md` (commit 5e1f280f).

- (i) The boundary band p=Theta(K/sqrt L) is KNOWN IN MECHANISM, NEW only in
  SCOPE: the tight equal-weight Littlewood-Offord (1943) / Erdos (1945) extremal
  case; the influence/boundary layer of a balanced threshold (KKL 1988;
  Benjamini-Kalai-Schramm 1999; Bollobas-Leader 1991); Nag's Lemma A.3 (I_L <=
  sqrt f) and the 1/2 of theorem A.4; in the wire-lower-bound literature the
  "central-limit square-root" gate survival / the "active plank" (IPS 1997 base
  1+sqrt2, stalled 30 years; Zhou-Li 2026 ScaleShift base 2, the 1/2 PROVED
  optimal for constant-margin interior product-rounding). NOT Nag App I. So
  dial_56's "NEW OBSTRUCTION" is OVERSTATED at the mechanism level; the genuine
  content is the SCOPE (all O(1)-move non-coset cells). RENAME RISK flagged
  (Fig 6:21; WATSON failure mode 1).
- (ii) No known object escapes: "import unavailable here" for the OBJECT; the
  FRAME is NAMED (anti-concentration / Littlewood-Offord / isoperimetric boundary
  / the active plank). Affine subspaces give band Theta(1/sqrt d); codes behave
  like subspaces; the "spread-variety" escape is defeated by the adversary's
  SUPPORT KNOB (a sparse support spanning both halves concentrates the restricted
  sum); a weight-balanced variety gives the binomial band at full support. The
  1/2 is a PROVED OPTIMUM for a named class (Zhou-Li). Per Fig 8:39 and Fig 9:60
  this is NOT an absence proof and the band is a FILTER, not the verdict -- the
  leaf stays the right thing to test (dial_57).
- (iii) A genuine next stratum to TEST, but the pool predicts it is TERMINAL for
  the PARTITION AXIS. The escape RELOCATES to the RESIDUAL-CHARGE AXIS (Nag
  section 7 item 1: a contraction of genuinely mixed residuals cheaper than the
  square root), NOT the partition axis.

## Build-out / disposition (cycle 12)

- Residual relocated to the RESIDUAL-CHARGE AXIS (Nag section 7 item 1).
- WATSON-7: is the residual-charge axis known; what contraction exists.
- dial_58: test concrete residual-charge contractions for sub-sqrt.
- dial_57 (running): the partition-axis test (B(V)); WATSON-6 predicts it caps.

## Cycle 11 partition-axis leg (dial_57, commit 55b3d1e1) -- CONFIRMS WATSON-6

`papers/loop_settlement_dial_57.md`: B(V) = max_theta Pr[Delta_T(z,m) != 0] over a
leaf's joint move set V (r=2 two-block cell, symmetric counting gate), computed
exactly, brute-validated (star B*sqrt L -> 2/sqrt pi = 1.1284).

- KEY STRUCTURAL FINDING (weight-histogram reduction): under the symmetric
  counting gate the per-move-pair mixed difference depends only on (|u|,|v|), so
  B(V) = max_theta Sum (N(w1,w2)/|V|) p_theta(w1,w2) -- B(V) is a functional of
  the leaf's JOINT WEIGHT HISTOGRAM ALONE; the PRODUCT-BREAKING IS INERT. Strict
  strengthening of dial_56.
- 14 leaves tested (affine subspaces/codes, low-degree GF(2) varieties, Hamming
  balls/spheres, parity/sum/rank constraints, random, extremal two-half): ALL have
  B(V)*sqrt L -> const > 0. Three showed a finite-L slope just past -1/2 but
  extending to L=48..256 they converge to a positive constant (0.565, 0.565,
  0.4235; c_tail ~ 1.5) -- ARTIFACTS, not escapes.
- VERDICT: (a) no concrete non-product leaf escapes; (b) the cap is the SAME
  threshold boundary band (universal B(V) <= Pr[Bin(2L,1/2) in (4K+1)-band] ~
  K/sqrt L), strengthened by the weight-histogram reduction; (c) the PARTITION
  AXIS IS TERMINAL -- the residual cannot be a non-product coupling of the
  two-half split; it must BREAK the weight-histogram reduction (an ASYMMETRIC
  gate) or RELOCATE to the RESIDUAL-CHARGE AXIS (Nag section 7 item 1) --
  confirming WATSON-6 5e1f280f.
- The boundary band is NOT escape-able by any leaf of the tested class; the only
  B(V)=0 leaf is the degenerate single-restriction one (Delta=0), excluded by
  dial_54/55.

## Route ledger (carried blocker)

- MOMENT/TAIL: CLOSED.
- LITERAL/BIG star/affine: capped 7/2 (dial_55).
- NONLINEAR count-move: capped 7/2 (band = known mechanism, new scope; dial_56
  corrected by WATSON-6).
- PARTITION AXIS: likely TERMINAL (WATSON-6).
- RESIDUAL-CHARGE AXIS: the new target (Nag section 7 item 1).
