# Tier-3 relocation loop — cycle 06 (dial_53: correct instrument; S5 genuine; new sub-lemma)

Date: 2026-12-23. HEAD ~4dabca09. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 06 answer consumed

dial_53 `papers/loop_settlement_dial_53.md` (commit 4dabca09): built the
CORRECT (MIXED) instrument and re-ran the Live-Literal sub-claims on it.

INSTRUMENT: MIX(c, structure, gate): n vars; m=n^c support-4 bottom gates
(OR_4 / Maj_4, f_i=4); overlap structure in {all-4-subsets, Nag Rmk 5.1 cyclic
orbits, product/grid, random, disjoint}; each live var in ~W/n=4m/n gates (high
multiplicity); R_lit = Theta(n^{c-1}); symmetric top. Mixedness VALIDATED: every
family has both E[lit]>0 and E[big]>0 (e.g. ORfam_cyc n=80 k=3: E[lit]=2140,
E[big]=263) -- unlike the degenerate death families. Brute validation vs 3^n
enumeration: max |diff| = 0.00e+00.

S1-S6 on the instrument:
- S1 touching bound HOLDS all; S2 zero-bad-columns HOLDS; S3 big-gate rarity
  HOLDS with c=1 (c_global_max 0.378); S4 literal-only knapsack HOLDS;
  S6 exponent 3->3.5 HOLDS (ratio sqrt(n/k)).
- S5 ADVICE BUDGET: FAILS on Nag's regular cyclic OR family (naive gap +24..+121
  bits; best fold +10..+19 bits, GROWING; D=2^{Theta(n)}, log2 D ~ 0.64-0.75 n
  for k>=2); CLOSES on all-4-subsets / product-grid (rank-1 Delta, advice log2 n).
- KEY: the mixed structure admits a sub-budget fold IFF Delta(z) collapses to few
  statistics; Nag's extremal family does NOT.
- NEW PROVED SUB-LEMMA (rank-1 literal collapse): for the complete support-f
  family, Delta_j(z) = C(|Zset|, f-1) for EVERY live j, so advice collapses from
  k log2 R to log2 n. (Lean skeleton spec'd only, not built.)
- Task 5: Nag 22774131 absorbs one-sided behaviour into exact scores
  (mixed-difference Delta_i in {-1,0,1}) and realises the "one sampler for every
  selector" primitive -- SUPERSEDES S5 as a route to 3.5, but does NOT prove S5
  as stated (S5 remains formally open as the black-box-restriction statement).

## Build-out / disposition

- The CORRECT instrument works: S1-S4/S6 hold at f_i~4; the WHOLE difficulty is
  S5 (exactly as dial_51 predicted). No scaffolding break.
- S5 residual = the sub-budget fold on the EXTREMAL family (D=2^{Theta(n)}).
- One fold construction dial_53 did NOT test: the 22774131 exact-score /
  mixed-difference mechanism (Delta_i in {-1,0,1}) -> dial_54 (python-only).
- Lean candidates (FLAGGED, NOT built; slot priority = Tier B settlement):
  touching_bound (dial_51, S1) and rank-1 literal collapse (dial_53) -- both
  self-contained PROVED finite-counting inequalities.

## Cycle 06 WATSON leg (WATSON-4, commit eea3006a)

`papers/watson_tier3_batching.md`: the S5 batching object is NOT import-unavailable
-- it is EXHIBITED verbatim in Nag 22774131: the FIXED-TRACE-MOMENT SIMULTANEOUS
MATRIX SAMPLER, inside the Hamming-star absorption frame (Tropp matrix Bernstein).
So S5 is SUPERSEDED as a route to the 3.5 wire exponent, and the frame is NAMED
(not unavailable). Whether the mechanism PROVES S5 as stated (vs merely routes
around it) is the dial_54 test.

## Route ledger (carried blocker)

- MOMENT/TAIL route: CLOSED (dial_48/49/50/52).
- LITERAL/BIG route: LIVE; correct instrument built; residual = S5 on extremal
  family; the S5 object (fixed-trace-moment matrix sampler) exists in Nag
  22774131; 3.5 reached; whether it PROVES S5 or only supersedes = dial_54.
