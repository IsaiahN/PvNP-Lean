# Tier-3 relocation loop — cycle 04 (build-out + INSTRUMENT CORRECTION)

Date: 2026-12-23. HEAD ~fd84ae8e. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 04 answer consumed

dial_51 `papers/loop_settlement_dial_51.md` (commit fd84ae8e) on Nag 2026's
LIVE-LITERAL LEMMA (Open Problem 8.2, zenodo 10.5281/zenodo.22382524):

- Decomposed into S1..S6. PROVED: S1 (touching union bound), S2 (zero-bad-column
  selection), S3 (big-gate rarity, CONDITIONAL on imported Kane-Williams
  anti-concentration; c=1, measured sup 0.50), S4 (literal-only knapsack
  residualization), S6 (exponent consequence 3->3.5). OPEN: S5 (core batching
  primitive / advice budget).
- S5 exact failing term: literal data Delta(z) in [R_lit]^k needs
  k log2 R_lit = Theta(k log n) advice vs the k - sigma log n budget; a
  multiplicative gap no parameter closes. OR-family n=80: k=1->+8.6, k=3->+25.4,
  k=9->+73.1 bits; 0 on all death families.
- NAG 22774131 (Hamming-star route) already proves 3.5 INDEPENDENTLY.

## THE INSTRUMENT CORRECTION (why the track reopens legitimately)

dial_51 proves the DEATH FAMILIES ARE DEGENERATE for the literal/big split:
every family is all-big (R_lit=0: F_repMaj^d, F_nested, exp, domtail) or
all-literal (R_big=0: identity+topMaj, thrshift). NO death family is MIXED, so
they cannot adjudicate the Live-Literal core. The core lives only in THIN
HIGH-MULTIPLICITY supports (f_i ~ 4; OR-family R_lit ~ W/(8n) = n^2/8 vs
touching scale kW/n = kn).

CONSEQUENCE: the cycle-03 scoped genuine-absence verdict was measured on a
DEGENERATE instrument. The "absence" is scoped to that instrument, not to the
core. Per strict WATSON Fig 6:32 ("An instrument is not built from a
description. It is improved from a worse instrument already returning
something") the correct move is to build the CORRECT instrument. This is a
rescope by misprediction, NOT churn.

## Build-out (cycle 05)

1. NEW INSTRUMENT: thin high-multiplicity family -- supports with f_i ~ 4 and
   multiplicity ~ W/n per live variable (the OR-family), which is MIXED and can
   actually exercise the literal/big split. Replace the death families as the
   test instrument for the Live-Literal core.
2. S5 RESIDUAL: the batching primitive -- fold Delta(z) into the top linear form
   for ALL columns in 2^{n-k} poly(n) within k - sigma log n advice (the
   "matrix sampler accurate for all rank-one selectors").
3. Effect-term proof-obligation: arity f_i ~ 4 high multiplicity ~ W/n per live
   variable; symmetry signed incidence |Delta_j(z)| <= Theta(W/n); scale n->inf,
   W ~ n^{3.5}.

## Disposition

- dial_53: build the new instrument + re-run S1..S6 on it (esp. S5).
- WATSON-4: batching primitive / all-rank-one-selector sampler analogues
  (sketching, subspace embeddings, list decoding, PRG-fooling-all-tests); and
  whether Hamming-star already supersedes S5.
- Lean candidate (flagged, NOT built): dial_51 specced `touching_bound` (S1, a
  self-contained PROVED finite-counting inequality over Q) as a possible kernel
  artifact -- carried-blocker, not settlement.
