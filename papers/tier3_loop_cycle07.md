# Tier-3 relocation loop — cycle 07 (dial_54: S5 superseded confirmed; route capped at 3.5)

Date: 2026-12-23. HEAD ~a53f8c2b. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 07 answer consumed

dial_54 `papers/loop_settlement_dial_54.md` (commit a53f8c2b): the Nag 22774131
exact-score / mixed-difference mechanism as an S5 fold on the extremal cyclic OR
family.

MECHANISM STATED (verbatim from 22774131): two-half star cell (r Hamming blocks
b=2s-1; products of radius-one Hamming stars partition the cube into 2^{q-k}
cells of size 2^k, k=rs; half the blocks live-left u, half live-right v, each
N=2^{k/2} choices; cell address z); mixed-difference absorption
Delta_i(z,u,v)=T_i(z+u+v)-T_i(z+u)-T_i(z+v)+T_i(z) in {-1,0,1} (four corner
scores form an additive rectangle; one-sided terms absorbed into exact scores);
one sampler for every selector Ehat_D=(Q/N^2) Sum_j D(U_j,V_j) e_U e_V^T with
error <= ||E_D||/(QN) SIMULTANEOUSLY for all rank-one selectors (no dictionary);
fixed trace moment (Tropp) Q=O(N h eta^-2 (4N^2 I)^{1/h}), h=4 => Q~2^{3k/4}n^{O(1)}.

EXACT ADVICE TABLE (mixed regime k~n/4; budget k - log2 n):
- naive k log2(2R+1); group-by-value log2 D; 22774131 fold log2 D_res.
- DECISIVE: D_res = 2^{n-k} EXACTLY at n=20,26,28 -- the column->residual-matrix
  map is INJECTIVE, i.e. the mixed-difference surrogate is MAXIMALLY
  INCOMPRESSIBLE (log2 D_res ~ n-k ~ 0.75n), >= group-by-value and >> budget.
  Robust to split (consecutive/interleaved) and live set.

VERDICT:
(a) ONLY SUPERSEDES, does not prove S5. The fold object (residual matrix) has
    D_res=2^{n-k}; no per-column advice fold exists, of Delta(z) or of the
    surrogate. The budget saving is the ONE-TIME fixed operator-norm sampler
    (~2^{3k/4}, o(1)/column), a different primitive from an advice fold.
(b) No S5 Lean skeleton; touching_bound and rank-1 collapse specs stand.
(c) Residual object (effect terms): a FIXED, column-independent sample list of Q
    rank-one (u,v)-masks whose operator norm controls the residual-error matrix
    for all rank-one selectors simultaneously. arity = live-half dimension k/2
    (not gate fan-in 4); symmetry = two-sided (left x right) operator symmetry,
    universal over selectors, no dictionary; scale = one-time dimension factor
    amortised over 2^{n-k} columns vs the per-column advice count. Requires a
    TWO-HALF CELL, so the single-restriction frame CANNOT express it
    (structurally blocked, as measured).
(d) CAPPED AT 3.5 = 7/2 (star-cell prob O(r^{3/2} f / q^{3/2}) => W <~ q^{7/2});
    a superseding route to 3.5, not a new exponent.

Cycle-06 falsifier answered NEGATIVELY: no in-frame exact-score decomposition
kills the literal accumulation; the star absorption is a sampler in a two-half
frame.

## Route ledger (carried blocker)

- MOMENT/TAIL route: CLOSED (dial_48/49/50/52).
- LITERAL/BIG route (wire-charged restriction, Nag): reaches 3.5 via the
  Hamming-star two-half frame; CAPPED at 3.5; in-frame S5 structurally blocked.
- RESIDUAL: BEYOND 3.5 (arbitrary poly size) -- a NEW stratum.

## Disposition (cycle 08 = MAGNIFICATION to the beyond-3.5 stratum)

- WATSON-5: what object/route goes beyond the 3.5 wire exponent; is 7/2 a hard
  cap in the paradigm or a chosen point; is there a barrier.
- dial_55: test whether the star-cell cap extends (higher trace moments h>4,
  larger cells) -- does W<~q^{7/2} move.
