# WATSON loop sqspectra_01 - empirical spectra at larger parameters: squared clocks k=8..16 and product clock d=0..12, kernel witnesses, no crossing found

QUESTION: Compute empty-oracle spectra beyond current proof reach,
ahead of proofs, for the squared clock sq1 kappa=(s+x+1)^2 at
k=8..16 (fuel k^2, representations s+x+1=k) and for the product
clock at K=3d+4, d=0..12 (altCode oracle reach altQ d =
(5*3^d-1)/2). Compare, per k resp. per d: empty attainments vs
oracle gadget attainments (gadget2b family shapes for sq1, altCode
for product). Any kernel-verified empty attainment at or above the
gadget value at a family point refutes persistence at that point;
any product d with a kernel empty attainment at or above altQ d is
saturation evidence at that d. Effect terms: a crossing gives
proof rooms an exact threshold; no crossing gives thresholds the
other way (a Phi proof needs only separate below the gadget values
at the named points). No P=NP or P!=NP claim either way.

DOMAIN CENSUS (per object, never averaged):
- D1 squared empty spectra (COMPILED PROBE, this loop; Node replica
  of OEvalnQ with BigInt pair/unpair, codes interned as node arrays
  by size, memoized evaluation keyed by (code,fuel,input), size-10
  roots streamed without interning; validator: Python replica and
  sqbound_01 published values, k=8 max 8 and k=10 max 21 reproduced
  exactly): exhaustive over all codes of exact size s at every
  representation of k. FULL exact maxima (all representations):
  k=8:8, k=9:8, k=10:21, k=11:29 (size-10 roots streamed: 39267455
  codes at the s=10 representation). For k=12..16 exhaustive only
  over representations s<=10 (exact maxima 37,35,44,49,72); the
  remaining representations s=11..k-1 were searched heuristically
  (D3), giving lower bounds only there.
- D2 squared oracle gadgets (PROBE for the scan, KERNEL for the
  named instances): four gadget shapes (gR = rfind' (comp right
  (rfind' query)), gL = rfind' (comp left (rfind' query)),
  rfind' (prec query query), rfind' (prec right query)), padded to
  every representation size, threshold oracles n<=T scanned over
  all T<=k^2 (Python replica, validated: gR at (64,22) threshold
  17). Best shape values per k in the table. Kernel instances in
  SqSpectraShadow.lean: gadget_k8 (64,22), gadget_k13 (169,79) at
  a non-family fuel by direct guard verification, gadget_k14
  (196,79), all via gadget2b_eval_from (replayed, kernel).
- D3 squared heuristic search for s>=11 reps (PROBE): genetic
  search in Node (population 600-1200, 60-120 generations, same-size
  subtree crossover/mutation, seeds = exhaustive winners padded
  size-preservingly), plus random+hillclimb samples. One seed bug
  found and discarded this loop (an oversize seed leaked into
  smaller representations; rerun with a size check, and the two
  codes that beat the exhaustive witnesses re-verified in the
  Python replica: k=13 s=12 q=43 and k=14 s=13 q=52, both now also
  kernel in the file as sqw_k13_s12, sqw_k14_s13).
- D4 product spectra (PROBE exhaustive over s<=10 reps by the same
  Node engine, FULL exact at d=0 (max 2), d=1 (max 5), d=2 (max 17,
  size-10 streamed); s>10 representations by named families
  (tower/pump/junk pairings, Python) and random+hillclimb search
  (Node), codes re-verified in Python where they set the bound):
  empty lower bounds only, no maximality claimed for d>=3.
- D5 product oracle family (KERNEL): altCode_tmcost (replayed
  rfindAlt_eval), altQ_table d=0..12 by kernel decide on literals.
- D6 product empty families (KERNEL): towerCode_tmcost (replayed
  towerCode_eval), tower_junk_tmcost (pair tower junkCode, clock
  2t+u+11, q=3t+14), tower_rfQuery_tmcost (pair tower (rfind'
  query), clock 2t+12, q=3t+15). Kernel lower bound per d in the
  table is the best of unpadded tower (odd K), tower+junk, and
  tower+rfind-query at that K.
- D7 depth3Code (KERNEL instances + PROBE scan): depth3Code0
  (16,4) and depth3Code2 (40,12) kernel by costB decide;
  depth3Code3 at own size fuel 58 is none kernel (evalB decide +
  agreement), matching the probe guard failure for T>=3 at own-size
  fuel. At product representations K=3d+4 (d<=12) depth3v/gated
  variants attain at most 17 (gated0L16 at (40,0), probe). At
  guard-maximal larger fuels (not product representations of the
  code size) depth3v T=3,L=21 attains 132 at fuel 94 and T=4,L=21
  attains 220 at fuel 270 (probe scan, step 7): the F^(7/8)-type
  family, irrelevant at the tested product clock values because
  altQ is exponential in d.
- D8 kernel-vs-compiled discipline (measured this loop): direct
  OEvalnQ kernel decide on a single size-10 code at fuel 256 is
  stuck at Nat.unpair (measured, scratch); costB kernel decide
  (decide +kernel at maxRecDepth 100000, via SlotIIAtom evalB
  budget recursion) succeeds on every single-code witness in the
  file (measured, EXIT=0, standard trio or no axioms, no native
  tokens). Exhaustive-table kernel decide was not attempted for
  k>=9 (sister measurement sqbound_12/13: stuck at 352s/46s on
  the 134285-code table); maximality statements below for k>=9 are
  compiled-probe exact, not kernel theorems.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-15. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_sqbound_02.md`..`loop_sqbound_15.md` (census and
  verdict sections read): gadget2b families ~k^2/2 at k=M+2,
  sq1 gaps (64,22) and (16,9) sq0, empty witness 123 at k=63,
  towers ~k^(7/4) replica, psi bound not empty-specific,
  persistence UNKNOWN both squared clocks at HEAD.
- `papers/loop_collapse_02.md`, `loop_collapse_06.md`,
  `loop_collapse_14.md`, `loop_collapse_15.md` (read) and a grep
  census of `loop_collapse_01.md`..`15.md` verdict lines: altCode
  family (5*3^d-1)/2 at K=3d+4, depth3 actual ~F^(7/8) at
  guard-maximal parameters (kernel bound crossing for T>=512 in
  loop_collapse_15), rfindNest actual 1, sqCode actual 0.
- `lean/SquaredBoundShadow.lean` gadget block and
  `lean/BothCollapseShadow.lean` altCode/tower/depth3 blocks
  (read, READ ONLY; replayed by declaration name into the new
  file). Note: HEAD moved during this loop (6928fa21 to
  5af4ff1b, collapse_16 landed); declaration names were re-verified
  present in the current BothCollapseShadow.lean before replay.
- `lean/SlotIIAtom.lean` sections 11 and the codeSize/evalB/
  codesUpTo infrastructure (read): OEvalnQ, tmCost, costB agreement,
  pumpCode. Prediction: costB kernel decide succeeds where direct
  OEvalnQ kernel decide sticks (budget recursion vs Nat.unpair);
  corroborated by D8 measurement.
- Compiled probes this loop (labelled PROBE above): Node exhaustive
  and genetic evaluators, Python OEvalnQ replica. Replica validated
  against published values before use (gadget 22 at fuel 64,
  wideTree 72, tower 14/17/20/23, altQ values, gated 1710 at 412,
  k=8/k=10 exhaustive maxima 8/21 from sqbound_01).
- Sources not opened this loop: sister files beyond the blocks
  named; never ABSENT.

VERDICT (per k, squared clock sq1; gap = gadget probe best minus
empty lower bound overall):
- k=8, F=64: empty max 8 FULL (probe exhaustive; kernel witness
  sqw_k8 = 8). Gadget probe best 22 (gR at (5,2), T=17; kernel
  gadget_k8 = 22). The sister gap (64,22) stands. Gap 14.
- k=9, F=81: empty max 8 FULL (kernel sqw_k9 = 8). Gadget probe
  best 22 (gR at (8,0), T=16). Gap 14.
- k=10, F=100: empty max 21 FULL (kernel sqw_k10 = 21). Gadget
  probe best 46 (gL at (7,2), T=50). Gap 25.
- k=11, F=121: empty max 29 FULL (kernel sqw_k11 = 29). Gadget
  probe best 46 (gL at (8,2), T=50). Gap 17.
- k=12, F=144: empty exact over s<=10 reps 37 (kernel sqw_k12 = 37
  at s=10,x=1); s=11 rep heuristic best 11. Empty LB 37. Gadget
  probe best 46 (gL at (5,6), T=51); note the gR shape alone gives
  only 22 here (plateau), below the empty LB 37: a plateau
  artefact of that one shape, not a crossing (gL attains 46).
  Gap 9.
- k=13, F=169: empty exact over s<=10 reps 35; heuristic s=11:30,
  s=12:43. Empty LB 43 (kernel sqw_k13_s12 = 43 at (12,0)).
  Gadget probe best 79 (gR at (10,2), T=101; kernel gadget_k13 =
  79 at fuel 169, a non-family fuel). Gap 36.
- k=14, F=196: empty exact over s<=10 reps 44 (kernel sqw_k14);
  heuristic s=13:52. Empty LB 52 (kernel sqw_k14_s13 = 52).
  Gadget probe best 79 (kernel gadget_k14 = 79, family point
  a=3). Gap 27.
- k=15, F=225: empty exact over s<=10 reps 49 (kernel sqw_k15);
  heuristic s>=11 best 46. Empty LB 49. Gadget probe best 79
  (gR at (8,6), T=102). Gap 30.
- k=16, F=256: empty exact over s<=10 reps 72 (kernel sqw_k16 = 72
  at s=10,x=5); heuristic s>=11 best 61 (s=15,x=0). Empty LB 72.
  Gadget probe best 79 (gR at (9,6), T=102). Gap 7, the narrowest
  in range; the s>=11 representations are not exhausted, so this
  margin is probe evidence only. No kernel witness at or above
  any gadget value was found at any k in 8..16: no crossing, no
  refutation at any tested k. Persistence for sq1 remains
  UNKNOWN (no Phi proved here); thresholds for proof rooms: a
  Phi below gadget must separate at k=8 (22 vs max 8), k=13/14
  (79 vs LB 43/52), and must respect the thin k=16 margin (79 vs
  LB 72, s>=11 unexhausted). Next gR family point is a=4, k=22,
  q=211 (outside this range, not computed here).

VERDICT (per d, product clock at K=3d+4; altQ kernel):
- d=0, K=4, altQ=2: empty max 2 FULL exact (kernel prodw_d0 = 2).
  Saturation at d=0 (empty attains altQ 2), trivial scale.
- d=1, K=7, altQ=7: empty max 5 FULL exact (kernel prodw_d1 = 5).
  No saturation.
- d=2, K=10, altQ=22: empty max 17 FULL exact (kernel prodw_d2 =
  17). No saturation.
- d=3, K=13, altQ=67: empty LB 20 (kernel tower unpadded). Gap 47.
- d=4, K=16, altQ=202: empty LB 21 (kernel tower+rfind-query;
  probe exact over s<=10 reps is 10). Gap 181.
- d=5, K=19, altQ=607: empty LB 29 (kernel tower). Gap 578.
- d=6, K=22, altQ=1822: empty LB 30 (kernel tower+rfind-query).
  Gap 1792.
- d=7, K=25, altQ=5467: empty LB 44 (probe heuristic at (25,0),
  Python-verified; kernel tower gives 38). Gap 5423.
- d=8, K=28, altQ=16402: empty LB 35 (kernel tower+junk). Gap 16367.
- d=9, K=31, altQ=49207: empty LB 50 (probe heuristic at (31,0),
  Python-verified; kernel tower gives 47). Gap 49157.
- d=10, K=34, altQ=147622: empty LB 44 (kernel tower+junk; probe
  family/heuristic best 35). Gap 147578.
- d=11, K=37, altQ=442867: empty LB 56 (kernel tower). Gap 442811.
- d=12, K=40, altQ=1328602: empty LB 50 (kernel tower+junk; probe
  heuristic best 44). Gap 1328552.
No d>=1 has an empty construction at or above altQ d (kernel or
probe); margins grow exponentially with d. Saturation evidence
exists only at d=0. Product persistence remains UNKNOWN (no Phi
proved here); spectra probe is consistent with the sister
kernel bound programme (loop_collapse_14/15), which remains the
proof route. depth3Code contributes nothing at these clock
values (D7): kernel T=0/T=2 instances (16,4), (40,12) sit far
below altQ at their K, and T=3 already fails at own-size fuel.

Shadow: `lake env lean SqSpectraShadow.lean` EXIT=0.
#Axiom audit: standard trio for all tmCost theorems listed at the
file end; altQ_table and the pure costB decide instances depend on
no axioms; 0 sorryAx; no native_decide tokens in the file.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not updated
this loop; sister files untouched (SquaredBoundShadow.lean and
BothCollapseShadow.lean read only).

Closures searched: exhaustive compiled spectra sq1 k=8..11 (full)
and k=12..16 (s<=10 reps exact, s>=11 genetic/random/family
search); gadget shape scans (4 shapes, all thresholds, all reps
k=8..16); product exhaustive s<=10 reps d=0..12 (full at
d=0,1,2), tower/junk/rfind-query kernel families, depth3/gated
variants at product reps and guard-maximal fuels; kernel costB
decide on every committed witness (direct OEvalnQ kernel decide
measured stuck). Not searched: exhaustive s>=11 squared
representations (337M+ codes at s=11), exhaustive product
representations s>10, kernel exhaustive tables at k>=9, gadget
shapes beyond the four scanned, k>=17 squared or d>=13 product.
