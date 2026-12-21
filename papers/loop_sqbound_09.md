# WATSON loop sqbound_09 - squared clocks block stratum: Nat.pair fiber intervals + succ transitions proved (kernel), simultaneous solvability and depth accounting vs gadget open

QUESTION: Zoom to the block-coordinate stratum. (1) Fiber/
block geometry for Nat.pair: fibers {fst(unpair j)=a} and
{snd(unpair j)=b} as explicit sets, max-blocks as intervals,
succ(w) coordinate transitions with boundary case split.
(2) Block-coordinate hitting: simultaneous-zero search in
(a,b) block coordinates, Phi_pair by induction on coordDepth
sum over blocks, with disjoint-equation fuel case split.
(3) Units-correct depth accounting vs gadget M(M+1)/2+1 at
k=M+2: sharper block bound or depth crossing.

DOMAIN CENSUS (per object, never averaged):
- D1 fiber lemmas (kernel, this loop): actors j with
  unpair j = (a,b); currency: fst-fiber = interval part
  {a*a+a+b : b<=a} union discrete part {b*b+a : b>a}
  (`fst_unpair_eq_iff`); snd-fiber dually
  (`snd_unpair_eq_iff`); max-block {max(fst,snd)=t} =
  [t*t, t*t+2t] (`max_unpair_eq_iff`, via pair>=max^2 and
  pair<=max^2+2max).
- D2 succ transitions (kernel): actors pair u s + 1;
  currency coordinate updates: u+1<s gives (u+1,s)
  (`unpair_succ_fst_lt`); u+1=s gives (s,0)
  (`unpair_succ_fst_eq_pred`); s<u gives (u,s+1)
  (`unpair_succ_snd_lt`); s=u gives (0,u+1)
  (`unpair_succ_diag`). Within a max-block, succ increments
  fst in the first part, wraps to (t,0) at the midpoint, then
  increments snd, wrapping to the next block at the diagonal.
- D3 units lemma (kernel): actor clock parameter k>=4;
  currency k*k <= (sqrt k + 2)^4
  (`candidate_pair_bound_ge_k_sq`, via sqrt(k+1)^2>k squared).
- D4 representation + depth-1/cf4 hitting (sqbound_08/04/06,
  kernel): straight-line values determined by iterated
  unpair paths to coordDepth; triangular/square hits;
  cf4 fourth-power hits (first hit (sqrt(sqrt m)+1)^4).
- D5 psi/vBoundU/gadget families (sqbound_02/05, kernel):
  oracle-uniform query bound, empty value-range, oracle
  reach ~k^2/2 at K=k^2 both clocks.
- D6 sister cross-check (read sqbound_07/08): collapse_06
  spine_depth_guard, collapse_07/08 F-form/EBsum obstructions
  (comp sqCode tower, prec cf-term) - same guard-aware wall;
  not replayed here.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-08. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  085c836f, edited this loop): pair_eq, sq_*_le_pair,
  snd/fst_unpair_le_sqrt, hitDepth/coordDepth infrastructure.
- Lean core Nat.pair definition (printed sqbound_02):
  if a<b then b*b+a else a*a+a+b; Nat.unpair_pair API.
  Prediction: fibers split at b=a (resp. a=b) into interval
  and discrete parts (D1, corroborated).
- `papers/loop_collapse_06.md`, `loop_collapse_07.md` (read
  sqbound_07): spine_depth_guard and F-form obstructions;
  prediction that succ/block transitions (D2) are the
  guard-aware mechanism at prec/comp boundaries, consistent
  with D2's midpoint/diagonal wraps.
- Sources not opened this loop: sister files beyond records
  cited; never ABSENT.

VERDICT (per item, then per clock):
- Item (1) fiber/block geometry: PROVED (D1/D2, kernel).
  Fibers are interval-plus-discrete as displayed; max-blocks
  are intervals [t^2, t^2+2t]; succ transitions are the four
  cases in D2 (interior fst/snd increment, midpoint wrap to
  (t,0), diagonal wrap to next block (0,t+1)).
- Item (2) block-coordinate Phi_pair: NOT proved in general.
  Restated in block coordinates, simultaneous search from m
  descends blocks t=sqrt(m), sqrt(m)-1, ...; within a block
  (a,b) ranges over the interval with transitions D2, and
  deeper coordinates recurse on unpair(a), unpair(b) inside
  the block. A bound by induction on coordDepth sum would
  need a simultaneous-solvability lemma for coordinate
  equations in each block range (existence of a common zero
  within the block product), with the disjoint case degrading
  to the fuel term (steps <= sqrt F by guard, already in
  psi_bound). That solvability step is exactly what breaks:
  succ-containing components have zero conditions involving
  succ transitions (D2 boundary cases), not pure path
  equations, and solvability within block ranges is not
  established. Proved instances remain depth-1 (triangular/
  square) and cf4 (fourth powers, block depth 2).
- Item (3) depth accounting (units translation): at sq1
  clock representations s+x+1=k, searched index pair a m has
  a,m <= sqrt(x+1) <= sqrt(k)+1, coordDepth D <= s <= k.
  Candidate Phi_pair = (sqrt m + D + a + 2)^(2^D) steps:
  for D>=2 and max(a,m) of order sqrt(k) (typical reps with
  x of order k), the base is at least sqrt(k)+2 up to lower
  order terms and D3 gives (sqrt k+2)^4 >= k^2, i.e. the
  candidate steps bound alone is at least gadget scale
  k^2/2 before any per-step query factor - the candidate
  bound cannot separate at depth>=2. This is a bound-form
  crossing (candidate too weak), not an actual empty-reach
  crossing: proved families cf4L (steps about 4*m^(3/4),
  queries about k^(11/8) at clock reps) and depth-1 shapes
  attain far below gadget, and deep prec towers (replica
  k^(7/4)) remain below k^2/2 at tested k. No threshold k0
  with proved Phi<gadget exists in this file, and no empty
  family attaining gadget values at infinitely many k is
  proved either.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (D1-D3
  clock-independent; gadget family sqbound_02 stands).
- DERIVED-ABOVE-B0: not earned either clock (no saturation
  proof; candidate-bound crossing at depth>=2 is weakness of
  the candidate, not empty reach).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Fiber/succ geometry (D1/D2) is the
  coordinate language any future EmptyPhi-iter proof must
  use; sister EBsum/spine work (collapse_08/09) hits the
  same guard-aware wall from the product side.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged (items (1)-(8) header,
(8) kernel-structured sqbound_07); sqbound_09 additions
(fst_unpair_eq_iff, snd_unpair_eq_iff, max_unpair_eq_iff,
unpair_succ_fst_lt/fst_eq_pred/snd_lt/diag,
candidate_pair_bound_ge_k_sq) are kernel standard trio per
#print axioms. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated this loop; sister files
untouched (BothCollapseShadow.lean modifications this loop
are the sister room's, not staged here).

Closures searched: fiber interval/discrete characterisations
(kernel); max-block interval (kernel); succ transitions with
midpoint/diagonal boundaries (kernel); candidate-bound units
translation at clock reps (kernel lemma D3 + calculation in
verdict). Not searched: simultaneous solvability within
block ranges in Lean, general Phi_pair induction, Lean table
at K=81, empty families attaining gadget values at large k
beyond replica ranges cited.
