# WATSON loop sqbound_07 - squared clocks path A: prec rounds + nested rfind' triangular composition proved (kernel), general pair induction obstructed (syndetic simultaneous-zero), Phi integration open

QUESTION: Path A item 1 (continued): (1) general pair induction
H(pair cf1 cf2) by hitDepth-sum induction via unpair
coordinates; (2) prec rounds lemma and H(prec cf cg);
(3) H(rfind' cf) via triangular composition, covering the
sqbound_03 witness comp (rfind' (prec right query)) right
(35 steps m=7->42) and replacing native chunk (8) if achieved;
(4) integrate Phi(s,x) vs gadget M(M+1)/2+1 at k=M+2 for both
squared clocks: GAP-PERSISTS or crossing. Cross-check sister
collapse room landed records (loop_collapse_06/07 read).

DOMAIN CENSUS (per object, never averaged):
- D1 prec rounds (kernel, this loop): actor prec right query
  at pair a t, empty oracle; currency exact value/queries:
  t>=1 gives (0,t), t=0 gives (snd(unpair a),0), under
  fuel-indexed guards pair a s <= f-(t-s) and cg guards
  (`prec_right_query_empty`, induction on t with fuel
  shifting).
- D2 inner search (kernel): actor rfind' (prec right query)
  at pair a2 s; currency stop index = queries = phiTrip
  (s if s>=1; 0 if s=0 and snd(unpair a2)=0; else 1)
  (`rfind_prec_right_query_empty`, guards in `f-2-max` form).
- D3 outer composition (kernel): actor
  rfind' (comp (rfind' (prec right query)) right) at pair a m;
  currency stop at first index V with phiTrip V=0, queries
  phiSum phiTrip m (V-m) (`comp_rfind_prec_right_eval`,
  `empty_rfind_comp_rfind_prec_eval`, step induction with
  phiSum recursion).
- D4 witness instance: actor D3 shape at input 55=pair 6 7,
  clock fuel 3969; currency OEvalnQ = some(42,123)
  (`empty_hitting_long`): kernel proof structure from D1-D3,
  finite unpair arithmetic checks (hitting nonvanishing on
  [7,42), guards, phiSum=123) by native_decide inside the
  proof because kernel decide is stuck on Nat.unpair of
  literals (observed this loop). Replaces sqbound_03 native
  chunk (8) as a whole-evaluation native_decide; now native
  only for finite arithmetic checks, itemized in header.
- D5 sister-room cross-check (read this loop, files untouched):
  loop_collapse_06 spine_depth_guard (sdSpine prec-spine rounds
  product bound (snd x -1)^(2^(d-1)) <= 2^(2^(d-1))*(sqrt(sqrt F)+2),
  BothCollapseShadow.lean:2356) and loop_collapse_07 F-form
  analysis (plain potential closes leaves/pair/rfind', fails
  prec cf-term and comp via kernel sqCode tower squaring
  obstruction; vBoundU replayed from sqbound_05). Their
  prec-spine guard is the depth-indexed strengthening of
  prec_iter_le (sqbound_02) for prec-headed spines; not
  replayed here (sqbound_02 rounds lemma + D1 suffice for
  the prec-right-query shape), cited as the prec composition
  route for general prec cf cg.
- D6 gadget families + psi bound (sqbound_02, kernel):
  oracle reach ~k^2/2 at family points; psi_bound
  oracle-uniform query bound.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-06. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  aad6a8d1, edited this loop): psi_bound, prec_iter_le,
  hitDepth, cf4 lemmas, vBoundU as base pieces.
- `papers/loop_collapse_06.md` and `loop_collapse_07.md`
  (read this loop; BothCollapseShadow.lean read-only,
  spine_depth_guard statement inspected): F-form potential
  obstructions at prec cf-term and comp (sqCode squaring
  tower, kernel in sister file); prediction that any
  squared-clock Phi must be guard-aware at transformed
  inputs, consistent with D1-D3 guard formulations here.
- Lean core Nat.find/unpair API (checked sqbound_04/06):
  Nat.unpair kernel-stuck under decide on literals (observed
  this loop in D4 checks), Nat.pair kernel-computable.
- Sources not opened this loop: sister files beyond the
  collapse records above; never ABSENT.

VERDICT (per constructor, then per clock):
- prec: rounds lemma PROVED for prec right query shape (D1,
  kernel): value/queries exact in t. General prec cf cg
  hitting assembly: psi_bound prec case already bounds
  queries via rounds <= sqrt(sqrt F) (prec_iter_le) plus IH;
  sister spine_depth_guard gives the depth-indexed rounds
  product for prec spines (D5, cited not replayed). A
  hitting-specific H(prec cf cg) beyond psi is not proved.
- rfind' composition: PROVED for the triangular shape (D2+D3,
  kernel): inner stop/queries = phiTrip, outer stops at first
  phiTrip-zero (doubly triangular indices) with phiSum total.
  General H(rfind' cf) for arbitrary cf: not proved (needs
  general pair/comp/prec hitting inputs).
- pair: general induction NOT proved; constructive obstruction
  named: simultaneous hitting cannot be bounded from
  component hitting bounds alone - abstract syndetic zero sets
  (multiples of 10 vs {10k+9} plus {1000}: both gap<=10, first
  common point 1000 > product of gaps) show hitDepth/coordinate
  structure is essential; coordinate-depth bounds
  (steps <= (2*sqrt(pair a m)+size+2)^(2^hitDepth)) are
  consistent with cf4 (sqbound_06) and D3 witness but no such
  general theorem is proved here. Pair case proved only for
  cf4 shape (sqbound_06) and depth-1 extractions (sqbound_04).
- comp: value-range proved (sqbound_05 vBoundU); hitting
  composition proved only for comp right (rfind' prec...) shape
  (D3). Sister sqCode tower (D5) shows comp outputs can be
  doubly exponential in size, so any H(comp) must be
  guard-aware (fuel-truncated), not plain-potential.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN. Gadget
  family proved (sqbound_02); EmptyPhi-iter remains missing
  exactly at: general pair simultaneous-hit bound via
  coordinates, and prec/rfind' hitting composition for
  arbitrary components. No crossing proved (witness 123
  queries at k=63 vs gadget 1597 at k=58 / 2629 at k=74;
  cf4L scaling k^(11/8); deep towers replica k^(7/4)).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN, same status
  (family proved sqbound_02; finite gap (16,9) sqbound_01;
  D1-D3 clock-independent, witness fuel 3969=63^2 reads as
  sq1 clock only).
- DERIVED-ABOVE-B0: not earned either clock.
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Sister F-form/guard-aware invariant
  (loop_collapse_07 named lemma) is the product-clock analogue
  of EmptyPhi-iter; neither room's lemma is proved, and the
  sqCode comp obstruction there matches the pair-squaring
  wall here, so the two rooms' missing lemmas should be
  regarded as the same guard-aware hitting problem.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks: items (1)-(7) unchanged from
sqbound_01 header; item (8) `empty_hitting_long` now has a
kernel proof structure (D1-D3 lemmas, standard trio) with
native_decide only for its finite Nat.unpair arithmetic
checks inside the proof (kernel decide stuck on Nat.unpair
literals, observed this loop) - disclosed in header and D4.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not
updated this loop; sister files untouched.

Closures searched: prec rounds exact evaluation (kernel);
inner nested search exact evaluation (kernel); outer
triangular composition with phiSum (kernel); witness
instance from lemmas (kernel structure + native finite
checks); sister spine_depth_guard/F-form cross-check (read).
Not searched: general pair induction by hitDepth sum, Lean
unpair literal computation by representations (decide stuck
noted), general H assembly, Lean table at K=81, crossing
computations beyond replica ranges already cited.
