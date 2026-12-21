# WATSON loop collapse_04 - Path A item 2: M1 proved, M2 partial, M3 families proved; persistence still UNKNOWN

QUESTION: Close the three missing steps from loop_collapse_03 for
the product clock kappa = s*(x+1): (M1) head-sensitive rfind'
step bound through prec-headed predicates, (M2) empty-specific
prec value bound, (M3) empty spectrum interval-filling at (K,0).
Effect terms: an empty bound Phi_prod below the altCode oracle
reach (5*3^d-1)/2 at K=3d+4 for all large d proves GAP-PERSISTS
(minimum 6 with the linear slot); empty interval-filling up to
the oracle values proves DERIVED-ABOVE-B0 for product
(SEPARATION, minimum 7 with mechanism).

DOMAIN CENSUS (per object, never averaged):
- D1 M1: actors rfind'(prec cf1 cg1) at pair a m, any oracle;
  currency final step index y. Anchors `rfind_prec_steps_le`
  (y <= sqrt(sqrt F)+1, kernel induction on fuel using
  `prec_iter_le` at the final step) and `rfind_prec_bound`
  (q <= (sqrt(sqrt F)+2) * Bnd (prec cf1 cg1) F via the unfilled
  unrolled rfind clause of `query_bound_aux`).
- D2 M2: actors prec cf cg at pair a (m+1), any oracle (hence
  empty); currency recursive result i. Anchor `prec_rec_le_sqrt`
  (kernel): successful eval gives i <= sqrt F for the recursive
  prec value at the top level, from the cg guard
  pair a (pair m i) <= F forcing i*i <= F.
- D3 M3 tower evaluations: actors towerInner t at pair 0 1 and
  pair 0 2, towerCode (t+1) at 0; currency empty query counts.
  Anchors `towerInner_at_one` (some(0,3) at pair 0 1, all t,
  fuel >= 2), `towerInner_at_two` (some(0,3t+5) at pair 0 2),
  `towerCode_eval` (some(2,3t+14) at fuel >= 2t+9), all kernel.
  The old native instances tower1..4_empty are subsumed.
- D4 M3 families: actors pair codes at input 0: tower+pump,
  tower+rfind-pump, tower+pair(pump,query), tower+junk,
  (tower+rfind'query)+junk, (tower+pairqq)+junk, tower+pairqq;
  currency EmptyAttainsAt clockProd K q' with K =
  2d+2u+9 / 2d+2u+10 / 2d+2u+11 / 2d+s+9 / 2d+s+12 / 2d+s+13 /
  2d+11 and q' = 3d+11+u / 3d+11+u / 3d+12+u / 3d+11 / 3d+12 /
  3d+13 / 3d+13. Anchors `tower_pump_empty`,
  `tower_rfindpump_empty`, `tower_pumpQuery_empty`,
  `tower_junk_empty`, `tower_rfindq_junk_empty`,
  `tower_pairqq_junk_empty`, `tower_pairqq_empty`, plus
  `junkCode_eval_zero`, `pair_tmcost_add` (kernel). Junk codes
  junkCode s attain 0 queries at input 0 at every size s+1.
- D5 interval arithmetic at odd K=2n+1 (record only, elementary;
  the family theorems are kernel, the union is arithmetic):
  pump interval [0,n] (prod_pump_capacity, earlier loop);
  tower+pump progressions q=2d+n+7 for d=1..n-4, i.e.
  {n+9, n+11, ..., 3n-1}; tower+junk q=3d+11, d=1..n-4, i.e.
  {14,17,...,3n-1} (residue 2 mod 3); tower+rfindq+junk
  q=3d+12, d=1..n-6, i.e. {15,18,...,3n-6} (residue 0);
  tower+pairqq+junk q=3d+13 (residue 1, up to 3n-5) and direct
  tower+pairqq q=3n-2 at d=n-5. Union: every integer in
  [n+9, 3n-1] except possibly endpoints checked case by case in
  this record's analysis (3n-2 is the direct family; 3n-3 has
  the tower+pump parity; residues mod 3 cover the rest).
  Remaining gap at (K,0) specifically: [n+1, n+8], eight values
  just above the pump interval. Other representations of K were
  not searched this loop for those values.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_03. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_collapse_03.md` and this file's earlier sections
  (read in full): Bnd two-rank bound, altCode family, named
  missing steps M1-M3. Prediction: M1 is the final-step instance
  of prec_iter_le (no new induction principle needed beyond fuel
  induction for the rfind recursion). Corroborated: D1 kernel
  proof is exactly that.
- `lean/SquaredBoundShadow.lean` proof patterns (sister room,
  read in loop_collapse_03, reused here): cases on sub-evaluations
  then simp at the hypothesis. Prediction: the same pattern
  proves the literal-input tower evaluations where blind simp
  unfolding of prec at literal m=2 gets stuck on Nat.rec form.
  Corroborated by D3 (sub-evaluation haves at pair 0 1 and
  pair 0 2, then simp only with those haves).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- (M1) PROVED for prec-headed predicates (kernel): steps through
  rfind'(prec cf1 cg1) end at index y <= sqrt(sqrt F)+1
  (`rfind_prec_steps_le`, any oracle), with query corollary
  `rfind_prec_bound`. NOT closed in full generality: predicates
  headed by pair/comp whose stopping component is prec-headed
  (e.g. pair (prec ..) query, the D5 gated codes of
  loop_collapse_03) are not covered; the needed general lemma is
  a head-sensitive step bound stated by recursion on cf's head
  constructor after pair/comp unwrapping. altCode's own levels
  are prec-headed, so M1 as proved applies to its cf levels;
  the empty-side gain is that prec-headed rfind levels under
  EITHER oracle cost sqrt(sqrt F)+2 per level in Bnd instead of
  sqrt F + 1.
- (M2) PARTIAL (kernel): prec recursive values i <= sqrt F in
  successful evaluations, any oracle (`prec_rec_le_sqrt`).
  Remaining exact step: an empty-only output bound Out0(c,x,F)
  for the cf(a) basecase values inside prec (and cf outputs
  inside comp) under the empty oracle, strong enough that the
  unrolled prec bound improves from (m+1) factor sqrt(sqrt F)+2
  to m(x)+2 at product fuel. The obstruction is comp: the
  intermediate value y = cg-output feeds cf at m(y), and guard
  coupling (pair y1 (pair pred i) <= F at the next prec level)
  is what limits m(y) in successful evaluations; no
  value-function lemma Out0 with that coupling is proved here.
- (M3) FAMILIES PROVED (kernel), interval union by arithmetic:
  at odd K=2n+1 (n>=6), empty-attained at (K,0) are [0,n]
  (pumps, earlier loop) and every integer in [n+9, 3n-1] by the
  D4/D5 families (union arithmetic in D5; the forall-q statement
  is NOT a kernel theorem, the seven family theorems are).
  Open at (K,0): the eight values [n+1, n+8] just above the pump
  interval, and everything above 3n-1 (empty towers/gated codes
  reach isolated larger values, loop_collapse_03 D5 PL).
- OVERALL: persistence for clockProd still UNKNOWN.
  GAP-PERSISTS would need an empty bound below altQ d =
  (5*3^d-1)/2 at every representation of K=3d+4 for large d;
  M1+M2 as proved give only the rank-form Bnd (with prec-headed
  rfind levels improved to sqrt(sqrt F)+2 per level in D1's
  corollary, not yet folded into a new global bound). At (K,0)
  the D4 families reach only ~3K/2, far below altQ, and no empty
  code family reaching altQ values at K was found; but no
  rank-independent empty upper bound is proved, so saturation
  (DERIVED-ABOVE-B0) is equally unproved: altQ values above the
  D5 interval are not shown empty-attained at any representation.
  Exact remaining step (single lemma): an empty-specific
  rank-independent bound q_empty(c,x,F) <= Phi(s,x,F) with
  Phi(K,0,K) < (5*3^((K-4)/3)-1)/2 for large K, equivalently the
  Out0 lemma of (M2) plus the head-sensitive step bound of (M1)
  folded through pair/comp heads. Minimum covering set stays 7
  (RichPad-level collapse only, loop_collapse_01).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. All Path A item-2 theorems kernel standard trio;
  disclosed native chunks are exactly the earlier ones
  (prodK16/24/36_oracle, tower1..4_empty superseded but retained,
  tower16_empty, phi_counterexample_eval). Design/shadow only:
  no filler existence claimed, no P=NP or P!=NP claim, no circuit
  lower bound. SlotIIAtom and docs not edited; sister files
  untouched.

REMAINING: head-sensitive step bound through pair/comp heads
(M1 general form); Out0 empty output bound with guard coupling
(M2 completion) and the resulting rank-independent Phi; the
[n+1,n+8] gap at (K,0) and values above 3n-1 at (K,0); the same
questions at even K (families 2 covers the even progression);
linear-clock persistence (still open from combinedclock_01).

Closures searched: M1 for prec-headed rfind (kernel, any oracle);
M2 prec recursive value bound (kernel, any oracle); general
tower evaluations at pair 0 1 / pair 0 2 and towerCode at 0 for
all depths (kernel); seven pair-sum families at (K,0) (kernel);
interval union arithmetic at odd K (record). Not searched:
pair/comp-headed step bounds; Out0 for comp/pair outputs under
empty; empty values in [n+1,n+8] at other representations;
nested gated empty towers of depth >= 2 (loop_collapse_03 D5
was depth 1 gated, PL only).
