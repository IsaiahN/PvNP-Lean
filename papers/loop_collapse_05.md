# WATSON loop collapse_05 - Path A item 2: M1-general spine bound proved, M2 guard coupling proved, gated instance; Phi still open

QUESTION: Close (M1-general) head-sensitive rfind' steps through
pair/comp-headed predicates, (M2) empty-specific prec output
bound Out0, and (M3-tail) the [n+1,n+8] gap at (K,0) and empty
reach above 3n-1 at odd K=2n+1, for the product clock
s*(x+1). Effect terms as in loop_collapse_04: a rank-independent
empty bound Phi below altCode reach (5*3^d-1)/2 at K=3d+4 for
all large d proves GAP-PERSISTS (minimum 6); empty
interval-filling up to altQ proves DERIVED-ABOVE-B0
(SEPARATION, minimum 7).

DOMAIN CENSUS (per object, never averaged):
- D1 spine machinery: actors precSpine predicates (prec head;
  pair with a spine component; comp through its cg; rfind'
  through its predicate); currency existence of a prec
  evaluation at the same second unpair component. Anchors
  `precSpine`, `spine_prec_eval` (kernel: every successful eval
  of a spine code contains a prec evaluation at fuel F with
  second component = z.unpair.2).
- D2 M1-general: actors rfind' cf with precSpine cf, any oracle;
  currency final index y <= sqrt(sqrt F)+1. Anchors
  `rfind_steps_le_general`, `rfind_spine_bound` (kernel). This
  covers gated predicates pair (subFrom T) (prec succ tree):
  first component is prec-headed (subFrom is prec), so steps are
  T-bounded by sqrt(sqrt F)+1, matching the gated constructions.
  NOT covered: predicates whose prec subcode is reached only
  after a comp whose cg transforms the input so the second
  component shrinks below the step index (comp spine is defined
  through cg only, by design).
- D3 M2 guard coupling: actors prec recursive values, rfind
  outputs, comp intermediates in successful evaluations (any
  oracle, hence empty). Anchors `prec_rec_le_sqrt` (loop_04:
  i <= sqrt F), `rfind_out_le_sqrt` (y <= sqrt F, from
  query_bound_aux), `comp_mid_le` (comp intermediate value
  y <= F, kernel this loop). These are the values at guarded
  positions; unguarded top-level outputs (e.g. pair-tree outputs
  ~x^2, iterated pairs ~x^(2^depth)) are not polynomially bounded
  in x uniformly in code size, so a fuel-free polynomial Out0
  does not exist; the usable Out0 is exactly these guard bounds.
- D4 gated instance: actors gatedCode =
  rfind'(pair (subFrom 4) (prec succ (queryTree 170))), size 412;
  currency empty reach at (412,0). Anchor `gated_empty`
  (disclosed native_decide): tmCost empty 412 = (412,1710),
  above the loop_collapse_04 interval top 3n-1=617 at n=206.
  Size lemmas `codeSize_subFrom` (2T^2+8T+3), `codeSize_queryTree`,
  `codeSize_gatedCode` (kernel). The general gated family
  (T^4 <= F guard, q ~ T^2 * leaves / 2) is PL evidence from
  loop_collapse_03/04, not a kernel family theorem here.
- D5 [n+1,n+8] gap analysis at (K,0), K=2n+1 odd: pair-sum
  accounting: a pair decomposition at (K,0) with second component
  code X of size s_X and empty queries q_X contributes excess
  q_X - (s_X-1)/2 over the pump interval endpoint; loop_04
  families achieve excess 1 (pair(pump,query), pairqq) or
  excess >= 10 (towers, size >= 9). Excess 2..9 at odd size was
  not attained by any code found in this loop's constructions
  (PL search over structured families; no kernel theorem).
  Values n+1..n+8 at (K,0) remain open (conjectured gap at
  (K,0) specifically; other representations of K not searched).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_04. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_collapse_04.md` (this room): M1 prec-headed only,
  M2 prec_rec_le_sqrt, M3 families and interval. Prediction:
  the spine generalization (pair both components, comp through
  cg, rfind' through predicate) closes M1 for gated predicates
  because their gating prec evaluates at the untransformed step
  input. Corroborated: D1/D2 kernel.
- `lean/SquaredBoundShadow.lean` (sister room, read in earlier
  loops, untouched): no spine/head analysis there (uniform rank
  bound); the head analysis here is new to this file.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- (M1-general) PROVED for prec-spine predicates (kernel):
  `rfind_steps_le_general` (steps <= sqrt(sqrt F)+1, any oracle)
  and `rfind_spine_bound`. Remaining head cases, named exactly:
  predicates whose only prec subcodes sit in comp cf position
  (input transformed by cg output, second component not
  preserved) — for those, steps are bounded only by sqrt F + 1
  (query_bound_aux). altCode levels are prec-headed, hence
  spine-covered.
- (M2) GUARD COUPLING PROVED, polynomial Out0 REFUTED as a
  uniform statement: pair-nesting outputs grow like
  x^(2^depth) (e.g. pair(succ,succ) iterated), so no
  degree-independent polynomial Out0(a,m) exists; the correct
  form is positional: values at guarded positions are <= F
  (comp_mid_le), <= sqrt F (prec_rec_le_sqrt, rfind_out_le_sqrt).
  The missing induction step for a rank-independent Phi is
  now isolated: fold the spine step bound (M1) and guard bounds
  (M2) into the unrolled prec/rfind induction at product fuel
  F = s*(x+1), i.e. prove the conjectured
  EmptyPhi: q_empty(c,x) <= s*(m(x)+2)*(sqrt(s*(x+1))+1)
  at fuel s*(x+1). Subcall obstruction (named in loop_04,
  unchanged): comp/prec subcalls have fuel ratio
  F/(s_sub*(x_sub+1)) not inherited from the top code, so the
  induction must carry the ratio explicitly. EmptyPhi at
  (K,0) would give 2K*(sqrt K+1) < altQ d for d >= 4
  (K=3d+4: 160 < 202 at d=4, exponential gap after), i.e.
  GAP-PERSISTS; it is NOT proved here.
- (M3-tail) PARTIAL: gated instance kernel-proved at (412,0)
  attaining 1710 empty queries (above the [n+9,3n-1] interval);
  [n+1,n+8] at (K,0) remains open with the excess obstruction
  of D5 (no construction with excess 2..9 found; no kernel
  unattainability theorem). General gated family is PL only.
- OVERALL: persistence UNKNOWN both directions, as in
  loop_collapse_04, but the missing step is now a single named
  induction (EmptyPhi with fuel-ratio tracking, using D1 spine
  steps and D3 guard bounds at prec/rfind/comp nodes). Minimum
  covering set stays 7 (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`spine_prec_eval`, `rfind_steps_le_general`,
  `rfind_spine_bound`, `rfind_out_le_sqrt`, `comp_mid_le`,
  size lemmas); `gated_empty` is disclosed native_decide
  (Lean.ofReduceBool), joining the earlier disclosed chunks.
  Design/shadow only: no filler existence claimed, no P=NP or
  P!=NP claim, no circuit lower bound. SlotIIAtom, docs, and
  sister files (incl. SquaredBoundShadow) untouched.

REMAINING: EmptyPhi induction with fuel-ratio tracking (the
single remaining lemma for GAP-PERSISTS via altCode);
comp-head spine cases (prec in cf position of comp);
[n+1,n+8] at (K,0) (excess classification or explicit codes);
general gated family kernel theorem (symbolic subFrom eval);
even-K interval (loop_04 families cover progressions, union
arithmetic not recorded); linear-clock persistence.

Closures searched: spine step bound for prec/pair/comp(cg)/
rfind' heads (kernel); guard bounds at prec/rfind/comp positions
(kernel); gated instance at (412,0) (native); excess analysis
for [n+1,n+8] (record). Not searched: comp-cf-position prec
heads; symbolic gated family; [n+1,n+8] at representations
x > 0; EmptyPhi induction attempt beyond the named statement.
