# WATSON loop sqbound_16 - squared clocks: succ-boundary zero normal forms (singleton zero sets) + disjoint pair search proved, prec-cf-query rounds generalised, depth-1/cf4 families below gadget in clock units (kernel); general Phi_pair still obstructed at simultaneous solvability

QUESTION: (Task 1) General Phi_pair for straight-line pairs by
coordDepth induction using block descent (fiber lemmas
`fst/snd/max_unpair_eq_iff`, `unpair_succ_*` transitions):
simultaneous-zero first-hit bound with succ boundary case-split
(interior increment / midpoint wrap / diagonal wrap),
disjoint-equation case degrading to the fuel term in
`psi_bound`; validate the formula against cf4
`(sqrt(sqrt m)+1)^4` and the depth-1 triangular/square shapes.
(Task 2) Prec/rfind' composition: `H(prec cf cg)` via rounds
lemmas generalising `prec_right_query_empty`, `H(rfind' cf)` via
triangular composition (sqbound_07 shapes).
(Task 3) Integrate `Phi(s,x)` vs gadget `M(M+1)/2+1` at
`k=M+2` per clockSq1/clockSq0 in clock units (fuel `k^2`):
GAP-PERSISTS below gadget for all `k>=k0`, or crossing-by-depth;
bound-form crossing alone = UNKNOWN (tighten using actual
zero-set gaps first). Native chunk `sq1K64_empty_ne`
(line ~1183) not touched (not superseded).

DOMAIN CENSUS (per object, never averaged):
- D1 succ-boundary normal forms (kernel, this loop): actors
  `comp left succ` and `comp right succ` at searched inputs
  `pair a t`; currency, by the four sqbound_09
  `unpair_succ_*` cases (interior fst increment `a+1<t`,
  midpoint wrap `a+1=t`, second-part increment `t<a`, diagonal
  `t=a`): `eVal_comp_left_succ_pair_eq_zero`
  (`fst(pair a t +1)=0 iff t=a`, only the diagonal case gives
  first coordinate 0) and `eVal_comp_right_succ_pair_eq_zero`
  (`snd(pair a t +1)=0 iff t=a+1`, only the midpoint case).
  Zero sets (in `t`, fixed `a`) are singletons `{a}` resp.
  `{a+1}`: tight first-hit bounds `Phi=a` resp. `a+1`
  (`hitBound2_comp_left/right_succ`).
- D2 disjoint pair (kernel): actor
  `pair (comp left succ) (comp right succ)`; currency
  `eVal_pair_succ_ne_zero` (never vanishes at any `pair a t`,
  D1 conditions `t=a` and `t=a+1` incompatible) and fuelled
  `rfind'_succ_pair_disjoint_none`: the `rfind'` search returns
  `none` at every fuel/start (via `eVal_eq_of_eval` +
  `rfind'_none_of_forall_ne`). This is the disjoint-equation
  case made exact: no simultaneous hit exists, so the only
  bound is the fuel term in `psi_bound`.
- D3 first-hit packaging (kernel): `HitBound1 P Phi` (search
  over `z`) and `HitBound2 P Phi` (search over second component
  at fixed first component `a`, the `rfind'` shape).
  Instances: triangular `m+3*sqrt m+2`, square
  `m+2*sqrt m+1` (`hitBound2_right_triangular/left_square`,
  from sqbound_04), cf4 `(sqrt(sqrt m)+1)^4`
  (`hitBound2_cf4`, from sqbound_06 +
  `eVal_cf4_pair_eq_zero_iff`); leaf bounds `Phi=m` for
  `zero/query/left/right` and vacuous `succ`
  (`hitBound2_zero/query/left/right/succ`); succ-shift
  `hitBound1_succ_shift` (`Phi(m+1)-1`, the
  `eVal_comp_succ_eq` predicate shift at `HitBound1` level);
  depth-0 transfer `eVal_eq_zero_iff_of_cd0` (fuel-free form of
  sqbound_10 `eval_zeroCond`) giving
  `hitBound2_pair_of_cd0`: pair with a cd0 component inherits
  the other component's bound unchanged.
- D4 anti-composition witness (kernel):
  `tri_sq_no_common_hit`: triangular (`snd=0`) and square
  (`fst=0`) conditions `j.unpair.1=j.unpair.2=0` force `j=0`,
  so no common hit exists at any `m>=1` despite each predicate
  having a `HitBound` (D3). Separate component bounds therefore
  never compose into a pair bound in general; simultaneous
  solvability is a genuine extra hypothesis, and D2 is its
  succ-shaped form.
- D5 prec generalisation (kernel): `prec_cf_query_empty`:
  for any `cf` evaluating at the seed `a` to the same `(b,q)`
  at every fuel `>=a`, `prec cf .query` under empty returns
  `(b,q)` at round 0 and `0` with `t*(q+1)+q` queries at every
  round `t>=1` (last round is an empty query; induction on `t`
  mirroring `prec_right_query_empty`, which is the case
  `cf=.right`). Corollary `rfind'_prec_cf_query_empty`:
  `rfind' (prec cf .query)` stops within one step (at `s>=1`
  immediately with `s*(q+1)+q` queries; at `s=0` at 0 iff
  `b=0`, else at 1 with `3q+1` queries), under explicit fuel
  guards. `H(prec cf cg)` for general `cg` remains open
  (`cg=.query` is the proved case); `H(rfind' cf)` in general
  remains at the sqbound_07 triangular shapes.
- D6 clock-units gap families (kernel): actors depth-1 right
  search `.rfind' (.comp .right (.rfind' .query))` at input
  `pair 1 m` and cf4 search `.rfind' (.pair cf4 (queryTree m))`
  at input `pair 1 m`; currency empty `tmCost` at fuel `k^2`
  with queries strictly below gadget.
  `cf4_steps_le_sqrt`: `(sqrt(sqrt m)+1)^4 <= 16*sqrt k`
  whenever `m*m<=k` (clock reps: `m*m<=pair 1 m<=k`; tighter
  than the candidate `(sqrt k+2)^4` because `m<=sqrt k` at
  clock reps). `depth1_right_sq1_gap` (`m>=4`, `k=m*m+7`,
  queries `<=3*sqrt m+3 < (k-2)(k-1)/2+1`),
  `depth1_right_sq0_gap` (`m>=4`, `k=m*m+6`, below
  `(k-3)(k-2)/2+1`), `cf4_sq1_gap` (`m>=64`, `L=m`,
  `k=m*m+2*m+14`, queries `(V-m+1)*(m+1)` below sq1 gadget),
  `cf4_sq0_gap` (`m>=64`, `k=m*m+2*m+13`, below sq0 gadget);
  fuel guards for `empty_rfind_comp_right_steps` /
  `empty_rfind_cf4_eval` discharged at fuel `k^2`
  (`pair 1 j <= j*j+j+2`, `j<=3m` resp. `j<=16m`).
  Arithmetic thresholds explicit: depth-1 gadget comparison
  for `k>=9` (`2*sqrt k<=k`); cf4 comparison for `k>=4096`
  (`64*sqrt k<=k`, `16*sqrt k*k < (k-2)(k-1)+2` resp. sq0).
- D7 native inventory (grep this loop): exactly one
  `native_decide` token in `lean/SquaredBoundShadow.lean`,
  at `sq1K64_table` (line ~1183). Untouched; no new native
  chunks; all sqbound_16 additions kernel standard trio.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-15. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  0af589f3, edited this loop): `unpair_succ_*` transitions and
  fiber lemmas (sqbound_09), `eval_zeroCond`/`zeroCond`
  (sqbound_10), `eVal` bases (sqbound_14),
  `exists_first_triangular/square/fourth_power`
  (sqbound_04/06), `prec_right_query_empty` and friends
  (sqbound_07), `empty_rfind_comp_right_steps`,
  `empty_rfind_cf4_eval`, `gadget2b_family_sq1/sq0`,
  `psi_bound`, `rfind'_none_of_forall_ne` (sqbound_14 salvage).
  Prediction: succ transitions decide the singleton normal
  forms D1 by case split, and clock-rep `m*m<=k` tightens the
  cf4 steps bound from `(sqrt k+2)^4` to `16*sqrt k` (D6).
  Corroborated (EXIT=0, axioms below).
- `papers/loop_sqbound_08.md` through `loop_sqbound_15.md`
  (read this loop): candidate Phi_pair form and its stated
  break point (succ/comp zero-condition normal form), depth-0
  base, cf4/depth-1 instances, native inventory.
- Sources not opened this loop: sister files
  BothCollapseShadow/ClockFreePhiShadow/BridgeCodingShadow
  (read-only; dirty working-tree changes there are the sister
  rooms', not staged here); never ABSENT.

VERDICT (per constructor for H, then per clock/depth):
- `H(zero/query/left/right/succ)`: PROVED, `Phi=m`
  (`hitBound2_*` D3; succ vacuous).
- `H(comp cf succ)` at HitBound1 level: PROVED as shift
  (`hitBound1_succ_shift`, `Phi(m+1)-1`). `H(comp left/right
  succ)` at HitBound2 level: PROVED tight singleton bounds
  (`Phi=a` / `a+1`, D1). General `H(comp cf cg)`: OPEN
  (inner value `eVal cg (pair a t)` is not a searched
  coordinate; no first-hit transfer proved).
- `H(pair cf cg)`: PROVED only for cd0 component
  (`hitBound2_pair_of_cd0`), leaves, and the named instances
  (triangular, square, cf4 D3). General simultaneous
  solvability: NOT proved, and now refuted as a free
  composition (D4 kernel counterexample; D2 succ-pair is
  disjoint at every `a,t` with `rfind'` returning `none`).
  Exact remaining blocker: a zero-set normal form for
  arbitrary straight-line components whose simultaneous
  equations (nested path equations plus succ-boundary cases)
  are solvable within block range; the singleton/disjoint
  cases D1/D2 and depth-0 D3 are proved, the general nested
  case is not.
- `H(prec cf cg)`: PROVED for `cg=.query` with fuel-uniform
  seed evaluation (`prec_cf_query_empty`,
  `rfind'_prec_cf_query_empty` D5). General `cg`: OPEN.
- `H(rfind' cf)`: stands at sqbound_07 triangular shapes plus
  D5's one-step prec-query case. General triangular
  composition of an arbitrary `HitBound` through `rfind'`
  (fuel-guard uniform) is NOT proved here.
- Depth-1 (triangular/right family): first-hit bound
  `m+3*sqrt m+2` validated (D3); clock-units GAP-PERSISTS
  both clocks for `m>=4` (D6, queries below gadget at
  `k=m*m+7` sq1 / `k=m*m+6` sq0).
- cf4 depth (coordDepth 3): formula `(sqrt(sqrt m)+1)^4`
  validated (D3); clock-units GAP-PERSISTS both clocks for
  `m>=64`, `L=m` (D6). Candidate bound
  `(sqrt m+D+sqrt k+2)^(2^D)` still crosses gadget scale at
  depth>=2 as a bound form (`candidate_pair_bound_ge_k_sq`,
  sqbound_09) — weakness of the candidate, not empty reach;
  D6 uses the actual zero-set gap at clock reps
  (`m<=sqrt k`) instead.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN (no general
  Phi below gadget; proved families D6 below gadget; D2
  shows searches can also fail at every fuel, bounded only
  by the psi fuel term).
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (same status;
  D6 sq0 families proved below sq0 gadget).
- DERIVED-ABOVE-B0: not earned either clock (no crossing
  family attaining gadget values; no proved saturation).
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. The remaining lemma is now isolated
  to simultaneous solvability for general straight pairs
  (D4 shows it cannot follow from component bounds alone)
  and general `H(comp)`/`H(prec cf cg)`.

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0.
#Axiom audit: standard trio for all sqbound_16 additions
(eVal_eq_zero_iff_of_cd0, eVal_comp_left/right_succ_pair_eq_zero,
eVal_pair_succ_ne_zero, rfind'_succ_pair_disjoint_none,
hitBound1_succ_shift, hitBound2_right_triangular/left_square,
tri_sq_no_common_hit, hitBound2_cf4, hitBound2_pair_of_cd0,
hitBound2_comp_left/right_succ, prec_cf_query_empty,
rfind'_prec_cf_query_empty, cf4_steps_le_sqrt,
cf4_queries_lt_gadget_sq1/sq0, depth1_right_sq1/sq0_gap,
cf4_sq1/sq0_gap); `Lean.ofReduceBool` only for the pre-existing
chunk (1) `sq1K64_table` (D7). Design/shadow only: no filler
existence claimed, no P=NP or P!=NP claim, no circuit lower
bound. Docs and ledger not updated this loop; sister files
untouched.

Closures searched: succ transition case splits for
`comp left/right succ` (kernel, all four cases each);
disjointness of the succ pair and of triangular/square
conditions (kernel); cd0-pair transfer and leaf/shift/cf4/
triangular/square HitBounds (kernel);
`prec cf .query` rounds by induction on `t` for arbitrary
fuel-uniform `cf`, plus its one-step `rfind'` corollary
(kernel); clock-rep tightening `(sqrt(sqrt m)+1)^4<=16 sqrt k`
under `m*m<=k` and the depth-1/cf4 gadget comparisons with
fuel guards discharged at `k^2` (kernel).
Not searched: zero-set normal form for arbitrary nested
straight terms (path equations with interleaved succ),
simultaneous solvability recursion over blocks beyond
D1-D4 cases, general `H(comp)` and `H(prec cf cg)`,
`H(rfind' cf)` assembly from an abstract HitBound,
pset implementation for the `sq1K64_table` chunk.
