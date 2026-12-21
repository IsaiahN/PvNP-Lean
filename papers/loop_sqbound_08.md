# WATSON loop sqbound_08 - squared clocks path A stratum: coordinate representation lemma proved (straight-line codes), general pair simultaneous bound still obstructed at succ/comp zero-conditions

QUESTION: Zooming into the pair stratum of EmptyPhi-iter:
(1) coordinate representation for rfind'-free cf (empty value
depends only on iterated unpair coordinates to depth
hitDepth/coordDepth cf, prec handled via round-indexed
coordinates or excluded); (2) fiber/block descent bound
Phi_pair(cf1,cf2,a,m) explicit in hitDepths and m, checked
against cf4 stops 2->16, 17->81 and covering the prec/rfind'
composition cases separately; (3) integrate Phi(s,x) vs gadget
M(M+1)/2+1 at k=M+2 for both squared clocks.

DOMAIN CENSUS (per object, never averaged):
- D1 representation (kernel, this loop): actors straight-line
  codes (straightB: leaves/pair/comp, no prec/rfind');
  currency value determination: equal iterated-unpair paths
  to coordDepth (left/right=1, pair=max, comp=sum, other
  leaves=0) imply equal empty output values at equal fuel
  (`eval_value_determined`, induction on cf; comp case via
  inner value equality then outer IH at equal inputs).
  Anchors `pathVal`, `coordDepth`, `straightB`,
  `coordDepth_pair_le`.
- D2 pair simultaneous instances (kernel, sqbound_04/06):
  depth-1 extractions (triangular/square hitting) and cf4
  (fourth-power hitting, first hit <= (sqrt(sqrt m)+1)^4).
- D3 prec/rfind' composition (sqbound_07, kernel): prec right
  query rounds, inner phiTrip search, outer triangular
  composition with phiSum; witness instance kernel-structured
  (native only finite unpair checks).
- D4 psi/vBoundU (sqbound_02/05, kernel): oracle-uniform
  query bound and empty value-range bound.
- D5 gadget families (sqbound_02, kernel): ~k^2/2 oracle
  reach at K=k^2, k=M+2, both clocks.
- D6 sister cross-check (read sqbound_07): collapse_06
  spine_depth_guard (prec-spine rounds product) and
  collapse_07 F-form obstructions (prec cf-term, comp sqCode
  tower) - same guard-aware wall; sqbound_08's D1 is the
  straight-line fragment of that programme.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-07. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  7da849ea, edited this loop): D3/D4 base lemmas.
- `papers/loop_collapse_06.md`, `loop_collapse_07.md` (read
  sqbound_07): spine_depth_guard statement and F-form
  obstructions; prediction that comp/prec cases need
  guard-aware (fuel-truncated) invariants, matching D1's
  exclusion of prec/rfind' from the representation lemma.
- Lean core Nat.unpair_pair / Nat.pair_unpair API (checked
  sqbound_04): pathVal components reduce on pair inputs.
- Sources not opened this loop: sister files beyond records
  cited; never ABSENT.

VERDICT (per item, then per clock):
- Item (1) representation: PROVED for straight-line
  (prec/rfind'-free) cf (D1, kernel): empty value at equal
  fuel is determined by iterated unpair paths of length at
  most coordDepth cf. Prec case: excluded from D1
  (straightB false); prec values depend additionally on
  round index and intermediate values i (bounded by
  prec_iter_le rounds <= sqrt(sqrt F) and vBoundU), handled
  for the prec-right-query shape in sqbound_07. Rfind'
  components: excluded; their values depend on zero-patterns
  below the input, handled for triangular shapes in
  sqbound_04/07.
- Item (2) Phi_pair general bound: NOT proved. Candidate
  form steps <= (sqrt m + coordDepth cf1 + coordDepth cf2
  + a + 2)^(2^maxDepth) is consistent with cf4 (depth 3:
  bound about m^4 at m=16..81 scale, actual first hits 16/81)
  and depth-1 shapes, but the induction breaks at the
  zero-condition normal form for comp with succ: paths of
  succ(w) are not path equations in w (unpair(w+1) crosses
  blocks), so simultaneous-zero existence within coordinate
  blocks cannot be concluded by pure path recursion.
  Disjoint case: if coordinate equations are disjoint, no
  simultaneous hit exists and rfind' exhausts fuel (queries
  then bounded by the psi fuel term, not Phi_pair); any
  correct Phi must case-split on solvability of the
  coordinate equations, which is exactly the unformalised
  step. No Lean theorem for general pair is claimed.
- Item (3) integration: no Phi below gadget proved.
  Even granting the candidate Phi_pair form, at clock
  representations (m about sqrt k, coordDepth up to s):
  depth>=2 gives steps bounds at least about k (depth 2:
  (k^(1/4))^4 = k) times per-step query costs (psi-bound),
  exceeding gadget k^2/2 for depth>=3 and constant-tight at
  depth 2; the proved cf4L family (k^(11/8)) and depth-1
  families sit far below gadget, and deep prec towers
  (replica k^(7/4)) remain the only near-gadget threat.
  No crossing is proved (no empty family attaining gadget
  values at infinitely many k), and no separation is proved.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (same proof
  status; D1 clock-independent).
- DERIVED-ABOVE-B0: not earned either clock.
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. D1 (representation) plus sister
  guard-aware invariant programme isolate the remaining
  lemma to: simultaneous-zero solvability bound for
  coordinate equations of straight-line predicates (with
  succ/comp zero-conditions), then prec/rfind' composition
  on top (sqbound_07 shapes proved).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0,
0 sorryAx. Native chunks unchanged (items (1)-(8) header,
with (8) kernel-structured per sqbound_07); sqbound_08
additions (pathVal, coordDepth, straightB,
eval_value_determined, coordDepth_pair_le) are kernel
standard trio per #print axioms. Design/shadow only: no
filler existence claimed, no P=NP or P!=NP claim, no circuit
lower bound. Docs and ledger not updated this loop; sister
files untouched.

Closures searched: representation lemma for all straight-line
codes (kernel induction, all constructors except prec/rfind'
excluded by straightB); depth-1 and cf4 pair instances
(sqbound_04/06); candidate Phi_pair scaling vs gadget at
clock representations (calculation in verdict); sister
spine/F-form cross-check (read). Not searched: zero-condition
normal form for comp-with-succ terms, simultaneous solvability
recursion over coordinate blocks, Lean table at K=81,
crossing families at large k beyond replica ranges cited.
