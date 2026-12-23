# WATSON loop sqbound_39 - squared clocks (PHASE 2 fill-in, ZOOM regime-wise zeroPoint stratum): two-sided prescription construction (vanishing + inflated false-branch lower bounds) + queried-prefix inequalities at non-forced nodes + conditional comp-outer bound under CoordialPrefix/hhitint/hV; discharging hhitint/hV OPEN (exact term)

PHASE 2 FORTIFY fill-in (post-verdict; NO verdict claim).
DIAL-OR-ZOOM DECISION: ZOOM regime-wise zeroPoint stratum
(continued sq34-38). Base HEAD 12d69a42 (sq38 pushed);
sqbound_39 lean commits 00f1e47f (S1), 377687d7 (S2),
1b2522f7 (S3). (Sq38 S1 landed inside sister commit
58cdf5a5 — disclosed sq38.)

QUESTION: (1) Two-sided prescription: vanishing +
queried-prefix inequalities at constructed points.
(2) Unconditional comp-outer Phi o>=1 by construction.
(3) Prec pair bound per-round analog.

DOMAIN CENSUS (per object, never averaged):
- D1 two-sided construction (kernel): `twoSidedPoint o d
  V lo` (false-branch lower bound inflated to
  bndTS o d lo + o + 1), `bndTS` recursive bound.
  Lemmas: size <= bndTS (`twoSidedPoint_le_bndTS`),
  lower-or-zero, vanishing spec
  (`twoSidedPoint_spec`), zero-forcing
  (`twoSidedPoint_eq_zero(_forces)`).
- D2 queried inequalities (kernel):
  `twoSidedPoint_ineq_at`: at every node u (length<d)
  with no V-path a prefix of u and false-branch not
  forced (no V-path extending u++[false] or
  u++[false,true]), pathVal(u++[true])Z + o <
  pathVal(u++[false])Z — false-branch lower bound beats
  any bound on true-branch. Via stripPath/loAlong
  sub-point lemma. Instance validation (decide): sq38
  counterexample codes (outer comp (comp right right)
  succ, inner right, a=0 m=2): two-sided point IS a hit
  and satisfies root interior inequality — construction
  repairs that instance (plain zeroPoint failed there).
- D3 conditional comp-outer bound (kernel):
  `pair_hit_bound_compOuter_twoSided`: CoordialPrefix
  inners (snd-headed prefixes false::c_i': every
  coordinate of eVal coreF is single coordinate
  (false::c_i')++u of input — e.g. right, comp right
  right), doubly-interior hit (hhitint at t0 in
  coordial-translated form), finite hV hypotheses (no
  composed path extends queried false-branches at
  nodes c_i'++rep), length hyps hc=len bounds. Bound:
  t' <= bndTS O D (max m (a+I+O+1)), O=max o1 o2,
  explicit recursive tower in (a,m,codeDepth,succDepth),
  no t0 in bound. Construction discharges the
  constructed-point inequalities (D2 at nodes
  c_i'++rep, translated via coordiality); hhitint/hV at
  the GIVEN hit remain hypotheses.
- D4 open term (exact): discharge hhitint (interior at
  given hit in coordial form — for arbitrary hits this
  is the regime-A-at-hit condition, not always true:
  hits in other cg-regimes need regime-specific
  constructions as in sq34's B/C/D given-hit bounds,
  whose t0-boundedness in (a,code) for comp-outer
  intermediate regimes is unproved) and hV (finite
  composed-path prefix checks per code family —
  decidable per instance, general discharge open);
  prec per-round analog (round regimes depend on round
  values; two-sided round prescriptions would need
  round-value inequality invariants by induction).
- D5 verdict path (CLASSIFICATION scope; no verdict
  claim): clock units fuel k^2 both sq clocks; GAP
  actuals banked straight/depth1/cf4/L<=3; D1-D3 are
  constructions/bound-forms, no attainments >= gadget,
  no D0. General UNKNOWN both clocks at D4 term.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-38. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` Phase 2 item 2 (assigned).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  zeroPoint (sqbound_33), regime/layer forms
  (sqbound_34/35), shiftCoords/compOuterCoords
  (sqbound_36), weakened iff + o=0 bound (sqbound_37),
  counterexample (sqbound_38), prec rounds (sqbound_36/38).
- `papers/loop_sqbound_38.md` (banked prior record, via
  sq38 header/inventory and D4 two-sided term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5,
no P=NP verdict claim):
- `H(pair)`: comp-outer o>=1 conditional bound via
  two-sided construction (D3, hypotheses named);
  o=0 unconditional (sq37); SuccLayerK (sq35); plain
  sharper (sq33). General straight: OPEN (D4).
- `H(comp)`: outer SuccLayerK conditional iff (D3);
  discharge via hhitint/hV OPEN (D4).
- `H(prec)`: seed transfer (sq38); uniform prec pair
  bound OPEN (per-round two-sided control, D4).
- `H(rfind')`: banked assembly (sq18) + succ first-hit
  (sq37).
- Phi vs gadget: GAP actuals banked; bound-forms only
  new; general UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized). #Axiom audit: standard trio
for all sqbound_39 additions (twoSidedPoint_le_bndTS,
twoSidedPoint_spec, twoSidedPoint_eq_zero_forces,
twoSidedPoint_ineq_at,
twoSidedPoint_instance_counterexample,
pair_hit_bound_compOuter_twoSided);
Lean.ofReduceBool only via sq1K64_table. Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Docs and ledger not updated;
sister files untouched.

Closures searched: two-sided construction with inflated
false-branch bounds (kernel D1); stripPath/loAlong
sub-point lemma + node inequality (kernel D2);
counterexample-instance repair by decide (kernel D2);
conditional comp-outer bound via coordial translation
(kernel D3); hhitint/hV discharge in general (analysis
D4: named hypotheses, finite per family).
Not searched: hhitint discharge for arbitrary hits
(D4 term), prec per-round two-sided control, native
K=64 routes.
