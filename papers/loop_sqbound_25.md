# WATSON loop sqbound_25 - squared clocks (ZOOM depB2 frontier): comp depB2-truehead inner Phi=m proved; depB2 maximal-coordinate bounding REFUTED (kernel counterexample, spurious pair-disjunct paths); frontier fresh-value solving OPEN (exact term: essential coordinates)

DIAL-OR-ZOOM DECISION: ZOOM depB2-coordinate stratum.
Fresh frontier solving was attacked via maximal depB2
coordinates; that route is refuted (D2), isolating the
exact remaining term: essential (determination-minimal)
coordinates, not syntactic maximal depB2 paths.

QUESTION: (1) Fresh frontier solving: simultaneous zero
index `t <= Phi_pair(cf1,cf2,a,m)` explicit via depB2-path
prescription (buildCoord sqbound_20), zeroEq systems
(sqbound_20), succ wraps; disjoint min-form (sqbound_21).
Validate cf4/L<=3. (2) Assemble H(pair)+H(comp)+H(prec)
general. (3) Integrate Phi vs gadget per depth. Base HEAD
4009532e; sqbound_24 banked depB2 length + depB2-rootfree
preservation (bound via given hit).

DOMAIN CENSUS (per object, never averaged):
- D1 comp depB2-truehead inner (kernel): actors
  `comp cf cg` with `cg` depB2-truehead (every depB2 path
  starts `true`; sqbound_23 class), arbitrary outer `cf`.
  Currency `hitBound2_comp_depB2_truehead_inner`:
  `Phi=m` — inner value `t`-independent at `pair a t`
  (sqbound_23 `eVal_indep_of_depB2_truehead`), so hits
  transfer to `m`. Depth-sensitive form of sqbound_21
  fstOnly-inner theorem.
- D2 maximal depB2 bounding REFUTED (kernel): actors
  `cf = comp left (comp right right)`, path `[false,true]`.
  Currency `depB2_maximal_coord_unbounded`:
  `∀B, ∃z, eVal cf z = 0 ∧ pathVal [false,true] z = B`
  (witness `pair 0 (pair B (pair 0 0))`, simp computation;
  `[false,true]` is depB2 for `cf` by sqbound_23 unfolding
  and maximal: extensions by `[true]`/`[false]` are not
  depB2 paths — same unfolding). So syntactic maximal
  depB2 coordinates at zeros are unbounded in general:
  depB2 over-approximates via pair-disjuncts in
  `depThroughPVf` (pair arm unions component dependencies
  even when the queried coordinate reads only one
  component), creating spurious maximal paths. Maximal-
  coord bounding (the planned frontier route) is false;
  frontier solving needs essential coordinates
  (determination-minimal paths, e.g. `[false,false,true]`
  for this `cf`, whose value is the eVal itself).
- D3 frontier solving status: simultaneous prescription
  for arbitrary straight pairs remains OPEN. Exact
  remaining term, sharpened: **essential-coordinate
  frontier solving** — prescribe fresh values at essential
  depB2 coordinates (determination-minimal paths) within
  `(a,m,code)` bounds satisfying both zeroEq systems;
  spurious maximal paths (D2) must be excluded by an
  essentiality predicate (e.g. paths `p` such that
  `pathVal p` is determined by... / minimal determining
  sets), not yet defined/proved here. Preservation forms
  banked: coarse depB2-rootfree (sqbound_24 D2, bound via
  given hit), truehead transfers (sqbound_23 D3, D1 here).
  Disjoint min-form banked (sqbound_21 D2). cf4/L<=3
  validations banked (sqbound_16/22, unchanged).
- D4 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (fresh inner value must match depB2 true-start
  constraints at fixed `a` and essential-coordinate
  equations; D1 covers truehead inners). `H(prec cf cg)`:
  straight `cg` rounds banked sqbound_18 D3; general `cg`
  values OPEN.
- D5 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation/
  existential forms disclosed): straight GAP-PERSISTS
  ∀k>=4/6 (banked actual tmCost); depth1/cf4 GAP-PERSISTS
  (banked); pathpair `L<=3` GAP by no-hit (banked
  sqbound_22); tower bound-form crossing `D>=2` only
  (banked arithmetic, no attainment); D1/D3 transfers
  inherit component Phi. No empty attainment >= gadget;
  no crossing D0. General Phi vs gadget UNKNOWN; exact
  terms: D3 essential-coordinate frontier solving,
  `Phi_least` choice forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-24. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depB2/determination/truehead (sqbound_23), depB2 length +
  preservation (sqbound_24), zeroEq (sqbound_20),
  buildCoord (sqbound_20), eVal/pathVal computation lemmas
  (banked).
- `papers/loop_sqbound_23.md`, `loop_sqbound_24.md`
  (depB2 construction, frontier term progression).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: explicit banked cases + depB2-truehead/rootfree
  transfers (sqbound_23/24). General frontier `Phi_pair`:
  OPEN (D3 exact term: essential-coordinate solving).
- `H(comp)`: depB2-truehead inner `Phi=m` proved (D1);
  pathCode/fstOnly inners banked; general cg OPEN (D4).
- `H(prec)`: straight cg banked; general OPEN (D4).
- `H(rfind')`: abstract triangular banked (sqbound_18);
  pair tmCost transfer banked (sqbound_21).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); tower bound-form crossing only; general
  UNKNOWN (terms D3/D5). No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized). #Axiom audit: standard trio for all
sqbound_25 additions (hitBound2_comp_depB2_truehead_inner,
depB2_maximal_coord_unbounded); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: comp-depB2-truehead-inner independence
transfer (kernel D1); maximal depB2 coordinate at zeros for
`comp left (comp right right)` — unbounded (kernel D2
counterexample, symbolic pair witnesses); frontier
fresh-value prescription attempts (analysis D3: blocked by
spurious maximal paths + true-start constraints).
Not searched: essential-coordinate predicate and frontier
solving under it (D3 term), general comp value-prescription
at fixed `a`, non-straight cg prec values, guard discharge
for general straight pairs at clock reps, native K=64 routes.
