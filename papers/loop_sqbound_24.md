# WATSON loop sqbound_24 - squared clocks (ZOOM depB2-path frontier): depB2 length bound + depB2-rootfree preservation proved (kernel, bound via given hit disclosed); fresh frontier-value solving at depth>=2 OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM depB2-path stratum. With the
refined dependency predicate (sqbound_23) now available,
frontier prescription was attacked in preservation form:
depB2 coordinates of a rebuilt index can be prescribed
exactly (buildCoord sqbound_20 + depB2 determination
sqbound_23), giving a strictly wider preservation theorem
than coarse depB. Fresh-value solving (values bounded in
`(a,m,code)` rather than inherited from a given hit) remains
the open step, now statable exactly in depB2 terms.

QUESTION: (1) Frontier prescription: simultaneous zero
index `t <= Phi_pair(cf1,cf2,a,m)` explicit via block
descent + depB2-path prescription (buildCoord), succ wraps
via zeroEq cases (sqbound_20), disjoint min-form
(sqbound_21). Validate cf4/L<=3. (2) Assemble H(pair)
general + H(comp) general cg + H(prec) general cg.
(3) Integrate Phi vs gadget per depth. Base HEAD 8b90a06f;
sqbound_23 banked depB2 defs/determination/truehead transfer.

DOMAIN CENSUS (per object, never averaged):
- D1 depB2 length bound (kernel): actors arbitrary `cf`,
  depB2 paths `p`; currency
  `depPV2f_and_depThroughPVf_length_le` (mutual by fuel
  induction; through part by induction on outer code:
  `|p| <= |q| + coordDepth f + coordDepth h`, comp case by
  f-induction at same fuel — comp-push preserves
  `coordDepth f + coordDepth h` exactly:
  `cd(comp a b)+cd h = cd a + cd(comp b h)`) and corollary
  `depB2_length_le_coordDepth` (`|p| <= coordDepth cf` at
  canonical fuel). WF defs do not unfold by defeq in
  `exact` — hyp transfers need `simp only [depPV2f]/
  [depThroughPVf]` unfolding (recorded for future sections).
- D2 depB2-rootfree preservation (kernel, DISCLOSED bound
  form): actors straight pairs with
  `depB2 cf_i [] = depB2 cf_i [false] = false`;
  currency `pair_preserve_hit_of_depB2_rootfree`: from a
  simultaneous hit at `pair a t0`, rebuilt index
  `t' = buildCoord D F'` (`F' p = pathVal p t0` nonempty,
  `F' [] = m`, `D = max coordDepth + 1`) is again a
  simultaneous hit (depB2 determination sqbound_23 +
  buildCoord_spec_ne sqbound_20; true-start paths are
  `a`-conditions, false-start paths of length>=2 preserved
  by spec_ne using D1 length bound), with
  `t' <= (max m t0 + 2)^(2^D)` (`buildCoord_add_one_le`,
  frontier values `pathVal p t0 <= t0` by `pathVal_le`).
  Strictly wider than sqbound_20 coarse preservation:
  `comp left (comp right right)` qualifies depB2-wise
  (sqbound_23 computations: rootfree true) but not
  coarse-depB-wise (`depB [false] = true` there).
  DISCLOSED: bound depends on the given hit `t0` through
  frontier coordinate values — preservation, **not** a
  `HitBound2 Phi(a,m)` (same disclosure as sqbound_20 D4).
- D3 frontier fresh-value solving status (analysis, no
  theorem claimed): with depB2 (D1/D2) the simultaneous
  system is now statable faithfully: choose depth-`D`
  coordinate values satisfying both zeroEq systems
  (sqbound_20 D1, succ cases included) with values bounded
  in `(a,m,code)`, realise by buildCoord. Fresh-value
  choice at comp nodes meets true-start depB2 constraints
  at fixed `a` (pathCode/fstOnly/truehead inners banked:
  sqbound_19 compPathPhi, sqbound_21 comp-fstOnly-inner,
  sqbound_23 truehead transfer); arbitrary straight inners
  remain open. Root/`[false]` depB2 cases are the
  succ-transition cases (sqbound_20) and sqbound_16
  disjoint witnesses — covered by D2's none dichotomy
  (sqbound_21) at the tmCost level, not by D2 preservation
  (its hypotheses exclude them).
- D4 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (D3 fresh inner value at fixed `a` needs depB2
  true-start compatibility; depB2 determination gives
  preservation form D2 only). `H(prec cf cg)`: straight
  `cg` rounds banked sqbound_18 (`precRoundVal`); general
  `cg` values OPEN (round inputs `pair a (pair s prev)`,
  depB2 form of round values is D2 determination — no new
  theorem claimed).
- D5 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation
  forms disclosed): straight GAP-PERSISTS ∀k>=4/6 (banked
  actual tmCost); depth1/cf4 GAP-PERSISTS (banked);
  pathpair `L<=3` GAP by no-hit (banked sqbound_22);
  tower bound-form crossing `D>=2` only (banked arithmetic,
  no attainment); D2 preservation bound is `t0`-dependent
  (no clock verdict). No empty attainment >= gadget; no
  crossing D0. General Phi vs gadget UNKNOWN; exact terms:
  D3 fresh frontier solving under depB2, `Phi_least`
  choice forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-23. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depPV2f/depThroughPVf/depB2/determination (sqbound_23),
  buildCoord/spec_ne/add_one_le + pathVal_consistent_point
  (sqbound_20), zeroEq + succ cases (sqbound_20),
  pair_preserve_hit_of_rootfree coarse form (sqbound_20,
  generalised here), rfind' pair tmCost bound + none
  dichotomy (sqbound_21).
- `papers/loop_sqbound_22.md`, `loop_sqbound_23.md`
  (depB collapse, depB2 construction, frontier term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: explicit banked cases + depB2-truehead/rootfree
  transfers (sqbound_23 D3) + D2 preservation (bound via
  given hit, disclosed). General frontier `Phi_pair(a,m)`:
  OPEN (D3 exact term: fresh frontier values under depB2).
- `H(comp)`: pathCode/fstOnly/truehead inners banked;
  general cg OPEN (D4).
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
sqbound_24 additions (depPV2f_and_depThroughPVf_length_le,
depB2_length_le_coordDepth,
pair_preserve_hit_of_depB2_rootfree); Lean.ofReduceBool
only via sq1K64_table. Design/shadow only: no filler
existence claimed, no P=NP or P!=NP claim, no circuit lower
bound. Docs and ledger not updated; sister files untouched
(BothCollapseShadow modifications are sister rooms').

Closures searched: depB2 length by mutual fuel induction
(kernel D1); depB2-rootfree preservation via determination
+ spec_ne + frontier bound (kernel D2); fresh-value
prescription attempts at comp nodes (analysis D3: blocked
by true-start depB2 constraints at fixed `a`).
Not searched: frontier fresh-value solving under depB2
(D3 term), general comp value-prescription, non-straight
cg prec values, guard discharge for general straight
pairs at clock reps, tmCost instantiation beyond L<=3,
native K=64 routes.
