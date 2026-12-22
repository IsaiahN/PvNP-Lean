# WATSON loop sqbound_26 - squared clocks (ZOOM essential coordinates): depB2 singleton computation corrects sqbound_25 framing ([false,true] is NOT depB2); maximal depB2 coordinate vanishing validation instance; essential frontier solving OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM essential-coordinate stratum.
This loop corrects the sqbound_25 maximal-coordinate
refutation framing (the witness coordinate is not a depB2
path at all), banks the exact depB2 computation for the
test code, and isolates essential-coordinate frontier
solving as the remaining step.

QUESTION: (1) Essential coordinates: define essDepB2 =
determination-minimal depB2 paths (semantic or syntactic
characterisation from depPV2f defs); pruning lemma
(eVal determined by essDepB2 coords); soundness vs depB.
(2) Frontier solving over essential coordinates:
simultaneous hit `t <= Phi_pair(cf1,cf2,a,m)` explicit via
block descent over essential coords, succ wraps, disjoint
min-form; validate cf4/depth1/L<=3. (3) Integrate vs gadget.
Base HEAD 9251becb; sqbound_25 banked comp-depB2-truehead-
inner and the maximal-coord unboundedness witness.

DOMAIN CENSUS (per object, never averaged):
- D1 depB2 singleton computation (kernel): actor
  `cf = comp left (comp right right)`, arbitrary path `r`;
  currency `depB2_comp_left_comp_right_right_eq`:
  `depB2 cf r = true <-> r = [false,false,true]` (simp
  unfolding of the fuel-first mutual defs at canonical
  fuel `wgt cf + compCount cf`; WF defs do not kernel-
  decide, simp equation unfolding works). In particular
  `depB2 cf [false,true] = false` (by the iff): the
  sqbound_25 witness coordinate `[false,true]` (unbounded
  at zeros, `depB2_maximal_coord_unbounded` banked) is
  **not** a depB2 path, so sqbound_25 D2's framing
  ("spurious maximal depB2 path") is corrected here: that
  theorem exhibits an unbounded non-depB2 coordinate at
  zeros, which does not refute maximal depB2 bounding.
  DepB2 correctly excludes `[false,true]`
  (`fst (snd z)` does not determine `fst (snd (snd z))`).
- D2 validation instance (kernel): same `cf`; currency
  `depB2_comp_left_comp_right_right_maximal_zero`:
  at zeros (`eVal cf z = 0`), the unique depB2 coordinate
  `[false,false,true]` vanishes (it is the value itself:
  `pathVal [false,false,true] z = eVal cf z` by simp).
  Maximal depB2 coordinate bounding holds for this `cf`
  (bound 0). General maximal-coord bound for arbitrary
  straight `cf` remains open (D3).
- D3 essential-coordinate status: semantic essentiality
  (exists inputs agreeing on depB2∖{p} with eVal differing)
  was analysed this loop: syntactic pruning via a
  depEV-style recursion mirroring depPV2f gives the same
  arms (pair-disjunct union is essential-correct for
  `q=[]`; the `[false,true]` exclusion already happens in
  depPV2f itself by fuel/path tracing, D1). A determination-
  minimal essential predicate (semantic, relative to the
  depB2 set) is statable but its frontier-solving use
  (fresh values bounded in `(a,m,code)` satisfying both
  zeroEq systems on essential coords) is exactly the
  remaining term: **essential-coordinate frontier solving**.
  Maximal depB2 coordinates at zeros: instance D2 holds;
  general bound `pathVal p z <= Bcf` for maximal depB2 `p`
  at zeros not proved (depPV2f maximal version needs
  target-`w` hypotheses and succ-wrap case analysis;
  attempted forms this loop hit the same transfer cycle
  as sqbound_23 determination bounds — recorded here as
  analysis, no theorem claimed).
- D4 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (fresh inner value at fixed `a` matching depB2 true-
  start constraints; D3 essential form). `H(prec cf cg)`:
  straight `cg` rounds banked sqbound_18 D3; general `cg`
  values OPEN.
- D5 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation/
  existential forms disclosed): straight GAP-PERSISTS
  ∀k>=4/6 (banked actual tmCost); depth1/cf4 GAP-PERSISTS
  (banked); pathpair `L<=3` GAP by no-hit (banked
  sqbound_22); tower bound-form crossing `D>=2` only
  (banked arithmetic, no attainment); D1/D2 are
  computation/validation instances (no clock verdict).
  No empty attainment >= gadget; no crossing D0. General
  Phi vs gadget UNKNOWN; exact terms: D3 essential
  frontier solving, `Phi_least` choice forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-25. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depPV2f/depThroughPVf/depB2/determination (sqbound_23),
  depB2 length + preservation (sqbound_24),
  depB2_maximal_coord_unbounded + comp-truehead-inner
  (sqbound_25, framing corrected D1), zeroEq (sqbound_20),
  buildCoord (sqbound_20).
- `papers/loop_sqbound_24.md`, `loop_sqbound_25.md`
  (frontier term progression; D2 framing corrected here).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: explicit banked cases + depB2-truehead/rootfree
  transfers (sqbound_23/24). General frontier `Phi_pair`:
  OPEN (D3 exact term: essential-coordinate solving).
- `H(comp)`: depB2-truehead/fstOnly/pathCode inners banked;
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
sqbound_26 additions (depB2_comp_left_comp_right_right_eq,
depB2_comp_left_comp_right_right_maximal_zero);
Lean.ofReduceBool only via sq1K64_table. Design/shadow only:
no filler existence claimed, no P=NP or P!=NP claim, no
circuit lower bound. Docs and ledger not updated; sister
files untouched.

Closures searched: depB2 computation for
`comp left (comp right right)` at canonical fuel by simp
unfolding (kernel D1 — singleton, `[false,true]` excluded);
maximal coordinate vanishing at zeros for that code
(kernel D2); essentiality analysis (semantic minimal
determination sets vs syntactic depPV2f arms — D3: depPV2f
already excludes the sqbound_25 witness path; maximal
bound general form needs target-w hypotheses + succ wraps).
Not searched: essential-coordinate frontier solving (D3
term), general maximal depB2 coord bound, general comp
value-prescription at fixed `a`, non-straight cg prec
values, native K=64 routes.
