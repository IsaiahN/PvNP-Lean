# WATSON loop sqbound_28 - squared clocks (ZOOM essential coordinates): correct maximal depB2 instance (singleton-style maximal path vanishes at zeros) + semantic essentiality essDepB2 subset depB2 proved; essential frontier solving OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM depB2-coordinate stratum
(continued sqbound_26/27). This loop corrects the
sqbound_25 maximal-path witness (wrong path: `[false,true]`
is not depB2 there — sqbound_26 singleton computation),
banks the correct maximal instance, and formalises
semantic essentiality with its depB2 inclusion.

QUESTION: (1) Essential = depB2 (prove): depB2 paths are
determination-minimal in general or spurious pair-disjunct
artifacts characterised exactly. (2) Frontier solving over
essential coordinates: simultaneous hit bound via block
descent with succ wraps, disjoint min-form; validate
cf4/L<=3/singleton instances. (3) Integrate vs gadget.
Base HEAD 9251becb; sqbound_27 banked essDepB2 minimal
determining sets + preservation along essential sets.

DOMAIN CENSUS (per object, never averaged):
- D1 correct maximal instance (kernel): actor
  `cf' = comp (pathCode [true]) (comp right right)`,
  value `fst (snd (snd z))`. Currency
  `depB2_comp_pathCode_comp_right_right_maximal`:
  `depB2 cf' [false,false,true,true] = true` (simp
  computation at canonical fuel through the WF defs),
  both one-step extensions `depB2 cf' ([false,false,true,
  true] ++ [b]) = false` (maximality, simp computations),
  and `∀z, eVal cf' z = 0 → pathVal [false,false,true,true]
  z = 0` (`pathVal [...] z = fst (fst (snd (snd z)))`:
  zero hypothesis gives `fst (snd (snd z)) = 0`, then
  `fst 0 = 0` by `(0).unpair = (0,0)` decide). So maximal
  depB2 coordinates vanish at zeros for this code —
  maximal-coordinate bounding holds here (bound 0), it is
  not refuted. Correction to sqbound_25/26 framing
  recorded: sqbound_25's `[false,true]` witness coordinate
  is unbounded at zeros of `comp left (comp right right)`
  but is not a depB2 path of that code (sqbound_26
  singleton computation: depB2 = `{[false,false,true]}`),
  so it does not refute maximal depB2 bounding; the
  correct spurious-maximal candidate `[false,true,true]`
  for `cf'` is likewise not depB2 (simp computation in
  the proof development: depPV2f trace ends at
  `[false,false,true,true]`).
- D2 semantic essentiality (kernel): actor arbitrary
  straight `cf`, path `p`. Currency `essDepB2 cf p`
  (semantic definition: inputs agreeing on all depB2
  coordinates except possibly `p`, differing at `p`, with
  different `eVal`) and `essDepB2_subset_depB2`
  (essential ⇒ depB2, by depB2 determination sqbound_23:
  if `depB2 cf p = false`, agreement on depB2∖{p} is
  agreement on all depB2 paths, forcing equal `eVal`).
  Single-path essentiality is strictly stronger than
  membership in a minimal determining set (sqbound_27):
  e.g. `pathCode [true]` depB2 paths
  `{[true],[true,true],[true,false]}` are pairwise
  non-load-bearing given the others (fst determines the
  extensions), so semantic essDepB2 there is empty while
  `{[true]}` is a minimal determining set. Frontier
  solving must therefore use minimal determining sets
  (sqbound_27), not single-path essentiality.
- D3 frontier solving status: simultaneous prescription
  over essential (minimal determining) coordinates with
  fresh values bounded in `(a,m,code)` remains OPEN.
  Preservation along essential sets banked (sqbound_27
  D2, bound via given hit). Fresh-value solving at comp
  nodes meets true-start depB2 constraints (sqbound_25
  D3/D4 analysis, unchanged); succ-transition cases are
  sqbound_20 zeroEq (depth-1 interactions). Disjoint
  min-form banked (sqbound_21 D2). Validations banked:
  cf4 sharp (sqbound_16), L<=3 no-hit (sqbound_22),
  singleton maximal-zero (sqbound_26 D2), D1 here.
- D4 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (fresh inner value matching essential true-start
  constraints at fixed `a`; depB2 determination gives
  preservation form D2-of-sqbound_27 only).
  `H(prec cf cg)`: straight `cg` rounds banked sqbound_18
  D3; general `cg` values OPEN.
- D5 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation/
  existential forms disclosed): straight GAP-PERSISTS
  ∀k>=4/6 (banked actual tmCost); depth1/cf4 GAP-PERSISTS
  (banked); pathpair `L<=3` GAP by no-hit (banked
  sqbound_22); tower bound-form crossing `D>=2` only
  (banked arithmetic, no attainment); D1/D2 are
  computation/validation instances (no clock verdict).
  No empty attainment >= gadget; no crossing D0. General
  Phi vs gadget UNKNOWN; exact terms: D3 fresh essential
  frontier values, `Phi_least` choice forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-27. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depPV2f/depThroughPVf/depB2/determination (sqbound_23),
  depB2 length + preservation (sqbound_24),
  depB2_maximal_coord_unbounded + comp-truehead-inner
  (sqbound_25, framing corrected D1), singleton computation
  (sqbound_26), essDepB2 minimal sets + preservation
  (sqbound_27), zeroEq + succ cases (sqbound_20).
- `papers/loop_sqbound_25.md`, `loop_sqbound_26.md`,
  `loop_sqbound_27.md` (frontier term progression).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: explicit banked cases + essential-set
  preservation (sqbound_27). General frontier `Phi_pair`:
  OPEN (D3 exact term: fresh essential frontier values).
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
sqbound_28 additions
(depB2_comp_pathCode_comp_right_right_maximal,
essDepB2_subset_depB2); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: depB2 maximal path computation for
`comp (pathCode [true]) (comp right right)` by simp
unfolding at canonical fuel (kernel D1 — corrected path
`[false,false,true,true]`, maximality by extension
computations, vanishing at zeros by coordinate algebra);
semantic essentiality inclusion via determination
(kernel D2); fresh essential frontier assignment attempts
(analysis D3: inherited values = preservation banked;
fresh bounded values need per-coordinate zeroEq solving).
Not searched: essential-coordinate frontier solving (D3
term), general maximal depB2 coord bound, general comp
value-prescription at fixed `a`, non-straight cg prec
values, native K=64 routes.
