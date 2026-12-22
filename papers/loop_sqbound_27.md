# WATSON loop sqbound_27 - squared clocks (ZOOM essential coordinates): essential depB2 sets (minimal determining subsets) exist for all straight codes + preservation along essential sets for arbitrary pairs (kernel); fresh essential frontier values OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM depB2-coordinate stratum
(continued sqbound_26). Essentiality is formalised as
inclusion-minimal determining subsets of depB2 paths —
the determination-minimal reading that survives the
sqbound_26 singleton computation.

QUESTION: (1) Essential coordinates: define essDepB2
(determination-minimal depB2 paths); pruning lemma
(eVal determined by essDepB2 coords); soundness vs depB.
(2) Frontier solving over essential coordinates:
simultaneous hit bound via block descent over essential
coords, succ wraps, disjoint min-form; validate
cf4/L<=3/singleton instances. (3) Integrate vs gadget.
Base HEAD 4be3d7c5; sqbound_26 banked depB2 singleton
computation + maximal-zero validation.

DOMAIN CENSUS (per object, never averaged):
- D1 essential sets exist (kernel): actors straight `cf`;
  currency `pathsLE` (all paths of length <= d, mem
  characterised by induction on the path),
  `determinesE cf S` (eVal determined by coords in list
  `S`), `exists_minimal_determines_aux` (finite
  minimisation by list-length induction: drop redundant
  members one at a time), `exists_essDepB2`: for every
  straight `cf` there is a list `S` with every member a
  depB2 path, `determinesE cf S`, and minimality
  (`¬determinesE cf (S.erase p)` for each `p ∈ S` —
  every member is load-bearing given the others, by
  construction of the minimisation). The full depB2 list
  `S0 = filter (depB2 cf) (pathsLE (coordDepth cf))`
  determines `cf` by sqbound_23 determination +
  sqbound_24 length bound (`depB2_length_le_coordDepth`).
  Soundness vs depB: essential sets are subsets of depB2
  paths (filter membership), and determination by them
  is the `determinesE` clause itself.
- D2 preservation along essential sets (kernel, DISCLOSED
  bound form): actors arbitrary straight pairs `(cf1,cf2)`
  with essential sets `S1,S2` (D1 existence, no rootfree
  restriction — strictly wider than sqbound_24 D2);
  currency `pair_preserve_hit_via_ess`: from a
  simultaneous hit at `pair a t0`, rebuilt index
  `t' = buildCoord D (pathVal · t0)` (`D = max coordDepth
  + 1`) is again a simultaneous hit (essential
  determination applied to coords: `[]` via spec at root
  (`t' = t0` rebuilt), true-start paths are `a`-conditions,
  false-start essential paths preserved by
  `buildCoord_spec` sqbound_20 at lengths <= coordDepth),
  with `t' <= (max m t0 + 2)^(2^D)` (`buildCoord_add_one_le`,
  frontier values `pathVal p t0 <= t0`). DISCLOSED: bound
  depends on the given hit `t0` (frontier values inherited
  from `t0` coords) — preservation, **not** a
  `HitBound2 Phi(a,m)` (same disclosure as sqbound_24 D2).
- D3 frontier fresh-value status: with essential sets
  (D1) the simultaneous system is statable on minimal
  determining coords: choose fresh values at essential
  false-start coordinates satisfying both zeroEq systems
  (sqbound_20 D1) with values bounded in `(a,m,code)`,
  realise by buildCoord. Remaining exact term:
  **fresh essential frontier values** — assignment to
  essential coordinates (values at paths in `S1 ∪ S2`
  false-start tails) satisfying both zeroEqs with bound
  in `(a,m,code)`; existence from a given hit gives
  inherited values (D2 preservation), fresh bounded
  values need per-coordinate solving (lexicographic by
  depth, succ wraps sqbound_20 D1) not yet formalised.
  Disjoint essential systems => no hit (sqbound_21
  `rfind'_pair_none_of_no_hit` with D1 essential
  determination for the predicate form). Validations
  banked: cf4 sharp (sqbound_16), L<=3 no-hit (sqbound_22),
  singleton maximal-zero (sqbound_26 D2).
- D4 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (fresh inner value must match essential true-start
  constraints at fixed `a`; depB2/essential determination
  gives preservation form D2 only). `H(prec cf cg)`:
  straight `cg` rounds banked sqbound_18 D3; general `cg`
  values OPEN.
- D5 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation/
  existential forms disclosed): straight GAP-PERSISTS
  ∀k>=4/6 (banked actual tmCost); depth1/cf4 GAP-PERSISTS
  (banked); pathpair `L<=3` GAP by no-hit (banked
  sqbound_22); tower bound-form crossing `D>=2` only
  (banked arithmetic, no attainment); D2 preservation
  bound is `t0`-dependent (no clock verdict). No empty
  attainment >= gadget; no crossing D0. General Phi vs
  gadget UNKNOWN; exact terms: D3 fresh essential
  frontier values, `Phi_least` choice forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-26. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depPV2f/depThroughPVf/depB2 determination (sqbound_23),
  depB2 length (sqbound_24), buildCoord/spec/add_one_le +
  pathVal_consistent_point (sqbound_20), zeroEq + succ
  cases (sqbound_20), pair_preserve_hit_of_depB2_rootfree
  (sqbound_24, generalised here), rfind' pair bound/none
  (sqbound_21).
- `papers/loop_sqbound_25.md`, `loop_sqbound_26.md`
  (frontier term progression; sq25 framing corrected
  sqbound_26).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: explicit banked cases + essential-set
  preservation for arbitrary straight pairs (D2, bound via
  given hit disclosed). General frontier `Phi_pair(a,m)`:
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
sqbound_27 additions (mem_pathsLE,
exists_minimal_determines_aux, exists_essDepB2,
pair_preserve_hit_via_ess); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: pathsLE membership by path induction
(kernel D1); finite minimisation of determining sets by
list-length induction (kernel D1); essential-set
preservation via buildCoord full-spec (kernel D2);
fresh essential frontier assignment attempts (analysis
D3: inherited values work, fresh bounded values need
per-coordinate zeroEq solving).
Not searched: fresh essential frontier solving (D3 term),
general maximal depB2 coord bound, general comp
value-prescription at fixed `a`, non-straight cg prec
values, native K=64 routes.
