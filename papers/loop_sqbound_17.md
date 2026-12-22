# WATSON loop sqbound_17 - squared clocks: general pair bound for path-chain components (nest construction) + exact straight persistence + prec-straight rounds; general pair/comp/prec still open; native disposition below

QUESTION: (1) General pair: simultaneous solvability for
arbitrary straight-line components via block descent, first
simultaneous-hit bound `Phi_pair(cf1,cf2,m)` by induction on
coordDepth sum, succ boundary split, disjoint case to fuel
term; validate against cf4 `(sqrt(sqrt m)+1)^4` and depth-1
shapes. State exactly where syndetic-set freedom is excluded.
(2) Assemble `H(comp cf cg)` general (cf hitting at cg-values,
vBoundU + coordinate representation), `H(prec cf cg)` general
`cg` via rounds generalised from `prec_cf_query_empty`,
`H(rfind' cf)` via triangular composition (sqbound_07 shapes
generalised). (3) Integrate `Phi(s,x)` vs gadget at `k=M+2`
per clock/depth: GAP-PERSISTS or crossing-by-depth with sharp
within-block bounds. (4) Native finish for `sq1K64_empty_ne`
via qB64 sections or pset path enumeration; goal
`grep native_decide = 0`, or measured reasons it survives.
ClockFreePhiShadow slices 1-6 read first for reusable lemmas
(no duplication): banked there are `OEvalnQ_succ_persist`,
`stopIdx/PhiAuxStep/PhiAux`, `PhiStep/PhiRec` exact-step
machinery with `eval_empty_le_PhiRec`, straight persistence
(`sq1/sq0_straight_persistence` via `PhiStep_straight_le`),
precTower/rfindNest Phi crossings. Reused here:
`OEvalnQ_succ_persist` only (verbatim replay, D5); PhiRec/
stopIdx not ported (their exact-step sums are the collapse
room's EBexact line; this file's hitting stratum is
`HitBound`-based).

DOMAIN CENSUS (per object, never averaged):
- D1 path-chain pair bound (kernel, this loop): actors
  components `pathCode p`, `pathCode q` (comp-chains of
  `left`/`right` over identity `pair left right`;
  `eVal_pathCode`: value `pathVal p`; `straightB_pathCode`;
  `coordDepth_pathCode = length+1`). Currency:
  unconditional simultaneous-zero construction on the searched
  index `nestPairBound p q m` (`nestPairBound_zero`: both path
  values 0 at every `m`; same-head recursion, mixed heads split
  into independent `nestPath`s, `[]` cases value 0 with
  `pathVal_zero`) and `nestPairBound_ge` (any simultaneous hit
  at `t>=m` forces `m<=nestPairBound p q m`; both-tails-empty
  mixed case uses `t=pair fst snd=0`). Hence
  `hitBound1_pathPair`, and at fixed first component
  `hitBound2_pair_pathCode` with explicit
  `Phi = nestPairBound2 p q a m` (head case-split: paths
  through `fst(pair a t)=a` become conditions on `a` alone —
  bound `m` in the both-`true` case; paths through
  `snd(pair a t)=t` recurse on `t` via `nestPath`/
  `nestPairBound`; `[]` cases bound 0). Syndetic freedom is
  excluded exactly here: zero conditions are iterated unpair
  path equations in `(a,t)`; solutions are *prescribed
  coordinates* (`nestPath`/`nestPairBound` set sibling
  coordinates to `m` and recurse), so simultaneous hits are
  constructed, not merely dense — contrast sqbound_16 D4
  (triangular/square predicates each syndetic-ish with gaps
  but no common hit) and abstract syndetic sets (common hits
  unbounded). At cf4's paths `[false,true]`,
  `[false,false,true]`: `nestPairBound2 = pair 0 (pair 0 m)`,
  `= m^4` for `m>=1`, consistent with (weaker than) the sharp
  `(sqrt(sqrt m)+1)^4` (sqbound_06 `exists_first_fourth_power`,
  sqbound_16 `hitBound2_cf4`).
- D2 exact straight persistence (kernel): actors straight-line
  codes at squared clock reps; currency
  `oevalnq_query_le_codeSize_of_straight` (any oracle, any
  successful fuelled evaluation: `q <= codeSize cf`; induction
  on code, leaves `<=1`, pair/comp add) and `tmCost` form.
  Clock units: `sq1_straight_tmCost_lt_gadget` (`k>=4`: actual
  empty queries `< (k-2)(k-1)/2+1` since `q<=size<=k-1` and
  `2(k-1)<=(k-2)(k-1)`) and sq0 version (`k>=6`, gadget
  `(k-3)(k-2)/2+1`). This is ClockFreePhiShadow's
  `PhiStep_straight_le`/`sq*_straight_persistence` content in
  actual `tmCost` terms (their `Phi<=codeSize` is the same
  exact-step bound for straight codes, which have no
  `rfind'` step factor).
- D3 comp/prec/rfind' assembly status (kernel where stated):
  `hitBound2_comp_of_cd0` (outer cd0 `cf`: `comp cf cg` has
  HitBound2 with `Phi=m`, zero condition input-independent —
  sqbound_17). `H(comp cf cg)` general: OPEN (hitting for
  `cf` must be at values `eVal cg (pair a t)` along the
  search; `vBoundU` bounds the range but values need not hit
  `cf`'s zero set — no surjectivity/gap transfer proved).
  `H(prec cf cg)`: rounds generalised to threshold form
  `prec_cf_query_empty_from` (seed eval needed only at fuels
  `>=F0`) and discharged for straight `cf`:
  `prec_cf_query_empty_of_straight` (exists `F0,b,q` uniform
  above `F0` via D5 persistence + `straight_eval_exists`;
  rounds value `0` for `t>=1` with `t*(q+1)+q` queries for
  `F0+t<=f`). General `cg` (not `.query`): OPEN — round values
  are `cg` at `pair a (pair s i_s)`, no exact rounds lemma
  beyond `cg=.query` (sqbound_16) and query bounds via
  `psi_bound`/`prec_iter_le`. `H(rfind' cf)`: OPEN in general;
  sqbound_07 triangular shapes (`phiTrip` composition) and
  sqbound_16 one-step prec-query case stand; abstracting the
  per-step eval function (phi/psi) out of
  `empty_rfind_comp_rfind_prec_eval` was not completed this
  loop (see closures).
- D4 native-finish attempts (all measured failures, chunk
  survives): (a) qB64 bound strength: VM `#eval` over
  `codesUpTo 7` (134285 codes) of the fuel-first clone
  `qB64F` (added, with `qB64F_eq_qB64` kernel): max value
  **1332** at actual params `alo=ahi=fst(7-size)`,
  `slo=shi=snd(7-size)`, `B=64` — far above 21, so
  `qB64_sound` (even kernel-decided) cannot exclude `(64,22)`;
  weakness is at prec/rfind' parameter resets (`shi:=8`,
  factor `min(shi+1,4)`, `rfFac` up to 9). (b) Kernel
  `decide` on the structural `qB64` statement gets stuck in
  the matcher on redex arguments from `codesUpTo` (probe,
  measured: stuck at
  `qB64 ((fun b => rfind' (comp b query)) succ) ...`, both
  plain `decide` and `decide +kernel`, ~55s to failure point).
  (c) Direct `decide +kernel` (maxRecDepth 10000) on the
  original `costB` table (background build this loop,
  EXIT=1): reduction stuck at
  `evalB ... (rfind' zero) ...` match — same wall as
  sqbound_12 (352s). The native chunk `sq1K64_table` is
  therefore retained (proof reverted to `native_decide`);
  grep `native_decide` in the file = 1 token (this chunk).
- D5 fuel persistence (replayed kernel): ClockFreePhiShadow
  `OEvalnQ_succ_persist` (their lines 956-1114, replay of
  collapse persistence) spliced verbatim with local names
  renamed (`eval_succ_guard_local->eval_succ_guard` etc.);
  plus `OEvalnQ_persist_le` (fuel monotonicity) and
  `straight_eval_exists` (some fuel succeeds for straight
  codes, by max-fuel + persistence). Used in D3.
- D6 prior proved shapes (kernel, sqbound_16 and earlier):
  succ singleton/disjoint normal forms, HitBound instances
  (triangular/square/cf4/leaves), cd0 transfers,
  `prec_cf_query_empty` uniform form, depth-1/cf4 clock GAP
  families. Candidate `Phi_pair` bound form crossing at
  depth>=2 (sqbound_09) unchanged; D1's explicit
  `nestPairBound2` is the sharp-within-class bound for
  path-chain pairs (coordinate-prescribed, no candidate).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-16. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/ClockFreePhiShadow.lean` (read-only; theorem inventory
  grepped, `PhiStep_straight_le`, `sq1/sq0_straight_persistence`,
  `OEvalnQ_succ_persist` read): D2/D5 above; its PhiRec/Bnd
  crossings (`sq1_cross`, `prod_cross_d7`) are bound-form
  statements in its own Phi, not ported (different currency:
  recursive exact-step bound with stopIdx ranges).
- `lean/SquaredBoundShadow.lean` (this room's file at
  999b5f77+, edited this loop): qB64/cls sections (origin
  sqbound_14 salvage), `psi_bound`, sqbound_16 sections.
  Prediction tested D4: qB64 at K=64 params maxes at 1332
  (VM), refuting the qB64 route to the native chunk.
- `papers/loop_sqbound_16.md` (previous loop, this room).
- Sources not opened this loop: BothCollapseShadow beyond
  status lines; never ABSENT.

VERDICT (per constructor, then per clock/depth; native below):
- `H(pair cf cg)`: PROVED for path-chain components
  (`hitBound2_pair_pathCode`, explicit `nestPairBound2`),
  cd0 components, leaves, triangular/square/cf4 instances.
  OPEN for general straight pairs (succ-containing components
  beyond sqbound_16 singleton/disjoint cases; pair-of-comp
  nesting). Disjoint case: proved instances return `none`
  (sqbound_16 D2); in general still degrades to psi fuel term.
- `H(comp cf cg)`: PROVED for cd0 outer (`hitBound2_comp_of_cd0`),
  succ-shift/succ-singleton cases (sqbound_16). General OPEN.
- `H(prec cf cg)`: PROVED for `cg=.query`, arbitrary `cf` with
  uniform seed eval (sqbound_16) and now straight `cf`
  (threshold form, D3). General `cg` OPEN.
- `H(rfind' cf)`: sqbound_07 shapes + sqbound_16 one-step case
  stand; general triangular composition OPEN.
- Depth: straight codes (no search): actual queries below
  gadget both clocks for all `k>=4`/`k>=6` (D2). Depth-1 and
  cf4 families: GAP-PERSISTS (sqbound_16 D6). Path-chain pairs
  at depth `length p + length q`: first hit
  `<= nestPairBound2` (D1); at cf4 depths this is `m^4` in
  search units vs sharp `(sqrt(sqrt m)+1)^4` — no crossing
  family, no general separation.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: chunk (1) `sq1K64_table` SURVIVES (D4 a-c measured:
  qB64 too weak (1332), structural decide stuck in matcher,
  direct decide+kernel stuck in evalB). Goal
  `grep native_decide = 0` not achieved; remaining routes are
  a pset/path-enumeration checker with kernel-friendly
  recursion or a sharper structural bound at K=64 params
  (fuel-aware prec/rfind' resets below `shi:=8`).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(sections D1-D3, D5). #Axiom audit: standard trio for all
sqbound_17 additions (oevalnq_query_le_codeSize_of_straight,
tmCost_query_le_codeSize_of_straight,
sq1/sq0_straight_tmCost_lt_gadget, hitBound2_comp_of_cd0,
qB64F_eq_qB64, eVal_pathCode, straightB_pathCode,
coordDepth_pathCode, pathVal_nestPath, nestPairBound_zero,
nestPairBound_ge, hitBound1_pathPair, hitBound2_pair_pathCode,
OEvalnQ_succ_persist, OEvalnQ_persist_le, straight_eval_exists,
prec_cf_query_empty_from, prec_cf_query_empty_of_straight);
native chunk (1) status per D4. Design/shadow only: no filler
existence claimed, no P=NP or P!=NP claim, no circuit lower
bound. Docs and ledger not updated this loop; sister files
untouched.

Closures searched: ClockFree theorem inventory (grep + reads);
qB64 kernel decide (stuck, measured) and VM max at actual
params (1332, measured); structural straight query bound by
code induction (kernel); nest construction for path pairs by
list induction with head case-splits (kernel); fuel
persistence replay + straight existence by max-fuel
(kernel); prec rounds threshold form (kernel).
Not searched: abstract phi/psi triangular composition for
`H(rfind' cf)` (sqbound_07 proof not abstracted this loop),
`H(comp)` value-range hitting transfer, general-`cg` prec
rounds values, pset path-enumeration for the K=64 table,
PhiRec/stopIdx port from ClockFreePhiShadow.
