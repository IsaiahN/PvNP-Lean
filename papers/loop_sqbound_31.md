# WATSON loop sqbound_31 - squared clocks (ZOOM false-side essential stratum): fresh prescription at fixed a via buildCoord rebuild (bound tower(B) in prescribed values) + comp pullback + prec true-side agreement + cf4/singleton fresh instances; consistent phi solving both zeroEq systems OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM false-side essential
stratum at fixed a (continued sqbound_30; tether map D3).
This loop builds the fresh index from prescribed
false-side values and transfers hits to it with a bound
in the prescribed values, assembles comp/prec from the
split, and validates on cf4 and the sq26 singleton.
Existence of the prescription itself (consistent phi
meeting both zeroEq systems, bounded in (a,m,code))
remains OPEN — named exactly, no filler claim.

QUESTION: (1) Fresh prescription: simultaneous zero
t' <= Phi_pair(cf1,cf2,a,m) explicit in (a,m,code) from
fresh false-side essential values, []-rigidity as named
subcase. (2) Assemble H(comp/prec). (3) Verdict per
depth/family in clock units (fuel k^2). Base HEAD
1ada2fc2; sqbound_31 lean commits 933bedae (S1),
b8383a9d (S2), 11a0b5b5 (S3).

DOMAIN CENSUS (per object, never averaged):
- D1 fresh prescription (kernel): actor arbitrary
  straight cf1 cf2 with ess sets S1 S2 (sq27), fixed a.
  Currency `pair_hit_fresh_of_prescribed` ([] not in
  S1/S2): from a consistent prescription phi (depth
  D = max coordDepth + 1), phi <= B at depth <= D,
  phi [] >= m, matching a given simultaneous hit t0 on
  all false-side essential projections
  (phi q = pathVal q t0 for false::q in Si), the rebuilt
  t' = buildCoord D phi is a simultaneous hit with
  m <= t' <= (B+2)^(2^D) — bound in the PRESCRIBED bound
  B, not in t0 (buildCoord_spec + buildCoord_add_one_le;
  true-side coords a-fixed, no prescription needed;
  false-side coords read off spec via depB2 lengths).
  `pair_hit_fresh_or_nil`: dropping [] notin S, bound
  disjunct t' <= tower(B) OR t' = t0 ([]-essential
  rigidity subcase, bound via given hit disclosed).
  Phi_pair form (conditional explicit):
  Phi_pair(a,m) <= (B+2)^(2^(D+1)) whenever a consistent
  phi <= B(a,m,code) matching both zero systems on the
  false-side essentials exists; unconditional explicit
  Phi only in the pure-head/disjoint/cf4 cases (sq29/30).
- D2 assembly (kernel): `comp_hit_fresh_of_prescribed`:
  comp cf cg with ess inner ([] notin S) fresh pullback —
  given comp hit at t0, fresh t' (same prescription form)
  is a comp hit with bound tower(B), arbitrary outer cf
  (inner value preserved by same-a split agreement).
  `precRoundVal_eq_of_true_agree`: prec round values for
  mixed ess cg ([] notin S) depend on seed a only through
  true-side values pathVal q a (true::q in S); true-side
  agreement => all rounds agree (generalises sq29
  all-false a-independence). General cg prec evals remain
  via banked prec_rounds_eval_straight (sq18).
- D3 instances (kernel): `cf4_hit_fresh_instance` (ess
  all-false-headed, []-free; phi from t0; bound
  (t0+2)^(2^(coordDepth cf4+1)) via given-hit values —
  disclosed; unconditional cf4 Phi banked sq30);
  `singleton_hit_fresh_instance` (comp left (comp right
  right): {[false,false,true]} determines the value,
  depB2 sq26, []-free false-headed; fresh form applies).
  cf4 shape and sq26 singleton validated in fresh form.
- D4 open term (exact): existence of consistent phi,
  phi p <= B(a,m,code), with phi matching both zeroEq
  systems on false-side essentials (equivalently: a hit
  t0 whose false-side essential values are <= B, with
  coordConsistent extension to depth D — pathVal . t0 is
  such an extension with B = t0, so the term is exactly
  bounding the false-side values of some simultaneous
  hit in (a,m,code)). Transfer/build proven (D1);
  solving/bounding the values OPEN. []-essential
  components: no fresh prescription at fixed a (D1
  rigidity) — subcase bound is t0.
- D5 Phi vs gadget per family/depth (CLASSIFICATION
  VERDICT scope; clock units fuel k^2, k=M+2): straight
  GAP-PERSISTS ∀k (banked actual tmCost < gadget);
  depth1 GAP ∀k>=9 (banked); cf4 GAP ∀k>=4096 (banked
  actuals; Phi=(√√m+1)^4 sq30, fresh form D3); L<=3 GAP
  by no-hit (banked); pure-head Phi = m / Phi1(m)
  explicit (sq29, no attainment); D1 conditional
  Phi_pair <= tower(B) is a hit-index bound-form only
  (tmCost via banked sq21 guards; no attainment
  claimed); tower bound-form crossing D>=2 stands
  bound-form only — no actual >= gadget attainment at
  any depth found (bound-form crossing is not
  saturation). No D0 named. General UNKNOWN both clocks.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-30. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (assigned section, done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  split determination + hit transfer (sqbound_30),
  headsB/essential classification (sqbound_29), essDepB2
  minimal sets (sqbound_27), buildCoord prescription API
  (sqbound_20), zeroEq normal forms (sqbound_20),
  prec rounds (sqbound_18/29), cf4 (sqbound_06/16/30).
- `papers/loop_sqbound_30.md` (banked prior record, via
  sqbound_30 header/inventory and D4 term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: fresh prescription conditional on prescribed
  phi (D1: Phi_pair <= tower(B) in prescribed bound;
  [] subcase t'=t0); pure-head/disjoint/cf4 explicit
  (sq29/30). Unconditional general Phi_pair: OPEN (D4).
- `H(comp)`: fresh pullback arbitrary outer, ess inner
  []-free (D2); true-head ess inner Phi = m (sq29);
  general cg OPEN (mixed ess with [] or unbounded
  false-side hit values).
- `H(prec)`: rounds depend only on true-side values for
  mixed ess ([]-free) (D2); straight cg banked (sq18);
  general OPEN.
- `H(rfind')`: abstract triangular banked (sqbound_18);
  pair transfer banked (sqbound_21); disjoint none
  (sq30).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); conditional tower(B) bound-form
  only; tower crossing bound-form, no actuals; general
  UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized final build). #Axiom audit: standard trio for
all sqbound_31 additions (pair_hit_fresh_of_prescribed,
pair_hit_fresh_or_nil, comp_hit_fresh_of_prescribed,
precRoundVal_eq_of_true_agree, cf4_hit_fresh_instance,
singleton_hit_fresh_instance); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: buildCoord false-side rebuild from
consistent prescribed phi with spec/bound lemmas (kernel
D1); []-rigidity packaging by by_cases on [] membership
(kernel D1); comp pullback via inner split agreement
(kernel D2); precRoundVal true-agree induction (kernel
D2); cf4/singleton fresh instances (kernel D3);
value-bounding of hits in (a,m,code) (analysis D4: open
term; pathVal . t0 gives B=t0 only).
Not searched: consistent-phi solving meeting both
zeroEq systems with B in (a,m,code) (D4/D1 term),
general maximal depB2 coord bound, []-essential fresh
prescription (rigidity obstructs), non-straight cg prec
values, native K=64 routes.
