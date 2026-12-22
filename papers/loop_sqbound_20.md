# WATSON loop sqbound_20 - squared clocks (ZOOM compat-realisation): zeroEq succ-transition equations + depB determination + buildCoord prescription + root-free preservation proved (kernel); general false-head pair reduced to frontier-value solving (OPEN, exact term named)

DIAL-OR-ZOOM DECISION: ZOOM to compat-realisation stratum.
Blocker is structural (simultaneous coordinate equations);
constants in the tower bound are not the obstacle.

QUESTION: (1) Compat-realisation: for arbitrary straight
`cf1 cf2`, first simultaneous hit `<= Phi_pair(cf1,cf2,m)`
explicit via block descent over `(a,b)` with compatP case
split (compat: prescribe coordinates lexicographically,
succ wraps per `unpair_succ_*`; incompatible: no hit, fuel
term; sq16 disjoint witnesses must be covered).
(2) Comp general `cg` via cg hitting pullback (vBoundU +
coordinate representation); prec general `cg` rounds via
pathVal at round inputs. (3) Integrate Phi vs gadget per
depth: GAP-PERSISTS ∀k>=k0 kernel, or crossing-by-depth with
attainments (named D0) — honest comparison vs tower bound.
Base HEAD d7424998; sqbound_19 banked nest2Val/compatP.

DOMAIN CENSUS (per object, never averaged):
- D1 zeroEq normal form (kernel): actors arbitrary `cf` at
  searched inputs `pair a t`; currency `zeroEq cf a t`
  (coordinate equations: left `a=0`, right `t=0`, pair ∧,
  comp = outer zeroEq at unpair coordinates of inner value;
  prec/rfind' dummy True matching dummy eVal).
  `eVal_pair_zeroEq` reads it off by code induction.
  `zeroEq_comp_succ_cases`: `comp cf succ` zero condition in
  the four `unpair_succ_*` cases (interior `a+1<t`:
  `(a+1,t)`; midpoint `a+1=t`: `(t,0)`; second-part `t<a`:
  `(a,t+1)`; diagonal `a=t`: `(0,a+1)`) — predecessor-shift
  sets handled as `(a,t)` cases, never rebuilt (sqbound_18
  D4 obstruction avoided by construction). Disjoint
  witnesses covered: `comp left succ` zero iff `a=t`
  (diagonal case only), `comp right succ` iff `t=a+1`
  (midpoint only) — both are instances via D1+sqbound_16
  transitions; incompatibility = empty case intersection.
- D2 dependency paths (kernel): actors straight `cf`;
  currency `depB cf p` (succ reads `[]`, left `[true]`,
  right `[false]`, pair unions, comp reads inner unless
  outer constant via `constB`) + `eVal_constB` (syntactic
  constancy). `eVal_determined_depB`: values agree whenever
  all depB coordinates agree (usable form of sqbound_08
  representation; its `p=[]` hypothesis forces equality).
  `depB_length_le` (`|p|<=coordDepth cf`), `pathVal_le`
  (coordinates `<= z`).
- D3 coordinate prescription (kernel): actor assignments
  `F : List Bool -> Nat`; currency `buildCoord d F`
  (children of node `p` are `p++[true]`, `p++[false]`),
  `coordConsistent d F`, `pathVal_consistent_point`
  (every `pathVal · z` consistent, via `pathVal_append`),
  `buildCoord_spec` (all paths `|q|<=d` under full
  consistency), `buildCoord_spec_ne` (nonempty paths under
  consistency at nonempty nodes only — root value free),
  `buildCoord_add_one_le` (tower bound from frontier max).
- D4 root-free preservation (kernel, DISCLOSED bound form):
  actors pairs `(cf1,cf2)` straight with
  `depB cf_i [] = false` and `depB cf_i [false] = false`
  (root and second-root coordinates unread);
  currency `pair_preserve_hit_of_rootfree`: from a
  simultaneous hit at `pair a t0`, the rebuilt index
  `t' = buildCoord D F'` (`F' p = pathVal p t0` for nonempty
  `p`, `F' [] = m`, `D = max coordDepth + 1`) is again a
  simultaneous hit (determination D2 + spec_ne D3; true-start
  paths are `a`-conditions, false-start paths of length>=2
  preserved by spec_ne), with
  `t' <= (max m t0 + 2)^(2^D)`. DISCLOSED: the bound depends
  on the given hit `t0` through frontier coordinate values
  `pathVal p t0 (|p|=D)` — this is preservation, **not** a
  `HitBound2 Phi(a,m)`. Frontier solving (fresh values
  satisfying the zero equations, as in
  `hitBound2_comp_pathCode` sqbound_19) is the remaining
  compat-realisation step for general pairs, including
  root/`[false]`-dependent components (succ-pair witnesses
  D1 are exactly the incompatible/root cases).
- D5 comp/prec status: `H(comp cf cg)` general `cg`: OPEN
  (value prescription at comp nodes meets a-coordinate
  constraints from depB true-start paths; vBoundU ranges
  banked sqbound_05/18 step forms only). `H(prec cf cg)`:
  straight `cg` rounds banked sqbound_18 D3
  (`precRoundVal` is the eVal form; pathVal-at-round-inputs
  is the same recursion read via D2 determination — no new
  theorem needed/claimed); non-straight `cg` values OPEN.
- D6 Phi vs gadget (CLASSIFICATION VERDICT scope as D4):
  straight/depth-1/cf4 GAP-PERSISTS (banked, actual tmCost);
  nest tower bound-form crossing `D>=2`, `L<=1` bound-form
  below (banked sqbound_19 D4, arithmetic only); D4
  preservation bound is `t0`-dependent (no clock verdict);
  `compPathPhi` towers over component Phis (sqbound_19 D3).
  No empty attainment >= gadget; no crossing-by-depth D0.
  General Phi vs gadget UNKNOWN; exact remaining terms:
  frontier-value solving in compat-realisation (D4),
  `Phi_least` choice forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-19. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` section A1 (this loop's assignment;
  A1 done-when = Phi<gadget ∀k>=k0 kernel OR attainment
  family >= gadget i.o., per clock — neither produced).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  unpair_succ_* transitions (sqbound_09), eVal/comp clauses,
  eval_value_determined (sqbound_08; depB is its usable
  sharpening D2), nestPath/liftPath/nest2Val/compatP
  (sqbound_17-19), hitBound2_comp_pathCode (sqbound_19).
- `papers/loop_sqbound_18.md` (D4 surgery obstruction,
  D5 existential disclosure), `loop_sqbound_19.md`
  (compatP reduction, tower bound).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D4/D6):
- Compat theorem status: compatP/nest2Val prescription
  banked (sqbound_19); D1 zeroEq + succ case equations and
  D4 root-free preservation proved this loop. General
  compat-realisation (frontier solving giving
  `Phi_pair(cf1,cf2,a,m)` for arbitrary straight pairs):
  **OPEN** — reduced exactly to: prescribe frontier
  coordinate values at depth `D=max coordDepth+1`
  satisfying both zeroEq systems (D1) with values bounded
  in `(a,m,code)`; root/`[false]`-dependent cases are the
  succ-transition cases (D1) and disjoint witnesses.
- `H(pair)`: explicit for path/fstOnly/cd0/depth1/cf4
  (banked+sqbound_19 D1); preservation form D4 (bound
  `t0`-dependent, disclosed). General explicit Phi_pair OPEN.
- `H(comp)`: pathCode pullback banked (sqbound_19 D3);
  general cg OPEN (D5).
- `H(prec)`: straight cg banked (sqbound_18 D3); general cg
  values OPEN (D5).
- `H(rfind')`: abstract triangular banked (sqbound_18).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4 (banked);
  tower bound-form crossing D>=2 / L<=1 below (banked);
  general UNKNOWN (exact terms D6). No D0 crossing claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized; multi-room contention slowed but did not
interrupt final builds). #Axiom audit: standard trio for
all sqbound_20 additions (eVal_pair_zeroEq,
zeroEq_comp_succ, zeroEq_comp_succ_cases, eVal_constB,
eVal_determined_depB, depB_length_le, pathVal_le,
pathVal_append, pathVal_consistent_point, buildCoord_spec,
buildCoord_spec_ne, buildCoord_add_one_le,
pair_preserve_hit_of_rootfree); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: zeroEq reading by code induction +
succ 4-case transitions (kernel D1); depB determination by
code induction with constB split (kernel D2); buildCoord
spec/spec_ne/bound by depth induction (kernel D3);
preservation via determination+spec_ne (kernel D4).
Not searched: frontier-value solving for arbitrary pairs
(the compat-realisation remainder), root/[false]-depB
compat cases beyond D1 succ instances, general comp
value-prescription at a-fixed inputs, non-straight cg prec
round values, tmCost instantiation of tower bounds,
min(Phi_pair, psi) disjoint fuel form, native K=64 routes.
