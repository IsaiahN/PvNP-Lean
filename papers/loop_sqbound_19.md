# WATSON loop sqbound_19 - squared clocks (ZOOM): fstOnly/sndOnly head classes generalise true-head pairs, nest2Val prescription under compatP, false-head comp-pathCode pullback at searched inputs; general straight pair still reduced to compat-realisation (OPEN)

DIAL-OR-ZOOM DECISION: ZOOM. The blocker is structural
(simultaneous solvability in block coordinates — prescription
compatibility along shared path prefixes), not a constant in
any candidate bound. This loop zooms into head-shape
coordinate structure (fstOnly/sndOnly classes, compatP) rather
than tightening numerics.

QUESTION: (1) False-head pair: general straight pair
simultaneous hitting via block descent with succ boundary
splits (nest-rebuild surgery refuted sqbound_18 D4: hit 8 vs
rebuild 10); bound must handle succ shifts via
predecessor-shift sets, not rebuild. (2) Comp general via
cg pullback along pathCode generalised (cf arbitrary
straight, vBoundU at searched indices). (3) Prec general cg
rounds generalised from prec_cf_query_empty_of_straight.
(4) Integrate Phi vs gadget per depth: GAP-PERSISTS ∀k>=k0
explicit, or crossing-by-depth with kernel attainments
(tower Phi' crossing D>=2 was bound-form). Base HEAD
20b8da33; sqbound_18 banked abstract rfind'/comp-in-rfind'/
prec-straight-cg/liftPath/true-head/least-hit existential.

DOMAIN CENSUS (per object, never averaged):
- D1 head classes (kernel, this loop): actors straight codes
  by syntactic head class. `fstOnlyB cf` (value at
  `pair a t` independent of `t`): left/zero/query leaves,
  pair of fstOnly, `comp f g` with `g` fstOnly and `f`
  arbitrary (succ in outer position OK — its input is
  already t-independent; this is the predecessor-shift-safe
  form: no rebuild, the value is literally constant in `t`).
  `eVal_fstOnlyB_indep` by induction (comp case rewrites the
  inner value). Corollaries: `hitBound2_of_fstOnlyB`
  (`Phi=m`), `hitBound2_pair_fstOnlyB_right/left` (pair with
  fstOnly component either side inherits the other side's
  `Phi`). Generalises sqbound_18 true-head path case
  (`pathCode (true::r)` is fstOnly) to arbitrary straight
  fstOnly components. Dually `sndOnlyB cf` (value independent
  of `a`): `eVal_sndOnlyB_indep`,
  `hitBound2_of_sndOnlyB_transfer` (HitBound1 on the
  t-predicate at `a=0` gives HitBound2 at every `a`, same
  `Phi(m)`).
- D2 simultaneous prescription (kernel): actors path pairs
  `p q` with prescribed values `u v`. `compatP p q u v` =
  prefix-compatibility (shared heads recurse; mixed heads
  free; `[]` cases are the remaining path equation
  `pathVal q u = v` resp. `pathVal p v = u`).
  `compatP_of_hit`: values from a common `t` are compatible.
  `nest2Val p q u v m`: same-head recursion, mixed heads via
  `liftPath` (sqbound_18), `[]` arms return `u` resp. `v`.
  `nest2Val_spec` (under compatP: both prescriptions hold at
  the constructed index) and `nest2Val_ge` (compatible hit
  at `t0>=m` forces construction `>=m`; both-tails-empty
  mixed case via `t0 = pair u v`). Exact exclusion point for
  syndetic freedom: separate component hit bounds give
  `u in Z(cf)`, `v in Z(cg)` independently — compatP between
  independently chosen `u v` is not guaranteed (sqbound_16
  disjoint examples), so false-head pair `Phi(a,m)` does NOT
  follow from component bounds; compat-realisation is the
  remaining step, stated exactly.
- D3 false-head comp pullback (kernel): actors
  `comp cf (pathCode p)`, arbitrary `cf` with
  `HitBound1 cf Phi` and `HitBound2 cf Phi2`. Currency
  `hitBound2_comp_pathCode` with explicit
  `compPathPhi Phi Phi2 p a m`: `[]` case = `Phi2 a m`
  (pathCode [] is identity); `true::_` case = `m`
  (a-condition only); `[false]` case = `Phi m`
  (HitBound1 on `t` directly); `false::p'` (nonempty tail):
  fresh cf-hit `u <= Phi 0` from HitBound1 at 0 (global hit
  from the given simultaneous hit), lifted by
  `liftPath p' u m` — bound
  `(max (Phi 0) m + 2)^(2^|p'|)` via sqbound_18
  `liftPath_add_one_le`/`liftPath_mono`. No nest-rebuild of
  the given hit (sqbound_18 D4 obstruction avoided: the
  prescribed value is a fresh hit, then lifted; cf sees
  `pathVal p' t' = u` exactly). Existential corollary
  `exists_hitBound2_comp_pathCode` for arbitrary `cf`
  (least-hit choice bounds, sqbound_18 D5 form) +
  `exists_hitBound1_of_decidable`.
- D4 tower bound + bound-form arithmetic (kernel):
  `nestPairBound_add_one_le`:
  `nestPairBound p q m + 1 <= (m+2)^(2^(|p|+|q|))`
  (`nestPath = liftPath p 0 m`, `pair_add_one_le`, pow_mul
  chains). `tower_small_le_gadget_sq1/sq0`: bound-form only
  (`(sqrt k+2)^2 * 9 < gadget` for `k>=64`, both clocks;
  `8*sqrt k<=k`, parity of `M(M+1)`). No instantiation to
  `tmCost` claimed for path-pair families (`L<=1` per-step
  cap 9 is the codeSize bound for those codes; guard
  discharge at fuel `k^2` not done this loop).
- D5 prec/rfind' status (banked sqbound_18, unchanged):
  `prec_rounds_eval_straight` already gives general straight
  `cg` rounds (`precRoundVal`, queries
  `<= (t+1)(q+codeSize cg)` via `precRoundQ_le`);
  non-straight `cg` only in step-eval hypothesis form
  (`prec_rounds_eval`). `rfind'_abstract_eval` triangular
  composition banked. No new prec/rfind' theorems this loop;
  task (3) is covered for straight `cg` by sqbound_18 D3.
- D6 Phi vs gadget (kernel where stated; CLASSIFICATION
  VERDICT scope = explicit-Phi H-assembly for the named
  classes below, existential least-hit forms disclosed
  separately; no persistence/crossing claim beyond named
  families): straight codes GAP-PERSISTS ∀k>=4 sq1 / k>=6
  sq0 (banked, actual tmCost). Depth-1/cf4 GAP-PERSISTS
  (banked sqbound_16). Path-pair nest bound: tower
  `(m+2)^(2^L)` (D4) — at clock reps `m<=sqrt k` this is
  `(sqrt k+2)^(2^L)`, bound-form crossing gadget for `L>=2`
  (sqbound_18 `gadget_sq1_le_tower`), bound-form below
  gadget for `L<=1` (D4 arithmetic, not instantiated).
  fstOnly pairs: inherit the other component's Phi verbatim
  (D1) — no new clock comparison. No empty attainment
  >= gadget proved anywhere (gadget2b is oracle-side);
  no crossing-by-depth empty family with named D0 exists.
  General empty Phi vs gadget: UNKNOWN, exact terms:
  `Phi_least` (choice, no form), `compPathPhi` tower
  `(max (Phi 0) m+2)^(2^|p|)` (D3, Phi-dependent),
  `nest2Val` compat-realisation gap (D2).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-18. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (edited this loop):
  liftPath/pathVal_liftPath/liftPath_ge/liftPath_mono/
  pair_add_one_le/liftPath_add_one_le (sqbound_18),
  hitBound1_comp_pathCode, true-head pair theorems,
  exists_hitBound2_of_decidable/eVal (sqbound_18),
  precRoundVal/Q + prec_rounds_eval_straight (sqbound_18),
  nestPath/nestPairBound (sqbound_17), eVal_pathCode,
  fst/snd_le_pair, pair_mono (banked).
- `papers/loop_sqbound_18.md` (read this loop: D4 surgery
  obstruction example, D5 existential disclosure, D6 tower
  bound-form crossing). `papers/loop_sqbound_17.md` (rank
  of pair cases before sqbound_18).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION VERDICT scope as D6):
- `H(pair cf cg)`: PROVED explicit for fstOnly component
  either side (D1, same Phi), pathCode pairs (sqbound_17),
  cd0, true-head path (sqbound_18, subsumed by D1), depth-1/
  cf4 instances. OPEN explicit for general false-head pairs:
  reduced exactly to compat-realisation (D2: need
  `u in Z(cf)`, `v in Z(cg)` with `compatP p q u v` bounded
  in `(a,m)` from component data — component bounds alone
  insufficient, sqbound_16 disjoint counterexamples).
  Existential least-hit form banked (sqbound_18 D5).
- `H(comp cf cg)`: PROVED for `cg = pathCode p` arbitrary
  `cf` with HitBound1+HitBound2 (D3 explicit `compPathPhi`),
  existential for arbitrary `cf` (D3 corollary), cd0 outer
  (banked), succ-shifts/singletons (banked sqbound_16).
  General `cg` hitting transfer: OPEN (values
  `eVal cg (pair a t)` along search, vBoundU ranges only).
- `H(prec cf cg)`: straight `cg` rounds banked (sqbound_18
  D3: values `precRoundVal`, queries
  `(t+1)(q+codeSize cg)`); `cg=.query` arbitrary cf banked
  (sqbound_16/17). Non-straight `cg` values OPEN (abstract
  step-eval form only).
- `H(rfind' cf)`: abstract triangular composition banked
  (sqbound_18 D1-D3 instantiations stand).
- Phi vs gadget: straight/depth-1/cf4 GAP-PERSISTS (banked,
  actual tmCost); tower bound-form crossing `D>=2` and
  `L<=1` bound-form below (D4/D6, bound-form only, no
  instantiation); fstOnly/comp-pathCode Phis inherit or
  tower over component Phis (no independent clock verdict).
  Empty attainment >= gadget: none. UNKNOWN general.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (sqbound_17
  D4 measurements banked; untouched this loop).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized builds; multi-room contention caused two
background timeouts, retries green). #Axiom audit: standard
trio for all sqbound_19 additions (eVal_fstOnlyB_indep,
eVal_sndOnlyB_indep, hitBound2_of_fstOnlyB,
hitBound2_pair_fstOnlyB_right/left,
hitBound2_of_sndOnlyB_transfer, compatP_of_hit,
nest2Val_spec, nest2Val_ge, exists_hitBound1_of_decidable,
hitBound2_comp_pathCode, exists_hitBound2_comp_pathCode,
nestPairBound_add_one_le, tower_small_le_gadget_sq1/sq0);
Lean.ofReduceBool only via sq1K64_table. Design/shadow only:
no filler existence claimed, no P=NP or P!=NP claim, no
circuit lower bound. Docs and ledger not updated; sister
files untouched.

Closures searched: fstOnly/sndOnly syntactic classes by code
induction (kernel D1); compatP/nest2Val prescription by
list induction with head splits (kernel D2); comp-pathCode
HitBound2 by path-length cases with liftPath pullback of a
fresh Phi-bounded hit (kernel D3); nest tower bound by
induction with pair_add_one_le squaring chains (kernel D4);
gadget arithmetic with parity (kernel D4).
Not searched: compat-realisation from component HitBounds
(false-head general pair, exact remaining step), general
`H(comp)` value transfer beyond pathCode, non-straight cg
prec round values, `tmCost` instantiation of L<=1 tower
arithmetic, min(Phi_pair, psi) disjoint fuel form, native
K=64 routes beyond sqbound_17 measurements.
