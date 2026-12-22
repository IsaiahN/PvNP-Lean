# WATSON loop sqbound_30 - squared clocks (ZOOM short-coordinate stratum): split determination at searched inputs ([]/true-side/false-side) with same-a hit transfer + disjoint validations (left/right none, succ-pair) + cf4 short-coord solving (ess all-false-headed, Phi re-derived); mixed false-side fresh prescription OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM short-coordinate stratum
(continued sqbound_29; tether structure map D3: length<=1
essential coords -> zeroEq-system solving as its own
compound; pure-head dials exhausted). This loop splits
determination at searched inputs into the three short-
coordinate sides, banks the same-a hit transfer, validates
the disjoint cases at kernel level, and solves the cf4
short-coord layer completely (it is empty).

QUESTION: (1) Short-coord solving: Phi_pair(cf1,cf2,a,m)
for mixed essential sets by block descent over essential
coords only (length<=1 coords [],[true],[false] plus long
headsB coords per sq29), zeroEq systems restricted to
essential coords with succ boundary splits; disjoint =>
no hit, min-form. (2) Validate cf4, sq26 singleton,
sq16 disjoint witnesses. (3) Integrate Phi vs gadget per
depth; decide actuals at tower crossing depths. Base HEAD
775793da (sqbound_29 pushed); sqbound_30 lean commits
3a96d390 (S1), 679dd171 (S2), 5e458437 (S3).

DOMAIN CENSUS (per object, never averaged):
- D1 split determination (kernel): actor arbitrary
  straight `cf` with determining ess set `S`, searched
  inputs `pair a t`. Currency `eVal_pair_eq_of_split_
  agree`: agreement on the three sides — `[]` (whole
  input `pair a t`), true-side (`pathVal q a` for
  `true::q in S`, including `[true]=a`), false-side
  (`pathVal q t` for `false::q in S`, including
  `[false]=t`) — forces equal `eVal`. Same-a corollary
  `eVal_pair_eq_of_false_agree_same_a` (true side
  automatic) and hit transfer
  `pair_hit_of_false_agree_same_a`: a simultaneous hit at
  `t0` transfers to any `t'` matching `t0` on both
  false-side essential systems, provided `[] in S_i`
  forces `t' = t0` (root-coordinate rigidity:
  `snd_eq_of_pair_eq_pair`). Fresh `t'` are thus
  constrained ONLY on false-side essentials (plus the
  `[]` rigidity) — the block-descent admissibility class.
- D2 disjoint validations (kernel): `pair_left_right_
  no_hit` (short demands a=0 and t=0 jointly force
  pair a t = 0; no hit for t>=1; pair form of sqbound_16
  `tri_sq_no_common_hit`) integrated to
  `rfind'_pair_left_right_none` (none form via sqbound_21
  `rfind'_pair_none_of_no_hit`); `tri_sq_pair_no_common`
  (component form); `succ_pair_no_common_zeroEq` and
  `succ_pair_no_common_zeroEq'` (succ boundary splits
  t=a vs t=a+1 disjoint, eVal and zeroEq forms over
  banked `eVal_pair_succ_ne_zero`). Disjoint essential
  systems => no hit, fuel term min-form: validated.
- D3 cf4 short-coord solving (kernel): computations
  `depB2 cf4 [] = false`, `depB2 cf4 [true] = false`,
  `depB2 cf4 [false] = false` (simp at canonical fuel;
  cf4 reads [false,true]-style coords, not [false]
  itself — correction disclosed: an earlier draft of
  this loop asserted depB2 cf4 [false] = true; kernel
  computation refuted it). Hence NO length<=1 depB2
  coordinate of cf4 exists (`cf4_depB2_short` vacuous),
  and with sq29 long false-heads, `ess_cf4_all_false_
  headed`: an essential set all-false-headed exists.
  One-dimensional bound at a=0 (`hitBound1_cf4_zero`
  from `exists_first_fourth_power`) transfers
  (`hitBound2_of_falseHead_ess_transfer`) to
  `hitBound2_cf4_via_ess`: Phi(a,m) =
  (sqrt (sqrt m) + 1)^4 — banked cf4 bound re-derived
  through essential short-coord solving. sq26 singleton
  instance validated sq29 (head false; maximal coord
  vanishes at zeros banked sq26).
- D4 frontier solving status: simultaneous prescription
  over MIXED essential sets remains OPEN. Exact term:
  fresh values on the false-side essential systems
  (long false-head coords + [false] where depB2) meeting
  both zeroEq systems at fixed a (true-side values are
  a-fixed by D1; hits transfer along D1 agreements from
  a given hit), bounded in (a,m,code) — i.e. solving for
  `t'` coordinate values, not merely transferring from
  `t0`. `[]` in an essential set pins `t' = t0` (D1
  rigidity), so []-essential components admit no fresh
  prescription at fixed a. Pure-head cases solved
  (sq29: Phi = m resp. Phi1(m)); cf4 solved (D3);
  disjoint solved (D2); preservation along essential
  sets banked (sq27, bound via given hit). No filler
  existence claim.
- D5 Phi vs gadget per depth (CLASSIFICATION VERDICT
  scope; fuel k^2, k=M+2): straight GAP-PERSISTS all k
  (banked actual tmCost < gadget sq1/sq0); depth1
  GAP-PERSISTS ∀k>=9 (banked); cf4 GAP-PERSISTS ∀k>=4096
  (banked actuals `cf4_sq1_gap`/`cf4_sq0_gap` at m>=64,
  queries (V-m+1)(m+1) < gadget; D3 Phi=(√√m+1)^4 is the
  hit-index bound feeding those actuals); L<=3 GAP by
  no-hit (banked); tower bound-form crossing D>=2:
  bound-form only, NO actual attainment at crossing
  depths found this loop (essential-coordinate
  attainments are the D3/D4 instances above, all below
  gadget or no-hit); pure-head Phi = m / Phi1(m)
  explicit bounds (sq29, no attainment claim). No empty
  attainment >= gadget at any depth; no crossing D0
  named. General Phi vs gadget UNKNOWN both clocks;
  exact terms: D4 mixed false-side prescription.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-29. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (assigned section, done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  headsB/essential classification + pure-head transfers
  (sqbound_29), essDepB2 minimal sets + preservation
  (sqbound_27), zeroEq + succ cases (sqbound_20/16),
  rfind' min-form (sqbound_21), cf4 evaluations and
  fourth-power bound (sqbound_06/16).
- `papers/loop_sqbound_29.md` (banked prior record, via
  sqbound_29 header/inventory; D3 structure-map term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: split determination + same-a transfer (D1,
  new); disjoint cases solved (D2); pure-head Phi
  (sq29); cf4 Phi via ess (D3). General mixed essential
  `Phi_pair` (fresh false-side values bounded in
  (a,m,code)): OPEN (D4 exact term).
- `H(comp)`: true-head ess inner Phi = m arbitrary outer
  (sq29); succ-inner disjointness validated (D2);
  general cg OPEN (fresh inner value at mixed ess coords).
- `H(prec)`: straight cg banked; ess-head round forms
  banked (sq29 S3); general OPEN.
- `H(rfind')`: abstract triangular banked (sqbound_18);
  pair tmCost transfer banked (sqbound_21); left/right
  none integration (D2, new).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); tower bound-form crossing only, no
  actuals at crossing depths (D5); general UNKNOWN.
  No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized final build). #Axiom audit: standard trio for
all sqbound_30 additions (eVal_pair_eq_of_split_agree,
eVal_pair_eq_of_false_agree_same_a,
pair_hit_of_false_agree_same_a, pair_left_right_no_hit,
rfind'_pair_left_right_none, succ_pair_no_common_zeroEq',
ess_cf4_all_false_headed, hitBound2_cf4_via_ess);
Lean.ofReduceBool only via sq1K64_table. Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Docs and ledger not updated;
sister files untouched.

Closures searched: split determination by cases on
coordinate head/length (kernel D1); same-a false-side
hit transfer (kernel D1); disjoint short systems via
pair_eq_zero_iff and banked succ lemmas (kernel D2);
cf4 depB2 short computations by simp at canonical fuel
(kernel D3, one assertion corrected by computation);
cf4 Phi re-derivation via ess transfer (kernel D3);
tower crossing-depth actuals (analysis D5: none found;
bound-form only stands).
Not searched: mixed false-side fresh prescription (D4
term), general maximal depB2 coord bound, general comp
value-prescription at fixed a, non-straight cg prec
values, native K=64 routes.
