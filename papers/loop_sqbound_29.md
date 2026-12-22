# WATSON loop sqbound_29 - squared clocks (ZOOM essential coordinates): headsB first-coordinate classification of depB2/essential paths + true-head t-independence (Phi=m, comp assembly) + false-head a-independence transfer + prec-round constancy; mixed essential prescription OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM essential-coordinate stratum
(continued sqbound_26/27/28). This loop classifies the
first step of every long depB2 path, applies the split to
essential (minimal determining) sets, and banks the two
pure-head assembly theorems (all-true-head => Phi=m;
all-false-head => HitBound1-to-HitBound2 transfer) plus
the prec-round consequences. General simultaneous
prescription over arbitrary straight pairs remains OPEN
(exact term D4).

QUESTION: (1) Essential prescription: simultaneous zero
t <= Phi_pair(cf1,cf2,a,m) explicit in (a,m,code) by
descending essential depB2 coordinates only, solving both
zeroEq systems lexicographically with succ boundary
splits; disjoint systems => no hit (min-form). (2)
Assemble H(comp/prec) from the essential pair bound.
(3) Integrate Phi vs gadget per depth (fuel k^2, k=M+2).
Base HEAD c7185ee1 (sqbound_28 pushed); sqbound_29 lean
commits f862e17c (S1), a12a8637 (S2), fcf2dd33 (S3).

DOMAIN CENSUS (per object, never averaged):
- D1 headsB classification (kernel): actor arbitrary code
  `cf`, depB2 path `p` of length >= 2. Currency
  `headsB cf` (possible first steps; pair = append of
  component heads, comp = inner heads, succ exempt) and
  `depPV2f_and_depThroughPVf_heads` (mutual fuel
  induction; through case by induction on the outer code):
  every depB2 path is `[]`, of length <= 1, or starts with
  an element of `headsB` of the inner code. Correction
  disclosed: a single-head-coordinate statement is FALSE
  (pair second-component paths start with the second
  component's head, not the pair's left head); the list
  form `headsB` is the correct classification. Corollary
  `depB2_head_eq`: if all heads equal `b0`, long depB2
  paths start with `b0`.
- D2 essential head split (kernel): actor arbitrary
  straight `cf` with ess set `S` (sqbound_27
  `exists_essDepB2`). Currency
  `essential_heads_classification` (long essential
  coordinates start in `headsB cf`, so the a/t split at
  `pair a t` applies: true-head reads only `a`
  (`pathVal_true_cons_pair`), false-head reads only `t`
  (`pathVal_false_cons_pair`)), plus the pure-head
  independence theorems:
  all-true-head `S` => `eVal cf (pair a t)` independent
  of `t` (`eVal_indep_of_trueHead_ess`), hence
  `hitBound2_of_trueHead_ess` with Phi = m, and
  `hitBound2_comp_trueHead_ess_inner`: comp with such an
  inner has Phi = m for arbitrary outer code (semantic
  form of sqbound_21's syntactic fstOnly inner);
  all-false-head `S` => independent of `a`
  (`eVal_indep_a_of_falseHead_ess`), hence
  `hitBound2_of_falseHead_ess_transfer`: Phi(a,m) =
  Phi1(m) from a HitBound1 bound at a = 0. Prec rounds
  (S3, feeding sqbound_18 `prec_rounds_eval`): true-head
  ess `cg` => round values constant from step 1
  (`precRoundVal_succ_of_trueHead_ess` =
  `eVal cg (pair a 0)`); false-head ess `cg` => round
  values `a`-independent (`precRoundVal_a_indep_...`).
- D3 instance validations (kernel): `pathCode (true::r)`
  essential long coordinates are true-headed, hence
  a-fixed at searched inputs
  (`ess_pathCode_true_head_fixed` — the true-start
  obstruction quantified over essential sets);
  `cf4` essential long coordinates are false-headed,
  hence t-read (`ess_cf4_false_head_t_or_path`, heads
  `[false,false]`); sqbound_26 singleton maximal
  coordinate `[false,false,true]` starts `false` via
  headsB (`depB2_sq26_singleton_head`); sqbound_28
  maximal coordinate starts `false`
  (`depB2_sq28_maximal_head`). cf4 quadruple-power shape
  and both singleton instances validated.
- D4 frontier solving status: simultaneous prescription
  over MIXED essential sets remains OPEN. Exact term:
  fresh values at essential coordinates of length <= 1
  (`[]`, `[true]`, `[false]`) of both heads — uncontrolled
  by the length>=2 classification, and `[]` reads the
  whole searched input `pair a t`, coupling a and t —
  satisfying both zeroEq systems (sqbound_20 normal
  forms), bounded in (a,m,code). Pure-head cases are
  solved (D2: Phi = m resp. Phi1(m)); preservation along
  essential sets banked (sqbound_27, bound via given hit,
  disclosed not Phi(a,m)). Disjoint/no-hit min-form
  banked (sqbound_21). No filler existence claim.
- D5 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named/pure-head classes;
  preservation/existential forms disclosed): straight
  GAP-PERSISTS (banked actual tmCost < gadget, sq1/sq0);
  depth1 GAP-PERSISTS ∀k>=9 (banked); cf4 GAP-PERSISTS
  ∀k>=4096 (banked actuals); pathpair L<=3 GAP by no-hit
  (banked sqbound_22); D2 pure-head Phi = m / Phi1(m) are
  explicit hit-index bounds (tmCost assembly only via the
  banked sqbound_21 guard form; no attainment claimed);
  tower bound-form crossing D>=2 only (banked arithmetic,
  no attainment). No empty attainment >= gadget at any
  depth; no crossing D0 named. General Phi vs gadget
  UNKNOWN both clocks; exact terms: D4 mixed essential
  prescription, Phi_least choice forms (sqbound_18).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-28. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (assigned section, done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depPV2f/depThroughPVf/depB2/determination (sqbound_23),
  essDepB2 minimal sets + preservation (sqbound_27),
  semantic essDepB2 (sqbound_28), pathCode/fstOnly and
  prec-rounds machinery (sqbound_17/18/19/21), cf4 shape.
- `papers/loop_sqbound_28.md` (banked prior record, read
  at loop start), `loop_sqbound_25/26/27.md` (frontier term
  progression, via sqbound_28 inventory).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: explicit banked cases + essential-set
  preservation (sqbound_27) + pure-head essential Phi
  (D2: true-head Phi = m; false-head Phi = Phi1(m)).
  General mixed essential `Phi_pair`: OPEN (D4 exact term).
- `H(comp)`: true-head essential inner Phi = m for
  arbitrary outer (D2, new); depB2-truehead/fstOnly/
  pathCode inners banked; general cg OPEN (fresh inner
  value at mixed essential coordinates).
- `H(prec)`: straight cg rounds banked (sqbound_18);
  true-head ess cg rounds constant, false-head ess cg
  rounds a-independent (D2/S3, new); general cg OPEN.
- `H(rfind')`: abstract triangular banked (sqbound_18);
  pair tmCost transfer banked (sqbound_21).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); pure-head Phi bounds explicit (no
  attainment); tower bound-form crossing only; general
  UNKNOWN (terms D4/D5). No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized final build). #Axiom audit: standard trio for
all sqbound_29 additions (depPV2f_and_depThroughPVf_heads,
depB2_head_eq, essential_heads_classification,
eVal_indep_of_trueHead_ess, eVal_indep_a_of_falseHead_ess,
hitBound2_of_trueHead_ess,
hitBound2_comp_trueHead_ess_inner,
hitBound2_of_falseHead_ess_transfer,
precRoundVal_succ_of_trueHead_ess, depB2_sq26_singleton_head);
Lean.ofReduceBool only via sq1K64_table. Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Docs and ledger not updated;
sister files untouched.

Closures searched: single-head-coordinate classification
(refuted for pair second components; replaced by headsB
list form, kernel D1); headsB mutual fuel induction
(kernel D1); essential-set head classification via
exists_essDepB2 + depB2_heads_mem (kernel D2);
determination-based t-/a-independence from pure-head ess
sets (kernel D2); precRoundVal constancy/a-independence
by round induction (kernel S3).
Not searched: mixed essential prescription at length<=1
coordinates (D4 term), general maximal depB2 coord bound,
general comp value-prescription at fixed a, non-straight
cg prec values, native K=64 routes.
