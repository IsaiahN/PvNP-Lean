# WATSON loop sqbound_21 - squared clocks (ZOOM frontier-solving): comp-fstOnly-inner Phi=m + rfind'-pair tmCost bound/min-form proved (kernel); L<=1 path-pair clock gap (no-hit); general frontier solving for arbitrary straight pairs OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM (block-descent/frontier stratum),
not dial. Frontier-solving was attacked via zeroEq (sq20 D1)
+ depB determination (sq20 D2) + buildCoord prescription
(sq20 D3); this loop banks the comp/rfind' halves that close
unconditionally and delineates the remaining frontier step.

QUESTION: (1) Frontier solving: for straight `cf1 cf2`,
simultaneous zero index `t <= Phi_pair(cf1,cf2,a,m)` explicit
via block descent/lexicographic coordinate solving with succ
boundary corrections (zeroEq systems, sq20); disjoint cases
exact with fuel min-form. (2) Comp general `cg` pullback;
prec general `cg` rounds. (3) Integrate Phi vs gadget per
depth (GAP-PERSISTS ∀k>=k0 kernel, or crossing D0 with
attainments). Base HEAD 806d082b; sqbound_20 banked zeroEq/
depB/buildCoord/preservation (bound via given hit).

DOMAIN CENSUS (per object, never averaged):
- D1 comp-fstOnly-inner (kernel): actors `comp cf cg` with
  `fstOnlyB cg` (sqbound_19 class), arbitrary outer `cf`
  (succ-outer included). Currency
  `hitBound2_comp_fstOnly_inner`: `Phi=m` — inner value
  `eVal cg (pair a t)` is `t`-independent (sqbound_19
  `eVal_fstOnlyB_indep`), so a hit at `t0` transfers to `m`.
  No frontier solving needed (predecessor-shift-safe: inner
  value literally constant in `t`).
- D2 rfind'-pair tmCost bound + disjoint min-form (kernel):
  actors straight pair predicate `.pair cf1 cf2` under
  `rfind'`, arbitrary `cf1 cf2` with a `HitBound2 Phi`
  (explicit cases banked: path/fstOnly/cd0/depth1/cf4).
  Currency: `phiSum_le_of_forall_le`;
  `rfind'_pair_tmCost_le_of_guards` (per-step guards:
  pair-input fuel guard + exact-fuel step evals with
  `q <= codeSize (pair ..)`): first hit `V <= Phi a m` by
  `Nat.find`, stop value/queries via sqbound_18
  `rfind'_abstract_eval`, total
  `q <= (Phi a m - m + 1) * codeSize (.pair cf1 cf2)`;
  `rfind'_pair_none_of_no_hit`: no simultaneous hit above
  `m0` ⇒ search `none` at all fuels (disjoint case exact;
  sqbound_20 D1 succ-pair/tri-sq witnesses are instances of
  the hypothesis). Together: min-form — compat hit gives
  the `Phi` bound, incompatible gives fuel/`none` term.
  Guard discharge at clock reps: only via S3 instantiation
  below (general straight guards remain hypotheses).
- D3 L<=1 path-pair clock gap (kernel): actors
  `.rfind' (.pair (pathCode p) (pathCode q))`,
  `|p|+|q|<=1`, input `pair 1 m`, `m>=8`. Currency
  `codeSize_pathCode` (`2|p|+3`), `sq1_pathpair_L1_gap`
  (`k=m*m+2L+10`, tmCost `(k^2,0)` — first component path
  value at `pair 1 t>=m` is never 0: `[]`→`pair 1 t`,
  `[true]`→`1`, `[false]`→`t>=8`; D2 none case applies),
  `sq0_pathpair_L1_gap` (`k=m*m+2L+9`). Queries `0 < gadget`
  both clocks. Honest scope: trivial-family GAP (no-hit),
  not a hitting bound.
- D4 frontier solving status (analysis of attempts this
  loop, no theorem claimed): prescription by preservation
  (sqbound_20 D4) keeps frontier values `pathVal p t0`
  (`t0`-dependent). Fresh-value solving at comp nodes
  (sqbound_19 `compPathPhi` pattern) works when the inner
  code is a pathCode (values prescribed by `liftPath`) or
  fstOnly (D1); for arbitrary straight inner `cg`, a fresh
  outer hit `u` must also match `cg`'s true-start depB
  coordinates at `a` — simultaneous system on `(f,g)` again.
  Root/`[false]` depB cases are exactly the succ-transition
  cases (sqbound_20 D1). Remaining exact term:
  **choose frontier coordinate values (depth `D=max
  coordDepth+1`) satisfying both zeroEq systems with values
  bounded in `(a,m,code)`** — equivalently compat-realisation
  for arbitrary straight components (sqbound_20 D4).
- D5 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (D4 value-prescription at fixed `a` meets true-start
  depB constraints; vBoundU ranges banked only).
  `H(prec cf cg)`: straight `cg` rounds banked sqbound_18
  D3 (`precRoundVal`); general `cg` values OPEN.
- D6 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation/
  existential forms disclosed): straight GAP-PERSISTS
  ∀k>=4/6 (banked actual tmCost); depth1/cf4 GAP-PERSISTS
  (banked sqbound_16); `L<=1` path-pair GAP by no-hit
  (D3, queries 0); tower bound-form crossing `D>=2` /
  below `L<=1` arithmetic (banked sqbound_19, bound-form);
  D2 transfers any explicit pair `Phi` to tmCost queries
  `(Phi-m+1)*codeSize` under guards (no new clock threshold
  for general `Phi`). No empty attainment >= gadget; no
  crossing D0 claimed. General Phi vs gadget UNKNOWN.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-20. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when restated D6).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  fstOnlyB/indep (sqbound_19), zeroEq/depB/buildCoord
  (sqbound_20), rfind'_abstract_eval + phiSum (sqbound_18/07),
  rfind'_none_of_forall_ne (sqbound_14), straightB_pathCode/
  eVal_pair_pathCode_iff (sqbound_17), gadget arithmetic
  (sqbound_19).
- `papers/loop_sqbound_19.md`, `loop_sqbound_20.md`
  (compatP reduction, frontier term, preservation bound).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D6):
- `H(pair)`: explicit banked cases unchanged; D2 transfers
  any explicit pair `Phi` to a tmCost bound under guards,
  with exact no-hit `none` dichotomy. General frontier
  `Phi_pair(a,m)` for arbitrary straight pairs: OPEN (D4
  exact term).
- `H(comp)`: fstOnly-inner `Phi=m` proved (D1); pathCode
  inner banked (sqbound_19); general `cg` OPEN (D5).
- `H(prec)`: straight `cg` banked; general OPEN (D5).
- `H(rfind')`: abstract triangular banked; pair instance
  D2 with guards named.
- Phi vs gadget: straight/depth1/cf4/L<=1-pathpair
  GAP-PERSISTS (actuals banked+D3); tower bound-form
  crossing only (banked, no attainment); general UNKNOWN
  (exact terms D4/D6). No D0 crossing claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized). #Axiom audit: standard trio for all
sqbound_21 additions (hitBound2_comp_fstOnly_inner,
phiSum_le_of_forall_le, rfind'_pair_none_of_no_hit,
rfind'_pair_tmCost_le_of_guards, codeSize_pathCode,
sq1_pathpair_L1_gap, sq0_pathpair_L1_gap);
Lean.ofReduceBool only via sq1K64_table. Design/shadow only:
no filler existence claimed, no P=NP or P!=NP claim, no
circuit lower bound. Docs and ledger not updated; sister
files untouched.

Closures searched: comp-fstOnly-inner independence transfer
(kernel D1); first-hit Nat.find + abstract rfind' assembly
+ phiSum bound (kernel D2); no-hit none dichotomy (kernel
D2); L<=1 path-pair no-hit + clock arithmetic (kernel D3);
frontier fresh-value prescription attempts at comp nodes
(analysis D4: blocked by true-start depB constraints).
Not searched: frontier solving for arbitrary straight
pairs (D4 term), general comp value-prescription at fixed
`a`, non-straight cg prec values, guard discharge for
general straight pairs at clock reps, tmCost instantiation
beyond L<=1, native K=64 routes.
