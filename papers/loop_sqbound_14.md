# WATSON loop sqbound_14 - squared clocks: zero-set bases for straight-line codes proved (eVal agreement, succ vacuity/shift), sq0 oracle kernel via symbolic prec rounds; sq1K64 table remains sole native chunk; persistence UNKNOWN

QUESTION: (Task 1, solvability stratum) Zero-set normal form for
straight-line cf via pathVal representation (sqbound_08):
Z(comp succ g) empty, Z(comp cf succ) = predecessor-shift of
Z(cf), Z(pair) = intersection; simultaneous-hit bound Phi_pair
by induction on coordDepth sum with block descent and succ
boundary corrections (sqbound_09 fiber/succ lemmas); test
against cf4 and depth-1 shapes. (Task 2, native finish)
sq1K64_table via structural qB64 bound + path enumeration;
sq0K16_oracle via symbolic prec rounds induction. Units
comparison vs gadget at k=M+2 per depth either way.

DOMAIN CENSUS (per object, never averaged):
- D1 eVal agreement (kernel, this loop): actors straight-line
  codes (straightB, sqbound_08); currency fuel-free empty value
  eVal cf z (leaves/pair/comp recursion; prec/rfind' clauses
  dummy 0, excluded by straightB) equals every successful
  fuelled empty evaluation output (`eVal_eq_of_eval`, induction
  on cf; comp case via inner value equality).
- D2 succ normal-form bases (kernel): `eVal_comp_succ_ne_zero`
  (comp succ g never vanishes, value form),
  `eVal_comp_succ_eq` (comp cf succ = cf at z+1, predecessor
  shift, by definition), `eval_comp_succ_ne_zero` (fuelled form
  for arbitrary g: successful comp succ g output nonzero).
  Succ transitions within blocks are sqbound_09 unpair_succ_*
  lemmas (interior increment, midpoint wrap (t,0), diagonal
  wrap (0,t+1)).
- D3 sq0 oracle kernel (this loop): actors prec query query
  under threshold oracle fun n => n<=1 at pair 0 t, and rfind'
  assembly at fuel 16; currency exact rounds by induction on t
  (`prec_query_query_thresh1`: value 1 for t<=1 else 0, queries
  2t+1, fuel-indexed guards; round>=2 query input
  pair 0 (pair t 0) exceeds threshold by pair arithmetic) and
  three-step rfind' assembly by hstep equations
  (`sq0K16_oracle_kernel`, tmCost = (16,9)). Replaces native
  chunk (2) of sqbound_13.
- D4 sq1K64 table structural attempt (measured failure, scratch
  only): actor qB64 exact-input bound recursion (prec factor
  snd(unpair x)+1 uncapped, comp via vBoundU 64 inputs, rfind'
  factor 8-snd+1) over codesUpTo 7 at x=7-size; currency kernel
  decide+kernel at maxRecDepth 10000 fails after 46s stuck at
  Nat.unpair (7-codeSize ...) reduction. Soundness of qB64 was
  not formalised (probe definition only; fuel-aware caps would
  be needed: prec rounds<=2 at fuel 64 via prec_iter_le, and
  mono_pairwise transport for comp-fed inputs fails for
  prec-headed components in general, cf. sqbound_13 analysis).
  sq1K64_table remains native chunk (1).
- D5 prior proved shapes (kernel, sqbound_04/06/07/08/10):
  depth-1 triangular/square hitting, cf4 fourth-power hitting,
  prec right query rounds + triangular composition, straight-
  line path representation, depth-0 zero-independence, fiber/
  succ geometry, psi/vBoundU bounds, gadget families.
- D6 sister cross-check (read sqbound_12/13 records):
  loop_collapse_10 EBexact stopIdx exact-step sums and
  loop_collapse_11 EBexact2 comp-at-actual-output bounds hit
  the same guard-aware wall (comp Bnd-cap / prec cg range
  sums); no shortcut replayed this loop beyond D1/D3 bases.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-13. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SquaredBoundShadow.lean` (this room's file at
  f1143431, edited this loop): evalB/costB tables, pathVal/
  coordDepth/straightB (sqbound_08), fiber/succ lemmas
  (sqbound_09), eval_zeroCond (sqbound_10).
- `papers/loop_collapse_10.md`, `loop_collapse_11.md` (read
  sqbound_12/13): EBexact stopIdx framework and comp/prec
  range-sum blockers - same hitting wall from exact-step side.
- Lean kernel behaviour measured this loop: Nat.unpair kernel
  reduction stuck in decide+kernel all-checks even at small
  literals inside large generated tables (D4, 46s), while
  Nat.pair literals and pair-representation rewrites
  kernel-compute (sqbound_12 witness); prec simp unfolding at
  literal rounds loops through Nat.rec forms (sqbound_11/13).
- Sources not opened this loop: sister files beyond records
  cited; never ABSENT.

VERDICT (per item, then per clock):
- Task 1 solvability: base normal-form lemmas PROVED (D1/D2,
  kernel): straight-line empty values are fuel-free eVal;
  comp-succ predicates never vanish; comp-with-succ on the
  right is exact predecessor-shift. General simultaneous-hit
  bound Phi_pair by coordDepth induction with block descent:
  NOT proved. The remaining step is unchanged in kind:
  simultaneous solvability of succ-containing coordinate
  equations within block ranges (succ transitions give case
  splits, not existence bounds; disjoint case degrades to
  fuel term in psi_bound). Proved instances remain depths
  0/1 and cf4 shape (D5).
- Task 2 native finish: sq0K16_oracle REMOVED from native
  (D3 kernel symbolic rounds + assembly). sq1K64_table NOT
  removed: qB64 structural decide measured stuck (D4, 46s at
  Nat.unpair) and its soundness needs fuel-aware caps plus
  mono_pairwise transport that fails for prec-headed
  components in general (sqbound_13 analysis); direct table
  decide stuck 352s (sqbound_12). Remaining native inventory:
  exactly one chunk, (1) sq1K64_table. Grep goal
  native_decide/Lean.ofReduceBool = 0 not achieved solely
  because of chunk (1) (plus header/doc mentions).
- Units/integration: no Phi below gadget proved; candidate
  Phi_pair reaches gadget scale at depth>=2 in clock units
  (sqbound_09/10 kernel arithmetic: gadget <= k^2 <=
  (sqrt k+2)^4-scale candidate), actual proved families
  (cf4L k^(11/8), witness 123 at k=63, towers replica
  k^(7/4)) remain below gadget. No proved crossing family,
  no proved separation.
- clockSq1 kappa=(s+x+1)^2: persistence UNKNOWN.
- clockSq0 kappa=(s+x)^2: persistence UNKNOWN (finite gap
  (16,9) now fully kernel: table sqbound_12 + oracle D3).
- DERIVED-ABOVE-B0: not earned either clock.
- Collapse implication: unchanged. Squared slot unresolved
  in the minimum-7 set. Native cleanup leaves exactly one
  table-sized native chunk (sq1K64_table) in this file; any
  future EmptyPhi-iter proof would also subsume it via the
  empty bound at k=8 (bound <= 21 at representations).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0.
#Axiom audit: standard trio for all kernel theorems including
sqbound_14 additions (eVal_eq_of_eval, eval_comp_succ_ne_zero,
prec_query_query_thresh1, sq0K16_oracle_kernel,
sq0K16_oracle); Lean.ofReduceBool only for chunk (1)
sq1K64_table (see #print axioms). Design/shadow only: no
filler existence claimed, no P=NP or P!=NP claim, no circuit
lower bound. Docs and ledger not updated this loop; sister
files untouched.

Closures searched: eVal agreement for all straight-line codes
(kernel induction D1); succ vacuity/shift normal forms
(kernel D2); symbolic prec-QQ rounds by induction on round
index (kernel D3, assembly by hstep equations); qB64
structural bound kernel decide (measured stuck D4); direct
table kernel decide (352s stuck, sqbound_12). Not searched:
pset implementation for sq1K64 table, general Phi_pair
induction, Lean table at K=81, empty families attaining
gadget values at large k beyond replica ranges cited.

## Salvage addendum (main session, post key-limit death)

The sqbound room died (session error) after assembling SqTestCls8
(vboundc2+qb_defs+cls_sound+q64_sound spliced before the query_bound
axiom prints) and fixing its cls errors. Main session fixed the last
scratch error (Bool.and_eq_true.mp unknown constant in clsSNDGE-prec
conjunction extraction, replaced by simpa obtain with left-associated
conjunction), verified SqTestCls8 EXIT=0, integrated it verbatim into
lean/SquaredBoundShadow.lean (1843 insertions, 0 deletions vs HEAD),
rebuilt EXIT=0, 0 sorryAx. One native_decide remains at
sq1K64_empty_ne (line 1183 post-integration), disclosed. Solvability
status unchanged from this record; persistence UNKNOWN both squared
clocks. Scratch files deleted after temp backup of SqMinQB2/3.
