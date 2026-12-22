# Loop frontierb3b_mint_01: Tier B (THR-THR) CAPP algorithm mint, staged

DECIDES: whether the extracted Chen-Tal-Wang proof structure
(Thm 6.1 fragments in loop_frontierb3b_01: Lemma 3.4 transform to
SUM∘POLY_F2[O(1)]∘1hotSUM∘THR, partition I of size n^{eps/10},
good columns with error 1/n^{eps/3}) can be minted in Lean as
definitions (stage 1), a proved acceptance-preserving transform
construction (stage 2), and a conditional per-good-column
estimation theorem (stage 3), with every paper-shaped field
labelled DISCHARGED (proof in file) vs NAMED-HYPOTHESIS.
HOURS: three staged Lean builds via the serialized build slot,
one record file, per-stage commits.
PRIOR CASE: lean/FrontierB3bShadow.lean (CappThrThr12Hyp fields,
ThrThr2/XorThrThr2 defs, read-only here), papers/
loop_frontierb3b_01.md (provenance: Thm1.1/1.2/Lemma3.8 complete
SEARCH-TEXT-OPENED; Thm6.1 proof fragments; Thm5.2/5.4 NOT
extracted).
ANALOGUE: n/a (minting from extracted fragments only).
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional CAPP algorithm claim. Every theorem
beyond the definitions and the acceptance-preservation
construction is conditional on named hypothesis fields.

SCOPE RULING (user, 2026-12-22, recorded in REMAINING_TASKS.md):
Tier A (ACC0-THR clone replay) suffices for the P VS NP
done-when; Tier B rides as the named CappThrThr12Hyp —
in-repo formalization of the THR-THR CAPP algorithm is NOT
required on the critical path. Consequence for this room:
Stages 2-3 (transform construction, estimation) are
STRENGTHENING work, not gating. Priority: Stage 1 faithful
definitions green + Stage 3 statement-level shapes (Claim
6.1.1 averaging form as a named-field theorem) to make
CappThrThr12Hyp faithful; no loops spent proving the full
transform/estimation unconditionally. Remaining stages below
are labelled OPTIONAL-STRENGTHENING accordingly.

PRIORITY REARRANGEMENT (user, 2026-12-22): P VS NP VERDICT ASAP
is the sole critical path; Tier B strengthening fills in AFTER
the verdict. This room finishes Stage 1 (faithful definitions)
+ statement-level Stage 3 shapes (MintHyp/Claim611Hyp fields +
averaging estimator definition + conditional compositions),
then STOPS. The unconditional Stage 2 transform proof is NOT
attempted in this loop; the transform gap is recorded only as
the named Prop statement `MissingLemma_Transform32`
(OPTIONAL-STRENGTHENING, post-verdict). Build-slot priority
goes to P-critical rooms; no tight retry loops.

HEAD at room start: d88019dc (lean sqbound_32 S3). Concurrent
research room loop_research_tcb_01: NOT present at HEAD at room
start (git log check); re-checked at finish (see below).
Build rule: powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner frontierb3b-mint; EXIT=0, axioms printed, 0 sorryAx
per stage (reported per stage below).

## FRAGMENT BASIS (SEARCH-TEXT-OPENED quotes, loop_frontierb3b_01)

Only text actually in that record is used:
- Transform: "For any ε > 0, SYM ⊆ POLYF2 [O(1)] ◦ 1hotSUM,
  where the SYM gate on the left hand side may have poly(n)
  many wires to each input" (part label "Lemma 3.4 transform to
  SUM∘POLY_F2[O(1)]∘1hotSUM∘THR" is main-session record, not
  search text; see error_named in frontierb3b_01).
- Partition/good columns: "Below we present a deterministic
  algorithm for finding a partition where most columns are
  good." and "and a partition I ∈ ( [n] nε/10 ). For any
  z ∈ {0, 1}[n]\I, we say Column(I) z is C-good, if at most
  n2−ε/2 gates in C are non-constant on Column" (truncated).
- Give up on bad columns: "but only for the good z's. Our
  algorithm would just "give up" on the bad z's. As a CAPP
  algorithm for the circuit C over {0, 1}n, this would incur an
  additive error of 1/nε/3, which is acceptable."
- Thm 1.2 runtime shape (complete, SEARCH-TEXT-OPENED):
  "deterministic algorithm for solving CAPP for ⊕2 ◦
  THRO(n2.5−ε) ◦ THR with error o(1) ... O(2n−nΩ(ε)) time";
  exponent_saving field shape already in CappThrThr12Hyp.
- Thm 5.2 / Thm 5.4 full statements: NOT extracted (frontierb3b_01
  provenance table). Any per-good-column fast-estimation content
  beyond the fragments above is UNGROUNDED-MINTING-TARGET.

Addendum fragments (main-session websearch, 2026-12-22 hourly;
SEARCH-TEXT-OPENED, ECCC TR26-039 download body; tails truncated
at fragment edges, not reconstructed):
- Part 1 sharpened: "Apply Item 2 of Lemma 3.4 to C's middle
  layer, we transform C into an ..." (truncated). Stage 2 uses
  this only for: the transform is applied at the middle layer;
  the output shape after "into an" is NOT in the fragment.
- Part 2 sharpened: collection C of n^eps copies of all THR
  gates at bottom layer of C*, |C| <= O(n^{2.5-eps});
  "Using Theorem 4.5, in 2^{n/2+o(n)} time, we can find a
  partition I in ([n] choose n^{eps/10}) such that at least ..."
  (truncated; what "at least" counts is NOT in the fragment).
- Claim 6.1.1 (statement extracted in the hourly return):
  assume a deterministic O(2^{n-n^{eps/100}})-time algorithm
  per k in [N] estimating Pr_{x~Column^(I)_z}[C*_k(x)=1]
  within 1/n^{omega(1)} for each z in A; then a deterministic
  O(2^{n-n^{eps/200}})-time algorithm solves CAPP_{o(1)} on
  C*. Proof start: output p~ := (1/2^{n-|I|}) * sum_{z in A}
  ... (summand truncated at fragment edge).
Stage mapping: part 2 → Stage 1 partition-finding is a NAMED
field (Thm 4.5 runtime 2^{n/2+o(n)} and the "at least" tail are
not modelled; the collection size O(n^{2.5-eps}) is the
unmodelled size gate, sister convention). Claim 6.1.1 →
Stage 3 averaging-estimator theorem shape: per-column
estimates averaged over good specs A with denominator
2^{n-|I|}; its per-column accuracy/runtime hypotheses and
the bad-spec bound are NAMED fields; the summand identity
over all specs is proved in-file for our definitions or
named with exact statement.

## STAGE 1 DEFINITIONS (DISCHARGED as definitions)

File: lean/FrontierB3bMint.lean (imports FrontierB3bShadow by
name; that file is not a lakefile lib, so its olean is built
beside its source and copied into .lake/build/lib/lean/, which
is on the search path; the olean is NOT committed).
Build: EXIT=0 via build-slot wrapper, standard trio
(propext/Classical.choice/Quot.sound), 0 sorryAx. Commit
0b81497a.
Definitions (all DISCHARGED as definitions, minimality
choices recorded in-file):
- ColumnPartition (I : Finset (Fin n)), Column n I z
  (assignments agreeing with z outside I).
- GateNonConstOnColumn, nonConstHiddenCount, GoodThrThr2,
  nonConstCount, GoodColumn — good-column predicate
  parameterized by a Nat bound B. Fragment justification:
  "at most n2−ε/2 gates in C are non-constant on Column"
  (truncated). DEFINITION vs NAMED split: the predicate shape
  and the counted gates (hidden gates of both XOR sides) are
  our modelling definition; the exponent value n^{2-ε/2} and
  the exact gate range (tail truncated) are NOT modelled —
  B is a parameter fed by Stage 3 named fields.
- oneHotBit / oneHotVec: the 1hotSUM encoding shape (each THR
  output bit → (¬b, b) over F₂). Only the gate name and its
  position in SUM∘POLY_F2[O(1)]∘1hotSUM∘THR are
  fragment-grounded; the paper's internal 1hotSUM definition
  is UNGROUNDED-MINTING-TARGET.
- PolyF2Gate (monomial-list shape + eval + DegreeBound) and
  TransformedCircuit (THR → 1hotSUM → 3 POLY_F2 gates → one
  integer SUM output gate): the minimal Stage 2 target type.
DISCHARGED theorems: column_congr (column depends only on
spec values outside I), column_card_le (|Column| ≤ 2^|I|),
goodColumn_congr. Axioms printed in file, standard trio.

## STAGE 2 TRANSFORM (OPTIONAL-STRENGTHENING — NOT ATTEMPTED)

Per the priority rearrangement (P VS NP verdict is the sole
critical path; Tier B strengthening after verdict), the
unconditional transform construction was NOT attempted in
this loop. Banked instead, at statement level:
- MissingLemma_Transform32 (Prop definition, not proved, no
  instance claimed): ∃ D, ∀ symmetric XorThrThr2 C (constant-
  weight output gates; modelling choice for the fragment's
  SYM class, UNGROUNDED beyond the fragment wording), ∃
  TransformedCircuit with eval equal everywhere and every
  POLY_F2 gate DegreeBound D.
- Fragment gaps blocking a proof at this grade: the
  "transform C into an ..." output tail (hourly addendum,
  truncated), the internal 1hotSUM definition, and the
  poly(n)-wires-per-input SYM gate model are not in the
  opened text. A construction at degree ≪ O(1) for general
  weighted output gates is not claimed either.
Exact missing statement: MissingLemma_Transform32 above.

## STAGE 3 ESTIMATION (statement-level shapes, conditional)

Definitions (DISCHARGED as definitions): Spec I =
({i // i∉I} → Bool), extendSpec, GoodSpec, badSpecs,
columnAcceptCount (computable enumeration procedure),
columnAcceptProb, estimateColumn, avgEstimate (Claim 6.1.1
shape: average over good specs with denominator 2^{n-|I|};
fragment summand truncated, ours uses the named per-spec
estimates).
DISCHARGED theorems: column_nonempty,
columnAcceptProb_nonneg, columnAcceptProb_le_one,
estimateColumn_exact (enumeration is exact vs column prob;
no runtime saving claimed or proved).
NAMED-HYPOTHESIS bundles (no field inhabited):
- MintHyp: part/partCardBound/strongPart (Thm 4.5 partition,
  runtime 2^{n/2+o(n)} and "at least ..." tail not modelled),
  boundB, errBad + errBad_tendsto + errBad_nonneg,
  bad_bound (|bad|·2^{|I|}/2^n ≤ errBad n; fragment error
  1/n^{ε/3} not exponent-modelled), runtime +
  exponent_saving (Thm 1.2 shape; NAMED because the averaging
  construction enumerates specs/columns and yields no
  2^{n-n^{Ω(ε)}} saving — converting it to proved would
  require the paper's per-column fast estimation, whose
  tails (Thm 5.2/5.4) were not in this loop's fragment basis).
- Claim611Hyp: estCol/colErr/colErr_tendsto/colErr_nonneg/
  col_accurate (per-column accuracy on good specs only;
  fragment's 1/n^{ω(1)} and ε/100 exponent not modelled),
  spec_sum_identity (exact statement; NAMED this loop per
  ruling — dischargeable combinatorial identity about our
  definitions, OPTIONAL-STRENGTHENING), spec_card (exact
  statement, NAMED).
DISCHARGED conditional compositions: claim611_conditional
(averaging error ≤ colErr + errBad from the named fields
only) and capp12OfMint (a CappThrThr12Hyp instance assembled
from the two named bundles; exponent_saving passed through
unchanged, still NAMED). Build EXIT=0, standard trio,
0 sorryAx. Commit 3ab880db.

## CONCURRENT RESEARCH ROOM (finish check)

git log at finish: loop_research_tcb_01 landed (bec4f87a +
98c9f02a): Tier B text tails Def 3.6 / Thm 5.2 / 5.4 /
Lemma 5.3 / Thm 6.1 statement CLOSED-BY-RESEARCH
(SEARCH-TEXT-OPENED ECCC TR26-039), Thm 6.1 proof body
STILL-OPEN. This mint built only on loop_frontierb3b_01
fragments + the hourly addendum above; the research room's
new tails were NOT incorporated into any definition or field
(regrounding the named fields against Thm 5.2/5.4 is
post-verdict OPTIONAL-STRENGTHENING).

## DOPPLER FIELDS

- N_before: 3 (definitions unspecified; transform missing
  clause unnamed; estimation shape unbound vs CappThrThr12Hyp).
- N_after: 2 (definitions banked green; estimation bound as
  conditional compositions over named bundles). Remaining
  terms: (a) MissingLemma_Transform32 discharge
  (OPTIONAL-STRENGTHENING, post-verdict), (b) named-field
  discharge incl. spec_sum_identity/spec_card proofs and
  regrounding vs research-room Thm 5.2/5.4 tails
  (OPTIONAL-STRENGTHENING, post-verdict). On the critical
  path this room contributes 0 open terms: Tier B rides as
  the named CappThrThr12Hyp per the scope ruling.
- net shift: 3 to 2 (minus 1).
- depth: search-text depth 1 (no new extraction this room;
  fragments from frontierb3b_01 + hourly addendum only).
- error_named: (a) superscript-flattened exponents in all
  fragments; (b) truncated tails: good-column gate range,
  "transform C into an ...", Thm 4.5 "at least ...", Claim
  6.1.1 summand; (c) Lemma 3.4 label is main-session record
  for part 1; (d) the SYM subclass modelling (constant-weight
  outputs) and the 1hotSUM internal definition are
  UNGROUNDED-MINTING-TARGET choices, labelled in-file.
  Quote-level only; nothing upgraded past its return.

## COMMITS

- 0b81497a lean/FrontierB3bMint S1 definitions (EXIT=0).
- 3ab880db lean/FrontierB3bMint S3 statement-level shapes
  (EXIT=0, standard trio, 0 sorryAx).
- This record commit (papers/loop_frontierb3b_mint_01.md).
No build logs committed; FrontierB3bShadow.olean untracked
and uncommitted. STOP per priority rearrangement: Stages 2+
resume post-verdict only on main-session signal.
