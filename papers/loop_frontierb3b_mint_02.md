# Loop frontierb3b_mint_02: Tier B transform construction + MintHyp discharge attack

DECIDES: whether the Lemma 3.4 transform and the Stage 3
estimation fields can be discharged in-repo beyond mint_01's
statement-level shapes, on the updated extraction record
(loop_research_tcb_01 W2 tails: Thm 5.2, Lemma 5.3, Thm 5.4,
Thm 6.1 statement + proof-step fragments).
HOURS: three staged Lean builds via the serialized slot
(transform; Claim611Hyp discharge; bad_bound attack), this
record, per-stage commits.
PRIOR CASE: mint_01 banked (0b81497a Stage 1 definitions,
3ab880db Stage 3 statement shapes), papers/
loop_frontierb3b_01.md + hourly addendum fragments,
papers/loop_research_tcb_01.md (W2 text completion; Thm 6.1
proof body steps 1-2 derivation STILL-OPEN there).
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Theorems are either
unconditional about the in-repo constructions (transform,
enumeration identities) or conditional on the fields still
named below.

RESUME NOTE (user correction 2026-12-22): Tier B formalization
is back ON the critical path (automation frontier-link item
(f)); mint_01's stop under the interim Tier-A-suffices ruling
is superseded. Frontier-link label: (f) fast CAPP beyond ACC0
formalized in-repo.

HEAD at room start: checked via git log (sqbound_34-era main,
incl. v4.37 toolchain bump). Build note: FrontierB3bShadow
olean rebuilt beside its source and copied into
.lake/build/lib/lean/ for the v4.37 toolchain (stale copy gave
"incompatible header"); olean uncommitted. All builds:
powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner frontierb3b-mint -Command "lake env lean
FrontierB3bMint.lean" (Shadow prelude where needed).
EXIT=0 each stage, standard trio printed, 0 sorryAx.

## FRAGMENT BASIS (updated this loop)

From loop_research_tcb_01.md W2 (SEARCH-TEXT-OPENED):
- Thm 5.2: deterministic O(2^{n-n^{eps/30}}) algorithm; given
  m = O(n^{2.5-eps}) LTF gates and partition I of size
  n^{eps/10}, outputs multi-output polynomials P_{r,a} of
  degree n^{1-eps/6} and choices a(z,r) with, for good z:
  Pr_{s,r,x~Column} [1hotSUM(C(x)) = P_{r,a(z,r)}(C(x))] >=
  1 - 2^{-n^{eps/500}}.
- Lemma 5.3: O(2^{n-n^{eps/50}}) deterministic algorithm for
  POLY_F2[n^{1-eps/8}]∘THR circuits with poly(n) distinct
  bottom THR gates, per-column probabilities.
- Thm 5.4: XOR2∘SYM_{O(n^{2.5-eps})}∘THR CAPP_{o(1)} in
  O(2^{n-n^{eps/100}}).
- Thm 6.1: XOR2∘THR_{O(n^{2.5-2eps})}∘THR CAPP_{o(1)} in
  O(2^{n-n^{eps/100}}); proof step 1 transforms to C* "where
  crucially each POLYF2[O(1)] gate has only O(1) many
  different 1hotSUM" (truncated); step 2 reduces to a list
  C1*..CN* (derivation not returned); step 3 per-good-column
  estimates then averaging.
From loop_frontierb3b_01 + hourly addendum: SYM ⊆
POLY_F2[O(1)]∘1hotSUM (poly(n) wires per input); "Apply Item 2
of Lemma 3.4 to C's middle layer, we transform C into an ..."
(truncated); partition/good-column fragments; Claim 6.1.1
averaging shape. Thm 6.1 proof body steps 1-2 remain
STILL-OPEN per research_tcb_01 Domain B.

## STAGE A: TRANSFORM CONSTRUCTION (DISCHARGED, degree 2h)

Construction (committed cc0fbbdc): monomialOf (selecting
monomial per hidden assignment), indicatorPoly (exact
indicator polynomial over F₂ of an output predicate),
transform : XorThrThr2 n h → TransformedCircuit n (Fin h ⊕
Fin h) for ALL circuits (hidden layers of both sides as THR
layer; polys for left output, right output, conjunction;
SUM weights ![1,1,-2], threshold 1 = XOR).
DISCHARGED theorems: monomialOf_injective,
prod_monomialOf_oneHot (monomial = exact indicator on
one-hot inputs), eval_indicatorPoly_oneHot,
degreeBound_indicatorPoly, eval_transform (acceptance
preserved pointwise), acceptCount_transform (counts equal),
transform_degreeBound (degree ≤ |Fin h ⊕ Fin h| = 2h).
NOT discharged: O(1) degree and the per-gate "O(1) many
different 1hotSUM" clause → refined named statement
MissingLemma_Transform32_v2 (constant D bounding both degree
and distinct hidden indices per monomial; index-count reading
of the truncated tail is UNGROUNDED-MINTING-TARGET). The
paper's middle-layer/SYM applicability and internal 1hotSUM
definition are likewise not established; oneHotVec is the
minimal shape the construction needs. Thm 5.2's randomized
degree-n^{1-eps/6} agreement is a different tradeoff (exact
here at degree 2h vs randomized low degree there); no claim
connecting them beyond the shared 1hotSUM vocabulary.

## STAGE B: Claim611Hyp DISCHARGE (DISCHARGED)

In dependency order (committed 7d11444b):
- column_card_eq: |Column(I,z)| = 2^|I| (columnEquiv ≃
  (↥I → Bool)). DISCHARGED.
- spec_card_proved: |Spec I| = 2^{n-|I|} over ℝ. DISCHARGED.
- sum_columnAcceptCount_spec: fiberwise partition identity.
  DISCHARGED.
- spec_sum_identity_proved: averaging identity over all
  specs. DISCHARGED.
- claim611Hyp_proved: full Claim611Hyp instance (estCol =
  estimateColumn exact enumeration, colErr = 0,
  col_accurate by estimateColumn_exact). DISCHARGED at the
  accuracy level; the bundle carries no runtime field.
- capp12OfMintHyp_only: capp12OfMint at the discharged
  instance; only MintHyp remains named in the assembly.

## STAGE C: MintHyp FIELD ATTACK (bad_bound + exponent_saving)

Committed f187c5c5. Per-field status:
- part/partCardBound/boundB/errBad/runtime (data): choices.
- strongPart, errBad_tendsto, errBad_nonneg: provable for
  degenerate choices (part = ∅, errBad = 0).
- bad_bound: DISCHARGED only degenerately:
  goodColumn_empty + bad_bound_degenerate at I = ∅ (singleton
  columns, no bad specs; labelled degenerate, NOT the paper's
  n^{eps/10} partition). At every |I| ≥ 1 it is FALSE over all
  circuits: exists_not_goodColumn_of_mem (DISCHARGED) gives,
  for a ∈ I and any B, a circuit (B+1 copies of x_a) with no
  good column at bound B. Conclusion: faithful bad_bound
  requires the paper's size gate (Thm 4.5 partition for
  O(n^{2.5-eps})-size collections), absent from the minimal
  datatype — a genuine named residue, not a proof gap.
- exponent_saving: still NAMED (in MintHyp and passed through
  capp12OfMintHyp_only). Enumeration inside avgEstimate
  yields no saving. Exact missing construction:
  MissingLemma_PerColumnFastEstimate (named Prop statement):
  a per-column estimator accurate on good columns
  (Tendsto colErr → 0) with per-eps runtime bound in the
  exponent_saving shape. Fragment basis: Thm 5.2
  multi-output poly construction + randomized choice a(z,r),
  Lemma 5.3 evaluation, Claim 6.1.1 O(2^{n-n^{eps/100}})
  hypothesis. Constructing the randomized polynomial
  evaluation in Lean is the missing step; no part of it is
  claimed here beyond the statement.

## DOPPLER FIELDS

- N_before (mint_01 after): 2 (transform O(1) clause named;
  MintHyp fields named incl. Claim611Hyp bundle).
- N_after: 2, different terms: (a) O(1)-degree transform
  clause (MissingLemma_Transform32_v2) — the degree-2h exact
  transform is banked, term now isolated to the paper's O(1)
  improvement; (b) faithful bad_bound + exponent_saving —
  bad_bound shown false at |I|≥1 without size gate
  (impossibility DISCHARGED, residue exact), exponent_saving
  isolated to MissingLemma_PerColumnFastEstimate.
  Claim611Hyp term CLOSED (instance constructed).
- net shift: 2 to 2 (one bundle closed, impossibility
  reclassified one residue from unnamed to exact; honest 0
  in term count, nonzero in discharge).
- depth: search-text depth 1 (no new extraction this loop;
  research_tcb_01 W2 + frontierb3b_01 fragments).
- error_named: (a) Thm 6.1 proof body steps 1-2 derivation
  and "O(1) many different 1hotSUM" tail truncated —
  index-count reading is a labelled modelling choice;
  (b) Thm 5.2 randomized agreement and exponents
  (eps/30, eps/6, eps/500, eps/50, eps/100) not modelled,
  parameterized shapes only; (c) 1hotSUM internal definition
  UNGROUNDED-MINTING-TARGET (oneHotVec is ours); (d) real vs
  integer weights mismatch (research_tcb_01 W2 footnote vs
  repo datatype) untouched this loop. Quote-level only.

## COMMITS

- cc0fbbdc S2 transform construction (EXIT=0).
- 7d11444b S3 Claim611Hyp discharge (EXIT=0).
- f187c5c5 S3 bad_bound attack (EXIT=0).
- This record commit. No build logs; Shadow olean uncommitted.
