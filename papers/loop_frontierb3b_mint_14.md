# Loop frontierb3b_mint_14: membership split, per-step cost, probabilistic correctness

DECIDES: (1) GateMarginOK membership of the paper
gated class — split discharge and exact verdict;
(2) runtime_rel per-step fiber-recompute bound —
cost model formalized, gap term exact;
(3) Thm 5.2 probabilistic correctness over explicit
restriction family — conditional form + tension.
HOURS: three staged Lean builds via the serialized slot
(S1+S2+S3 verified in one combined build; per-stage
commits are prefixes of it — disclosed), this record,
pathspec commits.
PRIOR CASE: mint_13 (0ad949d5): GateMarginOK class,
greedy potential, restriction degree general gates.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 0ad949d5 (mint_13 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: MEMBERSHIP SPLIT (DISCHARGED two-type form; membership NOT entailed)

Commit dc7ba16a.
- Checked in-file: the MintHypD gated class is
  `sizeOf C ≤ sizeBoundSeq ε n` only (`sizeOf = 2h+2`);
  no support predicate exists in any MintHypD/MintHypF2
  field, so `GateMarginOK` membership is NOT entailed
  by the paper gated class as formalized. Split class:
  `LargeSupport ε g` (margin `2k`) vs small gates.
- Large route DISCHARGED
  (`exists_partition_support_ge_hyper_large`): packaged
  hypergeometric union quantified over large gates
  only (small-gate Bad filters empty by predicate
  conjunction).
- Two-type bad bound DISCHARGED
  (`badSpecs_fraction_split`): fraction
  `≤ (k·W0/(B+1))·(#small + #large/√(m0+1))` —
  large gates via mint_08 fiber/√ bound (hsupp on 𝒥
  restricted to large gates), small gates via
  `C(m,⌊m/2⌋) ≤ 2^m` fiber bound with no √ saving,
  summed over 𝒥 from `exists_good_partition_fiber_supp`.
- Paper verdict (exact): small term dominates unless
  `#small ≪ S·(B+1)/(k·W0·√…)`-scale; at paper
  parameters `(S·k·W0)/(B+1) ~ n^{1/2+…} ≫ 1`, so the
  split bound closes bad_bound only under
  `GateMarginOK` membership for (almost) all gates.
  Membership remains the load-bearing named relation;
  the split form is the exact two-type discharge.

## STAGE 2: RUNTIME_REL PER-STEP COST (accounting DISCHARGED; shape gap exact)

Commit 4d905db6.
- Cost model formalized from definitions:
  `perEvalCost h n = (2h)·n` (gateBadSpecs/
  weightOutside enumerations: `2h` gates × `n`
  coordinates per spec), `badComplEvalCost =
  completions × perEvalCost`.
- `completionsCount_card_le` DISCHARGED (`≤ 2^n` via
  mint_11 counting `C(n-|P|,k-|P|)`).
- `greedyStepCost_le` DISCHARGED: one greedy step
  `≤ n·(2^n·perEvalCost)`.
- `greedyCrude_eq_mul_runtimeRel` DISCHARGED exact:
  crude total `= (k·2^k)·((2h)·n²·2^{n-k})` — the
  runtime_rel shape is exceeded by exactly `k·2^k`
  under full intermediate-completions enumeration
  (`C(n-r,k-r)` at step `r` vs final specs `2^{n-k}`).
  Matching runtime_rel needs incremental fiber
  updates across steps (unmodelled): per-step bound
  remains the named hypothesis inside
  `MintHypF2.runtime_rel`; crude form is discharged.

## STAGE 3: PROBABILISTIC CORRECTNESS (conditional DISCHARGED; field fails at paper params)

Commit c613abfd.
- Correctness condition DISCHARGED
  (`choiceFamily3_correct_of_live`): live set covers
  `oneHotSupport C x` ⇒ restricted family evaluates
  exactly (all outputs, all column choices `a`),
  general gates, mint_13 degree reused.
- Counting DISCHARGED conditional
  (`choiceFamily3_good_count`): good patterns
  `≥ 2^B - |supp|·2^{B-1}` given named fields
  `hcount` (per-code zero-bit count `≤ 2^{B-1}`) and
  `hcodes` (support codes `< B`), via union bound
  over support codes (explicit finite family
  `r ∈ range (2^B)`).
- Verdict: `hcount/hcodes` hold iff support codes
  `< B`; at paper parameters codes range over
  `[0,4h)`, `h ~ n^{2.5}`, `B ~ n^{ε/100}` — the field
  fails for typical `x` (exact fraction `2^{-#codes}`
  from mint_13). Paper's `a(z,r)`-selected constructed
  family probabilistic form remains the named residue;
  this stage isolates the exact restriction-count
  hypothesis under which a `1-|supp|/2`-type bound
  would follow.

## REMAINING NAMED FIELDS (verbatim)

- `GateMarginOK` membership of the paper gated class
  (size gate does not entail it; split bound closes
  only with `#small` negligible — Stage 1 verdict).
- `MintHypF2.runtime_rel` per-step bound at final-spec
  scale (incremental fiber updates unmodelled; crude
  gap factor `k·2^k` exact, Stage 2).
- Thm 5.2 probabilistic correctness for a constructed
  (non-restriction) family on general gates
  (`hcount` field fails at paper parameters, Stage 3).
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped).
- Squared-growth beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_13 after): 2 (membership + Thm5.2/
  runtime residues).
- N_after: 2, sharpened: (a) membership split fully
  formalized with exact count dependence — closure
  iff `#small` negligible, membership still named;
  (b) runtime_rel gap factor exact (`k·2^k`), crude
  bound discharged, incremental-update hypothesis
  isolated; (c) probabilistic correctness conditional
  theorem with named restriction-count field, shown
  to fail at paper parameters for restrictions.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (no new extraction).
- error_named: split bound's small term uses
  `C(m,⌊m/2⌋)≤2^m` (no √ saving) — exact; cost model
  counts enumerations definitionally (gate eval = n
  coordinate ops is the model, not a machine model);
  `hcount` is a hypothesis field, not proved (false
  at paper parameters as computed).

## COMMITS

- dc7ba16a membership split (EXIT=0).
- 4d905db6 per-step fiber-recompute cost (EXIT=0).
- c613abfd probabilistic correctness (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched (sister commit d603e200 landed during
  this loop, included by fast-forward).
