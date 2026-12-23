# Loop frontierb3b_mint_03: size gate + fast-estimate conditional composition

DECIDES: (1) whether `bad_bound` becomes provable once a paper
size gate is modelled, with the gate threshold computed
exactly against the good-column bound; (2) whether the
per-column fast estimate (Thm 5.2 shape) can be constructed
so that `exponent_saving` is discharged, conditionally on
named analytic fields at most.
HOURS: two staged Lean builds via the serialized slot, this
record, pathspec commits.
PRIOR CASE: mint_02 (4881c0bd): transform discharged at
degree ≤ 2h; Claim611Hyp fully discharged (exact
enumeration); `bad_bound` discharged only at `I = ∅` and
DISCHARGED-false at `|I| ≥ 1` over all circuits;
`exponent_saving` named via
`MissingLemma_PerColumnFastEstimate`.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Every runtime
statement below is conditional on the named fields listed
verbatim.

HEAD at room start: 4881c0bd (mint_02 tip), checked via git
log. Builds: wrapper
`powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner frontierb3b-mint -Command "lake env lean
FrontierB3bMint.lean"`; EXIT=0 per stage, standard trio,
0 sorryAx. (One transient `.git/index.lock` from a sister
process cleared itself; no lock removed by this room.)

## STAGE 1: SIZE GATE + EXACT bad_bound DICHOTOMY (DISCHARGED)

Fragments (SEARCH-TEXT-OPENED, loop_frontierb3b_01 /
loop_research_tcb_01 W2): Cor 6.2 "≤ O(n2.5−ε) gates"; Thm 5.2
"collection of m = O(n^{2.5-eps}) linear threshold gates";
Thm 6.1 head "⊕2 ◦THRO(n2.5−2ε) ◦THR".
Minimal measure (UNGROUNDED-MINTING-TARGET beyond gate count;
wires/weight bit-length unmodelled, research_tcb_01 G6):
`sizeOf C = 2h+2` on `XorThrThr2`, `TransformedCircuit.sizeOf
= |κ|+4`; `sizeOf_transform : (transform C).sizeOf = sizeOf C
+ 2` DISCHARGED.
Counterexample-family computation (task item 1): the mint_02
family "B+1 copies of x_a on one side" has `h = B+1`, size
`2B+4`; both-sides copies give non-constant count `2h` at
size `2h+2`. Exact dichotomy DISCHARGED
(`sizeGate_dichotomy`, `exists_not_goodColumn_gated`,
`goodColumn_of_two_h_le`, `badSpecs_eq_empty_of_two_h_le`):
with `hmax = (S-2)/2`, `2·hmax ≤ B` iff every size-≤S circuit
is good on every column at bound B; `B < 2·hmax` iff some
size-≤S circuit is bad on EVERY column (bad fraction 1,
`badSpecs_card_eq_full_of_not_good`). Gated restatement
DISCHARGED: `bad_bound_gated` (under `2·((S-2)/2) ≤ B`).
Consequence: at paper shapes (`S ~ n^{2.5}`, `B ~ n^{2-ε/2}`,
`S ≫ B`) the second horn applies — no `C`-independent
partition makes most columns good for all gated circuits.
The paper's Thm 4.5 partition is `C`-dependent; banked
`MintHyp.part : ∀ n, Finset (Fin n)` is `C`-independent, so
faithful `bad_bound` needs both the gate AND a
`C`-dependent partition shape (named residue, exact
statement: the dichotomy's second horn). Commit b9749b4b.

## STAGE 2: PER-COLUMN FAST ESTIMATE — CONSTRUCTED, RUNTIME CONDITIONAL

Procedure DISCHARGED as a Lean function (commit f65f6aa4):
`fastColumnEstimate` evaluates the transformed circuit's
multi-output POLY_F2 layer (over `oneHotVec` hidden bits)
on every assignment of the column and averages;
`fastColumnEstimate_eq` : it equals `columnAcceptProb`
exactly (via `eval_transform`). Op counts:
`polyOpCount`/`transformOpCount` defined;
`transformOpCount_le` DISCHARGED: naive cost
`≤ 3 · 2^{2h} · (2h+1)` — exponential in `h`, i.e. our exact
indicator polys do NOT give the paper's per-output bound.
Naive total over all specs from the discharged counts
(`spec_card_proved`: `2^{n-|I|}` specs; `column_card_eq`:
`2^{|I|}` per column) is `2^n · opCount`: no saving. The
saving in the paper comes from shared evaluation across
columns (Lemma 5.3 total bound), which is not formalized.
Disposition: CONSTRUCTED procedure + CONDITIONAL runtime;
no enumeration-optimality barrier proved (the named-field
route was taken per task option 2).
Named analytic fields (verbatim, `FastEstimateHyp`):
data `runtime`, `opBound`, `sizeBound`;
`opCount_bound`: ∀ C, `sizeOf C ≤ sizeBound n →
transformOpCount C ≤ opBound n` (paper shape: Thm 5.2's
`m+1` outputs of degree `n^{1-ε/6}`; our discharged bound is
the exponential one above, not this);
`lemma53_saving`: ∀ ε ∈ (0,1), ∃ δ c₀ M, `ε < δ < 1`,
`0 < c₀`, ∀ n, `runtime n ≤ M·2^{n-c₀·n^δ} + M` (Lemma 5.3
`O(2^{n-n^{ε/50}})` total + Claim 6.1.1 `ε/100`; shared
mechanism unformalized). Exponents parameterized, not
modelled exactly.
Composition DISCHARGED (conditional):
`exponent_saving_of_fast` (from `lemma53_saving`),
`mintHypOfFast` (MintHyp at degenerate `part = ∅`,
`errBad = 0`, `bad_bound` discharged there per mint_02),
`capp12_of_fast : CappThrThr12Hyp` from `FastEstimateHyp`
alone (accuracy via discharged `claim611Hyp_proved`).
`exponent_saving` status: DISCHARGED CONDITIONAL on
`FastEstimateHyp`'s two named analytic fields (listed
above); NOT discharged unconditionally, and the degenerate
partition in `mintHypOfFast` is labelled — faithful
`C`-dependent partition + size gate remains the dichotomy
residue from Stage 1.

## DOPPLER FIELDS

- N_before (mint_02 after): 2 (O(1)-degree transform clause;
  faithful bad_bound + exponent_saving).
- N_after: 2, reclassified: (a) O(1)-degree clause unchanged
  (MissingLemma_Transform32_v2); (b) bad_bound now EXACT:
  dichotomy theorem closes the question at fixed partitions
  (holds iff `2·((S-2)/2) ≤ B`; paper regime is on the false
  horn, residue = C-dependent partition shape), and
  exponent_saving now conditional on exactly two named
  analytic fields (`opCount_bound`, `lemma53_saving`) with
  the procedure constructed and exact.
- net shift: 2 to 2 (term count unchanged; both remaining
  terms now have exact named statements with the false/
  conditional horns proved where provable).
- depth: text depth 1 (no new extraction; records at HEAD).
- error_named: size measure beyond gate count
  UNGROUNDED-MINTING-TARGET; Lemma 5.3 shared-evaluation
  mechanism and Thm 5.2 randomized choice `a(z,r)` not
  formalized (inside `lemma53_saving`); exponents
  (ε/30, ε/50, ε/6, ε/500, ε/100) parameterized only;
  `mintHypOfFast` partition degenerate `∅` (labelled).

## COMMITS

- b9749b4b size gate + dichotomy (EXIT=0).
- f65f6aa4 fast estimate conditional composition (EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  files (`BothCollapseShadow`, `SettlementDialShadow`) and
  both mint_02 autostashes untouched by this room's commits.
