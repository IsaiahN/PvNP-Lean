# Loop settlement_dial_01: TC0 dial-turn skeleton + estimator manufacture round (new stratum)

Scope label: original critical-path frontier link, TC0 tier.
CONDITIONAL skeleton + candidate manufacture only. No P=NP claim,
no P!=NP claim, no circuit lower bound claim, no algorithm
existence claim anywhere below. `SepTC0` is labelled
milestone-not-settlement per the original done-when.

HEAD check (start of room, `git log` in PvNP-Lean): `5a4a42ab
papers methods_canon: pinned dial/zoom/doppler/generate methods +
assessment questions`. Bump/t4bind/v4 banked upstream of this
room (t4bind post-bump binding `TransferT4BindShadow` §9 at bump
25de0394; v4 final instance `bridge_equiv_prog_instance_v4` at
7ae61d9b per loop_settlement_census_01:9, statement at
`BridgeEquivShadow:4892`, see §Part 1).
Census room `loop_settlement_census_01`: checked at start — not
landed. It landed during this loop (765cf5dd, paper present at
finish recheck); landed state cited here per brief:
`loop_settlement_census_01` §1.3 records "NEXP notin TC0: does
not settle... Verdict: milestone-grade separation at most",
which is the landed basis for the milestone-not-settlement label
on `SepTC0` below; its §1 Route A/B shapes and its
`lean/SettlementShadow.lean` skeleton are the census room's own
files and are not edited or reused here.

DECIDES: instantiate the t4bind/v4 skeleton at TC0 predicates
conditional on a named estimator bundle (Part 1, mechanical), then
manufacture two new-stratum estimator candidates — Hamming-star
partition (A) and algebraic/sign-rank (B) — against the five
ground checks, minimum two dial/zoom rounds on the top candidate.
HOURS: census re-read of the three sisters + gen_01/02/03 kill
terms, one websearch/fetch round on the Nag star sources, two
candidate-internal numeric passes (script in room temp, values
quoted below recomputed this room), one kernel build; held apart
from results.
PRIOR CASE: loop_tc0_gen_01 (potentials dichotomy, A-R1/A-R2,
B-R1/B-R2), loop_tc0_gen_02 (middle-wire bias constants: product
law bias -> 0.479 at m = 101, recomputed below), loop_tc0_gen_03
(counting stratum bound extended; C5'' product-degree kill
D_1 = n^(alpha/d), affine L2 error >= 0.54 at Maj_11). All three
strata are treated as exhausted; Part 2 manufactures outside them.
ANALOGUE: BridgeEquivShadow v3/v4 five-conjunct form (its exact
genericity checked in Part 1 before reuse).
LIMIT: forall d, forall c, uniform saving. Fixed-(d,c) conditional
shapes are recorded as such, never as quantifier passes.

## PART 1 — DIAL-TURN SKELETON (`lean/SettlementDialShadow.lean`, NEW)

### v3 predicate-genericity check (checked first, as briefed)

`bridge_equiv_prog_instance_v3` (BridgeEquivShadow:4500-4515):

- Generic in the language type and both membership predicates:
  `LangT`, `memNQuasiPT`, `memACC0ThrT` are parameters. The Sep
  conjunct (line 4512) therefore instantiates at any predicates.
- Tier-A-specific in its premise types: `htierA : TierAPinHypV3`
  (4479-4482) carries `decider : AccThrDeciderHyp` (decision/SAT
  form, 110-116), and `htransfer : AccThrSepTransferHyp` consumes
  that decider type (124-128). A TC0 CAPP estimator bundle is not
  an `AccThrDeciderHyp`; v3 cannot be applied at TC0 predicates by
  substitution.
- Conjuncts 1, 2, 3, 5 are predicate-independent concrete verdicts
  with no remaining hypotheses (`size_verdict_v3`,
  `steps_verdict_v3`, `consumed_verdict_v3` at 4527-4544; the TM
  conjunct is the B3 checker conclusion). BridgeEquivShadow is not
  an importable module (shadow replay discipline,
  TransferT4BindShadow:19-22), so in the TC0 analog these four are
  carried as named abstract Props and discharged at import by
  those verdicts; they are not re-proved or disguised here.

Conclusion: TC0 version stated as new conditional theorems via a
`transfer_iff_hierarchyStep` analog proved for the estimator
premise (below), exactly the branch the brief names.

### Census diff vs the v4 skeleton

Invariant transports (replayed, kernel-proved at TC0 predicates):
G1 cast surjectivity at `id`; G2 predicate pair
(`predPairIff_of_id_Tc0`, `predPairIdHyp_rfl_Tc0`); G3 inputLen
(pointwise transport + definitional sigma form); G7 has no TC0
counterpart (no modulus `m ≥ 2` in the estimator form — fell off,
see below); no-global-coding witness (S2) re-proved
(`no_global_coding_gap_Tc0`); transfer↔hierarchy-step exactness.

Fell off (ACC0THR-specifics, not carried): the clone endpoint
(`not_forall_NQuasiP_mem_ACC0Thr`, ThrSAT decider, guarded
`evalSat`/`cloneGuard9` forms, G4/G5 eval-guard alignment, G7
modulus weakening). There is no opened TC0 clone endpoint to
replay (loop_research_tcb_01 W3: clone TC0 CAPP hypotheses are
definitions + conditional transfers, uninhabited at depth ≥ 1);
the TC0 skeleton therefore has no direct-route endpoint and its
only route is the estimator route. The `TierAPinHypV3.decider`
field is replaced by the estimator bundle.

Attached TC0 obligations (new): the `∀ d c` + size-guard
sharpening of the estimator fields; the uniform-`α`/uniform-`errU`
fields of the algebraic target; the star mixed-vars budget field.

### Theorem names (all in `SettlementDialShadow`, kernel-checked)

Estimator bundle and projections: `SepTC0Hyp` (fields `estimate`,
`err`, `runtime`, `fast : ∀ d c, Tc0RuntimeShape (runtime d c)`,
`err_tendsto_zero`, `accurate` guarded by
`size d C ≤ (inputLen d C)^c` — field-for-field the replayed
`Tc0EstimatorHyp` components of FrontierTC0Shadow:53-60 under
`∀ d c` + guard; `Tc0RuntimeShape` and `Tc0EstimatorHyp` replayed
verbatim in §1), `sepTC0Hyp_accurate_conditional`,
`sepTC0Hyp_runtime_conditional`, `sepTC0Hyp_err_conditional`.

Transfer analogs: `Tc0SepTransferHyp`, `HierarchyStepTC0Hyp`,
`transfer_of_hierarchyStep_Tc0`, `hierarchyStep_of_transfer_Tc0`,
`transfer_iff_hierarchyStep_Tc0`, `sepTC0_of_estimator`,
`not_estimator_of_not_sepTC0`.

Final instance (v3/v4 forms): `LockstepBumpHyp` (replayed),
`Tc0PinHypV3` (bump + estimator), `bump_of_tc0Pin`,
`estimator_of_tc0Pin`, `tc0_prog_instance_final` (five conjuncts:
SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧ SepTC0 ∧ TmPoly, fourth
conjunct at TC0 predicates), `PostBumpFieldsTC0`,
`tBindTC0_postBump`, `tc0_final_of_postBump`.

Transports: `SepTC0`, `CloneSepTC0`, `PredPairIdHypTC0`,
`predPairIff_of_id_Tc0`, `sepTC0_of_cast_of_predPairId_Tc0`,
`surjective_id_Tc0`, `predPairIdHyp_rfl_Tc0`,
`cloneSepTC0_iff_sepTC0`, `sepTC0Hyp_transport_inputLen`,
`sepTC0Hyp_sigma_fst_equiv` (data-returning projections are
`def`s, since the bundles are `Type`s not propositions).

Remaining named fields, verbatim (= Part 2 manufacture targets,
§6 of the Lean file): `MissingLemma_StarMixedBoundHyp`
(mixed-vars ≤ `(inputLen)^k` under the size cap),
`MissingLemma_StarEstimatorHyp` (accuracy exactly under that
budget), `MissingLemma_SignRankApproxHypV2` (single `α ∈ (0,1)`
and single `errU → 0` chosen before `∀ d c`, degree ≤
`(inputLen)^α`, uniform accuracy), plus the carried
`Tc0SepTransferHyp.transfer` diagonalization field. No instance
of any is claimed.

## PART 2 — MANUFACTURE (two new strata)

Ground checks (as prior rounds): 1 quantifier `∀ d, c` uniform;
2 error `o(1)` composition / progress; 3 opened-gate support only;
4 runtime recurrence; 5 kernel shape (Part 1 §6 fields).

### WORLD (opened this room, provenance exact)

Websearch this room returned the Nag star sources; two pages were
fetched in full this room (provenance: FETCHED):

- devnag.com research page (fetched): "Its main technique
  partitions the input cube into products of Hamming-code stars.
  A threshold gate is then charged only for genuinely mixed
  dependence on the two halves of each cell. One-sided behavior,
  however complicated, is absorbed exactly." (Wire–Correlation
  Tradeoffs at Exponent 7/2 paper entry; depth-two THR∘THR /
  SYM∘THR.) And on the near-quartic paper: "The algorithm works
  on products of Hamming-code stars, on which a circuit's score
  splits into a left part, a right part, and a mixed part to which
  only about W/n3/2 of the bottom gates contribute on average"
  (flattened exponent glyph as returned); scope there: SYM∘THR,
  algorithm for the exclusive-or of two circuits, wire cap
  `n4/polylog n`, "2n/nΩ(log log n) time" (flattened as returned).
- Zenodo record 23899748 (fetched): "a partition of the cube into
  products of Hamming-code stars bounds the expected number of
  gates with a nonzero mixed residual by Õ(W/n3/2)" (flattened as
  returned); "We give a certified counting algorithm for pairs of
  such circuits that runs in time 2ⁿ/n^{Ω(log log n)} below the
  wire cap" (superscripts as returned).

Scope of the opened support, stated exactly: depth-two,
symmetric-or-`THR` top compositions, XOR-of-two counting,
wire-measure caps, near-`n^4`/`n^{7/2}` wire exponents. No
depth≥3, no general TC0, no `∀ d c` estimator claim appears in
the opened text. Everything below that transplants the star
idea to depth ≥ 3 is candidate-internal and labelled so.

### CANDIDATE A (top candidate): Hamming-star partition estimator

Candidate-internal definition. Partition the input coordinates
into blocks of size `b`; a cell is a product over blocks of
radius-1 Hamming stars (block center plus its `b` one-flip
neighbours, size `b+1`). On a cell, a gate's score splits into a
left part, a right part, and a mixed residual (nonzero iff the
gate genuinely depends on both halves inside the cell). The
estimator absorbs one-sided parts exactly (convolution of the
two one-sided score distributions) and charges only mixed
dependence: either enumerate the mixed variables, or drop the
mixed residual and evaluate by the halves' marginals. Applied
level by level over `d` levels; `mixedVars` in the Lean field is
the input-variable count of the mixed part at the level being
estimated.

Test families (candidate-internal, reused from prior rounds where
named): F1 = F_repMaj^d: level 1 is `n^c` copies of `Maj_n` over
all inputs, upper levels `Maj` over the previous level; true
acceptance is `Pr[Maj_n = 1] = 1/2` at every `(d, c)` (replication
is idempotent under majority). F2 = F_nested (gen_02) padded by
copy layers to any `d ≥ 3`: nested thresholds on exponential
weights, top `Maj`, true acceptance `1/2`, product-law bias
recomputed this room: `Pr[Maj_101 of indep Bern(0.6)] = 0.979103`,
bias `+0.479103` (matches gen_02's 0.479).

A-R1 (dial: block size `b`, enumerate-mixed branch). Exact
per-cell evaluation summed over the partition is `2^n` by
coverage (cells partition the cube): at `n = 100`, cell log2 sizes
are 34.59 (`b = 10`), 18.80 (`b = 25`), 11.34 (`b = 50`)
(recomputed this room), so `#cells × cellsize = 2^n` at every
dial setting — the dial moves the per-cell cost, never the total.
Savings can only come from the mixed charge: enumerate only the
`mixedVars` variables. On F1 every level-1 gate is `Maj_n`, which
depends on both halves of every nontrivial cell split (one flip
in either half is pivotal at the threshold), so mixed fraction
`= 1` and `mixedVars = n` at every `(d, c)`: enumeration cost
`2^n`, saving exponent `n − mixedVars = 0` (verified at
`n = 21, 51, 101` this room). Exact failing term (enumerate
branch): `2^{mixedVars} = 2^n` on F1, for all `b`.
Check 4 FAIL by that term; check 1 FAIL (same family at every
`(d, c)`).

A-R2 (zoom: recursive mixed charge + drop-mixed branch). Two
zoom findings. (i) Recursion does not shrink the charge: a
level-2 gate reading a mixed level-1 gate is mixed in the inputs
even when its weights are one-sided in the level-1 wires, so
`mixedVars` at level `ℓ+1` (measured on inputs) is at least the
level-1 charge whenever the top gate is pivotal on a mixed wire.
On F1, `mixedVars = n` at every level `ℓ ≤ d`; the enumerate
branch pays `2^n` at level 1 already, before composition.
(ii) Drop-mixed branch: replacing mixed gates by their halves'
independent marginals is the gen_02 product law; on F2 its bias
is the exact term `+0.479103` at `m = 101` above (→ `0.5` as
`m → ∞`, gen_02 B-R2), unchanged by star cells, because the
bias lives in the correlation the drop discards, and embedded at
any `d ≥ 3` by copy layers (gen_02 padding, acceptance and bias
unchanged). Composition over levels only amplifies: with
per-level amplification `A(Maj_m) = m·C(m−1,(m−1)/2)/2^{m−1}`
(gen_03 form; recomputed this room: `A(11) = 2.707031`,
`A(101) = 8.038513`), the dropped-mixed error at depth `d` is
bounded below on F2 by the level-1 term and the recurrence
`E_ℓ ≤ A_ℓ·E_{ℓ−1} + η_ℓ` with `η_1 = 0.479103` does not tend to
0 in `n` at fixed `m = 101` scaling — check 2 FAIL by η_1.
Tomography transplant (the opened depth-2 mechanism): Nag's
algorithm recovers exact score distributions for XOR-of-two
depth-2 circuits under a wire cap, where mixed residuals are
integers in windows of side `n^{3/2}`/polylog. At depth ≥ 3 the
level-2 mixed residual is a Boolean function of the level-1
mixed pattern (range `2^{mixedVars}` patterns, `= 2^n` on F1),
not an integer in such a window; no opened source states a
tomography step for it. That is exactly
`MissingLemma_StarEstimatorHyp.accurate_guarded` under
`MissingLemma_StarMixedBoundHyp.bound`, refused above:
on F1 `mixedVars = n ≰ n^k` for any fixed `k` with enumeration
savings, and the drop branch fails η_1. Checks A: 1 FAIL (F1/F2
at every `(d, c)`); 2 FAIL drop branch (η_1 = 0.479103 exact),
PASS-trivial enumerate branch (error 0 where it terminates);
3 FAIL (opened support is depth-2 SYM/XOR/wire-cap only, quoted
above; depth≥3 star estimator UNGROUNDED);
4 FAIL enumerate branch (`2^n` exact term), drop branch runtime
is the star-cell convolution cost but its error term refuses
check 2; 5 shape PASS (`MissingLemma_StarMixedBoundHyp`,
`MissingLemma_StarEstimatorHyp` bound in Part 1 §6, no instance).

### CANDIDATE B: algebraic / sign-rank estimator (answering C5'')

The round-4 kill to answer, stated exactly (gen_03 C5''-R1):
composed degree `D_tot = ∏_ℓ D_ℓ ≤ n^α` forces
`D_1 ≤ n^(α/d)`, which at unbounded `d` (check 1) collapses to
bounded degree, where the per-gate benchmark error is bounded
below (`W_{>1}(Maj_11) = 0.333817`, L2 error ≥ 0.54 before
amplification); recurrence solved `E_d ≤ Σ_ℓ η_ℓ ∏_{k>ℓ} A_k`.

B-R1 (dial: one whole-circuit polynomial, no per-level
composition). Replace the composed family by a single real
polynomial `P_C` of degree ≤ `n^α` approximating acceptance (or
sign-approximating `C`), coefficients from input moments:
cost `n^{O(D)} = 2^{O(n^α log n)}` inside `Tc0RuntimeShape`
(check 4 PASS conditional on the lemma). Uniformity is now
carried by one `α` chosen before `∀ d c` — the
`MissingLemma_SignRankApproxHypV2` fields. Benchmark on
iterated `Maj` (gen_03 exact level weights, opened local text):
smallest `D` with `W_{>D} < 0.01` is 15, 23, 31, 41 at
`n = 25, 49, 81, 121` — degree growing faster than `n^{1/4}` on
this two-level family (at `n = 121, D = 3`: `W_{>D} = 0.4375`,
correlation ≤ 0.75 by the candidate-internal projection bound).
No opened source gives degree ≤ `n^α` with `α < 1` independent
of `d` for arbitrary weighted depth-`d` THR circuits (Razborov's
approximation is for `Maj` gates; gen_03 recorded Claim 4 over
`F_2` as silence on `ℝ`). Check 1: UNGROUNDED (the uniform-`α`
statement is the lemma, not a dial setting); check 2
UNGROUNDED (`η` at the required amplified rate is
`accurate_uniform`); check 3 FAIL; check 5 PASS as statement.

B-R2 (zoom: per-level sign-rank/degree recurrence, solved in
`d`). Compose per-level approximations with sign-rank/degree
multiplying at each level (substitution: degrees multiply,
sign-rank of a composition is bounded by the product form in
the candidate-internal accounting): `D_{ℓ+1} = D_ℓ · D_gate`,
`D_tot = D_1^d`, budget `D_tot ≤ n^α` gives the C5'' term
verbatim `D_1 = n^(α/d)`. Recomputed this room at
`n = 2^20, α = 1/4`: `D_1 = 32.000, 5.657, 3.175, 2.378, 1.542,
1.242` at `d = 1, 2, 3, 4, 8, 16` — `D_1 → 1` as `d` grows, where
`η(D_1) ≥ c > 0` on `Maj` layers (gen_03 benchmark above), and
amplification compounds it: `A(11)^d = 2.707, 7.328, 19.837,
53.700, 145.367, 21131.615` at `d = 1..5, 10` (recomputed this
room). Per-level error budget `η_ℓ = o(1/(d·∏_{k>ℓ} A_k))`
(gen_03 clause iii) at `D_ℓ = D_1` bounded is therefore refused
by the benchmark term, at every `d ≥ 2` scaling — the recurrence
is solved and its solution is the failing term, now attached to
sign-rank composition instead of polynomial substitution (same
product form; the sign-rank dial does not change the exponent
accounting). Fresh-reapproximation escape collapses to B-R1
(gen_03 R2-sum/fresh dichotomy, unchanged). Checks B: 1 FAIL
uniform version (product term `D_1 = n^(α/d)`, `d` unbounded);
2 FAIL at bounded `D_1` on `Maj` layers (exact benchmark above),
UNGROUNDED at the required `η`; 3 FAIL
`MissingLemma_SignRankApproxHypV2` (no opened support for real
THR/sign-rank approximation at any degree, uniform-α form
included); 4 PASS conditional at fixed `(d, c, α)` (moment cost
inside `Tc0RuntimeShape`, product-vs-sum accounting enforced);
5 shape PASS (Part 1 §6 fields, `α`/`errU` outside `∀ d c`).

## GROUND-TEST TABLE (this round)

1 forall (d,c) uniform; 2 error o(1) / progress;
3 opened support only; 4 runtime recurrence; 5 kernel shape.

- A-R1 star enumerate-mixed: 1 FAIL (F1 every `(d,c)`);
  2 PASS err 0 where terminating; 3 FAIL (depth-2 opened scope);
  4 FAIL `2^n` coverage/mixed term exact; 5 PASS statement.
- A-R2 star drop-mixed/recursive: 1 FAIL (F2 embedded every
  `d ≥ 3`); 2 FAIL η_1 = 0.479103 exact (m = 101, recomputed);
  3 FAIL `MissingLemma_StarEstimatorHyp` + `...StarMixedBoundHyp`;
  4 FAIL enumerate branch inherited (level-1 `2^n` on F1);
  5 PASS statement.
- B-R1 whole-circuit uniform-α: 1 UNGROUNDED (uniform α is the
  lemma); 2 UNGROUNDED (`accurate_uniform`); 3 FAIL
  `MissingLemma_SignRankApproxHypV2`; 4 PASS conditional
  (moments `2^{O(n^α log n)}`); 5 PASS statement.
- B-R2 per-level sign-rank composition: 1 FAIL
  (`D_1 = n^(α/d) → 1`, recomputed table); 2 FAIL at bounded
  `D_1` (W_{>1}(Maj_11) = 0.333817 exact, gen_03) before
  amplification `A(11)^d` (recomputed); 3 FAIL same v2 lemma;
  4 PASS conditional fixed `(d,c,α)`; 5 PASS statement.

## ITERATION LOG

- A-R1 dial (block size `b`): coverage term `2^n` invariant in
  `b` (recomputed cell sizes at n = 100); mixed charge on F1 is
  `n` at every dial setting → zoom R2.
- A-R2 zoom (recursion + drop branch + tomography transplant):
  mixed charge is inherited upward (`mixedVars = n` all levels
  on F1); drop branch inherits gen_02's exact η_1 = 0.479103 on
  F2; tomography window has no depth-≥3 analogue (residual range
  `2^{mixedVars}`). Two rounds on top candidate met; dial
  exhausted between enumerate (check 4) and drop (check 2).
- B-R1 dial (whole-circuit uniform α): escapes the product term
  by moving uniformity into one field; benchmark degrees
  (15/23/31/41, gen_03) show the field is substantive, not a
  dial → zoom R2.
- B-R2 zoom (per-level recurrence solved in d): product form
  reappears verbatim under sign-rank composition; exact failing
  term `D_1 = n^(α/d)` with recomputed values. No survivor.

## DOPPLER FIELDS (instrument readings, not evidence)

Counting rule as gen_03 (N = distinct named open terms for the
targeted cluster at the round boundary; net = closed − spawned;
ETA undefined at rate 0; error_named yes on a named failing term).

- TC0 estimator cluster: N_before 3 ESTIMATE (star mixed-charge
  term not yet named this room — counted from the Part 1 fields:
  estimator manufacture, uniform-α algebraic term, transfer
  diagonalization term; the five-conjunct verdict terms are
  engineering replay, excluded); N_after 2 ESTIMATE
  (`MissingLemma_StarMixedBoundHyp` bound term on F1,
  `MissingLemma_SignRankApproxHypV2` uniform-α term; transfer
  term unchanged and not counted here — see note); net shift
  +1 by count (the skeleton transports G1/G2/G3 close the
  engineering terms, two narrower research terms spawn in
  Part 2); zoom depth +2 (skeleton, then stratum, then
  mode dichotomy per candidate); error_named yes (exact terms
  `2^n` on F1, η_1 = 0.479103 on F2, `D_1 = n^(α/d)`).
  Note on the count: the transfer field was already named
  before this room (sister files) and is neither closed nor
  spawned here, so it is excluded from N_before/N_after rather
  than double-counted in both.
- Combined ETA: undefined under the stated rule (survivor
  closure rate for the TC0 estimator slot remains 0 across
  rounds 1-4 plus this manufacture round; named terms remain).

## KERNEL NOTE

`lean/SettlementDialShadow.lean` is new this round; sister files
untouched. Build receipt in §Receipts (wrapper, owner
`settlement-dial`). The §6 structures are the Part 2 targets
bound as statements only; binding them changed no check outcome,
same disposition as gen_03's kernel note.

## STOP CONDITION

Outcome (ii): refined frontier, no survivor at conditional level
for either family. Part 1 skeleton is banked conditional on the
named fields; Part 2 fails each candidate on exact terms:

- Star estimator fails on the dichotomy: enumerate-mixed pays
  `2^n` on F_repMaj^d at every `(d, c, b)` (mixedVars = n), and
  drop-mixed inherits the exact product-law bias η_1 = 0.479103
  (m = 101) on F_nested embedded at every `d ≥ 3`, amplified by
  `∏ A_k`. Escape requires discharge of
  `MissingLemma_StarMixedBoundHyp` (a mixed-vars budget that
  F_repMaj^d does not refute) or a depth≥3 tomography step with
  no opened analogue.
- Algebraic estimator fails on uniformity: per-level composition
  (polynomial or sign-rank) reproduces the C5'' product term
  `D_1 = n^(α/d)` exactly, and the whole-circuit escape is
  `MissingLemma_SignRankApproxHypV2` with its `α`/`errU`
  uniformity fields, UNGROUNDED in opened sources.

Refined frontier statement: the TC0 estimator slot now has a
complete conditional skeleton (Part 1, kernel-checked) whose
remaining content is exactly three named research fields —
star mixed bound, uniform algebraic lemma, transfer
diagonalization — plus engineering verdict replay at import.
Any future candidate must either discharge one of the two
estimator fields without passing through the enumerate/drop
dichotomy or the product-degree recurrence, or name a new
failing term outside both. No P=NP/P!=NP claim; `SepTC0`
remains milestone-not-settlement.

## §Receipts

- Build: `powershell -ExecutionPolicy Bypass -File
  lean-build-slot.ps1 -Mode Run -Owner settlement-dial -Command
  "cd PvNP-Lean\lean; lake env lean SettlementDialShadow.lean"`
  → BUILD-END EXIT=0 (third attempt; attempt 1 binder-type
  inference on unannotated `∀ d c` in unused-binder fields,
  attempt 2 `Type`-vs-`Prop` on three data-returning projections,
  both fixed in-file, no theorem content changed). Warnings:
  linter unused-binder-name only (`d`/`c` in `estimate`/`err`/
  `runtime` field types), no errors.
- Axioms: all 26 `#print axioms` declarations in the file report
  subsets of the standard trio `[propext, Classical.choice,
  Quot.sound]` or no axioms; `sorryAx` appears in none. Source
  grep for `sorry|admit` in `SettlementDialShadow.lean`: no hits.
- Census recheck at finish: `papers/loop_settlement_census_01.md`
  present (landed at 765cf5dd during this loop; HEAD at finish
  7d11444b after unrelated sister commits). Landed §1.3 cited in
  the header above.
- Numerics: candidate-internal values recomputed this room by a
  scratch python script (temp dir, not committed): pivotal
  amplifications, `A(11)^d` table, star cell sizes at n = 100,
  nested product-law bias 0.479103 at m = 101, `D_1 = n^(α/d)`
  table at n = 2^20, α = 1/4.
- Commits: this file + `lean/SettlementDialShadow.lean` only
  (hashes in the room report; unrelated dirty sister files in the
  tree untouched).
