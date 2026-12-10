# BARRIER PASS A — CONSTRUCTIVITY (THE MEMBERSHIP-TEST COMPLEXITY READ):
# THE DECISION PROCEDURE TRACED STAGE BY STAGE THROUGH THE BANKED
# INSTRUMENTS, THE PRE-REGISTERED EXPECTATION ADJUDICATED AGAINST THE
# TRACE, THE BRANCH RULED, THE WRAP ROW DRAFTED IN THE FOUR-COLUMN SHAPE,
# AND PASS B PRICED OFF THE BANKED CENSUS TIMINGS

Written 2026-12-09. Subagent DOCUMENT pass executing Run 1007's PASS A —
instrument calibration, NOT a field problem. NO LEAN BUILD (the crash guard
honored), NO CENSUS RE-FIRE (the banked census JSONs consumed read-only),
ZERO f-evals, ZERO new compute beyond read-only inspection. THE AUDIT NEVER
ATTEMPTS A LOWER BOUND AGAINST ANY CIRCUIT CLASS — nothing here bounds any
model; the pass characterizes the naturality status of the record's own
property's FIRST barrier condition. NO P=NP OR P≠NP CLAIM anywhere — s = 8
is a constant wherever it appears; the filters remain filters; the kernel is
the arbiter. This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the
main session stamps; consumed read-only). Circle.

Log: `Temp\opencode\barrier_passA_doc.log` (the unique log; the anchor list
with line numbers, the timing ladder, the discipline checks).

---

## The header

```
DECIDES:     the barrier's constructivity condition (i) for the corridor
             property, at the input model Run 1007 fixed (ONE truth table,
             2^n bits, via the F-leaf encoding — the same axis as Run
             1000's scope note): does the CURRENT decision procedure for
             corridor membership run in 2^{O(n)} from the truth table
             alone, or does it require generation machinery no table
             carries?  The trace rules Run 1007's branch (a) or (b), banks
             both branches' consequences, drafts the wrap's what-remains
             row (PRICED, four-column), and prices Pass B per sample.  IF
             the pre-registration holds (generation-side, not
             recognizable) -> branch (a) with the recognizer precondition;
             IF a recognizer exists from banked pieces -> branch (b),
             constructivity MET, the route's barrier exposure passes to
             Pass B.  Instrument calibration: no field problem is being
             solved, and no filter hands a verdict — the kernel remains
             the ground.
HOURS:       ~2 (the record's Run 1007/1008/995/1006/981/982/984/946
             entries read at line anchors; six banked files read; the
             census scripts q67_band.py (1,261 lines) and q67_final.py
             traced at line level; the census timing ladder read off the
             banked JSONs; zero builds, zero f-evals, zero census re-fire;
             this file + the unique log).
PRIOR CASE:  Run 1007 (the directive + the pre-registration, record
             :23320); Run 1008 (the sequencing amendment: the passes land
             BEFORE the prize test's demand-side re-key, :23322); Run 995
             (the reframing — the per-grammar membership check, the
             operator as reference implementation and oracle, :23296);
             Run 1000 (the F-leaf scope note: the knobs' width axis is
             the leaf-encoding width, :117-125 of watson_assemblytest.md);
             Run 946 (the region-valued criterion + the depth>=2 IFF
             unbridged>=2 COINCIDENCE — the decomposition-invariant form,
             :23250); Runs 896/898/902 (the K-pair checker; the first
             tau > nu cells); the band census bank (Runs 939's 7,297
             cells; q67_band.py / q67_final.py); Run 981 (the population
             set-equality: the carriers = f^{-1}(1), :23268); Q31
             sections 1-9 (the four-column falsifier shape, the A-F2
             amendment form); Q51 (the two-column discipline — this row
             is a PRICED row).  No earlier pass measures the membership
             test's complexity — this is the first.
ANALOGUE:    a customs inspector asked whether a shipping manifest can be
             authenticated from the MANIFEST ALONE walks the actual
             inspection pipeline and finds every stamp-check reads only
             the manifest's own fields — the mill that printed the paper
             sits upstream of the inspection and is not consulted at
             check time; the one thing the manifest cannot carry is the
             MILL'S OWN IDENTITY, which is a different document entirely.
             (actors: the truth table as the manifest, the census
             machinery as the stamp-checks, the grammar as the mill;
             currency: table reads / f-evals and the measured cost
             ladder; anchor: the banked census timings, zero new
             compute.)
LIMIT:       toy scale — the exact recognizer is EXECUTED full-exact only
             through width 19 (the banked census); the 20-22 rows are
             truncated BY PASS BUDGET with the exact residual PRICED, not
             class-forbidden (the truncation is not a 2^{O(n)}-bar
             failure).  The recognizer's 2^{O(n)} guarantee is the
             brute-force/DP form (the banked tau_exact_banked / mult_pack
             engines); the implemented B&B forms are the measured-fast
             variants with NO priced worst case (<5% of verdicts at the
             banked widths).  The per-grammar deployed property (Run
             995's reframing) is OUT of the function-side comparison —
             scoped, and NOT a cost claim.  The constructivity ruling
             does NOT by itself complete the barrier block: per the
             field's own form the block needs constructivity + largeness
             (Pass B's object) + usefulness (unmeasured, beyond Pass B),
             under exponentially-hard PRFs.  No P=NP or P≠NP claim; no
             lower bound against any circuit class; the kernel is the
             arbiter.
```

---

## §1 THE STAGE INVENTORY (the decision procedure traced as implemented)

**The pipeline traced:** the corridor membership decision as the record's
instruments implement it is the band-census pipeline — `scripts/q67_band.py`
(PHASE 4, the per-width census, :714-988) plus `scripts/q67_final.py` (the
surplus verification, :159-224). The design-table scoring (Pose C's
region-valued criterion, Run 946) and the variant engines (Run 982's knobs,
Run 1006's Q85) sit UPSTREAM of it: they produce candidate grammars and their
tables; the scoring then consumes census-shaped per-cell quantities. The
pipeline from a candidate object to a corridor-membership verdict, stage by
stage, with (a) input, (b) work, (c) census-dependency per stage:

| stage | (a) input | (b) work | (c) census dependency |
|---|---|---|---|
| **0. THE TABLE PRODUCTION** (`wf_v3_attempt.ftab_for`, wf_v3_attempt.py:292-295) | the width n (+ the grammar's rules) | `f_n` evaluated per string: `[f_n(format(v,...)) for v in range(1 << n)]` — the parse machinery computes the contrast function | none — this stage PRODUCES the table; the K0 anchor (Run 982) validates it, it is not consumed by it |
| **1. THE CARRIER ENUMERATION** (q67_band.py:719) | the table (`bf`) | `acc = np.nonzero(bf == 1)` — O(2^n) table reads | the banked accepted counts (q61/q62/q71 JSONs, :133-146) are consumed ONLY as an assert (:720) — a reproduction gate, not a verdict input |
| **2. THE SINGLETON LAYER** (:721-728) | the table + each carrier string z | n Hamming-1 flip probes per carrier → s1, Cm, comp | none |
| **3. THE MINIMAL-MASK SCAN** (`scan_minlist_naive`, :195-238; PATH R batched tiered :506-684 at 20-22) | the table + the carrier's comp positions | the full-subcube scan: `bf[zi ^ arr]` — 2^c TABLE LOOKUPS (:210), minimality by L1/L2 (:30-34) | none — the scan is pure table reads; the tiered truncation at 20-22 (depth 6/4) prices its own exact residual into the banked row (:806-811) |
| **4. THE K-PAIR VERDICT** (`verdict`, :436-485; exact-surplus engines q67_final.py:40-115) | the mask family (the scan's output) | the EXACT τ/ν decision: bipartite matching (König), greedy floors, `set_pack_exact` B&B, `hitting_exact` B&B; exact surplus via the banked `mult_pack` subset-DP and `tau_exact_banked` brute force | none |
| **5. THE SIGNATURE READ-OUT** (:771, :773) | the verdict's τ, ν | the band test τ > ν; depth = τ − ν; the tier comparisons vs k(n) (itself computable from the table as max ν over the population); the demand keying 2s+1 | none for the arithmetic; ONE record-side keying: the constant s (the certificate tier) in the demand-keyed corridor form |

**The census-dependency verdict, stated once:** NO stage of the decision core
looks up banked census DATA as an input to a verdict. The banked JSONs
(`ACCEPTED_BANKED`, `KNOWN_FAIL`, `SCALED_CAND`, the 106 co-certificate cells,
the walls carrier — q67_band.py:127-176, :862-916) are consumed ONLY as
anchor ASSERTS — the reproduction-gate discipline (Run 984's shape), which
checks the instruments before the census and never feeds the verdict. The
mask definition itself is a table-probe definition: a mask is REALIZED iff
flipping it drops f to 0 (`vals = bf[zi ^ arr]`, real = `arr[vals == 0]`,
:210-211), and minimal under inclusion among realized masks (L2's
ascending-popcount domination, :214-237).

**The second membership test in play (the Run 995 reframing, scoped).** Run
995 banked a SECOND test: the per-GRAMMAR signature membership check (S1-S4;
"the operator as both reference implementation and oracle", record :23296;
watson_q79_freethm.md §1). Its input is a candidate GRAMMAR's behavior — the
operator simulates the construction attempt before any build (Run 987). That
test is generation-side BY CONSTRUCTION: its input model is a step function,
not a truth table, and NO truth table carries it (many grammars can share one
table; the grammar is not table-recoverable). This is the test Q72's design
table consumes; it is NOT the test Pass B can sample with. The two tests are
kept separate throughout — never averaged.

---

## §2 THE ANSWER TO THE EXACT QUESTION

**Q (Run 1007, verbatim):** does the CURRENT decision procedure for corridor
membership run in time 2^{O(n)} or less (i.e. time polynomial in the 2^n-bit
truth table) FROM THE TRUTH TABLE ALONE, or does it require the
census/generation machinery (searching the carrier space: enumerating minimal
masks, running the banked f per carrier, the band census)?

**A: YES at the function-side reading — the decision core is
truth-table-only, and the dichotomy the question poses dissolves on
inspection.** The trace shows the "census/generation machinery" the question
opposes to the truth table IS ITSELF a 2^{O(n)} procedure ON the truth table:

- **The carrier definition is table-side.** The carrier population is
  f^{-1}(1) — Run 981's banked set-equality ("the populations 1..24
  (set-equality with the banked ftab)", record :23268): the carriers are
  exactly the strings where the function outputs 1, recoverable from the
  table by stage 1. The pre-registered worry ("keyed to the record's carrier
  population, which is generation-side BY CONSTRUCTION") is RESOLVED by the
  trace: the population is a table-side object; the grammar determines the
  table, and the barrier's input model HANDS you the table.
- **The masks are table-probe objects.** Realized masks = flip-sets dropping
  f to 0 at z (stage 3's lookups); minimal under inclusion. The relevant
  masks do NOT require searching a space the table does not expose — the
  mask space IS the table's own subcube structure around each carrier.
- **The τ/ν core is exact and brute-forceable in 2^{O(n)}.** The K-pair
  verdict's band decision is exact at every banked path (verdict's FAIL-noHS
  route decides τ_multi > H exactly — a hitting set of size ≤ H not existing
  IS the band condition; :480-482). The exact surplus uses the banked
  `mult_pack` subset-DP (2^c states × m masks) and `tau_exact_banked`
  (subsets of all n positions, ascending: ≤ 2^n combs × m mask checks).
- **The worst-case bound.** Scans: Σ_z 2^{c(z)} ≤ 2^n · 2^n = 2^{2n}. τ
  brute force: ≤ 2^{2n} per carrier worst case, ≤ 2^{3n} total. The ν DP:
  ≤ 2^{3n} total. Grand total ≤ ≈ (2^n)^3 = poly(2^n) — the barrier's
  constructivity bar (time poly(2^n) from the table) is met with room.
- **The executed form.** The record's own band census IS this recognizer run
  at population scale over the record's own f — FULL-EXACT through width 19
  (PATH N, "complete at every size", q67_band.py docstring :28-34): the
  measured ladder 18.6 s / 65.7 s / 253.7 s / 1,111.4 s at n = 16/17/18/19 at
  27.9-34.2M f-evals/s (q67_band_out.json census rows). At 20-22 the pass
  switched to the tiered truncation (depth 6/4) as a PASS-BUDGET decision —
  the exact residual PRICED in the banked rows: 1.44e11 / 5.89e11 / 2.40e12
  f-evals = ≈75 min / 5.1 hr / 20.8 hr at the measured PATH N throughput.
  INFEASIBLE-IN-PASS is not a cost failure at the 2^{O(n)} bar — the exact
  route remains 2^{O(n)} at every width; the truncation named a residual, it
  did not change the class.
- **The recognizer assembled.** A standalone exact recognizer for the
  per-width corridor property — PATH N + verdict + mult_pack + tau_exact_banked,
  run from stage 1 with the table GIVEN (no ftab_for) — is a composition of
  banked instruments, none of which is modified. It has been executed only
  over the record's own f; it has never been fed a foreign table.

**The two honest candidates, enumerated per the directive:**

- **(a) the direct route** — compute τ and ν from the table's own structure:
  this IS what the machinery does (stages 2-4). The carrier definition is
  table-side (f^{-1}(1)); the property IS well-defined from the table alone
  at the per-width existential reading. The definitional fear does not bind
  here.
- **(b) the recognition route** — scan the table for the corridor's
  signature: the subcube scan IS that route (2^{c} reads per carrier,
  ≤ 2^{2n} total); the τ/ν signature is detectable exactly; the relevant
  masks come from the table's own structure.

**The failure modes, ruled per the directive's fork:**

- **COST FAILURE: NO — the pre-registration's cost claim is REFUTED.** The
  pre-registration (Run 1007, verbatim: "the instrument is census-based, i.e.
  GENERATION-SIDE; membership is NOT currently truth-table-recognizable in
  the barriers sense") misidentified WHERE the generation side sits. It sits
  ENTIRELY at stage 0 — producing the table — and the barrier's input model
  already supplies that table. Everything downstream is table reads. The
  census is not opposed to truth-table-recognizability; it IS the
  truth-table-recognizer.
- **DEFINITIONAL MISMATCH: HOLDS, SCOPED.** The corridor property AS DEPLOYED
  in the record's proof routes is NOT a per-n function property: (i) the
  per-grammar membership check (Run 995's reframing) takes a GRAMMAR as
  input — a quantifier ("every grammar of the signature") no truth table
  carries; (ii) the free-theorem form binds relative to each grammar's OWN
  ceiling k_G(n) — table-computable per width, but the clause is stated per
  grammar; (iii) the corridor program's C1/C2 target is WIDTH-ASYMPTOTIC
  ("eventually"), a statement about a function FAMILY across widths, not
  about one width's table. The barrier comparison consumes per-n function
  properties only. This pass FIXES the function-side reading so the
  comparison has a well-formed object:

  **P_n = { truth tables T on n variables : ∃ z ∈ T^{-1}(1) with
  τ_T(z) − ν_T(z) ≥ 2 }** — the depth-2 corridor signature, chosen because
  Run 946 banked the COINCIDENCE that makes it the decomposition-invariant
  form of the corridor's own rung ("DEPTH >= 2 IFF THE UNBRIDGED COUNT >= 2
  — the two candidate formulations COINCIDE", record :23250). The
  demand-keyed form P_s (∃ corridor-shaped carrier with ν ≥ 2s+1, s = 8) is
  a well-defined function property for the fixed constant s, but it is
  VACUOUSLY FALSE below n = 17 by arithmetic (ν ≤ n < 17) — Pass B's
  pre-registration must use the depth-2 shape at the sampled widths (§5).

---

## §3 THE BRANCH RULED: (b) — with the reasoning byte-anchored

**Ruling: the trace lands in Run 1007's branch (b) for the function-side
reading — a 2^{O(n)} recognizer EXISTS — with branch (a)'s kernel-clear half
re-banked as branch-independent, and one honest modifier on the blockage
half.**

Reasoning, anchored:

1. **The recognizer exists and is banked-piece-assembled.** Every engine the
   exact recognizer needs is a banked instrument consumed verbatim:
   `scan_minlist_naive` (q67_band.py:195-238, the banked census's own scan),
   `verdict` (:436-485), `mult_pack` (:999-1033, "VERBATIM from
   scripts/q71_scaled.py"), `tau_exact_banked` (:1036-1052, same). The
   composition has a worst-case 2^{O(n)} guarantee (§2). Nothing new is
   minted.
2. **It has been EXECUTED at population scale through width 19.** The band
   census is not a design sketch — it is the recognizer's own run over the
   record's own f, full-exact at 6..19, with anchors reproduced at every
   width (the known fail cells, the scaled candidates, the 106 co-cert
   cells, the walls carrier — q67_band.py:862-916). The unexecuted part
   (widths ≥ 20 exact) is PRICED (≈75 min / 5.1 hr / 20.8 hr at the measured
   throughput), not forbidden.
3. **Therefore constructivity (the barrier's condition (i)) is MET** for
   P_n as fixed in §2. Per Run 1007's branch text: "a 2^{O(n)} recognizer
   exists or gets built -> constructivity HOLDS -> proof routes through the
   property are BARRIER-BLOCKED -> banked and routed around."
4. **The modifier, stated honestly and per the field's own form quoted in
   Run 1007 itself:** the natural-proofs block requires constructivity AND
   largeness (≥ 2^{-O(n)} of ALL 2^(2^n) functions) AND usefulness, under
   exponentially-hard PRFs. Constructivity alone does not complete the
   block — it removes the "not recognizable" shield. The record's proof
   routes through the corridor property are therefore BARRIER-EXPOSED as of
   this pass, and the blockage COMPLETES IFF Pass B measures the largeness
   bracket at ≥ 2^{-O(n)} (usefulness — whether the property contains a hard
   function — is unmeasured and beyond Pass B's scope; named here so it is
   never silently assumed). "Routed around" is PREMATURE until Pass B lands;
   the row below carries that condition.
5. **Branch (a)'s kernel-clear half, re-banked as branch-independent:** the
   claims carried by the kernel are automatically in the clear on BOTH
   branches — the kernel is the ground, not a filter (Run 1007's own ruling,
   unchanged). No kernel receipt ever passed through the corridor property
   as a filter; nothing in this pass touches that.
6. **Branch (a)'s standing precondition, ruled:** "any future inductive
   proof through the corridor property must FIRST BUILD A RECOGNIZER." On
   the function-side reading this precondition is DISCHARGED by the trace —
   the recognizer exists from banked pieces (priced as assembled, executed
   only through 19). On the per-grammar deployed property the precondition
   does not apply — that property is not a function property; its standing
   note is §2's scoped mismatch, not a recognizer debt.

**What branch (b) does NOT claim (the anti-overclaim guard):** it does not
claim the corridor property is natural (largeness is Pass B's unmeasured
object); it does not claim any proof route is blocked today (the block is
conditional per the field's form); it does not claim the recognizer is fast
in practice at scale (the measured ladder doubles per width — Run 1000's own
cost note); it attempts and banks NO lower bound against any circuit class
and NO P=NP or P≠NP claim.

---

## §4 THE WRAP ROW (the what-remains column, PRICED side)

Four-column shape per Q31 §1 (and the A-F2 amendment form, Q31 §9):

| column | content |
|---|---|
| CLAIM | The corridor membership test, at the per-width function-side reading fixed by Pass A — P_n = {T on n vars : ∃ z ∈ T^{-1}(1) with τ_T(z) − ν_T(z) ≥ 2} (the depth-2 signature, Run 946's decomposition-invariant form) — is 2^{O(n)}-RECOGNIZABLE FROM THE TRUTH TABLE ALONE: the decision core (accepted enumeration; the Hamming-1 singleton layer; the full-subcube minimal-mask scan; the exact τ/ν K-pair verdict; the signature read-out) consumes ONLY table reads, assembled from banked instruments (q67_band.py PATH N + verdict; q67_final.py mult_pack DP + tau_exact_banked brute force), worst case ≈ (2^n)^3; EXECUTED full-exact through width 19 (the banked census: 18.6 s at 16, 1,111.4 s at 19, 27.9-34.2M f-evals/s), truncated at 20-22 as a pass-budget decision with the exact residual PRICED (1.44e11 / 5.89e11 / 2.40e12 f-evals). Barrier constructivity (condition (i)) is MET on this reading; the proof routes through the property are BARRIER-EXPOSED, the block completing only with largeness (Pass B) + usefulness (unmeasured). The deployed per-grammar corridor statements (Run 995's reframed membership check; the free theorem's per-grammar quantifier; C1/C2's width-asymptotic target) are NOT per-n function properties — out of the barrier comparison's input model, a DEFINITIONAL scope note, not a cost failure. Run 1007's pre-registered cost expectation is REFUTED; its definitional caveat SURVIVES in this scoped form. Kernel-carried claims in the clear on both branches (unchanged). |
| FALSIFIER | (i) A named truth table on which the assembled exact recognizer (PATH N + verdict + mult_pack + tau_exact_banked, run to completion) exceeds 2^{O(n)} steps, or returns a verdict contradicted by the exact brute-force route — a measured cost or correctness failure at a named width. (ii) A demonstration that some verdict-path stage consumes a non-table object (a grammar-side lookup inside stages 1-5) — refuting the inventory's table-only claim. (iii) A largeness Pass B landing at ≥ 2^{-O(n)} together with a usefulness demonstration — which would COMPLETE the block this row leaves conditional (that firing does not cut the row; it completes its consequence). |
| INSTRUMENT | The assembled recognizer itself (the test is runnable WITHOUT ftab_for past stage 0 — feed it a table the grammar did not produce); the measured cost ladder read off the banked census rows (q67_band_out.json: census.s / probes / probes_per_carrier per width); the exact-residual prices (the tier_residual_price / full_scan_residual_price fields) for the ≥ 20 executions. |
| RE-OPENER | Pass B's landing (the largeness bracket) — with constructivity now MET, Pass B is the load-bearing unmeasured condition; either outcome re-opens or completes the row per Run 1007's both-branches-bank rule. Second re-opener: the exact recognizer EXECUTED past width 19 (the priced 20-22 runs) — upgrades the row from assembled-and-executed-through-19 to executed-at-scale, and measures the true cost ladder against the 2^{O(n)} bound. Third: any new proof route proposed through the corridor property must cite this row's scope line (the function-side reading), per the two-column discipline. |

---

## §5 THE PRICING FOR PASS B (per-sample cost of the census-based membership test per random truth table)

**The inheritance caveat, resolved:** Run 1007 banked "Pass B inherits Pass
A's cost — if membership is not truth-table-decidable, the sampler uses the
current census-based membership test per random truth table; PRICE THAT
PER-SAMPLE COST BEFORE FIRING." The trace collapses the caveat's fear: the
membership test IS truth-table-side (§2), so the sampler needs NO generation
machinery per sample — the sample IS the table; no ftab construction cost
applies (Run 917's 34.2 s / 69.7 s ftab prices at n = 23/24 do not transfer).

**Per-sample cost, read off the banked census ladder (q67_band_out.json):**

- **Population factor ≈ 1×.** The record's own f accepts 0.487-0.53 of all
  strings (measured: 3,988/8,192 at 13; 33,609/65,536 at 16; 277,778/524,288
  at 19) — the same order as a random table's ≈ 2^{n-1}. The banked
  per-width wall times transfer directly as population-matched.
- **Structure factor: random tables are CHEAPER per carrier.** The record's
  f has mean s1 ≈ 2.0-2.1 (read off probes_per_carrier: mean c = n − s̄1 ≈
  16.96 at 19), so its per-carrier scan is ≈ 2^{n}. A random table has mean
  s1 ≈ n/2 (each Hamming-1 flip kills w.p. 1/2), so c ≈ n/2 and the
  per-carrier scan is ≈ 2^{n/2}. The banked per-carrier wall times are
  therefore an UPPER BOUND for random samples at the same width.
- **Verdict-loop dominance.** The path histograms show the cheap exact paths
  dominate (n=19: no-multis 115,530 + bipartite 25,083 + greedy-agree
  110,882 + le2 12,268 of 277,778; the B&B paths < 5%), and the minimal
  families are SMALL (max_multi_size 9 at n=19). For a random table the
  minimal family is smaller still (dominated by ≈ n/2 singletons plus
  O(n) pairs). The per-carrier Python verdict loop (≈ 0.2-0.55 ms/carrier
  measured at 16-19) is the price driver, not the f-evals.

**Per-sample price (upper bound = the banked census wall time at that
width; realistic = the verdict-loop-bound figure):**

| width | banked census wall (record's f) | realistic per random sample | K = 1,000 samples |
|---|---|---|---|
| 8 | < 0.1 s | < 0.5 s | minutes |
| 10 | < 0.1 s | ≈ 1 s | ≈ 15 min |
| 12 | 0.3 s | ≈ 5 s | ≈ 1.5 hr |
| 13 | 0.7 s | ≈ 8 s | ≈ 2 hr |
| 14 | 2.0 s | ≈ 15 s | ≈ 4 hr |
| 16 | 18.6 s | ≈ 1-2 min | ≈ 1-2 days (vectorize or cut K) |
| 18+ | 253.7 s / 1,111.4 s | minutes-to-tens-of-min | HOLD — beyond the light-pass budget |

(The exact-surplus verification applies only to band cells — expected sparse
per random table; the xcheck route is cheap per cell, banked.)

**RECOMMENDATION: FIRE at n = 8..14** with K pre-registered (minutes-to-~4 hr
per width single-threaded; the banked batched engines — census_chunk_tiered_bm
— already cover the scan; the verdict loop is the vectorization target if K
is raised). **HOLD at 16+** until the verdict-loop vectorization or a reduced
K is priced. **HOLD above 16** in this pass's budget.

**Two design prerequisites banked for Pass B's pre-registration (required,
not optional):**

1. **Fix the corridor shape as the DEPTH-2 signature** (τ − ν ≥ 2). The
   demand-keyed form (ν ≥ 2s+1 = 17) is vacuously false below n = 17 by
   arithmetic (ν ≤ n) — sampling at 8..16 with the keyed shape would read a
   0-by-arithmetic fraction, a degenerate largeness bracket, not a
   measurement.
2. **The sampling distribution PRE-REGISTERED before the draws** (Q84's
   sampler with a different read-out, Run 1007's own sequencing), with the
   per-width K and the estimator's form stated before any table is drawn —
   Q84's discipline verbatim.

**Sequencing:** Pass B fires on this pass's landing, priced as above; both
rows feed the wrap's what-remains columns AND Q49's barrier audit (Run 1007:
the audit's three fields become MEASURED rather than argued), and both land
BEFORE the prize test's demand-side re-key (Run 1008's amendment).

---

## §6 THE DISCIPLINES (the honesty notes)

1. **The trace's one correction-shaped finding is the deliverable's
   headline, not a footnote:** the pre-registered expectation (Run 1007) is
   REFUTED on the cost axis. The corpus's own norm (Run 945's lesson; the
   anchors refuter) demands this be stated at full strength, not smoothed:
   the census machinery is NOT generation-side in its decision core — it is
   the truth-table-recognizer. The pre-registration's definitional caveat
   survives, scoped to the per-grammar deployed test (§1's second test,
   §2's mismatch).
2. **No census re-fire:** the banked census JSONs were consumed read-only;
   every number in this document is either a banked field quoted at its file
   or arithmetic ON banked fields (the throughput and residual-minute
   conversions in §2/§5), shown in the log. Zero f-evals, zero builds, zero
   new measurements.
3. **No Lean build; the crash guard honored. No lower bound against any
   circuit class attempted or banked. No P=NP or P≠NP claim anywhere** —
   the pass characterizes the constructivity condition of the record's own
   property at toy scale; the filters remain filters; the kernel is the
   arbiter; s = 8 is a constant.
4. **The two-column discipline:** the wrap row (§4) is PRICED — evidence +
   falsifier + instrument + re-opener, no held-column grammar. Nothing here
   promotes without a ground-payment on the record.
5. **TETHER_VPVNP_TRANSFER_RECORD.md NOT written** (the main session stamps).
   Prior cases: Runs 1007, 1008, 995, 1000, 981, 982, 984, 987, 946, 939;
   Q31, Q51, Q67, Q72, Q79, Q84.

This file adds: the decision procedure's stage inventory with the
input/work/census-dependency per stage byte-anchored (§1), the answer to the
exact question with the failure modes ruled — cost NO (the pre-registration
refuted), definitional YES scoped (§2), the branch ruled (b) with the
blockage made conditional per the field's own form and the kernel-clear half
re-banked (§3), the wrap row in the four-column shape (§4), and Pass B
priced off the banked timings with the two design prerequisites banked and
the fire/hold recommendation (§5). Circle.
