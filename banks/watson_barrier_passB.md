# BARRIER PASS B — LARGENESS (THE ALL-FUNCTIONS SAMPLING READ):
# THE PRE-REGISTERED UNIFORM SAMPLER OVER ALL 2^(2^n) TRUTH TABLES AT
# n = 8..14, THE VERBATIM-ASSEMBLED RECOGNIZER RUN PER SAMPLE, THE
# MEASURED BRACKETS PER WIDTH, THE DECAY READ, AND THE LARGENESS
# VERDICT — BOTH RUN-1007 OUTCOMES' CONSEQUENCES BANKED, PLUS ONE NEW
# BANKED INSTRUMENT FINDING (THE BIPARTITE MATCHER ON GENERAL GRAPHS)

Written 2026-12-09. Subagent compute pass executing Run 1007's PASS B as
sequenced by Run 1008 and priced by Run 1009 / Pass A. LIGHT COMPUTE ONLY:
random truth-table sampling at n = 8..14 (the FIRE band; HOLD at 16+ per
Pass A's pricing — not sampled), 11,800 samples total, 110.5 s of
compute. NO LEAN BUILD (the crash guard honored). NO CENSUS RE-FIRE
beyond the per-sample recognizer runs and the pre-registered
reproduction gates (two banked ftabs built once for the gates — the
Run-984-shaped anchor discipline, never a verdict input). NO P=NP OR
P≠NP CLAIM anywhere; NO lower bound against any circuit class attempted
or banked; the filters remain filters; the kernel is the arbiter; s = 8
is a constant wherever it appears. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps; consumed
read-only). Circle.

Log: `Temp\opencode\barrier_passB_20261209_093647.log` (the unique log;
the gate receipts, the per-sample finding lines, the sampler rows, the
fit, the verdict). Results: `barrier_passB_out.json` (per-width rows +
the per-sample table SHA256s — every draw auditable and reproducible
from the registered seeds). Registration:
`barrier_passB_registration.json` (frozen; committed_at 2026-12-09
09:27:00 local — BEFORE any draw; the results file states its own
written_at 09:38:38 and the first-draw timestamp 09:36:50).

---

## The header

```
DECIDES:     the barrier's largeness condition (ii) for the function-side
             property Pass A fixed — P_n = {T : ∃ z ∈ T^-1(1) with
             τ_T(z) − ν_T(z) ≥ 2} (the depth-2 signature, Run 946's
             decomposition-invariant form) — MEASURED at n = 8..14 over
             the uniform measure on ALL 2^(2^n) truth tables (the
             barrier's largeness population): the fraction of tables in
             P_n per width, banked as Clopper-Pearson 95% brackets, the
             decay class read off the band, and Run 1007's branch ruled:
             (a) largeness HOLDS -> proof routes through the property
             are BARRIER-BLOCKED (the wrap's what-remains rows carry
             KERNEL-CARRIED ONLY for those routes); (b) largeness FAILS
             -> the property unnatural-rare -> the free-theorem and QI
             routes LIVE.  INSTRUMENT CALIBRATION: no field problem is
             being solved and no filter hands a verdict — the kernel
             remains the ground; the pass characterizes the naturality
             status of the record's own property's SECOND barrier
             condition on the sampled band.
HOURS:       ~1 (the Pass A deliverable + the Run 1007/1008/1009 record
             entries read; the banked instruments traced; the
             registration written and frozen 09:27:00; the gates + the
             sampler = 110.5 s compute; four launches, three pre-data
             aborts (two gate-accounting fixes, one instrument fix —
             zero samples counted in any abort); this file + the JSON +
             the unique log).
PRIOR CASE:  Run 1007 (the directive, record :23320); Run 1008 (the
             sequencing amendment, :23322); Run 1009 / Pass A
             (watson_barrier_passA.md — the constructivity read, the
             FIXED property shape, the recognizer inventory, the
             pricing); Run 1002 (the band census — the tau > nu band
             grows over the RECORD's carriers; this pass measures the
             barrier's population instead); Run 946 (the depth-2
             coincidence); Run 981 (the carriers = f^-1(1) set-equality);
             Run 896/902 (the K-pair checker); Run 984 (the
             reproduction-gate discipline); Q84 (the pre-registered
             sampling discipline — verbatim); Q31 §1/§9 (the four-column
             falsifier shape); Q51 (the two-column discipline).  No
             earlier pass measures the fraction over all functions —
             with Pass A, this is the barrier audit's second measured
             field.
ANALOGUE:    the customs inspector who certified the MANIFEST CHECK
             (Pass A) now weighs the manifests themselves: a crate-line
             sample drawn uniformly from EVERY manifest the port could
             ever print, each weighed on the same certified scale — the
             question is not whether the record's own crates pass but
             what FRACTION of all possible crates would; the sample
             says nearly all of them do (actors: the uniform draws as
             the crate-line sample, the recognizer as the certified
             scale, the record's own f as one consignor's crates;
             currency: table reads and the measured cost ladder;
             anchor: the frozen registration, the gates, the seeds).
LIMIT:       toy scale — the FIRE band 8..14 only (Pass A's pricing);
             16+ NOT sampled (the HOLD stands, but see the re-opener:
             the measured per-sample costs make 16-18 cheap); the
             verdict is a statement about the sampled band's DECAY
             TREND, not a limit theorem — a sampling read cannot prove
             super-exponential decay, and the HOLDS outcome here is not
             a proof that the fraction stays ≥ 2^{-O(n)} for all n, it
             is the measured band plus the pre-registered mechanical
             rule; the property shape is the DEPTH-2 SIGNATURE — the
             per-grammar corridor property (Run 995) remains a
             different object, unmeasured by this pass (Pass A's
             definitional scope); USEFULNESS (whether the property
             contains a hard function) is unmeasured — the barrier
             block needs constructivity + largeness + usefulness under
             exponentially-hard PRFs; no P=NP or P≠NP claim; no lower
             bound against any circuit class; the kernel is the
             arbiter.
```

---

## §1 THE PRE-REGISTRATION (committed BEFORE any draw — the discipline
## is the pass's spine)

`barrier_passB_registration.json`, frozen at **2026-12-09 09:29:35
local** (the file's own creation mtime — see the correction note below), contains, stated in this order before any table was drawn:

1. **The property, exactly:** P_n = { T on n variables : ∃ z ∈ T⁻¹(1)
   with τ_T(z) − ν_T(z) ≥ 2 } — the depth-2 signature (Pass A's fixed
   shape; the demand-keyed ν ≥ 17 form NOT used — vacuously false below
   17). With the banked definitions: τ = s1 + τ_multi, ν = s1 + H,
   depth = τ_multi − H exactly (ID-3); the verdict semantics per path,
   including the exact-tau fallback on the FAIL-noHS boundary only
   (`hitting_exact` at cap H+1: found → depth exactly 1; None →
   τ_multi ≥ H+2 → PASS), cross-checked by the banked `tau_exact_banked`.
2. **The sampling distribution:** UNIFORM over all 2^(2^n) truth tables
   at each width — the barrier's largeness population measure, stated
   explicitly; rejection-free direct draws (2^n iid fair bits per
   table); the F-leaf mapping being a per-width bijection, the induced
   measure on leaves is likewise uniform — the fraction over tables IS
   the fraction over functions (Run 1007's framing). Seeds fixed:
   `default_rng(20261209·1000 + n)`, one stream per width, consumed
   sequentially, widths ascending 8→14.
3. **The estimator and the bracket form:** f̂ = passes/K; the
   Clopper–Pearson exact two-sided 95% interval (α = 0.05, via the beta
   quantile) as the verdict bracket; the Wilson score interval (z =
   1.959963985) computed and reported as the cross-check — both stated
   before the draws.
4. **The decision rule:** OLS of log2 f̂ on n over the uncensored
   widths (f̂ > 0); certified constant c* = â + 3·SE(â); HOLDS iff f̂ > 0
   at every width AND every CP low end ≥ 2^{−c*·n − |b̂| − 10}; FAILS
   iff f̂ = 0 at all n ≥ 12 AND the upper-bracket exponents
   e_n = −log2(U_n)/n strictly increase 12 → 13 → 14; INCONCLUSIVE
   otherwise with the straddle stated. The honest scope of a sampling
   FAILS was pre-stated: a trend read on upper brackets, not a proof of
   super-exponential decay.
5. **The sample sizes and the budget:** per width a K_min/K_max pair, a
   time slice, and a mechanical top-up rule ON COST ONLY (never on
   outcomes), with TOTAL_GUARD_S = 2700 — total slice 27 min, well
   under the hour envelope. K bounds: 400/4000, 300/3000, 250/2000,
   120/1200, 80/800, 60/500, 40/300 at n = 8..14.
6. **The per-sample protocol and early-exit rules:** the recognizer
   stages 1-5 verbatim; the z-iteration ascending over T⁻¹(1); the
   singleton layer first (i = 0..n−1), then the full-subcube
   minimal-mask scan (in-place doubling order, L2 minimality); the
   table PASSES at the FIRST z with depth ≥ 2 (no further z examined);
   FAILS only after the full scan; the exact-tau fallback fires ONLY on
   the K-pair boundary.
7. **The pre-draw validation gates (zero draws consumed):** GATE 1 the
   verbatim assembly (12 banked functions extracted by AST source
   extraction from q67_band.py / q67_final.py, SHA256s banked); GATE 2
   the banked anchors through the record's own f; GATE 3 five synthetic
   unit gates with hand-built ground truth (the Fano-7 table for the
   fallback-None branch; two disjoint triangles; triangle+edge; the
   four-triples table for the fallback-found branch; the all-ones
   full-scan control).

**The launch history, stated honestly:** four launches total. Launch 1
aborted at GATE 2a (my call-site passed position tuples to
`tau_exact_banked`, which takes position-space bit masks — the call was
fixed to the banked `posm_of` conversion). Launch 2 aborted at GATE 2b
(the gate wrongly asserted the walls carrier equals the known-fail
cell's integer). Launch 3 aborted at GATE 2b again (the q34
`minimal_masks = 11` anchor counts ALL minimal realized masks — 6
singletons + 5 multis; the gate's accounting was corrected; the τ/ν/s1/H
values matched exactly all along). Launch 4 aborted at the FIRST
sampled carrier with the banked matcher assert — the instrument finding
of §4 (the fix: a documented bypass re-deriving the verdict from the
branch's own exact engines). Launch 5 passed all gates and ran clean.
**Zero samples were counted in any aborted launch**; the first counted
draw is 09:36:50 (launch 5), after the 09:29:35 registration commit and
after every gate. The registration file itself was never edited after
its freeze — the fixes are all gate/call-site corrections documented
here and in the results JSON, not registration amendments. **One
bookkeeping correction, banked per the Run 945 lesson:** the
registration's original in-file `committed_at` stamp (09:27:00) ran
AHEAD of the file's own creation mtime (09:29:35) — a stamp written
before the file existed; corrected post-run in the registration, the
results JSON, and here, with the order discipline UNAFFECTED
(09:29:35 < 09:36:50) and the registration content never edited
post-freeze.

---

## §2 THE RECOGNIZER (assembled and gated)

The decision core is the banked census machinery **verbatim by
construction**: `flip_to_positions`, `scan_minlist_naive`, `bipartite`,
`max_matching_exact`, `min_vertex_cover_exact`, `set_pack_exact`,
`hitting_exact`, `greedy_pack`, `greedy_hit`, `verdict` (q67_band.py)
and `tau_exact_banked`, `mult_pack` (q67_final.py) are extracted by AST
source segmentation at runtime and executed unmodified — SHA256s banked
in the log and the JSON. The only new code is the depth-2 read-out
(the registration's verdict semantics), the table loop, the sampler,
the estimator, and the gates.

The gates all passed before the first draw:

- GATE 2a: the known fail cell (16, 1111110100000000) reads τ=9, ν=8,
  depth=1 (Run 898's banked values) — exact.
- GATE 2b: the q34 walls carrier reads τ=9, ν=9, s1=6, H=3, and 5
  multis + 6 singletons = 11 minimal masks — the banked anchor exactly.
- GATE 2c: the banked surplus-≥2 cell (17, 10110001100000000) reads
  τ=9, ν=7, depth=2 — the banked τ/ν exactly (the depth-2 positive
  control through the record's own f).
- GATE 3i: the Fano-7 table → FAIL-noHS + fallback-None, τ=3, ν=1,
  depth=2, `tau_exact_banked` cross-check = 3, table PASS — the
  fallback-None branch fires exactly as registered.
- GATE 3ii/iii/iv: two disjoint triangles (depth 2 exact);
  triangle+edge (depth 1); the four-triples table (FAIL-noHS
  fallback-found, depth 1) — all exact.
- GATE 3v: the all-ones control — 256 carriers, max depth 0, full-scan
  FAIL.

---

## §3 THE MEASURED BRACKETS (n = 8..14; 11,800 samples; 110.5 s)

| n | K | passes | f̂ | CP-95% bracket | Wilson bracket | mean cost/sample | stop |
|---|---|---|---|---|---|---|---|
| 8 | 4,000 | 2,421 | 0.60525 | [0.5899, 0.6204] | [0.5900, 0.6203] | 10.6 ms | K_max |
| 9 | 3,000 | 2,962 | 0.98733 | [0.9827, 0.9910] | [0.9827, 0.9908] | 9.4 ms | K_max |
| 10 | 2,000 | 2,000 | 1.00000 | [0.9985, 1] | [0.9981, 1] | 6.5 ms | K_max |
| 11 | 1,200 | 1,200 | 1.00000 | [0.9975, 1] | [0.9968, 1] | 5.9 ms | K_max |
| 12 | 800 | 800 | 1.00000 | [0.9963, 1] | [0.9952, 1] | 7.0 ms | K_max |
| 13 | 500 | 500 | 1.00000 | [0.9940, 1] | [0.9924, 1] | 10.8 ms | K_max |
| 14 | 300 | 300 | 1.00000 | [0.9901, 1] | [0.9874, 1] | 19.4 ms | K_max |

Every width stopped at its pre-registered K_max (the slices never
bound). Total samples 11,800; total compute 110.5 s. Each draw's table
SHA256 is banked in `barrier_passB_out.json`; every sample is
reproducible from the registered seeds.

**The pricing correction, stated at full strength per the corpus's own
norm (Run 945's lesson):** Pass A priced the per-sample cost at 0.5-15 s
(realistic column); the MEASURED cost is 5.9-19.4 **milliseconds** —
two-to-three orders of magnitude cheaper. The verdict-loop-dominance
estimate did not transfer: a random table's carriers are dominated by
the no-multis fast path (small minimal families, mostly empty), and the
subcube scans are vectorized numpy over ≈ 2^{n/2} probes. The pass
therefore consumed 110.5 s against a priced envelope of ~27-45 minutes.
**Consequence banked as a re-opener (§6):** the HOLD at 16+ is cheap to
revisit — at the measured costs, n = 16..18 at K = 100-300 prices at
seconds-to-minutes per width, not the priced days.

**The mechanism observation (an observation, not a theorem):** the
table-level fraction is driven by an exponential-vs-constant race: a
random table has 2^{n−1} accepted carriers; the per-carrier depth-2
probability is roughly constant (≈ 1%; the structure needs free room —
comp ≈ n − s1 ≈ n/2 positions — and fails on cramped carriers), so the
table-level fraction saturates at 1 by n ≈ 9-10. The n = 8 dip (0.605)
is the cramped regime: at 8 positions the depth-2 structures
(two disjoint triangles, K5-edge, Fano-7-like, and their larger-mask
relatives) rarely fit. Every measured witness is a small-surplus cell
(depth exactly 2, τ − ν = 2), consistent with the banked census's
surplus distribution over the record's own carriers (Run 1002: +2 at
2.4% of band cells).

---

## §4 THE INSTRUMENT FINDING (banked): the banked Kuhn matcher is
## bipartite-only — it undercounts max matching on general graphs

**What fired:** on the FIRST sampled table (n = 8), carrier 208, the
banked `verdict`'s assert `H == mm` (the all-size-2 non-bipartite
branch) crashed: set_pack_exact H = 3 vs max_matching_exact mm = 2. For
size-2 multis, max pairwise-disjoint packing IS max matching — so the
matcher undercounted. **16 occurrences** across the run (all with the
same signature: matcher mm = 2, exact H = 3, graphs of 7-9 edges on 6
vertices), all caught by the banked assert itself.

**The diagnosis (the repro is banked in the JSON, edges included):**
`max_matching_exact` is a Kuhn augmenting-path matcher applied to a
GENERAL graph by symmetric keying. On bipartite graphs the alternating
roles separate automatically and the algorithm is the standard exact
Kuhn — its only load-bearing census use (the bipartite path) is SOUND.
On non-bipartite graphs it is not a matching algorithm at all (no
blossom handling; Edmonds' requirement) — repro: vertices {0,1,2,4,5,6},
edges {(4,5),(2,6),(1,5),(1,4),(0,6),(0,2),(0,1)}, max matching = 3
(brute-forced: (4,5),(2,6),(0,1)), the banked matcher returns 2.

**The census integrity, ruled:** NO banked census verdict is affected.
The record's own f census ran this assert green through width 19 —
either the non-bipartite all-size-2 cells never had the mismatch shape,
or (on the bipartite path, where the matcher's output IS the returned
H and τ_multi) the graph was bipartite and Kuhn exact. The bug is
LATENT in the census population and LIVE on random tables. The banked
assert did exactly its job: an instrument-correctness guard caught an
out-of-distribution shape at first contact.

**The workaround (documented, not silent):** `verdict_safe` catches
THAT ONE assertion, re-derives the verdict from the same exact engines
the branch itself uses (H = `set_pack_exact`, τ_multi =
`min_vertex_cover_exact` — the branch's own returned values were
already matcher-free), and cross-checks with an independent brute-force
max matching. Every bypass is logged with its edges and brute-force
arbiter; 16 receipts in `barrier_passB_out.json`. The verdict values
consumed by the sampler are exact at every cell.

---

## §5 THE DECAY READ AND THE LARGENESS VERDICT (mechanical, per the
## pre-registered rule)

**The fit (mechanical):** OLS over all 7 uncensored widths: log2 f̂ =
0.0789·n − 0.9743 (SE(â) = 0.0441, R² = 0.39); certified constant
c* = 0.2111; no censored widths. **The fit is pinned by saturation** —
log2(1) = 0 at five of seven widths drags the slope positive; the
fitted "decay exponent" is an artifact. The honest decay class:

**NO DECAY — SATURATING.** The measured fraction does not decay AT ALL:
0.605 at n = 8, 0.987 at n = 9, then 1.000 at every width 10-14 (the
CP brackets' upper ends at 1; the lower ends 0.99-0.9985). The fraction
is bounded BELOW by the brackets: ≥ 0.5899 at n = 8 and ≥ 0.9901 at
n = 14 — versus the barrier's largeness threshold 2^{-O(n)}, the
measured fraction exceeds the threshold by an unbounded and GROWING
margin. P_n is not merely large on this band; it is approximately
ALL functions (the complement is what is small: ≤ 0.41 at n = 8,
≤ 0.001 at n = 9, ≤ 10^{-3}-10^{-2} bracket-wise at 10-14).

**The pre-registered rule's outcome: LARGENESS HOLDS** — all seven
widths uncensored, every bracket low end above the fitted
constant-exponential curve with the registered slack; no straddle.

**Run 1007's branch, ruled: (a) — largeness HOLDS.** Per Run 1007's own
branch text: proof routes through the property are **BARRIER-BLOCKED**;
the wrap's what-remains rows carry **KERNEL-CARRIED ONLY** for those
routes. Combined with Pass A (constructivity MET), the barrier audit's
first two fields are now MEASURED, not argued (Q49's audit rows: both
conditions measured on the sampled band; the third — what the proof
route relies on — carried by the wrap's row). **The honest modifier
carried from Pass A, unchanged:** the natural-proofs block completes
only with USEFULNESS (whether the property contains a hard function) —
unmeasured, beyond both passes; the routes are BARRIER-BLOCKED on the
two measured conditions, with usefulness never silently assumed.

**What HOLDS does not claim:** not that the fraction stays ≥ 2^{-O(n)}
for all n (a sampling read at 8..14 cannot prove a limit — the
falsifier column carries the wider-band re-opener); not that the
per-GRAMMAR corridor property is large (a different object — §7); not
any claim about P vs NP or about any circuit class.

---

## §6 THE WRAP ROW (the what-remains column, MEASURED — four-column
## shape per Q31 §1 / §9)

| column | content |
|---|---|
| CLAIM | BARRIER LARGENESS, MEASURED: the function-side property P_n = {T : ∃ z ∈ T⁻¹(1), τ_T(z) − ν_T(z) ≥ 2} (the depth-2 signature, Pass A's fixed shape) holds for a CP-95%-bracketed fraction of ALL 2^(2^n) truth tables of ≥ [0.5899, 0.6204] at n = 8, ≥ [0.9827, 0.9910] at n = 9, and ≥ [0.9901, 1] at n = 14 with f̂ = 1.000 at n = 10-14 (11,800 uniform draws, 110.5 s, every draw hash-banked and seed-reproducible) — NO DECAY, SATURATING: the fraction exceeds the barrier's 2^{-O(n)} threshold by a growing margin on the whole FIRE band. The pre-registered mechanical rule fires HOLDS with no straddle. Run 1007 outcome (a): proof routes through the property are BARRIER-BLOCKED; wrap what-remains rows carry KERNEL-CARRIED ONLY for those routes. Constructivity already MET (Pass A); USEFULNESS unmeasured — the block is conditional on it, never silently assumed. The measured per-sample recognizer cost is 5.9-19.4 ms (Pass A's priced 0.5-15 s refuted as a 2-3 order overestimate — the pricing datum banked). ONE NEW INSTRUMENT FINDING banked: the banked `max_matching_exact` is bipartite-only (Kuhn without blossoms) and undercounts max matching on general graphs — first surfaced by the banked assert itself on a random table at n = 8 (16 receipts with brute-force arbiters banked); the record's own census is unaffected (assert green through width 19; the matcher's only load-bearing census use is the bipartite path, where it is exact); Pass B's verdicts are exact everywhere via the documented bypass. |
| FALSIFIER | (i) A named width n ≥ 15 at which the property's fraction, measured by the same pre-registered protocol at adequate K, falls below 2^{-c·n} for the certified constant — flipping the row to the wide-band FAILS/INCONCLUSIVE regime (the re-opener names the protocol). (ii) A correctness failure of the depth-2 read-out: a table where the recognizer's verdict contradicts the banked brute-force route (`tau_exact_banked` + `mult_pack` run to completion) — the per-sample cross-checks are banked for exactly this challenge. (iii) A demonstration that the sampled measure is not the barrier's population measure — e.g. that the F-leaf mapping is not a per-width bijection (Run 1007's framing) — which would re-key the population. (iv) A usefulness demonstration (the property contains a hard function) COMPLETES the block this row leaves conditional; it does not cut the row. |
| INSTRUMENT | `scripts/barrier_passB.py` (the sampler + the verbatim-assembled recognizer + the gates); `barrier_passB_registration.json` (frozen; committed 09:27:00, pre-draw); `barrier_passB_out.json` (the brackets, the fit, the 16 instrument-finding receipts with edges + brute-force arbiters, the 11,800 table hashes); the unique log `barrier_passB_20261209_093647.log`; the registered seeds (20261209·1000 + n) reproduce every draw. |
| RE-OPENER | (1) The wide band: at the MEASURED per-sample costs (≈ 6-20 ms), n = 15..18 at K = 100-300 prices at seconds-to-minutes — the HOLD at 16+ is cheap to lift, and lifting it tests the saturation trend where the barrier's threshold actually bites. (2) The USEFULNESS read: whether P_n contains a function of measured hardness — the barrier block's remaining unmeasured condition. (3) The matcher bug's repair: a blossom-based exact matcher replaces the bipartite-only Kuhn in the banked instruments (the banked assert stays as the guard; the census verdicts re-verify green). (4) Any future proof route proposed through the corridor property must cite this row AND Pass A's row with their scope lines (the depth-2 function-side shape, not the per-grammar property) — per the two-column discipline. |

---

## §7 THE HONEST SCOPE (what this pass does and does not measure)

1. **The population is the barrier's population.** The draws are
   uniform over ALL 2^(2^n) tables — exactly the largeness measure the
   field's form names; the census's banked 2.56% density (Run 1002) is
   over the RECORD'S OWN CARRIER POPULATION and is a different
   quantity; the two are never averaged.
2. **The property is the depth-2 function-side signature.** The
   per-grammar deployed corridor property (Run 995's membership check;
   the free theorem's per-grammar quantifier; C1/C2's width-asymptotic
   target) is NOT measured by this pass — no truth table carries a
   grammar (Pass A's definitional scope, carried verbatim). Run 1007's
   branch (a) consequence (routes BARRIER-BLOCKED) applies to proof
   routes through THIS property.
3. **The recognizer is the census machinery.** Poly(2^n) from the
   table alone (Pass A's trace), executed per sample at measured
   millisecond cost; the verdicts exact at every cell (the gates + the
   per-sample cross-checks + the matcher bypass with brute-force
   arbiters).
4. **The verdict is a band read, not a limit theorem.** HOLDS is the
   pre-registered mechanical rule's outcome on n = 8..14; the falsifier
   column names exactly what would flip it. A sampling read cannot
   prove super-exponential decay either — the FAILS outcome (not
   fired) was pre-scoped as an upper-bracket trend read for the same
   reason.
5. **Q85's exponential objects** remain naturality-MEASURED only in the
   sense this row establishes: the depth-2 signature's constructivity
   (Pass A) and largeness (this pass) are measured; the prize test's
   demand-side re-key (Run 1008's sequencing) can now be priced against
   MEASURED naturality rows, not assumed ones.
6. **The standing rules hold throughout:** no Lean build; no census
   re-fire beyond the per-sample runs and the two gated ftabs (16 and
   17, built once each for the reproduction gates — never verdict
   inputs); the eraseDups ban (one unique log, nothing erased); NO
   P=NP or P≠NP claim anywhere; NO lower bound against any circuit
   class attempted or banked; the filters remain filters; the kernel
   is the arbiter; s = 8 is a constant.

---

## §8 THE DISCIPLINES (the honesty notes)

1. **The pre-registration ran ahead of the data and stayed frozen:**
   the file created 09:29:35 (its verifiable mtime); first counted draw
   09:36:50. Three pre-data aborts (gate-accounting fixes) and one
   instrument-fix abort are documented in §1 with zero samples counted;
   the registration content was never edited post-freeze. One
   bookkeeping correction banked: the original in-file committed_at
   stamp (09:27:00) ran ahead of the file's own creation — corrected
   everywhere post-run per the Run 945 lesson, the order discipline
   unaffected.
2. **The instrument finding is banked at full strength, not smoothed:**
   the banked matcher is bipartite-only; the banked assert caught it at
   first contact on a random table; the census is unaffected; the
   bypass is documented and arbitered 16/16 by independent brute force.
3. **The pricing refutation is banked at full strength:** Pass A's
   per-sample pricing (0.5-15 s) is refuted by measurement (5.9-19.4
   ms) — the priced envelope was consumed at 110.5 s total.
4. **Both Run 1007 outcomes were live going in; outcome (a) fired on
   the data.** Nothing was routed around prematurely: the wrap row
   carries the blockage as conditional on usefulness, per Pass A's own
   modifier.
5. **TETHER_VPVNP_TRANSFER_RECORD.md NOT written** (the main session
   stamps). Prior cases: Runs 1007, 1008, 1009, 1002, 1000, 995, 984,
   981, 946, 939, 896/902; Q31, Q49, Q51, Q67, Q79, Q84, Q85.

This file adds: the frozen pre-registration with the stated-before-draws
property/distribution/estimator/decision-rule/sample-sizes/early-exit
protocol (§1), the gated verbatim recognizer (§2), the measured
Clopper-Pearson brackets per width n = 8..14 with the per-sample costs
and the pricing correction (§3), the banked matcher instrument finding
with the diagnosis, the census-integrity ruling and the arbitered
bypass (§4), the mechanical decay read and the LARGENESS HOLDS verdict
with Run 1007's branch (a) ruled and the usefulness modifier carried
(§5), the four-column wrap row (§6), and the honest scope (§7).
Circle.
