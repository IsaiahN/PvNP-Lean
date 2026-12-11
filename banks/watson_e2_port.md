# THE E2-EXTENDED C PORT: BUILT, WIRED, ACCEPTANCE-GATED (the fire handoff's first step, revised by the verdict-side pass)

Mode: grounded (every byte-identity below is a checked gate result
against banked rows and the census's own fail rows, re-runnable from
the banked banks and the logs; the timing rows are this machine's
today rates, disclosed as such).
Date: 2026-12-11. Two passes: the NARROW pass (the scan-only port,
Run 1176 branch (a)'s first step, frozen in
e2_port_registration.json) and the EXTENDED pass (the revision
banked in watson_24_engine.md + engine24_out.json, frozen in
e2_port_ext_registration.json BEFORE any measurement). One question,
one loop chain per pass.

Constraints held: the build is NOT the fire (the 24 census did not
launch in either pass; the fire decision is the main session's; the
w22 merge freeing the cores is the fire's other gate); no existing
watson_*/posts file edited; no existing .py file edited (both
harnesses are NEW files; scan_engine_c.c is the build's own artifact,
extended in place by the revised scope); unique logs e2_port_*.log in
Temp/opencode; no P=NP or P!=NP claim anywhere; no lower bound
against any circuit class; no em-dashes.

---

## THE QUESTION (single)

Does the E2-EXTENDED C port (the C cascade scan AND the C bitset
verdict engine) pass the revised gates R1a'-R1e' byte-identically -
including the 400-row fail-row anchor against the census's own fail
rows - and what do the measured C scan class, the measured C
fail-verdict mean and the assembled 24 envelope land at against the
pre-registered fire conditions?

ANSWER: ALL GATES GREEN; ALL FOUR FIRE CONDITIONS HOLD. The
measured C scan class 48.237M probes/s (the fire floor was 5M); the
measured C fail-verdict mean 0.819 ms (the fire ceiling was 15 ms;
the Python anchor was 211.3 ms); the assembled 24 envelope 1.22-1.77
h, central ~1.5 h (the fire ceiling was 8 h). THE 24 CENSUS IS
FIRE-READY AT THE MEASURED ENVELOPE, PRICED AND NOT FIRED.

## THE EXTENDED PORT'S ARCHITECTURE

ONE C module, scripts/scan_engine_c.c -> scripts/scan_engine_c.dll
(zig cc -O2 -shared; the ziglang 0.17.1 PyPI toolchain, the disclosed
build route; no system compiler on PATH), two entry points:

1. cascade_run(n, K, zi, comp, bf, max_size, out_own, out_msk,
   out_probes, out_gathers, out_nlists) - the scan side: the EXACT
   pruned_cascade_chunk semantics per carrier (the candidate
   expansion, skip A before the probe count, the probes counted
   post-A pre-domination, skip B's domination subset tests against
   the carrier's accumulated minlist, the f-gather, the frontier
   rebuild); integer-only; the minlist emitted (chunk-owner, mask)
   carrier-major and re-sorted by the wrapper on the (owner, mask)
   key.

2. verdict_chunk(n, K, ml_msk, ml_off, s1, out_tau, out_nu, out_H,
   out_m, out_tm, out_path) - the verdict side (the E2-EXTENDED
   scope): the banked verdict engine in bitset form, the minlist
   masks consumed in the CALLER's order ('asc' = mask-ascending, the
   23 census leg's convention; 'pc' = (popcount, mask), the PATH N
   convention); the m==0/1/2 fast paths; the all-2-element branch
   (2-coloring bipartite test; bipartite: H = the true max matching
   via Kuhn's algorithm, value-identical to the banked corrected
   helper max_matching_exact_fixed = set_pack_exact of the edges;
   non-bipartite: greedy_pack/greedy_hit with the tie-breaks
   replicated exactly, then on greedy-disagree H = set_pack_exact
   B&B in uint32 bitsets and tau_multi = min_vertex_cover_exact B&B);
   the mixed-size branch (greedy_pack/greedy_hit, on
   greedy-disagree H = set_pack_exact and tau_multi = the min
   hitting-set size: found -> exact-mixed, none -> FAIL-noHS with
   tau = s1+H+1 and tau_multi = None (the C sentinel -1)); path
   codes 0-7 mapped back to the banked labels by the wrapper.

THE DETERMINISM CLAUSE (banked, and REQUIRED to be exact): the
exact set-machinery VALUES (max disjoint subfamily, min hitting set,
min vertex cover, max matching) are mathematically unique integers,
so the C searchers may prune differently from the Python provided
the returned integers are the exact ones; the ORDER-SENSITIVE pieces
are replicated exactly: greedy_pack's stable len-sort first-fit and
greedy_hit's first-occurrence first-max tie-breaks, because the path
LABEL depends on them. One subtlety turned out decisive and is
banked as an instrument note: the banked greedy_hit iterates
set(m) - CPython's small-int set slot order, NOT ascending - so the
C replicates the CPython set order for a set built from the
ascending position tuple (table 8 -> 32 -> 128 over this domain,
hash(x) = x, the probe sequence i = (5i+1+perturb) & mask with
perturb >>= 5, the resize at fill*5 >= mask*3 rebuilding in
old-slot order; the emulation validated against the real set() on
20,492 domain cases, 0 mismatches, before the port). The gate that
caught it: R1b' n=14's per-carrier comparison (the first runs
mismatched on 614, then 25, then 1, then 0 - each divergence a
distinct defect, named and fixed: an unreserved scratch pointer in
greedy_pack; the vd_hm block sized by the distinct-position COUNT
while indexed by the raw position VALUE; the position extraction
mapped mask bit b to position b (identity) where flip_to_positions
gives n-1-b, which preserves all values but REVERSES the within-set
element order the greedy tie-break consumes).

What stays Python: the prelude (width_prelude verbatim), the chunk
caps (K_CAP=1024), the wave law, the canonical orders, the banking,
the JSONLs and the gates. bf consumed zero-copy as uint8.

## THE REVISED GATES, RUN IN ORDER (all green)

R1a' the full-ftab byte-compare, widths 14, 15, 16, 23, 24 (the
banked f's table vs a fresh-namespace verbatim transcription
f_n_tr): EQUAL at all five widths (the narrow pass, e2_port log
e2_port_20261211_072318.log).

t1 the census-conditions scan class (the pass-1 8,001-carrier stride
sample at n=23, depth 4, run beside R1a'): the per-carrier probes
asserted EQUAL to the Python cascade's BEFORE any timing was read
(51,273,428 both sides); the C wall 1.063s vs the Python 33.133s;
THE MEASURED C SCAN CLASS 48.237M probes/s (x31.2 over the same
Python cascade on the same sample; x27.5 over the standing 1.756M/s
all-in class). FIRE CONDITION (ii) >= 5M probes/s: GREEN.

R1b' the 14-16 full populations (58,287 carriers), full depth:
- scan-side (the narrow pass): the C scan minlists byte-identical
  to the banked PATH N in the canonical (popcount, mask) order on
  every carrier; the PATH N reference re-run this pass (probes
  30,493,360 / 126,190,640 / 519,201,432 == the banked rows; fail
  18 / 76 / 279 == the banked rows); the aggregates (fail,
  satisfied, multi, ge3, the path and size histograms) equal to the
  banked q67_band_out.json rows.
- verdict-side (the extended pass): the C VERDICT ENGINE on every
  carrier vs the banked Python verdict on the same (pc)-ordered
  minlists: 8,124 + 16,554 + 33,609 carriers, MISMATCHES 0; the
  banked fail-cell rows at each width re-checked against the C
  verdicts (18 / 76 / 279 OK, 0 mismatched); the C-verdict path and
  size histograms and the counts EQUAL to the banked rows.
- the probes convention, named to prevent a future misread: the
  banked rows' probes are the PATH N UNPRUNED convention; the
  port's currency is the pruned-cascade convention (post-A,
  pre-domination), per-carrier-anchored against the Python cascade
  by the narrow pass's t2 (equal True, all three widths:
  22,459,047 / 90,648,904 / 365,164,116) and re-asserted here as a
  cross-run determinism check.

R1c' the 20-22 sampled cells at the banked depths (20:6, 21:4,
22:4), 1,001 + 1,001 + 1,003 cells: minlists and per-carrier probes
byte-identical vs the banked PATH R engine re-run on the same cells
this pass; the C verdict byte-identical to the banked Python verdict
on the same mask-ascending minlists; the q71 scaled candidates
reproduced (tau = nu at all five); the banked fail-cell rows 0
mismatched.

R1d' THE FAIL-ROW ANCHOR (the central revised gate): a
deterministic stride of 400 rows from the census's own
scan_rewrite_leg_fails_n23.jsonl (the pass-3 form verbatim: dedupe
by z -> 132,459 unique fail carriers; stride 331; the sample path
mix 387 FAIL-noHS + 13 FAIL-nonbipartite), minlists re-derived with
the C cascade at census depth 4 (byte-equal to the Python cascade's
on all 400), verdicts from the C VERDICT ENGINE with per-call
timing:
- CORRECTNESS ANCHOR: 400 of 400 reproduce the banked row EXACTLY
  (tau, nu, H, m, path). MISMATCHES 0.
- THE MEASURED C FAIL-VERDICT MEAN 0.819 ms (median 0.093, p90
  1.038, p99 19.587, max 51.855 ms; by path: FAIL-noHS 0.844 ms
  mean, FAIL-nonbipartite 0.058 ms). The Python pass-3 anchor was
  211.3 ms mean: THE MEASURED SPEEDUP x258. The top 10 percent of
  the C fail verdicts pay 82.6 percent of the fail wall (the tail
  keeps its shape).
- the batch form cross-check: 400 carriers in one C call =
  332.1 ms total = 0.830 ms/call amortised (the per-call and batch
  forms agree; the ctypes marshalling is not the cost).
FIRE CONDITION (iii) <= 15 ms: GREEN (0.819 ms).

R1e' the 23-window tier-satisfied sample (the calibration
protocol's rng(1915) choice of 300 satisfied accepted carriers at
n=23, census depth 4): the C verdict vs the banked Python verdict
MISMATCHES 0 (tau, nu, H, m, tau_multi, path). The C per-path means
on the sample: greedy-agree 0.119 ms (n=148), bipartite 0.042
(n=25), exact-mixed 1.302 (n=17), nonbipartite-equal 0.042 (n=2),
le2/no-multis ~0.04-0.06.

The census-conditions C-verdict ledger (the extra measurement, the
pass-1 8,001-carrier sample verbatim): the C cascade minlists
re-derived (51,273,428 probes == the banked pass-1 total); the C
engine re-verdicted ALL 4,825 ge3 calls of the banked pass-2 ledger:
MISMATCHES 0 on (tau, nu, m, path); the rates reproduced (multi
0.6359 vs the banked 0.636; ge3 0.6030 vs 0.603; the sample fail
share 0.0286 vs the banked 0.0286; the census's own 0.028843 is the
fire's threshold row and does not move). The C per-path means at
census conditions: bipartite 0.045 ms, greedy-agree 0.065,
exact-mixed 0.509 (n=421), FAIL-noHS 2.382 (n=222), nonbipartite
-paths ~0.04; the ge3 mixture mean 0.208 ms per call, 0.162 ms
amortised in batch.

## THE ASSEMBLED 24 ENVELOPE (the MEASURED terms; both brackets; the conservative one adjudicates)

- the scan term: the banked 24 probes projection 6.2-9.5e10 at the
  MEASURED class 48.237M probes/s = 0.36-0.55 h.
- the fail term: the floor > 266,595 to the expectation 298,000
  fails at the MEASURED C fail mean 0.819 ms = 0.06-0.07 h.
- the satisfied term: 5.25M ge3-satisfied carriers at the MEASURED
  C per-path means under the measured path mix (the bulk mean
  0.063 ms; the exact-mixed mean 0.509 ms at its banked rate band
  1.9-9.2 percent of ge3) = 0.10-0.15 h.
- the aux term (banked, not re-measured): the ftab build ~2 min,
  the calibration ~5 min, the completion budget 1800s, the receipts
  ~15 s, the Lean module minutes = 0.7-1.0 h.
ASSEMBLED: 1.22-1.77 h, CENTRAL ~1.5 h. FIRE CONDITION (iv) <= 8 h:
GREEN - and the envelope lands at the BOTTOM of the E2-EXTENDED
pricing's 1.2-6.5 h band (the priced central was ~2-3 h; the
measured bitset forms beat the priced proxy model: the fail mean
2-15 ms priced, 0.819 ms measured; the exact-mixed 0.5-2 ms priced,
0.509 ms measured).

## THE FIRE-READINESS STATUS

THE 24 CENSUS: FIRE-READY AT THE MEASURED ENVELOPE, PRICED AND NOT
FIRED. All four pre-registered fire conditions hold measurably:
(i) the gates R1a'-R1e' green, byte-identical, including the
400-row fail-row anchor and the path LABEL; (ii) the measured scan
class 48.237M probes/s >= 5M; (iii) the measured fail-verdict mean
0.819 ms <= 15 ms; (iv) the assembled envelope 1.22-1.77 h <= 8 h
(so the 6-8 h session-guard rider does not engage). The fire itself
is the main session's office; the w22 merge freeing the cores is
the fire's other gate; nothing in this pass launches the census.

## WHAT I DO NOT KNOW, CARRIED

- the reconciliation residual (~1.4-2x between the census-era walls
  and the measured rates) stays UNRESOLVED and is now MOOT for the
  window decision: even the CENSUS-IMPLIED (optimistic) bracket of
  the old pricing sat inside the window, and the measured envelope
  1.22-1.77 h leaves ~4.5x headroom to the 8 h ceiling on the
  conservative bracket alone.
- the C timings are this machine's today rates (the
  substituted-habitat lesson, Fig 11 :70): they prove the wiring
  class and price the envelope; the census's own wall is the fire's
  measurement.
- the 24 inputs remain projections (the accepted 9,242,857; the
  probes 6.2-9.5e10; the fails 296k-298k against the floor
  266,595); the census itself is the measurement.
- the C exact-mixed and FAIL-noHS tails are bounded (the measured
  max 51.9 ms on the anchor's worst carrier) but the 24 census's
  own worst carriers could exceed it; the wave law's per-call
  checkpointing rides as banked.
- the narrow pass's t2 scan-only speedups (x31-x51 over the Python
  cascade on the 14-16 full populations) are the scan side's own
  gated speedups; they are NOT the all-in census speedup (the
  verdict side is now also in C, so the all-in is HIGHER; no
  all-in number is claimed - Fig 1 :22's lesson stays banked).

## SOURCES

- scripts/scan_engine_c.c (the extended C module: cascade_run +
  verdict_chunk + verdict_free; read in full), scripts/scan_engine_c.dll
  (zig cc, 231,936 bytes)
- scripts/e2_port_gates.py (the narrow pass's harness, run in full,
  ALL GATES GREEN) + scripts/e2_port_gates_ext.py (the extended
  pass's harness, run in full, ALL REVISED GATES GREEN)
- e2_port_registration.json (the narrow frozen pre-registration) +
  e2_port_ext_registration.json (the extended frozen revision,
  written BEFORE any measurement)
- e2_port_out.json (the EXTENDED bank: the gate results, the
  timing rows, the fire conditions) + e2_port_narrow_out.json (the
  narrow bank, preserved)
- Temp/opencode/e2_port_20261211_072318.log (the narrow pass) +
  e2_port_20261211_080449.log (the extended pass) +
  e2_port_ext_fail_calls_*.jsonl (the 400-call anchor ledger)
- the banked anchors consumed: q67_band_out.json, q61_cap_out.json,
  q71_scaled_out.json, scan_rewrite_leg_fails_n23.jsonl,
  engine24_verdict_calls.jsonl, wf_v3_attempt.py (the ftab),
  scan_rewrite_engine.py (the Python cascade + the prelude),
  q67_band.py (the banked verdict engine)
- scripts/e2_ext_smoke.py (the pre-gate smoke test: 3,500 carriers
  at n=14 full depth and n=23 census depth 4, C vs Python verdicts
  0 mismatches after the four debugged defects)

NO P=NP OR P!=NP CLAIM ANYWHERE. No lower bound against any circuit
class. The filters remain filters. Circle.
