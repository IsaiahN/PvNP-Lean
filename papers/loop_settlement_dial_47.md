# Loop settlement_dial_47: breadth-first candidate generation + cheap ground filtering — 13 candidates / 13 classes, 1 PASS-FILTER (moment-LP depth≤2, re-confirmed), 12 FAIL with exact terms

Scope: Tier C frontier link, breadth room (parallel
generate/filter descent instead of sequential family-by-family
manufacture). No P=NP/P!=NP claim, no TC0 claim; milestone-only
labels per candidate below. HEAD check at start: tip
`e88cc297` (TC0 pipeline resource map update); dial_45 running in
sister session, dial_46 queued there (per spawning brief);
sister-owned uncommitted edits to
`lean/SettlementDialShadow.lean` + `lean/FrontierB3bMint.lean`
present in worktree at start — NOT touched this room. Python
scripts in temp (`...\Temp\opencode\dial47\`), not committed.
USER SPRINT DIRECTION (2026-12-23, mid-room): finish only the
python filter table + record; do NOT build a Lean skeleton
even for filter survivors this sprint (kernel stage deferred
to main-session decision after the dial_46 pipeline verdict;
dial_46 is the one missing ingredient — estimator object via
pipeline assembly). Complied: no Lean file in this commit
(a skeleton drafted + wrapper build queued behind the sister
slot was cancelled and the file removed before any completed
build; see Receipts). No new candidates beyond the 13 below.

DECIDES: (1) generate ≥12 estimator candidates spanning ≥6
solution classes with precise definitions (algorithm + runtime
+ error formulas); (2) cheap-filter all of them in python
(n≤18 exact enumeration) on the banked death families, with
predeclared pass rules, exact failing terms for failures;
(3) kernel-formalize only filter survivors (top ≤2) as
conditional skeletons with named fields — DEFERRED by sprint
direction (see Scope); this room stops after the record.
HOURS: derivations + one python filter campaign (31 family
instances, brute-force ground); no kernel build.
PRIOR: dial_13 (battery + random-subset adversarial costs,
selection), dial_14 (Gaussian Θ(1) bias; depth-2 moment-LP
survivor sketch; overlap dichotomy), dial_16 (equivalence web —
every general accurate field transports to `SepTC0Hyp`, so a
general PASS at filter grade would have to be rechecked against
the web; restricted passes do not transport), dial_20
(shared-block family; easy-witness exponent-sum term),
dial_21 (indep-approximant Θ(1) biases; restriction coverage
4^n), gen_02 (F_nested/F_domtail/F_exp definitions).

## 1. CANDIDATES (13 candidates, 13 classes)

Common filter circuit shape: depth-2 threshold gates
`g_j = 1[Σ_i w_ji x_i ≥ t_j]`, top `1[Σ_j g_j ≥ thr]`, x uniform
on {0,1}^n. Depth ≥3 enters by banked copy-padding unless a
candidate states composition. Runtime shape:
`Tc0RuntimeShape` (dial_01): `t(n) ≤ M·2^(n−c₀n^δ)+M`, `0<δ<1`.

- **C01 HYB-RDP** [restriction/DP hybrid]. Involvement
  `u_i = Σ_j |w_ji|`; restriction set W = top-w vars by u;
  enumerate 2^w assignments, residual counted exactly by
  sequential profile-DP; w chosen minimizing measured
  `2^w·S_res(w)`. Runtime `2^w·S_res(w)·poly`; error 0 (exact).
  Claim: general. (Dial_20 predicts the failure term
  `w + (n−w) = n` when `S_res(w)=2^{Ω(n−w)}`.)
- **C02 FOURIN-d2** [Fourier over inputs]. Each gate replaced by
  its degree-≤2 Fourier truncation (over u_i=(−1)^{x_i}); top
  threshold replaced by degree-≤3 expansion in
  z_j=(−1)^{g_j}; substitute z_j≈1−2p_j, truncate input degree
  ≤4 (products = symmetric difference of monomials); estimate =
  constant term. Runtime poly by formula (expansion ops
  counted). Error: composed tail mass beyond the truncations;
  claimed controlled by top-gate anticoncentration only.
- **C03 WALSH-r** [Walsh over gate outputs]. 
  `est = Σ_{|T|≤r} f̂_top(T)·E[Π_{j∈T} z_j]`, z_j=(−1)^{g_j},
  f̂ from FWHT of the top threshold function over gate bits.
  Runtime `Σ_{k≤r}C(m,k)·poly(n)` (moments charged). Error
  bound form `Σ_{|T|>r}|f̂(T)|`. Claim: depth ≤2.
- **C04 MOMLP-r** [moment-LP midpoint]. Factorial moments
  `S_k=E[C(Σg,k)]`, k≤r (Venn-DP cost charged as dial_14
  `exp(O(r·log(mn)))`); LP-extremal laws on {0,…,m} matching
  S_k, k≤r; midpoint of `Pr[Σg≥thr]` bounds. Error ≤ δ_r/2
  (dial_08 δ_r=Θ(1/r); dial_14 §2). Claim: depth ≤2 only
  (dial_08 recurrence `E_d=Θ(min(1,δ_r·n^{c(d−1)/2}))` at d≥3).
  Parameter rule at filter: r = round(√n) (bias), r(n)=
  ⌈n/log²n⌉ (runtime formula).
- **C05 IE-BONF** [inclusion–exclusion over top gates].
  At-least-thr Bonferroni partial sums
  `B_K=Σ_{k=thr}^K (−1)^{k−thr}C(k−1,thr−1)S_k`, K=thr+2
  (the cap is forced ≥thr); est=(B_K+B_{K−1})/2. Runtime
  `m^K·n`. Error: Bonferroni tail (measured).
- **C06 TN-BOND-χ** [tensor network / variable elimination,
  bond truncation]. Sequential elimination over vars; state =
  partial gate-sum vector; if #states > χ=48, merge states by
  rounding each coordinate to a multiple of Δ (doubling Δ).
  Runtime O(n·χ·merge scans). Error: rounding (measured).
- **C07 SUMCHK-DET** [algebraic: deterministic sumcheck].
  F(y)=E_{z∼Bern(y)}C(z) (multilinear extension); n rounds,
  messages {0,1,2} enumerated deterministically: 3n evaluations
  of F at fractional points; each evaluation is a sequential
  profile-DP over the remaining vars (gates correlated through
  z, so per-gate weight-DP does NOT apply). Runtime
  `3n·S_prof`; error 0 exact. (Filter tests the cost claim.)
- **C08 WB-ADAPT** [white-box adaptive querying /
  branch-and-bound]. Branch on max-influence var; per-gate
  output interval [lo_j,hi_j] from the partial assignment; if
  the top gate is forced, add 2^{remaining} completions and
  prune. Runtime = #nodes (= adaptive subcircuit queries on
  partial inputs). Error 0 exact. Claim: general.
- **C09 MITM-SPLIT** [meet-in-the-middle]. Split vars in
  halves; key = partial-sum vector per half-assignment
  (kA, kB distinct keys); join over key pairs.
  Runtime `2^{n/2}+2^{n/2}+kA·kB·m`; error 0 exact.
- **C10 DPLCACHE** [DPLL counting + component cache]. C08
  branching + memo on residual key (per-gate partial sum,
  threshold, sorted remaining weights; remaining count).
  Runtime = #uncached nodes. Error 0 exact.
- **C11 SMALLBIAS-256** [small-bias / PRG sample space]. At
  n=15: GF(16) trace samples `{Tr(a·α^i+b)}_{(a,b)∈GF16²}`
  (256 samples, pairwise independent); est = accepted fraction
  on samples (whole circuit per sample). Runtime 256·size.
  Adaptive-composition variant claim: per-level resampling
  (dial_09 amplification term applies at depth ≥3).
- **C12 ISO-HASH-b3** [isolation + hash buckets]. b=3 linear
  parity hashes appended to the profile-DP state (×2^b);
  exact per-bucket counts summed. Runtime = DP states with
  parity state. Error 0 exact. Claim needs bucket-conditioned
  DP ≪ 2^{n−b} (measured).
- **C13 SUBSEL** [subclass approximant + cost-model
  selection]. Approximants: indep-copy (dial_21) and
  wire-truncated proportional rescale (dial_10/gen_02);
  selector = dial_13 min predicted bound (indep always poly ⇒
  selected; both biases reported). Runtime poly. Error =
  eps_app (measured).

## 2. FILTER (predeclared rules; python, brute-force ground)

Families (31 instances; ground = exact enumeration 2^n):
repMaj (m=n copies of Maj_n, top Maj; n=9,13,15), ident (x_i
gates, top Maj; 9,13,15), thrshift (x_i gates, top thr
n/2+1+2; 9,13,15), nested (w_i=2^i, thresholds at 0.4–0.6
quantiles of 2^n, top Maj; 9,13,15), exp (same weights,
thresholds j·2^n/(m+1), top Maj; 9,13,15) + expOff (top thr
⌈0.6m⌉), domtail (w=(2^{n−1},1,…,1),
t=2^{n−1}+⌈(n−1)/2⌉, m=n copies, top Maj; 9,13,15),
randSub (m=n Maj(S_j), |S_j|=n/2+1, seed 7; n=10,12,14,16) +
randSub-shift2 variants, shared (Maj7(shared³,private³,
const1)⇔sum≥3 under Maj_{m'}; m'=3,5 ⇒ n=12,18).
Ground anchors: randSub16 acc 0.474396 (shift0) / 0.367722
(shift2); randSub12 0.474121 / 0.352295; shared5 0.683487;
domtail15 0.302368; thrshift15 0.150879; exp15Off 0.437500;
symmetric families exactly 1/2.

Predeclared rules (script header, written before the run):
exact counters PASS iff runtime-proxy log2 ≤ n−√n at the
largest tested n on ALL claimed families; bias estimators PASS
iff max|bias| at largest n ≤0.06 and non-increasing in n
(largest ≤ smallest +0.01), plus for growing-parameter
candidates bias decreasing in r at fixed n and the
r(n)=⌈n/log²n⌉ formula-runtime ≤ n−n^{1/2} at n=256
(formula extrapolation, labelled). Estimator-internal moments
(C03/C04/C05) use brute gate-output moments ONLY as the
filter's stand-in for the charged moment computation.

### Verdicts (exact terms)

| cand | class | verdict | exact failing / passing term |
|---|---|---|---|
| C01 HYB-RDP | restriction/DP | **FAIL** general | patched min cost = 2^n on randSub at every n=10,12,14,16 (w*=n endpoint, log2cost slope exactly 1.000); ident15 log2cost 15.00 > bound 11.13. Restricted passes: repMaj15 w*=0 cost 136; domtail15 w*=1 cost 240 |
| C02 FOURIN-d2 | Fourier-in | **FAIL** | domtail15 bias **+1.068774**; randSub14s0 +0.442991 |
| C03 WALSH-r | Walsh-top | **FAIL** | domtail15 bias +1.025601 (r=3,4) → **−1.582502** (r=6) (oscillating, not decreasing); randSub16s2 r6 −0.263311. (Implementation self-check: full-degree r=m reproduces truth exactly on tested families — the truncation itself fails.) |
| C04 MOMLP-r | moment-LP | **PASS-FILTER, depth≤2 restricted** | max\|bias\| over 31 instances at r=round(√n) = **0.039762** (randSub10s2, smallest n); largest-n: randSub16s2 −0.004588, thrshift15 +0.022964, shared5 −0.006729, nested15 −0.000014; r-sweep randSub16s2: r3 +0.011478, r4 −0.004588, r6 −0.005571; formula log2cost(1024, r=11)=231 ≤ 992. Depth≥3: FAIL by dial_08 recurrence (banked, not re-measured) |
| C05 IE-BONF | incl–excl | **FAIL** | repMaj15 bias **+10224.000000** at K=thr+2=10 (Bonferroni partial-sum magnitude ~C(m,thr) scale); runtime m^K·n = 15^10·15 |
| C06 TN-BOND-χ | tensor | **FAIL** | ident bias **−0.500000** at n=9,13,15 (χ=48); randSub16s0 −0.474396 (estimate 0) |
| C07 SUMCHK-DET | algebraic | **FAIL** | randSub16s0 cost 6,291,360 (log2 22.58 > bound 12.00); measured equivalence: eval cost = profile-DP states (2^k on randSub), so SUMCHK collapses to dial_13 weight-DP cost, not a new tractable class |
| C08 WB-ADAPT | white-box adaptive | **FAIL** general | randSub16s0 nodes 28229 (log2 14.78 > 12.00; last segment slope ≈0.94); ident15 nodes 25704. Restricted: nested/exp nodes = 3 |
| C09 MITM-SPLIT | meet-in-middle | **FAIL** general | randSub16s0 cost 1,049,088 (keys 256×256); ident15 cost 491,904. Restricted: domtail15 cost 2270 |
| C10 DPLCACHE | DPLL+cache | **FAIL** general | randSub16s0 nodes 28229 = C08 (cache buys nothing on dense primal graph); ident15 = C08. Restricted: domtail15 nodes 73 (cache 73), repMaj15 nodes 80, shared3 nodes 211 |
| C11 SMALLBIAS-256 | small-bias | **FAIL** general | thrshift15 bias **−0.119629** (est 0.031250 vs true 0.150879); exact 0 on symmetric n=15 families (repMaj/ident/nested/exp) — symmetry, not accuracy |
| C12 ISO-HASH-b3 | isolation+hash | **FAIL** | randSub16s0 cost 131070 (log2 17.00 > 12.00; 131070 = 2^17−2 scale: parity-state DP ≫ 2^{n−b}·poly) |
| C13 SUBSEL | subclass-select | **FAIL** | selected (indep) bias randSub12s2 **−0.279297**; trunc variant domtail15 +0.197632 — both approximants fail, selector cannot fix (dial_21 terms reproduced at small n) |

Pass rate: **1/13 ≈ 7.7%** (C04 only, depth≤2 restricted —
the dial_14 survivor re-confirmed by an independent breadth
filter; no new survivor class emerges). Every FAIL above is
by a measured exact term on a banked death family, not by
absence of proof.

## Appendix A. Largest-instance numbers (bias = est − true)

Bias estimators at the largest instance of each family type
(`r` = round(√n) rule; IE at K=thr+2; FOURIN d2, run only
n≤15, hence `—` at n=16/18; SMALLBIAS only n=15):

| instance (true) | MOMLP(r) | WALSH(r) | WALSH(r6) | IE(K) | FOURIN | TN-χ48 | SUBSEL-indep | SUBSEL-trunc | SMALLBIAS |
|---|---|---|---|---|---|---|---|---|---|
| repMaj15 (0.500000) | +0.0000 | +0.0000 | +0.0000 | +10224.0000 | +0.0000 | +0.0000 | +0.0000 | +0.0000 | +0.0000 |
| ident15 (0.500000) | −0.0000 | +0.0000 | +0.0000 | −0.7793 | +0.0000 | −0.5000 | +0.0000 | +0.0000 | +0.0000 |
| thrshift15 (0.150879) | +0.0230 | +0.0000 | +0.0000 | −0.8285 | +0.0000 | −0.1509 | +0.0000 | +0.0000 | −0.1196 |
| nested15 (0.500000) | −0.0000 | +0.0001 | −0.0001 | +8258.2559 | +0.0001 | +0.0208 | −0.0000 | +0.0000 | +0.0000 |
| exp15Off (0.437500) | +0.0150 | −0.5005 | +0.4814 | +602.4375 | +0.3301 | +0.0208 | −0.1692 | +0.0000 | +0.0000 |
| domtail15 (0.302368) | +0.0000 | +1.0256 | −1.5825 | +6182.8242 | +1.0688 | +0.0000 | −0.2501 | +0.1976 | −0.0211 |
| randSub16s0 (0.474396) | +0.0045 | −0.5193 | +0.6977 | +4244.9170 | — | −0.4744 | −0.0726 | −0.1748 | — |
| randSub16s2 (0.367722) | −0.0046 | −0.2904 | −0.2633 | +253.9149 | — | −0.3677 | −0.2627 | −0.1550 | — |
| shared5 (0.683487) | −0.0067 | −0.0346 | +0.0000 | −0.9872 | — | −0.2415 | +0.0910 | +0.0000 | — |

Exact-counter costs at the same instances (HYB patched;
shared5 n=18 beyond the n≤16 counter cap):

| instance | HYB cost | WB nodes | DPCACHE nodes | MITM cost | ISO cost | SUMCHK cost |
|---|---|---|---|---|---|---|
| repMaj15 | 136 | 25740 | 80 | 1464 | 797 | 6075 |
| ident15 | 32770 | 25740 | 25740 | 491904 | 65530 | 2.949e6 |
| thrshift15 | 32770 | 16020 | 16020 | 491904 | 65530 | 2.949e6 |
| nested15 | 32770 | 3 | 3 | 491904 | 65530 | 2.949e6 |
| exp15Off | 32770 | 9 | 9 | 491904 | 65530 | 2.949e6 |
| domtail15 | 240 | 12870 | 73 | 2274 | 1338 | 1.08e4 |
| randSub16s0 | 65540 | 28230 | 28230 | 1049088 | 131070 | 6.291e6 |
| randSub16s2 | 65540 | 26230 | 26230 | 1049088 | 131070 | 6.291e6 |

## 3. KERNEL STAGE — DEFERRED (sprint direction)

No Lean skeleton this sprint, even for the sole filter
survivor C04 MOMLP. Kernel formalization of C04 (conditional
`BreadthMomLpHyp`-style skeleton with the named
`accurate_depth_two` field) is deferred to a main-session
decision after the dial_46 pipeline verdict (estimator object
via pipeline assembly). A draft skeleton was written to
`lean/SettlementBreadthShadow.lean` and its wrapper build
queued behind the sister slot before the sprint direction
arrived; the build was cancelled by this room before
completion (no EXIT=0 claimed, no axioms printed) and the
file removed — nothing from it is committed. Depth≥3 composed
estimator remains out of scope in any case (dial_08
recurrence).

## DOPPLER (breadth metrics)

Candidates generated: **13** (target ≥12 ✓). Distinct classes
covered: **13** (target ≥6 ✓): restriction/DP, Fourier-in,
Walsh-top, moment-LP, inclusion–exclusion, tensor-network,
algebraic-sumcheck, white-box-adaptive, MITM, DPLL-cache,
small-bias, isolation-hash, subclass-select.
Filter pass rate: **1/13 ≈ 0.077**. Family instances tested:
31 (8 family types × sizes/shifts), exact ground by brute
force. N_before 2 (sequential manufacture pace: one candidate
family per room, dial_01–21; breadth outcome unknown);
N_after 2 (breadth pass rate measured 1/13 with the sole pass
a re-confirmation of the banked dial_14 depth-2 term;
12 exact failing terms banked in one room); net 0 by count,
contents replaced (sequential-rate term → breadth-rate term);
zoom +1 (room level → portfolio level); error_named yes
(every FAIL ends on a measured exact term in §2); ETA
undefined. Reading: breadth-first filtering reproduces, in one
room, the dial_01–21 verdict pattern — the depth-≤2 moment
term is the only filter survivor among 13 independently
generated classes, which is evidence *about the portfolio*
(not a theorem) that the remaining open term is the single
general accurate field of the dial_16 web tested here from
13 directions.

## STOP

Breadth sweep complete: 13 candidates / 13 classes generated
with precise definitions; 1 PASS-FILTER (C04 MOMLP, depth≤2
restricted, MILESTONE-ONLY — re-confirmation of dial_14, not a
new class), 12 FAIL with exact measured terms (§2 table).
Kernel stage deferred by sprint direction (no skeleton;
decision after dial_46 pipeline verdict). No P=NP/P!=NP claim.

## §Receipts

- Build: NONE this sprint (sprint direction). Disclosure: a
  standalone skeleton build via wrapper
  (`-Owner settlement-dial47`) was queued behind the sister
  slot (`settlement-dial`), reached BUILD-START after the
  sister released, and was cancelled by this room on receipt
  of the sprint direction before completion (wrapper exit
  −1 from the cancellation, no EXIT=0, no olean kept, draft
  file removed). No Lean claim of any kind is made.
- Numerics: python campaign in temp
  (`dial47/breadth_filter.py`, `results.json`, `hyb_fix.py`):
  ground acceptances and all biases/costs quoted in §2 are
  from that run. Disclosed attempts/bug-fixes during the
  campaign: (1) first run killed — unused joint-moment
  computation made MOMLP/IE rejectorily slow (no numbers
  taken from it); (2) WALSH sign/scale bugs found by the
  full-degree exactness self-check (fixed; self-check then
  exact); (3) IE cap corrected K=thr+4→thr+2 before the
  recorded run (thr+4 at m=10 was trivially exact — a
  filter-design bug, caught pre-run); (4) HYB residual-cost
  proxy bug (0 at w=n) + involvement weighting fixed in the
  disclosed patch pass `hyb_fix.py` (all other candidates'
  numbers unchanged from the main run); (5) verdict-print
  crash on SMALLBIAS dict shape after results.json was
  written (verdicts recomputed from results.json; no
  recomputation of estimators).
- HEAD: start `e88cc297`; sister uncommitted edits to
  `lean/SettlementDialShadow.lean` /
  `lean/FrontierB3bMint.lean` untouched; this room's files:
  this record only (scripts uncommitted in temp, per brief).
