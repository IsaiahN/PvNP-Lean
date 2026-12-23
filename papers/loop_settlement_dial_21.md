# Loop settlement_dial_21: subclass-approximation FAIL (eps_app Θ(1) on all test families) + restriction-recursion FAIL (coverage identity)

Scope: Tier C frontier link, manufacture round 21. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_20 `8bb69452`, clean for our files.

DECIDES: (1) approximate general depth-d TC0 by an
ACC0[MAJ]-indep circuit (dial_03 survivor class) and estimate
by indep DP — eps_app per family, uniformity in d;
(2) restriction-recursion estimator — residual size
distribution and total runtime shape. HOURS: exact arithmetic
(banked computations reused, cited per term); one kernel
build. PRIOR: dial_03 (indep DP exact; shared-block bias
5/16), dial_13/14 (adversarial random subsets; Gaussian
biases), dial_01 (ThrTopCollapse: THR gates survive
restrictions), dial_09 (amplification Θ(√m)).

## 1. SUBCLASS APPROXIMATION: eps_app = Θ(1) on every test family (construction poly, error refused)

Candidate: C′ = indep-copy approximant — replace each shared
occurrence of a variable inside a gate by a fresh independent
copy (same marginals), making sibling subtrees disjoint ⇒ in
ACC0[MAJ]-indep class; estimate C′ exactly by dial_03 DP.
Construction is syntactic, poly(size) — runtime is not the
failure term; eps_app is:
- Shared-block family (dial_03): C′ acceptance = product-law
  value; true acceptance = shared-mixture value. Bias
  (product − true): m=101: **+0.311880**; m→∞: **5/16 =
  0.312500** (dial_03 exact computation, Cov(y_i,y_j) =
  0.077148 ≠ 0 is the mechanism). eps_app = Θ(1).
- Random-subset Maj (dial_13/14): symmetric top threshold:
  eps_app = 0 by complement symmetry (both 1/2) — recorded,
  not a pass: shifted top threshold (shift 2, n=m=16):
  true 0.406631, indep approximant Pr[Bin(16,½) ≥ 10] =
  14893/65536 = 0.227252, **eps_app = 0.179379** exact.
  Adversary chooses the shift; Θ(1) at every n by the
  dial_14 limit computation (indep limit vs equicorrelated
  limit laws differ by Θ(1) at θ≠0).
- F_nested: indep copies ⇒ gates independent Bern(p_j) ⇒
  product law: bias → 0.5 (gen_02 banked).
Recursion/uniformity: level-1 eps_app = Θ(1) already at
depth 2 on all three families; amplification through upper
Maj gates (Θ(√m)/level, dial_09) only worsens it:
E_d ≥ eps_app^{(1)} (copy-layer embedding, dial_03 pattern)
for all d ≥ 2. Uniform-in-d o(1): FAIL with exact terms
above. Search over approximants instead of the copy
construction: the copy approximant is the *natural* indep
approximant (same marginals); optimizing over indep
approximants is an unconstrained search whose runtime field
is named in §27 (`MissingLemma_SubclassApproxHyp` carries
construction cost + eps_app uniformity; both refused by the
terms above — even the best indep approximant cannot beat
the correlation gap: for shared-block, any indep C′ has
gate outputs independent ⇒ top acceptance is a product-form
value ≠ mixture value by the dial_03 computation applied to
marginals... stated for the copy approximant exactly, and
for arbitrary C′ via marginals: indep gates force
Cov=0 vs true Cov=0.077148, acceptance difference at the
computed family ≥ 5/16 − o(1) in the limit along m→∞
(sketch: any indep approximant with matching gate marginals
gives the product value; mismatching marginals moves the
product value by ≤ Σ|Δp_j|·Inf terms — the 5/16 gap is not
closable within o(1) by marginal tuning at fixed m→∞
scaling, labelled candidate-internal sketch).
Checks: 1 FAIL (eps_app Θ(1) at every (d,c) via families);
2 FAIL (exact terms); 3 FAIL (no opened subclass-approximation
theorem at this scope); 4 PASS (construction poly + DP
exact — runtime never the term); 5 PASS (§27 fields).
Disposition: **FAIL. indep is a survivor *class*, not an
approximation scheme.**

## 2. RESTRICTION-RECURSION: residual collapses (switching works) but averaging cost = coverage 4^n (FAIL)

Candidate: random restriction ρ (each var live w.p. q=k/n,
else uniform fixed bit); estimate = average over restrictions
of residual acceptance (residual estimated exactly/brute
force on k live vars, or by survivors).
Residual size distribution (candidate-internal, exact forms):
- Maj_n gate (F_repMaj): nonconstant after ρ iff
  |fixed margin| ≤ (live count): fixed margin ~ sum of
  n−k signs, std √(n−k); live count ≈k concentrated.
  Pr[nonconst] ≈ Θ(k/√n) for k=o(n) (local CLT): at
  k=n^δ, δ<1/2: →0 — switching *works* for majority gates
  (contrast dial_01 ThrTopCollapse for concentrated-weight
  THR gates, which survive: exp-weight gate residual
  nonconst prob →1 since top bit live w.p. q and dominates;
  F_nested residual after ρ: top bits live ⇒ gates survive
  with prob Θ(1) per gate — mixed picture by weight profile).
- Random-subset gates: Pr[nonconst per gate] ≈ Θ(k/√n)
  similarly (subset sums), residual circuit on k vars with
  o(m) nonconstant gates at δ<1/2.
Runtime shape (exact accounting): exact averaging over ALL
restrictions (each var live/fixed-0/fixed-1: 3^n restrictions)
with brute-force residuals costs
Σ_L C(n,|L|)·2^{n−|L|}·2^{|L|} = 4^n·poly — coverage, no
saving at any k (grouping by live set L does not help: the
2^n live sets each re-enumerate completions). Sampled
restrictions (R of them, deterministic set):
runtime R·2^k fits shape for R,k = 2^{n^δ}-scale, but
deterministic sampling error is adversarially Θ(1):
white-box adversary (dial_11 lesson) chooses C agreeing
with the estimator's sampled region on sampled completions
(≤ R·2^k ≪ 2^n points) and opposite elsewhere within
poly-size threshold form (threshold-shift family dial_11:
sampled restrictions concentrated at low weights give
estimate ≈0.42 vs true values down to 0.023 at t=10 —
exact computed acceptances). Randomized sampling is
Monte Carlo (poly, trivial — dial_11 distinction), not the
deterministic skeleton model. Checks: 1 FAIL general
(averaging term); 2 PASS-form only for residual collapse
(Θ(k/√n) nonconst prob at δ<1/2 on Maj gates — recorded,
switching itself is not the failure); 3 FAIL (no opened
deterministic restriction-averaging theorem at this budget);
4 FAIL general (coverage 4^n exact enumeration term; sampled variant
fails uniformity); 5 PASS (§27
`MissingLemma_RestrictionRecursionHyp` fields).
Disposition: **FAIL. Residual simplification is real but
averaging over restrictions costs exactly brute force;
deterministic sampling is adversarially biased.**

## DOPPLER

Cluster: approximation/recursion terms. N_before 2
(eps_app uniformity; restriction averaging cost);
N_after 2 (correlation-gap term 5/16/0.179379/0.5-limit;
coverage-identity term 4^n) — contents sharpened, count
unchanged; net 0; zoom +1 (residual distribution vs averaging
cost split); error_named yes (eps_app 0.311880 @m=101→5/16;
0.179379 exact binomial; coverage Σ_L C(n,|L|)2^{n-|L|}2^{|L|}=4^n exact
identity). ETA undefined.

## STOP

Subclass approximation: eps_app Θ(1) on shared-block
(→5/16), random-subset shifted (0.179379 exact), F_nested
(→0.5) — indep DP estimates the approximant exactly and
still errs Θ(1) vs C. Restriction-recursion: residual
switching works (Θ(k/√n)) but deterministic averaging costs
coverage 4^n / adversarial sampling bias. Both FAIL general;
survivors remain the §16 restricted classes only.
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §27 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (127 incl. three new §27 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `8bb69452` (dial_20), dial_19 `178a334d` beneath;
  finish-check tip in room report; our files only here.
- Numerics: none new (all terms banked exact values cited:
  dial_03 bias 0.311880→5/16, dial_14 random-subset true
  0.406631 vs Bin(16) tail 14893/65536=0.227252 diff
  0.179379, gen_02 nested limit bias 0.5). One corrected
  identity: exact restriction-averaging enumeration total is
  Σ_L C(n,|L|)2^{n−|L|}2^{|L|} = 4^n (not 3^n/2^n sketches).
