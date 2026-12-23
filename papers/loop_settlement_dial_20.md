# Loop settlement_dial_20: easy-witness estimator (compresses nested/replicated, forced w=n−O(1) adversarial) + wire-truncation composition stall term

Scope: Tier C frontier link, manufacture round 20. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_19 `178a334d`, clean for our files.

DECIDES: (1) easy-witness (Murray–Williams analogue) estimator
— witness length, verification/counting cost, family tests;
(2) dial_10 truncation ∘ dial_09 PRG composition retry at
c ≥ 2. HOURS: derivations + exact family arithmetic (banked
values, no new numeric pass needed beyond cited computations);
one kernel build. PRIOR: dial_11 (white-box support escapes),
dial_13 (adversarial random-subset Maj: patterns/DP/profiles
exp), dial_10 (truncation flips), dial_09 (HHTT wire budget).

## 1. EASY-WITNESS ESTIMATOR: survivor on nested/replicated families; adversarial family forces w = n − O(1)

Candidate (precise): choose a witness variable set W
(|W| = w) whose assignment makes residual completion-counting
DP-tractable (residual components small / disjoint / profile
classes §§8–12); enumerate all 2^w witness assignments,
verify consistency (evaluate gates determined by W), count
completions by DP, aggregate. Runtime = 2^w · poly(size) +
witness-search cost (search for W itself: named in §26 field
`boundedWitness` guard — construction of W is part of the
estimator runtime, charged inside `fast`).
Family tests (exact terms):
- F_repMaj^d: w = 0 (residual = Maj_n counting by binomial
  tail, poly). Runtime poly. PASS trivially (same collapse
  as dial_11/12).
- F_nested (exp-weight nested thresholds on scalar
  S = Σ2^i x_i): witness = top t bits of S (t = n^δ):
  residual S-range is an interval of length 2^{n−t}; each
  nested gate's completion count given witness = interval
  lengths past its threshold — O(m) arithmetic per witness.
  Runtime 2^{n^δ}·poly ≪ budget. PASS on this family
  (witness length n^δ, verification O(size)).
- Random-subset Maj (dial_13 adversarial): residual
  tractability requires breaking the primal graph (vars
  co-occurring in a gate) into small components. Random
  (n/2)-subsets ⇒ primal graph dense (every pair co-occurs
  w.h.p., dial_13): removing any w ≤ n−τ variables leaves a
  dense graph on n−w variables whose profile/DP state count
  is 2^{Ω(n−w)} (dial_06 injectivity / dial_13 treewidth
  terms). Total cost 2^w · 2^{Ω(n−w)} minimized at endpoints:
  w=0 (2^n) or w=n−O(1) (enumeration 2^n) — **no witness
  length beats brute force by more than poly factors**:
  exact failing term `w + (n−w) = n` exponent sum, min over w
  is 2^n·poly. Witness compression (Murray–Williams) fails
  here because easy witnesses exist for SAT *satisfaction*
  (one assignment) but acceptance *counting* needs the full
  profile distribution, which random overlaps make rigid.
Checks: 1 PASS-restricted (F_repMaj, F_nested at every
(d,c) in class); 2 PASS-restricted (exact aggregation);
3 FAIL general (no opened easy-witness lemma for acceptance
counting at depth ≥3; Murray–Williams is SAT-witness
existence for their algorithm, not counting);
4 FAIL general (exact term above on adversarial family),
PASS restricted families; 5 PASS (§26
`EasyWitnessEstimatorHyp` + refused general field
`MissingLemma_EasyWitnessHyp.accurate`).
Disposition: **conditional survivor on witness-compressible
families (nested/replicated), MILESTONE-ONLY; general FAIL.**

## 2. WIRE+TRUNCATION COMPOSITION RETRY (M2 stall revisit): stalls exactly at W ≤ n/2 (flip 1/2)

Composition: truncate general size-n^c circuit to total
wires ≤ n^{1+δ(d)} (dial_10), then PRG-estimate truncated
circuit (dial_09 HHTT, error 2^{−n^δ}). Budget arithmetic
(dial_10, recalled): uniform allocation gives per-gate kept
wires `W ≈ n^{1+δ−c}`.
- c ≥ 2: W ≤ n^{δ−1} ≤ 1 for δ=δ(d)<1: truncation keeps ≤1
  wire per gate. Exact term (already dial_10, banked):
  W=1 kept wire on Maj_n with threshold (n+1)/2 ⇒ truncated
  gate ≡ 0 ⇒ flip = Pr[Maj_n=1] = **1/2 exactly**.
- c = 1: W = n^δ < n/2 for large n (δ(d) ≤ 1/2 schematic):
  same threshold argument: kept sum ≤ W < (n+1)/2 ⇒
  truncated Maj gate ≡ 0 ⇒ flip = 1/2 exact (dial_10 values:
  W=10/50 at n=101 both exactly 0.500000).
- Reordering objection answered: truncation keeps
  largest-|w| wires; equal weights (Maj gates) are
  reorder-invariant — no ordering saves the σ-ratio
  (dial_10: σ_D/σ_S = √((n−W)/n) → 1). Decay-profile gates
  (geometric/poly α>1/2 with exponent condition) are exactly
  dial_10's survivor class and compose fine there — the
  composition adds nothing beyond dial_10+09 separately:
  survivors compose, generality does not extend.
Recurrence: truncation τ_ℓ = Θ(1) at level 1 for Maj gates
(flip 1/2), amplified Θ(√m) per level (dial_09/10) ⇒ E_d =
Θ(1) at every d ≥ 2, every c ≥ 1. Checks: 1 FAIL general
(exact term above); 2 FAIL general (τ=Θ(1) composed);
3 FAIL (HHTT applies only post-truncation; truncation error
is the refusal); 4 PASS-conditional (runtime fits iff
truncation error term absent — decay class, dial_10);
5 PASS (§26 `MissingLemma_WireTruncCompositionHyp.accurate`
refused field + construction
`prgTc0Estimator_of_wireTrunc` skeleton transport).
Verdict: **composition stalls exactly at W ≤ n/2 ⟹ flip
1/2**; M2 wire stall (dial_17) is not circumvented by
truncation, because truncation error replaces the wire-budget
term with an equal-or-larger acceptance term on equal-weight
gates. No P=NP/P!=NP claim.

## DOPPLER

Cluster: witness/composition terms. N_before 2
(easy-witness counting field; truncation∘PRG composition);
N_after 2 (witness-length exponent-sum term w+(n−w)=n;
W≤n/2 flip-1/2 term) — contents sharpened; net 0; zoom +1
(witness compression vs residual profiles); error_named yes
(2^n total on adversarial family; flip 0.500000 exact).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §26 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (124 incl. four new §26 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `178a334d` (dial_19); finish-check tip in room
  report; our files only in this commit.
- Numerics: none new (all terms banked: dial_10 Maj flip
  0.500000 exact at W=10/50 n=101; dial_13 adversarial
  pattern/DP/profile terms; dial_11/12 pattern counts).
