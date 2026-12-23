# Loop settlement_dial_13: meta-estimator selection — battery passes family-wise, random-subset adversarial family defeats all three methods

Scope: Tier C frontier link, manufacture round 13. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_12 `87145601`, clean for our files.

DECIDES: (1) formalize method selection among pattern
enumeration (dial_12), weight-DP counting, and summary/profile
DP (dial_05/06) with cheap structural cost bounds and runtime
≤ min-cost + overhead; (2) evaluate the composed estimator on
the full banked hard-family battery, or exhibit an adversarial
family where all three methods are exponential simultaneously.
HOURS: derivations + exact counts (recomputed); one kernel
build. PRIOR: dial_12 (patterns), dial_05/06 (profiles),
dial_08 (§8 DP classes), gen_02 (F_nested/F_domtail/F_exp).

## 1. SELECTION THEOREM (conditional, kernel §19)

Methods and computable upper bounds (all poly(size)-computable
criteria; overhead = hashing distinct subcircuits + greedy
ordering + read-set scans, poly(size)):
- Pattern: `U_pat = 2^{#distinct gate functions}` (syntactic
  distinct-subcircuit count; actual #patterns ≤ 2^{distinct}).
  Refined: if all level-1 weight vectors are proportional
  (common scalar sum; nested detection poly), patterns are
  prefixes ⇒ `U_pat = m+1`.
- Weight-DP: sequential DP over inputs/gates with frontier
  state = partial gate sums + decided counts; bound
  `U_DP` from greedy (min-fill) ordering width w:
  states ≤ (n+1)^{w+1}-grade bound (actual ≤ bound for the
  chosen ordering's DP).
- Profile: `U_prof = ∏_b min(2^{s_b}, ∏_j(|A_{bj}|+1))` over
  shared blocks (dial_07 bounds (i)).
Selection: run the method with min upper bound; runtime
≤ min(U_pat, U_DP, U_prof)·poly + poly(size) overhead.
Kernel form (§19): `MetaEstimatorHyp` with the sum-form
bound field `runtime_bound` (min ≤ sum; the min form is the
paper statement, sum form is the skeleton-grade binding,
recorded as such), accuracy field `accurate` per selected
method's exactness class, constructions
`sepTC0Hyp_of_meta`, `sepTC0_of_meta`. Exactness of each
method is inherited from its round (pattern: dial_12
weights; DP: §8–§12 classes by ordering; profile: dial_06
sufficient statistics) — selection does not create accuracy,
it only chooses among exact-on-class methods, refusing
(budget-overflow) where all bounds exceed shape.

## 2. BATTERY (per-family method costs; ✓ = fits shape)

| family | patterns | weight-DP states | profiles | winner |
|---|---|---|---|---|
| identity gates g_i=x_i + top Maj | 2^n ✗ | n+1 (count) ✓ | disjoint ⇒ §8 poly ✓ | DP/profile |
| F_repMaj^d | 2 ✓ | 2 ✓ | copies ⇒ DP ✓ | any |
| F_nested (exp weights) | m+1 ✓ (prefix patterns) | 2^n ✗ (partial sums all distinct) | 2^n ✗ (sum determines assignment) | patterns |
| threshold-shift | 2 ✓ | 2 ✓ | ✓ | any |
| shared-block dial_03 (w=3) | Σ_a2^m ✗ | 8(m+1)·poly ✓ (shared-first order) | 8 ✓ | profile/DP |
| F_domtail | m+1 ✓ | O(n) ✓ (dom. bit first) | ✓ | any |
| F_exp | m+1 ✓ | 2^n ✗ | 2^n ✗ | patterns |
| all-but-j Maj gates (near-miss) | 2+C(n,mid) ✗ exact | seq. 2^k ✗; gate-by-gate (W,count) poly ✓ | 2^n ✗ exact | gate-DP only |
| random-subset Maj (adversarial) | ≥2^n/poly (est.) ✗ | ≥2^{Ω(n)} (est.) ✗ | 2^n w.h.p. ✗ | none |

Exact anchors (recomputed): all-but-j patterns =
2+C(n,(n+1)/2) (12@5, 37@7, 128@9, brute-forced);
all-but-j profiles = 2^n (subset sums W−σ_j injective);
sequential DP states 2^k after k inputs (partial-sum vectors
injective); gate-by-gate DP wins there via weight symmetry
(state (W, count), ≤(n+1)²) — the near-miss that motivates
random subsets (no symmetry to exploit).

Adversarial family (existence, probabilistic): m=n level-1
gates `g_j = Maj(S_j)`, S_j random (n/2)-subsets of [n]
(independent), top Maj_m (pad copy layer for depth ≥3).
Costs (labelled w.h.p./heuristic where probabilistic):
patterns ≥ 2^n/poly (output map from 2^n inputs, expected
collisions O(2^n/poly)-scale — birthday estimate, candidate-
internal); DP states ≥ 2^{Ω(n)} (primal graph on variables is
dense w.h.p. — every pair co-occurs in some S_j with
probability →1 — treewidth Θ(n), frontier partial-sum
profiles injective w.h.p. by random-subset genericity
dial_06); profiles = 2^n w.h.p. (random 0/1 matrix of
read-sets invertible over ℝ w.h.p. ⇒ subset-sum map
injective). All three selection bounds therefore exponential:
composed estimator exceeds Tc0RuntimeShape on this family.
Checks (composed): 1 FAIL general (adversarial at every
(d,c) with c≥1, m=n gates); 2 PASS where a method is exact
and selected in budget (battery rows above), FAIL as uniform
statement; 3 FAIL `MissingLemma_MetaSelectionHyp.accurate`
(general accuracy+budget field — refused by adversarial
cost terms, not merely ungrounded); 4 FAIL adversarial
(min-cost ≥ 2^{Ω(n)} ≫ shape), PASS on battery rows 1–7;
5 PASS (§19 kernel, sum-form bound + constructions).
Disposition: **composed estimator is a conditional survivor
exactly on the union of the per-method classes (battery rows
without adversarial row), MILESTONE-ONLY; general TC0 FAIL
by the random-subset family.** Selection overhead is poly in
all cases and is never the failing term.

## DOPPLER

Cluster: meta-selection terms. N_before 2 (selection theorem
unformalised; adversarial-battery outcome unknown);
N_after 1 (random-subset cost-term quantification — pattern
image size and DP injectivity are w.h.p. estimates, not exact
counts); net +1 (selection theorem closed at skeleton grade;
adversarial existence probabilistic); zoom +2 (bound
functions, then adversarial construction); error_named yes
(#patterns=2^n identity exact; all-but-j profiles 2^n exact;
adversarial 2^{Ω(n)} terms). ETA undefined.

## STOP

Composition theorem: runtime ≤ min(U_pat,U_DP,U_prof) +
poly overhead, kernel-bound §19 (sum form). Battery: every
banked family passes by some method (table); random-subset
Maj family defeats all three simultaneously (probabilistic
existence, costs labelled) — composed estimator FAIL general,
survivor = union of method classes, MILESTONE-ONLY.
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §19 append. Warnings linter-only.
- Axioms: all `#print axioms` (89 incl. five new §19 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start/finish-check: dial_12 `87145601` (no sister
  commits landed during this loop at check time); our files only.
- Numerics: all-but-j pattern counts exact (12/37/128 brute
  force vs formula 2+C(n,mid)), profiles 2^n exact at n=7,
  sequential DP state injectivity counts — scratch python in
  temp, recomputed this room. Adversarial random-subset costs
  are labelled probabilistic (w.h.p.) estimates, not exact
  counts, in §2.
