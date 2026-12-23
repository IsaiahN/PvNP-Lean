# Loop settlement_dial_04: correlated DP over shared variables (ACC0[MAJ]-shared-bounded) + coset partition tradeoff extension

Scope: Tier C frontier link, manufacture round 4. No P=NP/P!=NP
claim, no TC0 claim. All separation shapes milestone-only
(dial_01/02/03 labels carried). HEAD at start: `bc270c32`
(dial_03), clean for our files.

DECIDES: (1) correlated DP over shared pivotal inputs — exactness,
class, cost in `w`; (2) non-subcube (coset/hash) partitions —
does the dial_03 tradeoff `μ + 2^{−s} ≥ A_n` extend, or escape?
HOURS: derivations + exact numeric pass (recomputed this room);
one kernel build. PRIOR: dial_03 (shared-block bias +0.311880
@m=101, limit 5/16, Cov 0.077148; subcube tradeoff;
`MissingLemma_PartitionChargeTradeoffHyp`), dial_02 §B (DP exact
on disjoint subclass), gen_02 (product-law terms).

## 1. CORRELATED DP: ACC0[MAJ]-shared-bounded survivor (conditional, milestone-only)

Definitions (candidate-internal). In a majority circuit, a
variable is *shared* if it occurs in ≥2 sibling subtrees of some
gate. Shared variables linked by a common gate form a
*shared component*; `w` = max component size, `W` = total shared
variables over `ν` components. Class ACC0[MAJ]-shared-bounded:
depth `d > 2`, size `≤ n^c`, gates AND/OR/NOT/MAJ, and the
savings guard `2^w · poly(n,size) ≤ M·2^{n−c₀n^δ} + M` for the
shape constants — equivalently `w ≤ n − n^{Ω(1)}` up to the
polynomial factor absorbed by the `n^δ` slack.

Estimator: enumerate shared assignments componentwise; given a
full shared assignment σ, every remaining sibling subtree is
support-disjoint, so the dial_02 product DP is exact
conditionally; aggregate over σ by total probability. Components
aggregate sequentially (convolve vote distributions per
component), so cost is `O(ν · 2^w · poly(n, size))`, not
`2^W · poly` — `w` = max component size is the right parameter.
Exactness is the total-probability identity conditional on
component independence given σ (the named Lean field
`AccMajSharedEstimatorHyp.accurate_shared`); error is exactly 0
where the guard holds. In Lean the aggregation identity is bound
as that field (sister packaging); the paper's claim is the
candidate-internal identity just stated.

Test on dial_03 family (`y_j = Maj₇(shared³, private³, const1)`,
top Maj_m): one shared component (the 3 shared bits feed all
siblings at the top gate), so w = 3, ν = 1, cost factor 2³ = 8
(8·m² ≈ 81608 DP ops at m=101). Aggregated acceptance recomputed
this room equals the dial_03 true values exactly: 0.683487
(m=5), 0.687249 (m=11), 0.687500 (m=101) — bias 0 by construction,
vs product-DP bias +0.311880. ✓ (Cov/limit terms of dial_03 are
exactly the σ-mixture this enumeration integrates out.)

Uniformity in d (honest): components can merge/grow through
levels — worst case `w_d = Σ_ℓ s_ℓ` for per-level shared blocks
`s_ℓ`. Runtime `2^{w_d}·poly` fits `Tc0RuntimeShape` iff
`w_d ≤ n − n^{Ω(1)}`; in the general class `w` reaches `n`
(all variables shared), cost `2^n·poly` exceeds the shape by the
`n^δ` gap — exact failing term outside the guard. The skeleton
quantifiers `∀ d c` are inside the guarded class (class
membership includes the savings guard), so:

Checks (shared-bounded class): 1 PASS restricted (∀d,c in class);
2 PASS restricted (err 0); 3 PASS candidate-internal (total
probability + conditional disjointness, no external theorem);
4 PASS restricted exactly under the guard, FAIL outside by term
`2^w` at `w=n`; 5 PASS (Lean §10:
`AccMajSharedEstimatorHyp`, `SepAccMajShared`,
`transfer_iff_hierarchyStep_AccMajShared`,
`sepAccMajShared_of_estimator`, `accMajShared_prog_instance_final`,
constructions `accMajSharedEstimator_of_accMajGenEstimator`,
`accMajSharedEstimator_of_sepTC0Hyp`). Remaining named:
`accurate_shared` (Lean formalization of the aggregation identity),
`AccMajSharedSepTransferHyp.transfer`, verdict replay.
Disposition: **conditional survivor, MILESTONE-ONLY, not general
ACC0[MAJ], not TC0.** (`MissingLemma_CorrelatedMajDPHyp` of
dial_03 remains refused off-class: unguarded accuracy is false
by the 5/16 term; the guard here is precisely what repairs it.)

## 2. NON-SUBCUBE PARTITIONS: coset tradeoff extension proved; hash families charge ≈ n; no escape at savings regime

Cosets of a linear code C (dim k) in F2^n: 2^{n−k} cells of size
2^k, savings exponent s = k. Let mv = #coordinates nonconstant
on C (support), f = n − mv fixed coordinates. Every coset has
the same varying-coordinate set, so a mixed coset has
mixedVars = mv and Ē = mv·μ (μ = mixed mass fraction).

Extension theorem (candidate-internal, min-cap form). For coset
partitions on F_repMaj^d (any d ≥ 2), with
`B := C(mv, ⌊mv/2⌋)`: **μ + min(1, B/2^k) ≥ A_n**, i.e.
**Ē ≥ mv·(A_n − min(1, B/2^k))**, s = k.
Proof. Cosets refine the fixed-coordinate fibers (subcubes of
dimension mv obtained by fixing the f constant coordinates).
Fix a fiber pattern a with f₁ fixed ones; on the fiber, Maj_n is
the threshold `wt_V > n/2 − f₁`, and the cosets meeting the
fiber form a coset partition of the fiber's V-space into
`2^{mv−k}` cosets of the projected code. Fiber middle layer =
points of V-weight exactly `t_a = (n+1)/2 − f₁`, count
`C(mv, t_a)`, partitioned among fiber cosets: points in mixed
cosets number `≤ μ_a·2^{mv}`; points in a const-1 coset number
at most the total layer count `C(mv, t_a) ≤ B` (its layer
points are distinct weight-t_a strings), and there are
`≤ 2^{mv−k}` const cosets in the fiber. Hence
`C(mv,t_a) ≤ 2^{mv−k}·B + μ_a·2^{mv}`, i.e.
`C(mv,t_a)/2^{mv} ≤ B/2^k + μ_a`. Weighting over fibers by
`2^{−f}` and using Vandermonde
`Σ_a C(mv, t_a) = Σ_{f₁} C(f, f₁)·C(mv, (n+1)/2 − f₁) =
C(n, (n+1)/2) = A_n·2^n` gives `A_n ≤ B/2^k + μ`; if
`B/2^k ≥ 1` the min-cap form is trivial since `A_n ≤ 1`. ∎
Note: dial_03's "≤1 middle point per const cell" does NOT
transfer to cosets (a const coset can contain many layer
points); the `B/2^k` cap is the correct replacement and is
exactly the Lean field's `mu_bound`. Residual gap, exact: when
`B/2^k ≥ 1` (roughly `k ≤ mv − (1/2)log₂mv`) the cap is
vacuous and counting alone does not rule out escape for dense
codes with `mv ≫ k ≥ n^δ`, `mv < n`; no escaping coset family
was constructed there (coordinate codes reduce to dial_03
subcubes, full-support codes have Ē = n below, hash cells
Ē ≈ n), so that regime is the refined frontier term.
Full-support case is exact and stronger: mv = n ⇒ every coset
has average weight exactly n/2 (each coordinate balanced over
the coset), hence attains both Maj values, so μ = 1 and
Ē = n — the dial_02 star charging reappears for all
full-support linear codes. Small case computed: C =
span{e₁+e₂} (mv=2, k=1, s=1): E[charge] = 0.625000 (n=7),
0.546875 (n=9), 0.492188 (n=11), 0.352394 (n=21), brute-forced
this room — Ē = Θ(1/√n) at s=1, as in dial_03's pair partition
(the bound Ē ≥ 2(A_n − 1/2) is vacuous at s=1, and the computed
values show no escape trend beyond the dial_03 regime).
Hash families (k-wise independent h:{0,1}^n→[2^{n−s}], cells =
preimages, size ≈2^s random-like): Pr[cell Maj-constant] ≈
2·2^{−2^s} (independence heuristic, labelled as such), so
μ ≈ 1 and Ē ≈ n (all coordinates vary in a typical cell): no
escape at any s ≥ 3 (2^s ≥ 8 already gives const-prob ≤ 2^{−7}).
Conclusion: **no non-subcube escape found; the tradeoff extends
to cosets in min-cap form (fiber layer counting + Vandermonde
above; dense-code regime `mv ≫ k ≥ n^δ`, `mv < n` recorded as
the residual gap, no family constructed there) and hash cells
are worse (charge ≈ n).** Charge-only escapes remain the dial_03
subcube ones (decision tree, pairs), both cost-fatal; cosets
with mv < n reduce fiberwise to those. Named field bound in
Lean §10: `MissingLemma_CosetChargeTradeoffHyp.bound`
(`avgCharge ≥ mv·mu`) + `.mu_bound`
(`mu + min 1 (C(mv,mv/2)/2^k) ≥ A_n` — the min-cap form of the
fiber bound, since C(mv,t_a) ≤ C(mv,⌊mv/2⌋)).

## 3. KERNEL NOTE

§10 appended (`AccMajShared*`, `SepAccMajShared`,
`MissingLemma_CosetChargeTradeoffHyp` + projections); receipts
below. New named fields verbatim: `accurate_shared`,
`AccMajSharedSepTransferHyp.transfer`,
`MissingLemma_CosetChargeTradeoffHyp.bound`,
`.mu_bound`.

## DOPPLER

Cluster: correlated-DP + partition-escape terms. N_before 2
(unguarded correlated DP term; non-subcube escape unknown);
N_after 2 (shared-bounded guard term — class restriction now
load-bearing; coset tradeoff field at the min-cap strength);
net 0 (both terms refined, neither closed at TC0 grade); zoom
+2 (shared-component parameter, then cell-family generalization);
error_named yes (outside-guard term 2^w at w=n; full-support
coset charge = n exact). ETA undefined.

## STOP

Correlated DP: exact conditional survivor on
ACC0[MAJ]-shared-bounded (w with savings guard), MILESTONE-ONLY;
general class fails by 2^w outside guard. Non-subcube partitions:
tradeoff extends to cosets in min-cap form
(μ + min(1,B/2^k) ≥ A_n, Ē = mv·μ; mv=n ⇒ Ē=n exact; dense
`mv≫k≥n^δ` regime residual, no escape constructed); hash cells
charge ≈ n. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §10 append. Warnings linter-only.
- Axioms: all `#print axioms` (48 incl. seven new §10 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (checked pre-commit).
- HEAD at start `bc270c32`; sister commits landed during loop
  (HEAD at finish-check `dd0c1b66`), unrelated files untouched.
- Numerics: shared-aggregation verification (exact dial_03 true
  values), span{e1+e2} coset charges n=7..21 brute-forced,
  hash-cell const probabilities — scratch python in temp,
  recomputed this room. One in-room correction: an initially
  mis-enumerated coset brute force (representatives fixing only
  x1 with x2=1−x1) was caught and recomputed over all coset
  representatives; values quoted are the corrected ones.
