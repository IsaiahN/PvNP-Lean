# Loop settlement_dial_06: fibre-bound scope (counterexample outside global fibres) + profile-state count dichotomy

Scope: Tier C frontier link, manufacture round 6. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: `5938fdb9` (dial_04) with dial_05 `0cff8549` banked on top
at finish-check (sister commit `ac2c71cc` above it); our files
clean at start.

DECIDES: (1) scope of the dial_05 fibre bound — arbitrary
balanced-cell partitions vs global-fibre partitions; (2) profile
enumeration vs summary-state exit. HOURS: derivations + exact
brute-force profile counts (s=6, recomputed this room); one
kernel build. PRIOR: dial_05 (fibre-average μ ≥ E_min for cosets;
summary states ∏(s_ℓ+1), exit `d·log₂(s+1) ≥ n−n^δ`), dial_04
(coset min-cap tradeoff), dial_03 (decision-tree partition
charge 0, #cells 2·C(n,(n+1)/2); pair partition).

## 1. FIBRE BOUND: holds iff global fibre split; balanced cells alone do NOT suffice (counterexample)

Definition (fibre-balanced partition, precise). Fix a global
coordinate split F ⊎ V, |F| = f, |V| = mv for the whole
partition. A partition is *fibre-balanced* (for this split) if
every cell (i) fixes all F-coordinates (lies in one fibre), and
(ii) has every V-coordinate balanced (exactly half its points
have that coordinate 1; in particular nonconstant). Coset
partitions are fibre-balanced for F = code-constant coordinates.
Theorem (candidate-internal, same proof as dial_05 §1 verbatim):
for fibre-balanced partitions on F_repMaj^d,
`μ ≥ E_a[min(p_L(a), 1−p_L(a))]` (a over F-patterns,
`p_L(a) = Pr[Bin(mv,1/2) < t_a]`): per fibre, cell V-weight
average is exactly mv/2 (balance), killing const-0 cells when
`t_a ≤ mv/2` and const-1 cells when `t_a > mv/2`; below/above
threshold mass then lies only in mixed cells. No equal-cell-size
or linearity assumption is used — measure counting only. ∎
So the bound's scope is exactly: global split + per-cell
F-constancy + per-cell V-balance.

Counterexample outside the class (balanced cells, no global
split). Sequential decision-tree partition of Maj_n (dial_03):
cells are subcubes, and every varying (live) coordinate of a
subcube cell is balanced (half its points have it 1) — the
per-cell balance condition alone holds everywhere. But there is
no global split (F,V) making it fibre-balanced: take the only
candidate with mv = n, F = ∅: then E_min = 1/2 (p_L =
Pr[Bin(n,1/2) < (n+1)/2] = 1/2 exactly, recomputed n=11,101),
while μ = 0 (every cell Maj-constant). For any split with
f ≥ 1, some cell varies an F-coordinate across its interior
(decision leaves fix different coordinate sets), violating (i);
and with F = ∅, condition (ii) is exactly per-cell balance,
which holds — yet the bound fails because the fibre-average
step needs the *same* V in every cell to compare averages
against the *same* threshold t_a: decision-tree const cells
have average weight a + ℓ/2 > n/2 with cell-specific fixed
ones a, no contradiction. Hence:

**Verdict: μ ≥ E_min is FALSE for arbitrary balanced-cell
partitions; TRUE exactly under global fibre structure.**
Partition route status: charge bounds are closed for
fibre-balanced (incl. all coset/subcube-with-global-split)
partitions; variable-split partitions (decision trees, pair
matchings along varying directions) escape charge entirely,
and are governed instead by the dial_03 cost tradeoff
(#cells ≥ 2·C(n,(n+1)/2) at charge 0; savings Θ(log n)).
Random partitions: cells are random balanced-ish sets with
varying set = all coordinates w.h.p. but no global F (f=0,
mv=n case): E_min = 1/2 and μ ≈ 1 (random cell of size ≥2
straddles Maj w.h.p.) — bound would hold there but cell
processing cost is the coverage term again. Lean binding:
`MissingLemma_FibreBalancedBoundHyp.bound_exists` (§12,
scoped by its statement to the fibre-balanced class; the
counterexample is the reason the class must be named).
Checks: bound PASS on fibre-balanced class; FAIL (counterexample
μ=0 < 1/2, exact) off-class.

## 2. PROFILE GENERALIZATION: count dichotomy — s+1 (whole-block) vs 2^s (generic/singleton reads)

Definition. For a shared block S (|S| = s) read by gates with
read-sets A₁,…,A_m ⊆ S, the *profile* of an assignment
σ ∈ {0,1}^S is `(Σ_{i∈A_j} σ_i)_j`; profile enumeration costs
(#distinct profiles)·poly, exact by the same conditional-DP
argument as dial_04/05 (profiles are sufficient statistics:
each gate's output given its private inputs depends on σ only
through its read-set sum).

Counts (brute-forced this room, s=6, exact):
- whole-block reads (all A_j = S): profiles = 7 = s+1
  (dial_05 summary states recovered exactly);
- singleton reads (A_j = {i} for each i): profiles = 64 = 2^s
  (profile map is the identity on σ);
- random 2-subsets and random 3-subsets (12 gates each):
  profiles = 64 = 2^s in both cases (subset sums already
  determine σ);
- whole-block + singletons jointly: 64.
Lower-bound argument: if the read-sets include all singletons
—or, computationally, generically whenever the subset-sum map
is injective—#profiles = 2^s exactly, recovering naive
enumeration (dial_04 cost, exit at s ≥ n−n^δ per component).
Compression below 2^s occurs only for laminar/whole-block read
structures where many read-sets coincide (profile = sums of
few distinct read-set counts); the dial_05 whole-block family
is the extremal case s+1.

Nested/dial_05 growing family quantified (s_ℓ = 3 per level):
summary states (4)^d vs profile states when one level reads
singletons: 2³·4^{d−1} (d=5: 2048 vs 1024; d=10: 2097152 vs
1048576; d=20: factor 2 over summary — recomputed), i.e. one
singleton-read level multiplies the exit cost by 2^s/(s+1)
and every subsequent level inherits the full assignment
information for that block (profiles multiply across levels
sharing a block: joint profile over levels reading the same
block = profile of the union of read-sets, so a singleton read
at any level forces 2^s for that block at all levels).
Conclusion: **profile enumeration does not beat the dial_05
summary exit in general; it interpolates exactly between
summary (whole-block reads, ∏(s_ℓ+1)) and naive (generic reads,
∏2^{s_ℓ}), with the endpoint determined by read-set structure.**
Checks (profile class, guard = profile budget): 1 PASS
restricted; 2 PASS restricted (err 0 exact, sufficient
statistics); 3 PASS candidate-internal; 4 PASS iff profile
count fits savings guard — FAIL outside by term #profiles at
generic reads (=2^{Σs_ℓ}, the dial_04 naive term); 5 PASS
(Lean §12 `AccMajProfileEstimatorHyp`, `SepAccMajProfile`,
`transfer_iff_hierarchyStep_AccMajProfile`,
`sepAccMajProfile_of_estimator`, `accMajProfile_prog_instance_final`,
construction `accMajSharedEstimator_of_profile`).
MILESTONE-ONLY. Named remaining: `accurate_profile`,
`AccMajProfileSepTransferHyp.transfer`, verdict replay,
`MissingLemma_FibreBalancedBoundHyp.bound_exists`.

## DOPPLER

Cluster: fibre-scope + profile-count terms. N_before 2
(fibre bound generality unknown; profile-vs-summary exit
unknown); N_after 1 (profile-count dichotomy term — the exit
is now read-structure-indexed, one narrower term: laminar vs
generic read-set classification at scale); net +1 (fibre scope
closed by counterexample+theorem; profile term refined).
Zoom +2 (global-split condition; read-set profile map).
error_named yes (μ=0 < 1/2 decision-tree counterexample,
exact; profiles=64=2^s at s=6 generic reads). ETA undefined.

## STOP

Fibre bound: proved for global-fibre balanced partitions
(measure counting, no linearity), refuted off-class by
decision-tree counterexample (balanced cells, μ=0 vs E_min=1/2).
Partition route: charge-closed exactly on the fibre class;
off-class governed by dial_03 cost tradeoff. Profiles:
count dichotomy s+1 ↔ 2^s by read structure (brute-forced
s=6 + injective-map argument); no general improvement over
dial_05 summary exit. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §12 append. Warnings linter-only.
- Axioms: all `#print axioms` (60 incl. six new §12 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `5938fdb9`, dial_05 `0cff8549` banked beneath
  sister tip `ac2c71cc` at finish-check; our files only here.
- Numerics: profile counts brute-forced s=6 (whole-block 7,
  singleton/random/whole+singleton 64), stacked-level profile
  vs summary costs s=3, E_min(mv=n)=1/2 exact — scratch python
  in temp, recomputed this room.
