# Loop settlement_dial_34: GCT n=3 degree-1 equality proved (gap starts degree ≥2, values missing) + hashing estimator coverage term 4^n-class

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_33 `f8a0f81b`, clean for our files.

DECIDES: (1) GCT border multiplicities at n=3 from first
principles for candidate λ (degree-1 computation exact;
degree ≥2 data status); (2) Valiant–Vazirani hashing-bucket
estimator cost accounting. HOURS: derivations + kernel
fields (§40); one build. PRIOR: dial_30/31 (GCT occurrence
closed, values missing), dial_32/33 (measure deaths),
dial_21 (restriction coverage 4^n).

## 1. GCT n=3: degree-1 multiplicities EQUAL (proved); degree ≥2 values missing from opened text (exact formula named)

Degree-1 computation (candidate-internal, standard
representation facts): ℂ[Ω₃]₁ and ℂ[Z_{3,3}]₁ both equal the
dual of the linear span of the respective GL₉-orbits inside
Sym³(C³⊗C³)*. Sym³ of the defining GL₉-representation is
irreducible, so every nonzero orbit spans the whole space:
both degree-1 pieces are the full Sym³(C³⊗C³)*, multiplicity
of the unique GL₉-irrep λ=(3) is 1 on both sides:
multPerm₃([3]) = multDet₃([3]) = 1. No gap at degree 1 —
proved here by irreducibility+spanning (the same argument
dial_33 noted at GL₉ level). Degree d ≥ 2: ℂ[Ω₃]_d =
Sym^d(Sym³V*)/I(Ω₃)_d where the ideal is kernel of restriction
to det orbit closure; border multiplicity multDet₃(λ) for
λ⊢3d equals the symmetric rectangular Kronecker coefficient
(BIP fetched dial_31: K_n(λ) ≤ k_n(λ) bound only; equality
formula — the symmetrisation over S_d of rectangular
Kronecker data — is not in fetched text). Ordinary Kronecker
diagnostics (dial_33, MN-verified dims): k((2,2,2)³)=1,
k((3,3)³)=0, k((4,2)³)=2, k((3,2,1)³)=5,
k((2,2,2),(3,3),(3,3))=1 — none is a border multiplicity;
the Hexagon six-against-five claim (dial_32, AI-generated
unchecked, λ unnamed) is neither verified nor refuted by
these numbers. Exact missing data (named §40 field
`MissingLemma_GCTBorderDataHyp.deg1_equal` proved-at-paper-
level component + `gap_exists` open component): symmetric
rectangular Kronecker values for n=3, d≥2, λ⊢3d — first
candidate degrees d=2 (λ⊢6: eleven partitions, dial_33
character table computed) once the equality formula is
opened. Verdict: **degree-1 equality proved; degree ≥2
insufficient opened data** (formula named, values not
claimed). No P=NP/P!=NP claim; hexagon claim stays
UNVERIFIED grade (dial_32 provenance carried).

## 2. HASHING-BUCKET ESTIMATOR: per-hash coverage identity — total |H|·2^n·poly, no saving at any codimension

Candidate (precise): hash family H of affine maps
h:{0,1}^n→{0,1}^r (r = codim), buckets = fibers (affine
subspaces, 2^r of them, each size 2^{n−r}); estimator =
average over h∈H, buckets b of residual acceptance estimated
by brute force/survivor DP on the n−r free variables
(dial_21 restriction recursion on affine subspaces: residual
circuit = C restricted to affine subspace, gates thresholds
with shifted offsets — same class analysis as dial_21:
residual estimation by survivor classes only when residual
is disjoint/indep/etc., generally brute force 2^{n−r}).
Exact cost accounting: per hash h, Σ_b (residual cost)
≥ Σ_b 2^{n−r}·1 = 2^n even at O(1) per completion evaluation
(bucket partition of the cube: Σ_b |bucket| = 2^n). Total
≥ |H|·2^n·poly ≫ shape for every |H| ≥ 1, every r.
Isolation regime (Valiant–Vazirani for SAT *decision*):
buckets with r ≈ n−log₂(#sat) isolate a unique accepting
input — that is a search phenomenon: bucket acceptance
estimation still costs Σ_b = 2^n per hash. Parameter regime
r = n−n^δ: residual brute force 2^{n^δ} per bucket × 2^r
buckets = 2^n per hash again. No (r, survivor-on-residual)
pair fits: residual cost on random-subset family is
2^{Ω(n−r)} by dial_13/21 terms even before bucket
multiplication. Checks: 1 FAIL general (coverage term
|H|·2^n exact); 2 PASS-form only (per-hash bucket averaging
is exact identity — averaging over buckets of one hash
recovers acceptance exactly, so hashing adds no accuracy,
only cost); 3 FAIL (no opened hashing-estimation theorem
at this scope; VV isolation is decision, not counting);
4 FAIL (exact term); 5 PASS (§40
`MissingLemma_HashingEstimatorHyp.total_bound` =
numHashes × 2^codim × residualCost form, refused).
Disposition: **FAIL. Hashing buckets partition the cube;
averaging over them is brute force with extra hashes.**

## DOPPLER

Cluster: GCT-data/hashing terms. N_before 2 (n=3 values;
hashing cost); N_after 2 (degree-1 equality proved, d≥2
formula named; coverage |H|·2^n term) — contents sharpened;
net 0; zoom +1 (degree level); error_named yes (mult equal
at d=1 by irreducibility; Σ_b|bucket|=2^n identity).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §40 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (172 incl. two new §40 prints)
  subsets of trio or none (`gctBorderData_conditional` trio);
  `sorryAx` none; source grep `sorry|admit` no hits
  (pre-commit check).
- HEAD at start `f8a0f81b` (dial_33); finish-check tip dial_33
  (sister `561646f4` beneath); our files only in this commit.
- Numerics: none new (degree-1 irreducibility argument;
  dial_33 MN character table carried for d=2 partitions).
