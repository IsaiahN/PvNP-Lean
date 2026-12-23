# Loop settlement_dial_41: S4 Kronecker all ≤1 (no k=2 triples); degree-4 gap triples (det 0 < perm 1, python two-prime + kernel nonzero coords); n=4 degree-3 gap persists computationally; rect-lifting named missing

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim; milestone-only labels carried. HEAD at start:
dial_40 `9b0d5b5c`, clean for our files.

DECIDES: (1) lifting status for the n=3,d=3 gap;
(2) degree-4 multiplicities (n=3 tensors) + S4 table;
(3) hexagon 6v5 matching check. HOURS: MN character
computations + mod-p projection dicts (python exact/mod);
kernel certificates (§47). PRIOR: dial_31 (Prop 2.3/2.4
quotes re-read verbatim lines 70-96), dial_38-40.

## 1. LIFTING: Prop 2.3 does NOT give multiplicity lifting

Banked dial_31 quote (re-read): "Prop 2.3: row-extended
rectangles (k×ℓ)^{♯nk} occur in ℂ[Ω_n]_k for n ≥ kℓ,
ℓ even — positivity constructions" (encoding as banked);
"Theory 1.4: λ occurs in ℂ[Z_{n,m}] ⇒ λ occurs in ℂ[Ω_n]"
(occurrence, threshold n≥m^25); "K_n(λ) ≤ k_n(λ)".
These are occurrence/positivity for GL_n matrix orbit
closures — no multiplicity-value lifting perm→det, and
different group setting from our GL_3³ tensors.
Direct computation instead: n=4 tensors (ε₄/perm₄ in
(ℂ⁴)^{⊗3}), degree-3 triple ((3),(1,1,1),(1,1,1)):
det projection ZERO (python exact integer dicts:
BC-sign partial nnz=0, full projection nnz=0), perm
nonzero (nnz 12672). Kernel: perm coord DISCHARGED
`proj3perm4_311_nonzero`=72; det zero NOT kernel-certified
this round (reps decide over Fin4^6×36 terms hits heartbeat
limit at ~38s for 1/4 sorted patterns — exact obstruction
recorded). Missing transfer named §47 verbatim:
`MissingLemma_RectLiftHyp.rect_occurrence` (Prop 2.3 form)
+ `mult_lift` (gap at 3 ⇒ gap at n>3) — NOT inhabited;
`rectLift_conditional` projection only. The n=4 gap is
direct computation, not lifting-theorem application.

## 2. DEGREE 4: S4 Kronecker all ≤1; det zeros at two-(2,1,1) triples

S4 characters by MN (python; dims 1,3,2,3,1 at
(4),(3,1),(2,2),(2,1,1),(1,1,1,1)): Kronecker table
31 GL₃ triples with k=1, NO k=2 triples anywhere
(task premise corrected; kernel `kronS4_le` DISCHARGED
∀ codes∈Fin5: 0≤24k≤24; spots `kronS4_211cube`,
`kronS4_4211`, `kronS4_222`, `kronS4_31cube` =24).
Hence degree-4 multiplicities ∈{0,1} by projection
nonvanishing (multiplicity space dim k=1).
Table (python mod 10007, det zeros reconfirmed mod 10009):
det ZERO at exactly 6 triples — two (2,1,1) legs + third
leg (4) or (3,1): ((4),(2,1,1),(2,1,1)),
((3,1),(2,1,1),(2,1,1)), ((2,1,1),(4),(2,1,1)),
((2,1,1),(3,1),(2,1,1)), ((2,1,1),(2,1,1),(4)),
((2,1,1),(2,1,1),(3,1)). Perm nonzero at all 31.
Other 25 triples: 1=1 both.
Kernel DISCHARGED: perm coords at gap triples
`proj4perm_4211_nonzero`=64, `proj4perm_2112114_nonzero`=64
(coord (0,0,1,2,1,1,2,0,2,2,0,1), decide ~50s each);
agreement `proj4det_211cube_nonzero`=16 /
`proj4perm_211cube_nonzero`=-16 at ((2,1,1)³) coord.
Det degree-4 zeros: python-verified (two primes),
NOT kernel-certified: ∀-decide over Fin3^12 infeasible;
partial route (BC antisym over {0,2,3} factors through
dial_40 `projBCdet_zero`, python partial nnz=0) needs
character-projector = Σ_T α_T c_T factorization lemma in
Lean — exact missing formalization, recorded not claimed.
Gap verdict d=4: multDet=0<1=multPerm at the 6 triples
(python-grade det side, kernel-grade perm side).

## 3. HEXAGON MATCH CHECK: NO MATCH anywhere tested

All computed multiplicities at (n=3,d≤4) and (n=4,d=3)
are 0 or 1 (k≤1 at d=3,4 for S₃,S₄). No (5,6)/(6,5) pair
occurs. Six-against-five claim (λ,degree unnamed in
fetched text, dial_32/33) stays UNVERIFIED; our gaps
(values 0<1) are independent direct computations.

## DOPPLER

Cluster: lifting/degree-4 terms. N_before 3 (lift?; k=2
triples?; det4 zeros kernel?); N_after 3 (lift named
missing, n=4 computed direct; k≤1 corrected, mult 0/1;
det zeros python-grade with obstruction named); zoom +1
(prime/S4 level); error_named yes (k=2 premise false;
heartbeat obstruction quantified). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §47 append (first attempt). Standalone timing
  tests disclosed: n=4 reps decide heartbeat timeout (~38s
  for 1/4 patterns), degree-4 coord decide ~51s each
  (options set in-file).
- Axioms: all `#print axioms` (245 incl. twelve new §47
  prints) subsets of trio or none (`rectLift_conditional`
  none); `sorryAx` none; source grep `sorry|admit` no hits.
- HEAD at start `9b0d5b5c` (dial_40); our files only.
- Numerics: MN S4 characters + Kronecker (python exact
  rim-hook recursion); projections dict-based mod
  10007/10009 (det zeros) and exact integer (n=4);
  kernel certificates decisive where marked DISCHARGED.
