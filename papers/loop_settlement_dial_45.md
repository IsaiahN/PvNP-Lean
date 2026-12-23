# Loop settlement_dial_45: learning-theoretic estimator refuted conditionally (hypothesis enumeration) + degree-3 triple stability proven directly (mult=1 for all n≥5 by embedding)

Scope: Tier C frontier link (estimator sprint); stability
classification is GCT sidecar, closed per sprint direction
after this record (no new multiplicity rounds).
Framing (user ruling 2026-12-23): Tier B (depth-2
THR∘THR / CappThrThrHyp) governs the settlement done-when;
this loop's learning field targets the ABSTRACT
Tc0EstimatorHyp (Tier C, ∀d) — depth≥3 aspects are
carried-blocker side-investigation, not settlement.
No P=NP/P!=NP claim; milestone-only labels carried.

DECIDES: (1) learning-theoretic estimator disposition;
(2) representation stability of the degree-3 triple
((3),(1,1,1),(1,1,1)) across n. HOURS: kernel theorems
(§53); python exact spots (n=7,8 coords). PRIOR:
dial_16 (equivalence web collapse), dial_40-44
(multiplicity tables), watson_tc0est_01 (C4 Qin, C7
Limaye), dial_52 (stack_no_shape machinery reused).

## 1. LEARNING ESTIMATOR: enumeration term kills it (Tier C abstract)

Candidate: PAC/membership-query learning of depth-d
threshold circuits, samples = uniform inputs labeled by
white-box evaluation of C (free), hypothesis search over
size-≤n^c circuits, estimate Pr[h] from learned h.
Exact terms:
- Hypothesis class size: encodings per gate ≤ A=n+s
  choices (gate type × input indices); #hypotheses
  ≤ A^{n^c} (`hypCount_card` DISCHARGED: card(Fin s→Fin A)
  = A^s, §53). Enumeration runtime ≥ #hypotheses
  inspected ≥ 2^{n^c} for A≥2.
- No-shape theorem (DISCHARGED `learning_no_shape` via
  §52 `stack_no_shape`): any runtime obeying the
  enumeration lower bound `runtime_ge`
  (`2^{d·n^c} ≤ runtime` — field assumption, the search
  must inspect pattern/hypothesis space) admits no
  `Tc0RuntimeShape` at any d≥2, c≥1. Shape budget
  exponent `n−c₀n^δ` vs enumeration exponent `d·n^c`:
  gap → ∞.
- Servedio–Tan conversion check (opened quotes via
  Karchmer HTML fetched this room): nontrivial savings =
  runtime `2^{n-s(n)}`, `s(n)∈ω(log n)`; their classes
  (functions of few LTFs, LTF-of-AC0, Parity-of-AC0,
  size <n²) — learning gives hypothesis h with
  |Pr[f]−Pr[h]|≤ε, then Pr[h] must still be estimated:
  compression bridge (Karchmer Thm 6.1, fetched): h of
  size O(n·2^{n−λ}) with ≤2^{n−λ} mistakes hardwired —
  estimating Pr[h] by enumeration costs 2^n·size, no
  saving in shape terms. Hypothesis class (size-n^c
  TC0) is not closed under cheap Pr[·] estimation within
  budget: exact failing term = enumeration exponent
  `n^c` (search) compounded with cube enumeration `2^n`
  for Pr[h]. Kearns–Valiant fence (JACM 1994,
  SEARCH-TEXT quotes fetched): poly-time distribution-
  free learning of constant-depth threshold circuits
  breaks factoring Blum integers — our regime is
  super-polynomial savings, outside the fence's poly
  scope; route dies earlier on enumeration, fence not
  needed. Karchmer ALT24 (fetched abstract): agnostic MQ
  learning, ≤n^0.99 sublog-degree PTF gates, time
  2^{n−s(n)}, s(n)≈n/(k+1), success 2/3 — oracle +
  randomized + gate budget <n^1: DOES-NOT-APPLY here
  (also litwatch N6). Joshi et al. (arXiv:2503.07932,
  fetched abstract): CoT-observed vs latent, sample
  complexity independent of CoT length for linear
  thresholds via time invariance — latent intermediates
  still block bottom-up LP identification from top-only
  labels (exact term: bottom gates unobserved; LP on
  (input→top-output) pairs has ≥2^{#latent} consistent
  assignments on F_repMaj-type families by block symmetry).
- Magen–Joshi–Vardi (arXiv:2610.17283, fetched abstract):
  single AR threshold neuron simulates size-s circuits
  with dim O(ns+s²), O(s²) steps, depth-independent.
  As estimator ingredient: evaluating the simulator on
  all inputs costs 2^n·O(s²) — simulation overhead
  `simDim_le` DISCHARGED (`ns+s²≤(n+s)²`, §53) but total
  counting cost ≥2^n·steps ≥ 2^n: no shape saving.
  Simulation ≠ counting.
Verdict: FAIL (enumeration term, kernel-conditional).
Field `MissingLemma_LearningEstimatorHyp` named §53
(estimate/err/runtime/err_tendsto/accurate/runtime_ge),
refuted conditionally by `learning_no_shape`. This is
Tier C abstract (∀d,c): depth-2 restriction of the same
field is the Tier B line (dial_52 moment survivor),
not claimed here.

## 2. STABILITY: triple stabilizes to equality at n₀=5 (proven directly)

Sequence multDet_n((3),(1,1,1),(1,1,1)) in n (border
multiplicities, dial_39 definition; k=1 so mult∈{0,1} by
projection nonvanishing): n=3: 0 (dial_40 kernel),
n=4: 0 (dial_42 kernel), n≥5: 1.
- n=5: nonzero coord kernel (dial_42 `proj3det5_311_nonzero`=12).
- n=6: kernel coord =−12 (§49 dial_43 `proj3det6_311_nonzero`).
- n=7: coord ((1,0,4),(6,1,2),(3,1,4))=12 DISCHARGED
  `proj3det7_311_nonzero` (§53).
- n=8: coord ((3,5,6),(2,3,0),(1,2,3))=12 DISCHARGED
  `proj3det8_311_nonzero` (§53).
- All n≥5: embedding lemma DISCHARGED
  (`tensorDetnTab_castLE` + `projBCdetn_castLE` §53:
  BC-partial at embedded Fin5 coord =1 for every n≥5,
  hence full projection nonzero at embedded coords —
  multDet_n=1 ∀n≥5 for this triple; perm side similarly
  1 throughout, kernel spots dial_40-42).
Classification: finite-prefix artifact for THIS triple
(gap at n=3,4 only, closes at threshold n₀=5, then
constant equality). Not BOR ordinary-Kronecker
stabilization: BOR (arXiv:0907.4652, fetched abstract:
"values do not depend on the first part of the indexing
partitions" for n large; exact stabilization value
computed there; SEARCH-TEXT threshold formula
stab(α,β)=|α|+|β|+α₁+β₁ from citing paper) governs
ordinary/reduced Kronecker coefficients as degree grows —
our quantity is border multiplicity (orbit-closure span,
dial_39) at FIXED degree 3 as ambient size n varies,
a different limit. Via dial_31 bound K_n≤k_n the two
are related only by inequality, so BOR stability does
not classify border sequences; direct embedding proof
above supersedes for this triple. 2025 "Algebraic
Obstructions" (arXiv:2511.22856) is WITHDRAWN per
user corrections — regime-split match to n=3,4 vs n≥5
data is HYPOTHESIS ONLY, never cited as evidence here.
Named field `MissingLemma_FIStabilityHyp`
(eventual_formula) NOT inhabited in general;
`fiStability_eventual_eq` conditional projection proved.
Hexagon six-against-five: values 0/1 at every tested
(n,d) — no match, UNVERIFIED unchanged.

## DOPPLER

Cluster: learning/stability terms. N_before 2
(learning estimator viable?; sequence stable?);
N_after 2 (enumeration refutation kernel-conditional;
triple stabilized proven n≥5); zoom +1 (embedding level);
error_named yes (∀n vanishing false dial_42; BOR ID in
supplier map was wrong paper — correct ID 0907.4652
fetched; 2511.22856 withdrawn per corrections).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §53+§54 combined file (see dial_46 record for
  joint build receipt; slot overlap disclosure in dial_44).
- Axioms: all `#print axioms` (incl. §53 prints:
  hypCount_card, simDim_le, learning_no_shape,
  tensorDetnTab_castLE, projBCdetn_castLE, proj3det7/8,
  fiStability_eventual_eq) subsets of trio or none;
  `sorryAx` none; source grep `sorry|admit` no hits.
- Numerics: python exact-integer spots (n=7,8 coords;
  random-search exact sums) cross-checked by kernel
  norm_num coordinates; Karchmer/Joshi/Magen/BOR quotes
  from fetched arXiv abstracts/HTML this room (grades:
  opened abstract/HTML text; Servedio–Tan searches
  SEARCH-TEXT snippets via Karchmer discussion, PDF
  fetch failed — recorded).
