# Loop settlement_dial_15: depth-reduction approximation — acceptance-trivial, construction-circular; L2 flattening correlation Θ(1)

Scope: Tier C frontier link, manufacture round 15. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_14 `9b5a36fd`, clean for our files.

DECIDES: depth-2 approximation object C′ with
`|Pr[C]−Pr[C′]| ≤ ε(d,n)`, blowup B(d,n,ε), composed estimator
runtime vs Tc0RuntimeShape, verdict survivor or exact term.
HOURS: derivations + Monte Carlo correlations (recomputed);
two kernel build attempts (one in-room Tendsto.add target
mismatch, fixed by simpa — receipts). PRIOR: dial_14 (depth-2
moment survivor), dial_11 (uniform ≡ SepTC0Hyp), gen_03
(Fourier benchmarks for iterated Maj), FrontierB3bMint
TransformedCircuit/XorThrThr2 shapes (names replayed in §21
comments; no import — shadow discipline).

## 1. APPROXIMATION OBJECT: acceptance-only existence is trivial; function approximation is Θ(1) for flattening

Two readings, kept separate (task states acceptance form):
(a) Acceptance-only: for *any* C with acceptance a, the
depth-1 circuit Maj^{(t)} := [wt(x) ≥ t] (single threshold
gate, size n wires) has acceptance Pr[Bin(n,1/2) ≥ t];
consecutive t values differ by the point probability
Pr[Bin(n)=t] ≤ √(2/(πn)) (max at centre), so some t achieves
`|Pr[Maj^{(t)}] − a| ≤ √(2/(πn))/… = O(1/√n) = o(1)` with
B = 1 gate. Existential blowup is trivial — and vacuous:
finding that t requires knowing a to o(1), i.e. estimating
the acceptance being approximated. (Dial_11 values used:
binomial tails at n=101 differ by ≤0.0796 between consecutive
t near centre, consistent.)
(b) Function (L2/L1) approximation — the substantive reading
for F_repMaj^d disambiguated as *iterated* majority
IterMaj_d (disjoint blocks; replicated F_repMaj computes
Maj_n at every depth, depth-1 exact, noted for scope):
collapsing the bottom two Maj levels into one Maj gate per
superblock ("flattened" depth-(d−1) approximant) has
correlation with IterMaj_3 → (2/π)·arcsin(√(2/π)) = 0.588
(CLT: Corr(Σ_b sign(S_b), Σ_b S_b) = √(2/π) per superblock,
signs correlation (2/π)arcsin(·)); Monte Carlo recomputed:
k=5,d=3 (n=125): corr(IterMaj,flattened) = 0.5594,
disagreement 0.2203; k=3: corr 0.7102, disagreement 0.1449
(trending to the CLT constant from above as k grows).
L2 error Θ(1) for the flattened approximant at any B that is
block-flattening; general B-gate depth-2 approximant lower
bound via sign-rank/pattern-matrix sketch gives only
B ≥ Ω(n^{1/d}) (polynomial) — no exponential blowup proved,
and no construction achieving o(1) L2 error at B ≤ 2^{n^δ}
exhibited. Fourier-degree form: ε-L2 polynomial approximation
of IterMaj_d needs degree D ≈ √n·ω(1) at d=3 (level-weight
concentration at Θ(√n) inherited from Maj_n-scale tails;
gen_03 anchors at depth 2: D=41 for W_{>D}<0.01 at n=121) —
degree is not the obstruction; *circuit-form* construction
is.

## 2. COMPOSED ESTIMATOR: runtime shape conditional on construction field; construction ≡ estimator problem

Composed runtime (if approximant existed with construction
runtime T_constr in shape): T_constr + dial_14 depth-2 moment
estimation exp(O(n/log n)) — fits Tc0RuntimeShape iff
T_constr ≤ 2^{n−n^δ}·poly. But §1(a) shows the existential
approximant (one tuned Maj gate) is found only by knowing
the acceptance to o(1): **construction search for C′ with
|acc(C′)−acc(C)| ≤ o(1) is itself an acceptance estimator**
(formally: given such a constructor in shape runtime +
dial_14 depth-2 estimation, composition is a SepTC0Hyp
estimator — kernel §21 `sepTC0Hyp_of_depthReduction`
(discharged construction, length-preservation argument) and
`sepTC0_of_depthReduction`; conversely any SepTC0Hyp
estimator yields such a constructor by outputting a tuned
Maj^{(t)} with t chosen from its own estimate, acceptance
error ≤ est. error + O(1/√n) binomial gap). So the
construction field `MissingLemma_Depth2ConstructionHyp`
(constrRuntime ≤ runtime in shape + accurate_approx) is
*equivalent* to the open estimator field, not an independent
step — the depth-reduction route relocates the difficulty
from estimation to search without changing it. Checks:
1 FAIL general (construction field refused: equivalence to
SepTC0Hyp above; flattening L2 term Θ(1) at (b) reading);
2 FAIL acceptance-reading construction (circular), PASS
existential-only (recorded as vacuous, not a pass);
3 FAIL (no opened depth-reduction approximation theorem at
this scope; HHTT is PRG not approximation); 4 PASS-conditional
only (runtime sum fits iff construction field holds);
5 PASS (§21 fields + discharged compositions).
Disposition: **FAIL as an unconditional route; conditional
survivor only modulo the construction field, which is the
SepTC0Hyp field restated** (`Depth2ApproxHyp`,
`MissingLemma_Depth2ConstructionHyp`,
`DepthReductionEstimatorHyp` in §21). No blowup exponential
lower bound is claimed: B for acceptance-only is 1 (trivial);
for L2 function approximation on IterMaj_d the proved term
here is flattening correlation →0.588 (Θ(1) error for the
natural approximant), general B-gate lower bound beyond
Ω(n^{1/d}) sketch is open — named, not asserted.

## DOPPLER

Cluster: depth-reduction terms. N_before 1 (existence of
depth-2 approximant with construction in shape);
N_after 1 (construction-search equivalence term — approximation
existence closed trivially in acceptance reading, collapsed
into SepTC0Hyp field); net 0 (existence term closed vacuously,
construction term spawned as the exact equivalence);
zoom +1 (acceptance vs function reading); error_named yes
(flattening corr→0.588, disagreement 0.2203 @k=5; binomial
gap √(2/(πn)) trivial-existence bound). ETA undefined.

## STOP

Depth-reduction: acceptance-only approximants exist trivially
(B=1, error O(1/√n)) but finding them is the estimator
problem (equivalence, kernel §21); function approximation by
flattening fails Θ(1) (corr 0.588 limit, Monte Carlo 0.5594
@k=5,d=3). Conditional survivor modulo construction field
≡ SepTC0Hyp. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §21 (second attempt; first attempt failed on a
  Tendsto.add target mismatch `nhds (0+0)` vs `nhds 0` in
  `sepTC0Hyp_of_depthReduction`, fixed with simpa; the failed
  attempt's sorryAx prints were error-recovery artefacts, not
  source sorries — source grep clean). Final build: all
  `#print axioms` (97 incl. five new §21 prints) subsets of
  trio or none, `sorryAx` none.
- HEAD at start `9b5a36fd` (dial_14); sister commit `2d777fe7`
  landed during the loop (finish-check); our files only here.
- Numerics: Monte Carlo correlations IterMaj_3 vs flattened
  approximant (k=3: corr 0.7102 err 0.1449; k=5: corr 0.5594
  err 0.2203; CLT constant (2/π)arcsin(√(2/π))=0.588095) —
  scratch python in temp, recomputed this room. One discarded
  reading: replicated F_repMaj depth-reduction is trivial
  (computes Maj_n at depth 1); substantive family is disjoint-
  block IterMaj_d, stated in §1(b).
