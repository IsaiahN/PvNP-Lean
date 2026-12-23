# Loop settlement_dial_26: quantum estimator route (no opened implication to SepTC0; query model ≠ classical shape) + iEF width-collapse stall formalized

Scope: Tier C frontier link + settlement-route diversity.
No P=NP/P!=NP claim, no TC0 claim; milestone-only labels
carried. HEAD at start: dial_25 `c24f4c90`, clean.

DECIDES: (1) quantum CAPP/amplitude estimator shape and the
Williams-quantum implication question from opened sources;
(2) iEF width stall point formalized. HOURS: opened-source
fetch (quantumalgorithms.org Thm 5.4/5.5, Theory Lunch
Murray–Williams summary, arXiv:2408.16406 abstract);
one kernel build. PRIOR: dial_11 (Monte Carlo triviality vs
deterministic white-box), dial_23/24 (proof-complexity/GCT/
KW/log-rank/sensitivity skeletons), dial_17 §3 (EF poly
proofs PHP/F_repMaj).

## 1. QUANTUM ESTIMATOR ROUTE: estimator exists in query model; implication to SepTC0Quantum OPEN (exact gap named)

Estimator shape (opened): amplitude estimation (Brassard et
al. 2002, FETCHED quote): given A with
A|0⟩ = √p|y,1⟩ + √(1−p)|G,0⟩, P iterations output p̃ with
`|p̃−p| ≤ 2π√(p(1−p))/P + (π/P)²` w.p. ≥ 8/π² (Thm 5.4/5.5,
quantumalgorithms.org Ch.5). For circuit C: A = uniform
superposition + coherent evaluation of C (gate count
Θ(size) per oracle application, rotations for threshold
gates need precision gates). Queries P = Θ(1/ε) for absolute
error ε; ε = n^{−δ} ⇒ P = n^δ oracle calls, total quantum
gates Θ(size·n^δ) = poly — quantum-poly estimator for *any*
circuit acceptance, trivially (quadratic speedup over
Monte Carlo sampling, which is already poly randomized —
dial_11 distinction: skeleton model is deterministic
classical; quantum estimator is randomized quantum, runtime
in quantum gates, not Tc0RuntimeShape classical time).
Classical simulation of the quantum estimator: statevector
simulation costs 2^n amplitudes ⇒ classical runtime
2^n·poly — conversion obstruction exact term: quantum gate
count poly(n) vs classical simulation 2^n·poly. No free
lunch claimed in either direction.
Ground test F_repMaj^d: acceptance 1/2 exactly (symmetry);
amplitude estimation with P=n^{1/4} queries gives error
O(1/P)=O(n^{−1/4}) = o(1) with Θ(size·n^{1/4}) quantum
gates — but classical Monte Carlo also poly (dial_11), and
deterministic classical is O(n) by symmetry. Query count is
never the obstruction on this family; model conversion is.
Implication question (opened): Murray–Williams STOC 2018
(FETCHED summary): "NQP (non-deterministic
quasi-polynomial time) does not have polynomial-size ACC⁰
circuits" — NQP here is NTIME[n^{log^O(1)} n] classical
nondeterministic (search-text SIAM abstract: "NQP =
NTIME[n^{log^O(1)} n]"), NOT quantum polynomial time.
No opened source this round states: BQP-speedup CircuitSAT
⇒ NEXP⊄TC0 (or SepTc0Quantum with classical NEXP). The
Williams diagonalization needs a nondeterministic hierarchy
theorem in the *same* model as the SAT subroutine:
classical NTIME hierarchy (Williams) / NQP hierarchy
(Murray–Williams, classical NTIME[n^{polylog}]). A BQP
SAT subroutine diagonalizes against BQEXP-type classes
(quantum-classical separations, Grewal–Kumar arXiv:2408.16406
FETCHED abstract: BQP outside uniform GC⁰ via oracle,
Raz–Tal extension — landing class is quantum, not NEXP).
Exact gap named: `QuantumSepTransferHyp.transfer` (§32) —
requires (i) quantum time hierarchy at the needed scale and
(ii) simulation of the resulting BQEXP diagonalizer inside
classical NEXP (false/open: BQEXP vs NEXP relationship is
itself open; no opened implication). Skeleton bound §32
(`QuantumEstimatorHyp` with `query_bound` encoding the
Brassard scaling 1 ≤ P·ε + P²ε²-form, `SepTc0Quantum`,
`sepTc0Quantum_of_quantumEstimator` conditional).
Checks: 1 FAIL unconditional (implication open, gap above);
2 PASS quantum-model only (error O(1/P) by Thm 5.4/5.5);
3 FAIL for SepTc0 implication (no opened theorem);
4 FAIL classical-shape conversion (2^n simulation term);
5 PASS (§32 skeleton). Disposition: **quantum route =
separate model landing (BQEXP/GC⁰-grade separations opened),
not a SepTc0 route; transfer field named-and-open.**

## 2. iEF WIDTH STALL: formalized collapse point

Width-based lower bounds (Resolution/EF): track max #variables
(width) in a line; restriction does not increase width;
small width ⇒ small proof (size-width tradeoffs). EF extension
rule: introduce new variable z with definition z ↔ φ
(arbitrary formula). Written line {z} has width 1 while its
expansion φ has arbitrary width: kernel example §32
`width_collapse_example` (DISCHARGED): ∀F (Finset vars),
∃ ext line with card 1 — width on written lines is not
extension-invariant: a one-step extension collapses width
w → 1. Hence any width measure on iEF/EF derivations must be
defined on *expanded* lines, where the extension step can
jump width 1 → w in one inference: the restriction/width
induction breaks exactly at the extension-introduction step
(erasure of extension variables under restriction is not a
derivation of the restricted formula at the same width
bound — the standard stall, here pinned to the kernel
example: written-width queries the wrong invariance).
Consequence for dial_24 test: no width argument on written
lines can give superpoly iEF/EF lower bounds without a
measure invariant under extension — and such measures
(e.g. semantic width / proof complexity measures for EF)
are exactly the open named content
(`MissingLemma_IefWidthHyp` in paper terms; §32 binds the
collapse example + `IEFCandidateHyp` from dial_24 §30).
PHP/F_repMaj remain the poly-proof witnesses (dial_17):
extension variables are precisely what makes their EF
proofs short. Disposition: **stall formalized as written-vs
-expanded width non-invariance (kernel example); iEF LB
route remains (c) with this exact obstruction named.**

## DOPPLER

Cluster: quantum/iEF terms. N_before 2 (quantum implication
shape; iEF width stall); N_after 2 (hierarchy-mismatch gap
term BQEXP-vs-NEXP; extension-collapse term) — contents
sharpened; net 0; zoom +1 (model-conversion level);
error_named yes (2^n classical simulation term; width 1 vs
arbitrary w collapse). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §32 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (143 incl. three new §32 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start/finish-check: dial_25 `c24f4c90`; our files only.
- Opened sources FETCHED this room: quantumalgorithms.org
  Ch.5 Thm 5.4/5.5 (Brassard et al. 2002 amplitude estimation
  error bound verbatim), Theory Lunch Murray–Williams summary
  (NQP = nondeterministic quasi-poly, STOC 2018), arXiv:2408.16406
  abstract (Grewal–Kumar quantum-classical separations).
  ICM survey PDF fetch FAILED (recorded, not relied on).
