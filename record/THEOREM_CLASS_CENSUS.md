# Theorem-class census — classes only (BULK HARVEST, PROVISIONAL)

**Scope:** 831 unique arXiv records from 30 `cs.CC` queries, deduplicated. Ten multi-label
keyword classes. Zenodo was reachable but size-capped from this environment, so this is
**one closure**, not two witnesses (Fig 2 :31 — two scrapes of the same corpus are one pool).

**Status:** every row is a MEASUREMENT of what text mentions, not what a theorem settles.
No class draws a boundary until its sources are opened and the METHOD/12 worksheet is
filled. Boundary statuses below are provisional hypotheses about where to cut, not rulings.

| class | papers | effect — what you would see if this class paid | what it closes | what it leaves open | provisional cut status |
|---|---:|---|---|---|---|
| `CIRCUIT_LOWER_BOUND` | 404 | an explicit function needs circuit size above a bound | small-circuit claims for that function | the specific function, bound and model | capability — cut by model |
| `CONDITIONAL_IMPLICATION` | 285 | one statement yields another under a stated premise | nothing unconditionally | every premise | conditional — do not count as excluded |
| `FINE_GRAINED` | 259 | a fine-grained assumption yields a bound for a specific problem | fast algorithms under SETH/ETH | routes not using that assumption | conditional — assumption-dependent |
| `AVERAGE_CASE_SAMPLING` | 219 | a hard distribution is sampled, or a sampler dominates an ensemble | reductions violating domination | the sampler complexity and the ell-gap | live — overlaps the frontier |
| `PROOF_COMPLEXITY` | 166 | tautologies need proofs above a size bound in a named system | p-boundedness of that system | the implication to Boolean circuits | exclusion + conditional |
| `ARITHMETIC_VPVNP` | 149 | an algebraic lower bound transfers or fails to transfer | algebraic transfer routes | non-algebrizing routes | transfer excluded; algebraic ground held |
| `CONSTRUCTIVE_REFUTER` | 131 | an explicit witness certifies a separation | nonconstructive-only claims | feasibility and NP-verifiability | live — supplies NO-instances |
| `BARRIER` | 124 | a proof attempt fails for a stated structural reason | whole proof families at once | routes outside the barrier class | exclusion class — cut first |
| `CRYPTO` | 86 | a cryptographic primitive yields a separation | unconditional claims | the primitive's assumption | conditional |
| `ANTICHECKER_META` | 39 | an explicit NO-instance / adversary is constructed for a solver | the "unknown antichecker" node | EF-efficiency and worst-case AH | live — the frontier itself |

## Recursive cut order (how to use this)

1. **Cut `BARRIER` first.** It is the only class that excludes whole families regardless of
   cleverness. Open each barrier source, fill the worksheet, and attach a figure line and a
   reverser. This removes the most nodes per unit of work.
2. **Cut `ARITHMETIC_VPVNP` second.** The algebraic transfer is excluded; the algebraic ground
   itself is certified. This closes the algebra-to-bits corridor without touching the live frame.
3. **Split `CONDITIONAL_IMPLICATION`, `FINE_GRAINED` and `CRYPTO` into premise-ledger rows.**
   They are proved implications with unproved premises — excluded *only under* their assumptions,
   never counted as unconditional exclusions.
4. **Zoom into the live three:** `ANTICHECKER_META` (39), `AVERAGE_CASE_SAMPLING` (219) and
   `CONSTRUCTIVE_REFUTER` (131). Sort by relevance, open the top candidates, and fill the
   worksheet. Only then may a node be plotted or a boundary drawn.
5. **`CIRCUIT_LOWER_BOUND` (404) is a capability class, not a barrier.** Cut it by circuit model
   (AC0, monotone, depth, formula, general) before treating any row as an exclusion.

## Deeper cut: CIRCUIT_LOWER_BOUND by model (2026-11-27)

Question: are we ready to go beyond countries? Answer: **no** — but one country
was partitioned. Keyword partition of the 404 circuit-lower-bound records by model
(multi-label; counts overlap):

| model | hits | what it closes / leaves |
|---|---:|---|
| general circuits | 151 | the live sub-country — hard bounds here are the relevant capability |
| quantum / other | 73 | no Boolean crossing; TOOL only |
| AC0 / constant depth | 57 | model-specific; does not transfer to general circuits |
| monotone | 55 | model-specific; does not transfer |
| formula / branching program | 39 | model-specific; partial transfer only |
| depth hierarchy | 17 | model-specific |

This is still a MEASUREMENT — no paper body was opened, so the country gate stays
AMBER. But it removes the excuse "404 papers = one unexplored country": the class
is now six sub-countries, four of which are model-specific and cannot by themselves
answer the Boolean question.

## Readiness verdict beyond countries

Not ready. Still open at the country/nation stratum:

- the four live classes (antichecker 39, constructive refuters 131, average-case
  sampling 219, general-circuit lower bounds 151) have **named leads but unopened bodies**;
- the generic barrier families (25 "barrier to lower bounds" hits and 2
  meta-complexity hits) are marked *open individually* — not explored;
- the four rejected claimant preprints were rejected by matching to prior claims,
  not by opening each source — their rejection is provisional;
- conditional implications (285), fine-grained (259) and crypto (86) are split
  into premise-ledger rows but not individually verified.

The correct next cut is to open the top candidates inside those four live classes
and the generic barrier families. Until that is done, the residual shape is known
but the descent is not earned — the L2 and L4 gates say exactly this.

## What this does not measure

- It does not measure whether a theorem is true, correctly named, or relevant.
- Classes are multi-label and overlap. Counts are not independent witnesses.
- A class with many papers is not a class with a viable route (Fig 8 :39).
- arXiv `cs.CC` is one closure. OpenAlex and Semantic Scholar were budgeted/rate-limited; Zenodo
  was size-capped. Nothing here is a proof of absence.

## Reversers

Every class-level status is reversible by an opened paper whose theorem crosses it, or by a
checker receipt. Until then the statuses are where to look, not what is true.

---

# Barrier cut tree — deeper cut within the classes

The `BARRIER` class has 124 keyword hits. Mining them by named family yields ten barrier
families. **A keyword hit is not a barrier theorem.** Each row below is typed by whether its
source was opened, is held from the prior record, or is a candidate to reject.

| barrier family | hits | EXCLUDES | LEAVES OPEN | status |
|---|---:|---|---|---|
| Relativization (Baker–Gill–Solovay 1975) | 38 | diagonalization proofs that relativize | non-relativizing routes | named + prior record; Fig 6 :23 |
| Natural proofs (Razborov–Rudich 1994) | 31 | constructive + large + useful properties under a PRG | non-natural properties | named + prior record; Fig 13 :115 |
| generic "barrier to lower bounds" | 25 | nothing until opened | everything | PROVISIONAL — open individually |
| proof-complexity barriers | 10 | p-boundedness of a named system | the Boolean implication | mixed; EF specifically OPEN |
| derandomization barriers | 8 | natural-proof-style derandomization routes | non-constructive routes | conditional on PRG assumption |
| Algebrization (Aaronson–Wigderson 2009) | 6 | algebrizing algebra→bits transfer | non-algebrizing routes | source opened; Fig 6 :23 |
| GCT occurrence obstructions | 5 | occurrence-obstruction route | non-occurrence GCT | prior record: excluded |
| algebraic natural proofs | 5 | algebraic proof strategies lacking a circuit bridge | other algebraic routes | prior record: excluded |
| meta-complexity barriers | 2 | nothing until opened | everything | PROVISIONAL |
| coAM / nonadaptive barrier (TR26-052) | 2 | parametric-honest nonadaptive reduction to GapLearn | ADAPTIVE reduction only SUGGESTED, not constructed; Avoid route also closed by AM∩coAM (STOC 2026) | source opened; in live shape |

Also in the harvest: the **Pich–Santhanam barrier** (JACM 2026) — excludes dropping the
hypothesis of a concrete proof-system→circuit implication; source opened; breakthrough-equivalent.

## Rejected candidates — no boundary drawn

These preprints surfaced as barrier-class hits but mirror proof claims already rejected in
`TETHER_VPVNP_TRANSFER_RECORD.md`. They are **not** certified barriers and draw no edges:

- `arXiv:2508.13200` "An Intrinsic Barrier for Resolving P = NP (2-SAT as Flat, 3-SAT as
  High-Dimensional Void-Rich)" → the rejected homology / Betti-dichotomy family.
- `arXiv:2512.11820` "Toward P vs NP: An Observer-Theoretic Separation via SPDP Rank..." →
  the rejected observer-theoretic / rank family.
- `arXiv:2608.05613` "Predictor-Impossibility Theorem" → the rejected Chaitin-Ω family.
- `arXiv:2604.16389` "Complex Boolean Turing Machines..." → asserts a semantic framework
  escapes three barriers; no opened receipt, no boundary.

This is the bulk-harvest failure mode made concrete: a paper can *claim* a barrier without
being one. Rule 2 of METHOD/12 exists for exactly this case.

## Cut result

After the barrier cut, the class landscape reduces to:

- **Fully cut by barrier:** the algebrizing transfer inside `ARITHMETIC_VPVNP`; the
  nonadaptive slice of `AVERAGE_CASE_SAMPLING`; the hypothesis-drop move inside
  `CONDITIONAL_IMPLICATION`; natural-proof and occurrence-obstruction strategies.
- **Cut conditionally:** `FINE_GRAINED`, `CRYPTO`, and the rest of `CONDITIONAL_IMPLICATION`
  — excluded only under their stated premises, never unconditionally.
- **Surviving the cut:** `ANTICHECKER_META` (39), `CONSTRUCTIVE_REFUTER` (131), the adaptive
  part of `AVERAGE_CASE_SAMPLING`, and `CIRCUIT_LOWER_BOUND` partitioned by circuit model.
- **Not cut at all:** terra incognita. A barrier cut removes routes inside the map; it adds no
  atom and proves no absence (Fig 8 :39).

## Reversers

Every row above is reversible by an opened paper whose theorem crosses the barrier, or by a
checker receipt. The rejected candidates are reversible only by an opened receipt that
overturns the prior rejection - not by their own abstracts.

## Imports from differing closures (2026-11-28, automation run 2)

METHOD/13 step 6 was applied twice: when the circle stopped shrinking, the move was
an import, not more scraping. The two new closures opened this run:

- **Learning-theoretic boosting** — ECCC TR26-052 Section 1.3 only *suggests* adaptive
  reductions; every NP-hardness reduction in that paper is nonadaptive. Schapire 1990,
  Freund–Schapire 2012, Feldman 2010, Kalai–Kanade 2009 are learning algorithms, not
  complexity-theoretic gap reductions. HN21 is Hirahara–Nanashima (FOCS 2021), whose
  agnostic boosting has a cubic hypothesis-size blowup; GK23 is Goldberg–Kabanets
  (CCC 2023). No concrete adaptive reduction closing ℓ/polylog ℓ vs O(ℓ) was found.
  Reverser: exhibit one that evades the coAM barrier and the cubic blowup.
- **Interactive-proof / iEF** — arXiv:2405.02232 lands at `#P ⊈ FP/poly`, hence
  `PSPACE ⊈ P/poly`, **not** NP vs P/poly. Blockers: a #P-powerful LFKN sum-check
  prover; soundness must be efficiently provable in iEF; `iEF^{tt(h)}` is only
  conditionally Cook–Reckhow; no EF→iEF magnification is known. An unconditional
  strengthening would trigger the Pich–Santhanam barrier (NEXP ⊄ P/poly). Reverser:
  an explicit Taut protocol with an NP-only prover, iEF-proved soundness, iEF-proved
  average-case hardness, and a superpolynomial lower bound for that system.

Neither import shrinks the circle. FINE_GRAINED was re-anchored in run 1 (bounded-width
ETH/SETH refuted; unbounded-width SETH and OV survive). All four residual premises remain
open, and no terminal receipt exists.


## Imports from differing closures (2026-11-28, automation run 3)

Three more closures were opened after the circle failed to shrink twice:

- **SAT certificate engineering** — DRAT-trim, SAT Competition 2023, FRAT,
  cake_lpr, CakeML, the 200 TB Pythagorean-Triples certificate, Buss–Thapen
  RAT⁻ separations, Cook–Reckhow framing. A receipt here is a per-instance,
  polynomial-time-checkable derivation log ending in the empty clause. It
  audits one formula's UNSAT; it is not p-boundedness and gives no circuit
  lower bound. Reverser: a single proof system with polynomial-size receipts
  for all UNSAT plus feasible interpolation.
- **Formalization libraries** — cslib-frontier (MCSP, GapMCSP, MCSP in NP,
  P/NP/coNP, Cook–Levin), Complexitylib magnification, Mathlib
  formal-conjectures, Isabelle AFP, Coq ITP 2021, DeepMind formal-conjectures.
  Statements are formalized; NONE of the four residual premises is
  (EF not p-bounded, feasible antichecker, E hard subexp, adaptive ell-gap),
  nor half-Levin witness extraction or the EF bridge bound. Terminal receipt
  requires the exact Boolean statement with zero sorries/axioms plus all four
  premises discharged separately — not found.
- **Proof-complexity monographs** — Cook–Nguyen, Arora–Barak, Krajíček's
  feasible interpolation and τ-formulas, Grochow–Pitassi IPS, Pich–Santhanam
  Proposition 1, iEF and quantified C-Frege disjunctions. No unconditional
  implication from proof lower bounds to unrestricted Boolean circuit lower
  bounds exists. The known bridges point the other way (circuit → proof via
  feasible interpolation), land at algebraic circuits (IPS → VP≠VNP), or are
  conditional (iEF → #P ⊈ FP/poly). Cook–Reckhow is an equivalence with
  NP = coNP, not a circuit bridge.

All three report crosses_residual = false. The circle is unchanged: one
composition, eight inclusion rules, four open premises, no terminal receipt.

## Foundational originals: attribution corrections (2026-11-28, run 4)

Opened originals, not surveys: Cook 1971, Levin 1973, Karp 1972, Razborov–Rudich
1994/1997, Aaronson–Wigderson 2009, Lipton–Young 1994/2002, Feige–Kilian 1997,
Levin 1986. Corrections to earlier map labels:

- **Antichecker** is Lipton–Young (STOC 1994 / SICOMP 2002), not Feige–Kilian;
  Feige–Kilian's actual paper is refereed games (STOC 1997). Set existence is
  conditional on hardness at size s, not ZFC-unconditional.
- **Levin domination** is Levin 1986 (SIAM J. Comput. 15(1)), not Levin 1973;
  Levin 1973 universal search problems are a separate unmapped object.
- **Algebrization** (Aaronson–Wigderson) is asymmetric for inclusions vs
  separations and contains no VP/VNP/permanent/algebra-to-bits transfer claim;
  the map's earlier transfer wording was an extrapolation. The barrier half
  ("any P vs NP resolution needs non-algebrizing techniques") is verified.
- **Range avoidance / Missing-String** is not a Lipton–Young object; the
  correct object is the antichecker.

Unmapped named objects from the originals: Cook's {DNF tautologies} and
proof-procedure complexity; Karp's 21 problems and polynomial-depth backtrack
search; Levin 1973 universal search problems and (r,p,s) reductions; RR's
AC0-natural proofs and unconditional discrete-log boundary; AW's non-k-algebrizing
theorem and stronger target list; Feige–Kilian refereed games.

Reverser: an opened original proving any of the corrected attributions wrong
(e.g. Feige–Kilian authoring the antichecker theorem, or AW stating a VP≠VNP
transfer). None was found. The circle is unchanged.


## Automation run 5: three constructive closures (2026-11-28)

Opened because they could plausibly construct the explicit NO-instance A or
realize the sampling gap:

- **Pseudorandomness / extractors** — Trevisan weak designs, Guruswami-Umans-
  Vadhan condensers, Reingold-Shaltiel-Wigderson, Umans hitting sets, Vadhan
  survey, Lipton-Young original, Pich 2022. Explicit extractors and condensers
  exist; the closest polylog-vs-linear phenomenon is a seed/output tradeoff,
  not the ell/polylog(ell) vs O(ell) sampling gap. Lipton-Young antichecker
  verification is Sigma_2^P, not NP. No explicit NP-verifiable A.
- **Coding / LTC / PCP** — Annals 2026 c^3-LTC, left-right Cayley complexes,
  Error Correction Zoo, univariate sumcheck, Thaler sum-check, PCP soundness.
  Explicit locally testable codes exist; local self-correction and witness-
  preserving reductions are generic extraction patterns, not a residual-specific
  half-Levin extraction and not an explicit NO-instance set A.
- **Quantum complexity** — MIP*=RE, Raz-Tal oracle BQP not in PH, quantum PCP,
  QCPH random-oracle separations. Results are computability-level (RE) or
  oracle-relative; quantum PCP is open; targets are halting and correlation
  sets, not SAT. No crossing to classical Boolean P vs NP.

Reversers: an explicit NP-verifiable antichecker construction from any of these
closures; a residual-specific witness step; or an unrelativized classical
consequence. None found. Circle unchanged; no receipt.


## Automation run 6, part 2: GCT originals (2026-11-28)

Opened Mulmuley-Sohoni, Bürgisser-Ikenmeyer-Panova (arXiv 1604.06431),
Bürgisser-Landsberg-Manivel-Weyman, Grochow-Mulmuley-Qiao, Blasiak et al and
Christandl et al. Correction: the occurrence-obstruction impossibility
(Theorem 1.4, n >= m^25) rules out ONLY the occurrence route for separating
padded permanent from the determinant orbit closure. The paper explicitly does
not rule out multiplicity obstructions, and Mulmuley's GCT V redirects to them.
P vs NP appears as motivation/analogy, not a proved implication. No explicit
candidate family and no explicit antichecker A is constructed; matrix-multiplication
barriers are separate method-specific results.

Reverser: a proved multiplicity obstruction, or a GCT implication reaching
Boolean P vs NP. crosses_to_boolean = false. The map's earlier broad label
"GCT occurrence obstructions excluded" is narrowed to the occurrence route only;
multiplicity remains OPEN. Circle unchanged.


## Automation run 6: communication, GCT, computability (2026-11-28)

Communication originals (Yao, Babai-Frankl-Simon, Kushilevitz-Nisan, Sherstov,
Jukna, Rothvoss): CC separations are model-internal and explicitly not Turing-
machine P vs NP; the only polylog gap is log-rank. No explicit A or crossing.

GCT originals: Bürgisser-Ikenmeyer-Panova Theorem 1.4 rules out occurrence
obstructions for n >= m^25; it explicitly does NOT rule out multiplicity
obstructions. P vs NP is motivation only; no explicit candidate family and no
Boolean implication. Corrected boundary: occurrence route closed, multiplicity
route OPEN.

Computability / recursion: Turing/Rice/Friedberg-Muchnik diagonalization proves
undecidability and time hierarchies (P ⊊ EXPTIME, NP ⊊ NEXPTIME) but relativizes;
arithmetical strictness does not descend to PH. No non-relativizing P vs NP route
and no explicit NP-verifiable A; feasible antichecker remains a hypothesis.

Reversers named for each; none found. Circle unchanged; no receipt.


## Automation run 6, part 4: learning-theory originals (2026-11-28)

Opened Valiant 1984 (PAC), Pitt-Valiant 1988, Kearns-Vazirani 1994, Angluin
1988, Littlestone 1988 (WINNOW), Schapire 1990, Feldman 2009/10 and
Kalai-Kanade 2009 full texts. None contains the terms coAM or antichecker.
Classic NP-hardness of consistent-representation finding is nonadaptive and
conditional (R != NP); boosting adaptivity is internal to the learner. TR26-052
Theorem 1.12 runs the reduction INTO coAM containment, so an NP-complete language
cannot cross unless NP is contained in coAM. The suggested adaptive escape comes
from TR26-052's citation of boosting, not from any original.

constructs_set_A = false, crosses_coam = false. Reverser: an actual adaptive
NP/gap-to-GapLearn reduction evading coAM, or an NP-verifiable A derived from
hard-core sets. None found. Circle unchanged; no receipt.


## Automation run 7, part 3: cryptography originals (2026-11-28)

Opened Goldreich-Levin 1989, Goldwasser-Micali, GMR/GMW zero knowledge,
GGSW witness encryption (ePrint 2013/258 full paper), Gentry-Lewko-Waters
2014, and BGIRSVY obfuscation. GL decodes a full witness from a 1/2+epsilon
inner-product predictor, presuming the predictor — not a half-Levin step for
the residual. Witness encryption promises correctness given a witness and
semantic security ONLY when x is NOT in L; the definition is explicitly silent
when x is in L but the decrypter knows no witness — exactly the residual case.
Obfuscation and ZK are hiding/impossibility results. No source supplies an
NP-verifiable antichecker set A, a witness-extraction step, or a P vs NP crossing.

supplies_witness_step = false, constructs_set_A = false. Reverser: an actual
extraction algorithm for x in L without a witness, or an NP-verifiable A from a
primitive with a receipt. None found. Circle unchanged.


## Automation run 7: cryptography, information theory, optimization (2026-11-28)

Cryptography originals: Goldreich-Levin decodes a full witness from a
1/2+epsilon inner-product predictor (not a half-Levin step); witness encryption
is explicitly silent for x in L without a witness — the residual case.
Obfuscation/ZK are hiding or impossibility results. No A, no crossing.

Information theory / statistics: rate-distortion, property testing and
hypothesis-testing exponents are statistical/query machinery; the O2P range-
avoidance witness is input-oblivious and lands in P/poly; the Topological
Collapse claim lacks a validated dichotomy. No A, no ell-gap, no crossing.

Optimization / convex geometry: Lipton-Young min-max gives existence with
Sigma_2^P verification; SOS/SDP gives PSD Gram certificates with proof degree,
not sample size; LP/SDP solve over reals, not finite NP-verifiable sets.
Efficient Adversaries Condition 2 remains an assumption. No A, no crossing.

Reversers named for each; none found. Circle unchanged; no receipt.


## Automation run 8, part 1: counting complexity (2026-11-28)

Opened Valiant 1979 (#P, permanent completeness), Toda's theorem and Fortnow's
simple proof (PH contained in BPP^oplus P contained in P^#P), #SAT completeness,
FP=FNP iff P=NP, approximate counting. These are containments, completeness and
conditional equivalences — not separations, not explicit NO-instance sets, and
not the ell/polylog(ell) vs O(ell) sampling gap.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground receipt
turning a containment/completeness fact into an explicit NP-verifiable A, a
realized sampling gap, or a Boolean separation. None found. Circle unchanged.


## Automation run 8, part 2: descriptive complexity (2026-11-28)

Opened Fagin 1974 (NP = ESO), Immerman-Vardi (P = FO[LFP] on ordered
structures), Immerman-Szelepcsenyi (NL = coNL, explicitly not transferable to
time), graph canonization and order-independent query results. The logical link
P = NP iff FO(LFP) = ESO is an equivalent reformulation of an OPEN problem, not
a proof. Order-independent P logic remains open; graph canonization is
quasipolynomial. No explicit NP-verifiable A and no ell/polylog(ell) vs O(ell)
sampling gap appears in this closure.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a natural logic
for PTIME on unordered structures yielding A, or a constructive order-independent
characterization. None found. Circle unchanged.


## Automation run 8, part 3: parameterized complexity (2026-11-28)

Opened Downey-Fellows W hierarchy, Downey-Rogan parameterized circuit
complexity, Pich-Santhanam, a magnification survey, the 2026 k-Clique
refutation, the distinct k x k Clique hypothesis, a sampling protocol paper,
and a relativized SAT-exponent result. FPT != W[1] remains the untouched
parameterized analogue of P != NP. The fine-grained k-Clique hypothesis was
refuted in an unrefereed November 2026 preprint; the distinct k x k Clique
hypothesis still stands. Gap-MCSP[s, s log n] is exactly the
ell/polylog(ell) vs O(ell) assumption, not a realized gap. Anticheckers run
lower bound -> A; inverting them is conditional and self-defeating under
Pich-Santhanam Proposition 1.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a verified
inversion receipt or independent verification of the refutation. None found.
Circle unchanged; no receipt.


## Automation run 9, part 2: algorithmic information theory (2026-11-28)

Opened Scholarpedia AIT/universal search, Kabanets-Kolokolova chain rule
(ECCC TR25-089), OPS anti-checker lemma, Pich-Santhanam metamathematics, and
two unrefereed/withdrawn P vs NP preprints. AIT defines K, Kt, Omega and
universal Levin search; the chain-rule equivalence depends on
GapMcKtP NP-hardness plus E not in io-SIZE[2^o(n)]; anti-checkers are
constructive only under NP contained in Circuit[poly]. The penalty is
ell*O(log t), not the ell/polylog(ell) vs O(ell) sampling gap. No explicit
NP-verifiable A and no Boolean separation.

constructs_set_A = false, realizes_ell_gap = false. Reverser: an unconditional
chain-rule separation or explicit A. None found. Circle unchanged.


## Automation run 9: independence, AIT, classical circuit originals (2026-11-28)

Independence / set-theoretic logic: no proved independence of P vs NP from PA
or ZFC; independence is only suggested by barriers. A technique-level result
says PA/ZFC independence by current methods would already yield near-polynomial
NP algorithms. The standard ZFC-independence catalogue omits P vs NP.

Algorithmic information theory originals: K, Kt, Omega and universal search;
chain-rule equivalence depends on GapMcKtP NP-hardness and E not in
io-SIZE[2^o(n)]; anti-checkers constructive only under NP contained in
Circuit[poly]. Penalty ell*O(log t), not the sampling gap.

Classical circuit lower bound originals: Shannon/Lupanov counting is
non-explicit; Furst-Saxe-Sipser (correcting the earlier "Frazier-Stan-Sachs"
label), Ajtai, Hastad and Razborov-Smolensky prove restricted-class bounds, not
P/poly; natural proofs blocks the SAT-discrepancy strategy under PRFs; only
crossing criterion (SAT not in P/poly) is conditional.

All three: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged; no receipt.


## Automation run 10, part 1: SAT solver engineering (2026-11-28)

Opened SAT problem, SAT solver, DPLL, CDCL, proof-complexity link, SAT
Competition 2026, HordeSat. Empirical scalability is explicitly distinct from
unchanged exponential worst case. Tree-like Resolution and Resolution lower
bounds rule out efficient DPLL/CDCL algorithm families, not SAT in P. No explicit
NP-verifiable NO-instance set A, no ell/polylog(ell) vs O(ell) sampling gap,
no crossing; p-boundedness would give NP=coNP and remains open.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a worst-case
polynomial SAT algorithm or an explicit NP-verifiable A. None found. Circle
unchanged.


## Automation run 10, part 2: extremal combinatorics (2026-11-28)

Opened Erdos probabilistic method, Ramsey theorem and SAT+CAS/DRAT-trim
certificates for R(3,8)/R(3,9), Szemeredi regularity, graphons, container
method, graph removal lemma, explicit expanders. The probabilistic method is
explicitly nonconstructive; Ramsey certificates are huge per-instance proofs;
regularity has tower-type bounds; containers and expanders are counting/seed-
output tools. No explicit NP-verifiable antichecker set A over SAT truth
tables, no ell^{1-o(1)} vs O(ell) sampling gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit
input-dependent NP-verifiable A with EF-proved transformation, or an adaptive
gap-closing reduction. None found. Circle unchanged.


## Automation run 10, part 3: tacit-knowledge / proof-explanation practice (2026-11-28)

Opened the tacit-knowledge essay, FAILURE_MODES.md, METHOD/10, METHOD/12,
the local record and README. Rule: text carries context, some subtext and
almost no pretext; only the ground settles truth. A complete, sourced, typed
map can still leave the answer unreachable. Calling the map the theorem is
verdict overreach. Every boundary must be scoped to what was measured and carry
a named reverser; only a ground receipt makes a claim grounded.

This is a rule import, not a crossing. Reverser: an opened checker receipt, a
proof crossing the gate, or an outside frame reporting a shape failure. The
circle is unchanged; no receipt.


## Automation run 11: algorithms/DS and category/topology (2026-11-28)

Algorithms/data structures originals (Knuth, union-find, DFS, Fibonacci heaps,
CLRS, Hopcroft-Karp, dynamic shortest paths) give efficient polynomial/almost-
linear algorithms and conditional fine-grained lower bounds. No NP-verifiable
antichecker set over SAT truth tables, no crossing.

Category/topology/HoTT originals (Lawvere, Mac Lane, Grothendieck topoi,
Lurie, HoTT Book, Voevodsky, effective homology) are foundational/homotopical.
Effective homology computes chain complexes; it does not certify SAT instances.
The rejected homology/Betti claimant finds no legitimate support; the claimed
step is a category error, not a theorem.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.


## Automation run 11, part 3: statistical physics (2026-11-28)

Opened Barahona 1982 NP-hardness of 3D Ising spin-glass ground states,
percolation NP-hardness (ECCC TR15-132), Bogdanov-Trevisan average-case survey,
Pich-Santhanam, Neukart thermodynamic claimant, Cole-Brown critique of the
observer claimant, and Stanford Encyclopedia. Rigorous receipts import
NP-hardness INTO physical models; they never export a separation out. Entropy
annealing is a heuristic; the observer claimant is refuted as a non-Turing-
equivalent model with no nonpolynomiality proof. No explicit NP-verifiable A
and no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground-certified
physical argument exporting a Boolean separation. None found. Circle unchanged.


## Automation run 11, part 4: automated reasoning (2026-11-28)

Opened Robinson resolution 1965, SLD/Prolog, tableaux, DPLL, SMT/DPLL(T),
Cook 1971, magnification (OPS, Chen et al), Pich-Santhanam and Atserias STACS
2025. Resolution/tableaux/DPLL are complete refutation procedures with
exponential worst case; the only ground receipt here is that the Anti-Checker
Hypothesis is FALSE (ITCS 2020 Corollary 62, locality barrier). Witnessing
formulas and magnification remain conditional; the short-proof vs SAT question
is explicitly open. No explicit NP-verifiable A, no realized ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a reverse
construction to an explicit NP-verifiable A with EF-proved transformation.
None found. Circle unchanged.


## Automation run 12, part 1: cognitive science / analogy (2026-11-28)

Opened METHOD/07-WATSON_ANALOGUES.md, ANALOGUE_TRAVERSE_RECORD.md, the local
transfer record, METHOD/03, Gentner 1983 structure-mapping, Hofstadter 2001,
the WATSON GPT charter and Wikipedia on analogy. Analogy transfers relations,
form, method and research programs as named reversible hypotheses; it does not
transfer truth, identity or ground. A gate, criterion or barrier is not the
ground. No crossing, no explicit NP-verifiable A; analogy licenses the residual
shape and the choice of import, not the answer.

Reverser: an exact checked Boolean receipt or construction of the input-dependent
NP-verifiable A with EF bridge. None found. Circle unchanged.


## Automation run 12, parts 2-3: visualization and knowledge representation (2026-11-28)

Visualization / cartography: quadtree tri-state (homogeneous known, grey mixed
must refine, blank not rendered), tiled zoom levels, Hilbert/Z locality order,
overview-zoom-filter-details-on-demand and focus+context. A circled residual is
honest only if labeled with its exact cell set, the decidable test that declared
it residual, and an update rule. Rule import only; no crossing.

Knowledge representation / ontology / FCA / DL: OWL 2 EL/QL/RL reasoning is
classified in P/AC0/LogSpace; DL trades expressiveness for decidability; FCA
handles exponential output. No explicit NP-verifiable A, no crossing; the sole
SAT antichecker source remains conditional (Pich-Santhanam).

Both report crosses_to_P_vs_NP = false, constructs_set_A = false. Reversers
named; none found. Circle unchanged.


## Automation run 12, part 4: history / philosophy of proof (2026-11-28)

Opened Hilbert's program, Godel incompleteness (SEP), Lakatos, Thurston's
"On proof and progress", Mac Lane, Curry-Howard and SEP mathematical
explanation. Proof is a social/critical achievement, a leading idea organizing
steps, and a fallible thought-experiment; a map, plan or transcript is not the
proof. Checkers verify against an independently fixed relation or type; no
document certifies itself. A map claiming to be the theorem is a category
mistake. No explicit NP-verifiable A and no crossing.

Reverser: a checker receipt against an independently fixed relation, or a
Lakatosian counterexample. None found. Circle unchanged.


## Automation run 13, part 1: automata / formal languages (2026-11-28)

Opened Kleene regex, Chomsky hierarchy, Myhill-Nerode, pumping lemma, finite
automata, Turing 1936 and Cook-Levin. Regular-language characterizations and
grammar hierarchies; regex-to-DFA exponential blowup is representational, not
the ell-gap. Cook-Levin gives the ordinary polynomial-time SAT verifier and
explicitly says P vs NP is unsolved. No explicit NP-verifiable antichecker set
A over SAT truth tables, no sampling gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an automata
original constructing an input-dependent NP-verifiable A. None found. Circle
unchanged.


## Automation run 13, part 2: game theory / economics originals (2026-11-28)

Opened von Neumann minimax, Nash, Arrow-Debreu, PPAD/TFNP, Yannakakis, Yao's
principle, Shapley and mechanism design. Min-max gives saddle points via LP
duality; fixed-point existence (Nash, Arrow-Debreu) is non-algorithmic; PPAD/TFNP
gives polynomially checkable total witnesses but cannot be NP-complete. Yao's LP
hard distributions fail succinctness. No explicit NP-verifiable antichecker set A
and no crossing; the derived second-equilibrium question is NP-complete but
presupposes a known equilibrium.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an LP/fixed-point
construction yielding an explicit NP-verifiable A with EF bridge. None found.
Circle unchanged.


## Automation run 13, part 3: distributed computing (2026-11-28)

Opened Lamport clocks, Byzantine Generals, Paxos, Linial's LOCAL model, FLP
impossibility and the PODC/Dijkstra canon. These give happened-before order,
agreement thresholds, quorum protocols, round/locality lower bounds and
asynchronous-scheduling impossibility. None constructs an NP-verifiable
antichecker set over SAT truth tables, no ell-gap, no Boolean P vs NP crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a distributed or
locality result yielding an explicit NP-verifiable A. None found. Circle unchanged.


## Automation run 13, part 4: molecular / DNA computing (2026-11-28)

Opened Adleman 1994 DNA computing, P systems, CRN reachability (SWAT 2026),
tile self-assembly and Pich-Santhanam. DNA NP-solving requires exponentially
many molecules and was abandoned for scaling; P systems give conditional
frontiers; CRN and self-assembly give completeness classifications with an
explicitly OPEN gap. No NP-verifiable antichecker set A over SAT truth tables,
no ell-gap, no Boolean P vs NP crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a molecular
construction yielding an explicit NP-verifiable A. None found. Circle unchanged.


## Automation run 14, part 4: analog / continuous computation (2026-11-28)

Opened Vergis-Steiglitz-Dickinson 1986 (correcting an earlier "Vergis-Chen"
label), BSS machines, GPAC, computable analysis, real RAM, hardness magnification.
IMPORTANT: Lemma 27 of arXiv:1911.08297 constructs an explicit NP-verifiable
antichecker set A = {(y_i, f(y_i))} CONDITIONAL on NP subset of NC1; existence
is by counting. This is the closest any import has come to constructing A, but
the premise is unproved and the implication does not yield P vs NP. Vergis-
Steiglitz-Dickinson assume P != NP; BSS NP-completeness is an analogue with no
transfer theorem. No unconditional receipt, no crossing.

Reverser: an unconditional discharge of NP subset of NC1, or an EF-proved set A
with the four premises discharged. None found. Circle unchanged.


## Automation run 15, part 1: AI formalization agents (2026-11-28)

Opened openai/math (730 manuscripts, ~42% top-line formalization, raw research
data), anthropics/formal-math (per-project kernel/comparator receipts for
zeta23, 3sum-apsp, eth, vp-vnp), DeepMind formal-conjectures (5093 statements,
1942 open), ProofAtlas (P vs NP workspace, no claimed separation), Plectis
atlas (a comparator pass certifies the Lean statement, not the English claim)
and Pich-Santhanam. No terminal receipt, no explicit NP-verifiable A; the only
A-with-EF-bridge is nonuniform and conditional.

Reverser: independent semantic review of the terminal proposition plus an
explicit NP-verifiable A and EF lower bound. None found. Circle unchanged.


## Automation run 15, parts 2-3: ECCC sweep and proof benchmarks (2026-11-28)

ECCC 2026 reports after 20 Nov (TR26-347, -344, -341, -340, -339, -332, -331,
-325): zero receipts; ETH refutation only; the 1-o(1) terms are sorting/PSM
parameters, not the ell-gap; common-information NP-hardness is conditional.

Proof benchmark libraries (TPTP, SMT-LIB, Mizar, Isabelle AFP, Cook-Levin
tracker, Fortnow's vacuous-proof post): Cook-Levin formalized in Coq and
Isabelle; Lean incomplete; the advertised Coq P!=NP proof was vacuous. No
terminal receipt, no explicit NP-verifiable A.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.


## Automation run 15, part 4: Zenodo late-claim sweep (2026-11-28)

Thirteen Zenodo records dated 28-29 Nov 2026. Two claim outright proofs by
self-assertion; the rest give per-instance certificates, barrier formalizations,
benchmark speedups, or explicit non-claims. Machine-checked sub-claims and
comparator receipts never cover the exact Boolean P vs NP statement. No terminal
receipt, no explicit NP-verifiable A, no crossing.

Reverser: a checked exact P vs NP proof with independent semantic review. None
found. Circle unchanged.


## Automation run 16: hardware/compiler verification and software fuzzing (2026-11-28)

Hardware/compiler: CompCert proves source-to-target semantic preservation;
seL4 guarantees are spec-relative and partial; EDA equivalence checking is
per-instance Boolean reasoning. No NP-verifiable antichecker set, no ell-gap,
no Boolean class crossing.

Software testing/fuzzing: coverage-guided mutation (AFL, libFuzzer), symbolic
and concolic execution, property-based testing are heuristic or solver-backed
test-input generators; no bug found is not correctness; SAT/SMT is an oracle.
No A, no ell-gap, no crossing.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.


## Automation run 16, part 3: instance hardness / algorithm selection (2026-11-28)

Opened SATzilla, runtime prediction, Hard Instances on Demand, Atserias-Muller,
Efficient Adversaries CCC 2026 and Pich-Santhanam. Empirical hardness models are
solver-relative. The strongest result is CONDITIONAL: Efficient Adversaries
Condition 2 gives a poly-size A with an EF proof and implies NP not in
Circuit[n^ell] (non-uniform), while Pich-Santhanam converts feasible anticheckers
plus EF not p-bounded into P!=NP. No unconditional receipt.

constructs_set_A = true only conditionally, crosses_to_P_vs_NP = true only
conditionally. Reverser: an unconditional discharge of the premises, or a
checked exact Boolean receipt. None found. Circle unchanged.


## Automation run 16, part 4: practical optimization solvers (2026-11-28)

Opened HiGHS, Gurobi, OR-Tools CP-SAT, SCIP, SAT solver, OPS magnification,
cslib issue 4383 and the locality barrier. Evidence is per-model optimality
certificates, heuristics, timeouts and empirical speed. OPS Lemma 4.1's
antichecker is conditional on NP subset of P/poly; the ell in tensor-power proofs
is not the sampling ell-gap; AH was refuted. No explicit unconditional
NP-verifiable A, no ell-gap, no crossing; P vs NP remains open.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
receipt or explicit NP-verifiable A with EF bridge. None found. Circle unchanged.


## Automation run 17, parts 1 and 4: obfuscation and QEC (2026-11-28)

Obfuscation implementations: iO candidates rest on LWE, bilinear maps, circular
security or falsifiable assumptions; ObliVM is secure computation; the only
SAT-antichecker sources are proof-complexity and conditional/nonuniform. No
explicit NP-verifiable A, no crossing.

Quantum error correction: threshold theorem, surface codes, Kitaev anyons and
decoder experiments establish reliable BQP simulation below an accuracy
threshold; Aaronson explicitly does not believe physical proposals solve
NP-complete problems efficiently. No A, no crossing.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.


## Automation run 17, parts 2-3: program synthesis and database theory (2026-11-28)

Program synthesis: SKETCH/SyGuS/enumerative/deductive synthesis classified at
Sigma^0_3, EXPTIME and NEXPTIME; MCSP not known NP-hard. The NP-verifiable
antichecker set A and ell machinery live in proof complexity and imply circuit
lower bounds only conditionally. No A, no ell-gap, no crossing.

Database theory: conjunctive queries (NP-complete combined, AC0 data, CSP
equivalence), Datalog (P/EXPTIME-complete), CSP dichotomy presupposing P != NP
for NP-intermediate cases, and worst-case optimal joins with an ell_1-to-ell_infinity
input-statistic runtime parameter — not the sampling ell-gap. No A, no crossing.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.


## Automation run 18, part 1: streaming / sketching / sampling (2026-11-28)

Opened AMS/CountSketch/CountMin linear sketches, reservoir sampling (Vitter
1985), turnstile model, StreamingCycles communication lower bounds, hardness
magnification anticheckers and an unreviewed quantale-weakness preprint.
Turnstile linear sketches and l_p sampling are algorithmic; the real gap here
is l^{Omega(l)} vs l^{O(l)}/O(l!) communication for StreamingCycles, not an
ell^{1-o(1)} vs O(ell) advice-of-sampling gap. Magnification anticheckers are
over MCSP truth tables built with an NP oracle, not an explicit NP-verifiable
SAT set A; the only o(t)/Omega(t) claim is an unreviewed preprint, not a
receipt. The bridge runs backward: sampling gaps and anticheckers formulate
conditional magnification, not a P vs NP result.

constructs_set_A = false, realizes_ell_gap = false, crosses_to_P_vs_NP = false.
Reverser: a streaming/sampling result yielding an explicit NP-verifiable A or
the ell gap. None found. Circle unchanged.


## Automation run 18, part 2: learning-augmented algorithms / advice complexity (2026-11-28)

Opened learned index structures, algorithms-with-predictions consistency/
robustness, caching with learned advice, learning-augmented SAT (PPSZ speedup,
MAX-SAT ratios), AOC string-guessing advice complexity, dual bin packing advice
classes, predictor sample complexity and Pich-Santhanam. SAT advice is random
variable subsets or noisy labels; the gap is a competitive-ratio bound in
eta/OPT or an advice-class separation explicitly analogous to pseudo-poly vs
polynomial time; feasible SAT anticheckers remain a conditional proof-complexity
assumption. arXiv 'sampling gap' AND 'advice' returns zero papers.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit
NP-verifiable A or an ell^{1-o(1)} advice gap. None found. Circle unchanged.


## Automation run 18, part 3: differential privacy (2026-11-28)

Opened the DP definition and sensitivity calibration (Dwork-McSherry-Nissim-
Smith), fingerprinting-code lower bounds, private threshold learning, DP
sampling, DP-SGD, private-learning sample complexity and non-interactive DP
from one-way functions. The real gaps are statistical: Theta(log d) vs
Omega-tilde(sqrt d), Omega(ell log*|X|) private vs O(ell) non-private for
thresholds (closest to the ell-vs-O(ell) shape, but sample complexity over
ordered domains, not the advice-of-sampling gap), and Theta(k/(alpha eps)) DP
sampling vs Theta(k/alpha^2+k/(alpha eps)) DP learning. The only NP/RP
conditionals run the other way (private-learning hardness unless RP=NP; DP
hardness under OWFs). No explicit NP-verifiable A, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A or an ell^{1-o(1)} advice-of-sampling gap. None found. Circle
unchanged.


## Automation run 18, part 4: compressed sensing / sparse recovery (2026-11-28)

Opened Donoho's Basis Pursuit, Candes RIP (delta_2s < sqrt(2)-1), Candes-Tao
Decoding by LP, Candes-Romberg-Tao UUP, matrix completion, PhaseLift and a
compressed-sensing survey. Every originary result is a recovery/sample-
complexity theorem for random or structured measurement matrices; deterministic
UUP matrices are explicitly OPEN. The nr polylog(n) vs nr log(n) gap is a
sampling-rate log factor, not the ell^{1-o(1)} vs O(ell) advice gap. The genuine
hardness receipt is conditional/structural: l0 minimization is NP-hard only for
general A,y (reduction from EXACT COVER BY 3-SETS), while l1 is efficient under
RIP/UUP structure. No explicit NP-verifiable A, no advice gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a realized ell gap. None found. Circle unchanged.


## Automation run 19, part 4: symbolic computation / computer algebra (2026-11-28)

Opened Buchberger Grobner bases, Collins CAD quantifier elimination, the Risch
algorithm (blocked by the undecidable constant problem), LLL polynomial
factorization, Schwartz-Zippel PIT (co-RP, not known in P), Grochow-Pitassi IPS,
Efficient Adversaries and Pich-Santhanam. CAS results are symbolic/algebraic.
The closest bridge is algebraic: IPS lower bounds imply VP != VNP, not Boolean
P != NP, and EF-equivalence to IPS is conditional on PIT axioms. The adversary-
to-algorithm reversal follows the natural-proofs paradigm and yields algorithms
breaking EF's canonical pair, not separations; anticheckers remain an assumption.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT with EF bridge. None found. Circle unchanged.


## Automation run 19, parts 2-3: approximation / inapproximability (2026-11-28)

Opened Arora's PCP survey, Goemans-Williamson SDP (0.87856 max-cut), ALMSS
PCP/MAX-SNP, Christofides 3/2 metric TSP, the PCP theorem PCP[O(log n),O(1)]
= NP, the PTAS/FPTAS/APX hierarchy and UGC-based hardness. PCP verifiers check
encoded proofs by random spot-checks; every hardness/threshold has the one-way
form P != NP (or UGC, or a stronger assumption) IMPLIES no PTAS. The 0.87856
and 3/2 gaps are algorithm upper bounds. The completeness/soundness and SDP
integrality gaps live inside conditional reductions; none is an explicit
NP-verifiable A over SAT truth tables and none reverses to a Boolean separation.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A or an unconditional Boolean separation. None found. Circle
unchanged.


## Automation run 19, part 1: fine-grained complexity / conditional lower bounds (2026-11-28)

Opened the fine-grained complexity survey, Backurs-Indyk edit distance (SETH),
Abboud-Hansen-Vassilevska Williams-Williams shave-a-polylog, Nederlof's survey,
Pich-Santhanam and Perez-Guijarro's BPP/samp separation. All fine-grained bounds
are conditional (a faster edit distance would refute SETH; P != NP is a standing
assumption). The only genuine sampling-advice separation found is BPP/samp
strictly inside P/poly over labeled training sets — randomized learning, not
NP-verifiable anticheckers over SAT truth tables, and no ell^{1-o(1)} vs O(ell)
gap. Feasible anticheckers remain an assumption, with feasible witnessing
functions explicitly open.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an ell gap. None found. Circle unchanged.


## Automation run 19, part 4: interactive proofs / zero-knowledge (2026-11-28)

Opened GMR knowledge complexity, LFKN PH subset IP, Shamir IP=PSPACE, BFL
MIP=NEXP, Goldwasser's ZK survey, Sigma protocols and Cramer-Damgard-Schoenmakers
witness hiding. Arithmetization replaces Boolean truth tables with low-degree
polynomials over finite fields (permanent, #SAT, TQBF); soundness is a
Schwartz-Zippel degree/field-size gap, not an ell-gap over SAT truth tables.
IP=PSPACE and MIP=NEXP land in PSPACE or NEXP, never in P or NP; LFKN is
explicitly non-relativizing. The closest antichecker-like device is Sigma
special soundness (two transcripts yield a witness), which is extraction over an
arbitrary NP relation. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an unrelativized Boolean separation. None found.
Circle unchanged.


## Automation run 20, part 3: social choice / computational voting (2026-11-29)

Opened Arrow's impossibility theorem, Condorcet paradox, Kemeny/Dodgson winner
determination, Hemaspaandra-Hemaspaandra-Rothe Theta_2^p-completeness and
approval voting. Arrow's A is a set of social alternatives, not an antichecker
set; Dodgson's only NP-verifiable witness is a list of k adjacent swaps
certifying a Condorcet winner. Hardness is by X3C reduction and kept conditional;
Dodgson is Theta_2^p-complete and not NP-complete unless PH collapses. No
explicit NP-verifiable A over SAT truth tables, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 20, part 2: computational geometry (2026-11-29)

Opened Shamos-Hoey geometric intersection, Bentley-Ottmann reporting/counting,
Fortune Voronoi sweepline, Lipton-Tarjan planar separator, line arrangements and
pseudoline stretchability. Algorithms are input-size polynomial (O(n log n));
the letter A is a planar-separator side or two sets of reals in an element-
uniqueness analogy; the arrangement k-level open complexity gap is combinatorial
geometry, and pseudoline stretchability is existential-theory-of-the-reals /
NP-hard. No explicit NP-verifiable A over SAT truth tables, no ell-advice gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an ell-gap realization. None found. Circle unchanged.


## Automation run 20, part 4: reversible computing / thermodynamics (2026-11-29)

Opened Landauer 1961 erasure cost (kT per irreversible function), Bennett 1973
compute/copy-output/retrace reversible TM simulation, Bennett 2003 Landauer
principle and Maxwell demon, Fredkin-Toffoli conservative logic, Lloyd physical
limits and the reversible-space = deterministic-space equality. Logical
irreversibility is tied to heat; Bennett is the literal reverser of the closure,
not of P vs NP. The only nearby class result is a space equality; cslib
anticheckers are outside the closure and conditional on Gap-MCSP hardness.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 20, part 1: bioinformatics (2026-11-29)

Opened Needleman-Wunsch global alignment, Smith-Waterman local alignment,
maximum-parsimony hardness (Foulds-Graham via Exact 3-Cover/Steiner),
Unger-Moult folding NP-hardness, Lyngso pseudoknot prediction, Pich-Santhanam,
Chen et al. locality and Perez-Guijarro BPP/samp. Alignment originals are
polynomial DP; parsimony/folding/pseudoknot hardness is model-relative and
conditional with matching polynomial or PTAS restricted cases. The Antichecker
Hypothesis is refuted and the only sampling-advice separation is BPP/samp
properly inside P/poly. No explicit NP-verifiable A, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 21, part 2: computer graphics / rendering (2026-11-29)

Opened Bresenham's line algorithm, ray tracing, rasterization, Phong shading,
texture mapping, physically based rendering, volume rendering and the rendering
equation. Integer rasterization and interpolation pipelines are algorithmic;
ray-tracing decision problems are PSPACE-hard or undecidable for scenes given by
rational linear inequalities; the rendering equation is a Fredholm integral
equation solved by Monte Carlo/path tracing. No explicit NP-verifiable A over
SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a graphics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 21, part 4: computer vision / image processing (2026-11-29)

Opened Canny edge detection, Hough transform, Sobel operator, image segmentation,
image registration, SIFT (Lowe 1999/2004) and optical flow (Horn-Schunck,
Lucas-Kanade). These are local gradient, voting and regularization pipelines;
the only complexity remark found is that variational (Potts/Mumford-Shah)
segmentation energy minimization is NP-hard in general. SIFT's 'verification'
means geometric least-squares pose consistency, not NP verification. No explicit
NP-verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 21, part 1: computer architecture / parallel computing (2026-11-29)

Opened Wyllie's PRAM model (1979), NC/NC1 via uniform circuits and PRAM, Flynn's
taxonomy (SISD/SIMD/MISD/MIMD, SIMT/GPU), Amdahl's law, cache coherence,
hypercube interconnection topology and Cook-Reckhow proof complexity. PRAM is
the model underlying NC with NC subset of P and NC = P explicitly open; Amdahl
speedup and cache coherence are hardware limits. Cook-Reckhow p-bounded TAUT iff
NP = co-NP is the open conditional program; Frege corresponds to VNC1 formalizing
NC1 reasoning, not an assumed NP subset of NC1. No explicit NP-verifiable A, no
advice gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: discharge NP
subset of NC1 or construct an explicit NP-verifiable A with EF bridge. None
found. Circle unchanged.


## Automation run 21, part 3: information retrieval / web search (2026-11-29)

Opened Manning-Raghavan-Schutze Boolean retrieval, inverted index, Boolean query
processing, tf-idf vector space, PageRank, Brin-Page WWW7 and Salton-Wong-Yang
VSM. Boolean here is a match/no-match retrieval predicate, not Boolean
satisfiability; indexing saves a constant versus linear scan; tf-idf vectors are
sparse real term weights and PageRank is a [0,1] link score, not certificates;
even VSM optimality is disclaimed. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an IR source
defining a poly-time-verifiable NO-instance family over SAT truth tables plus an
ell-gap and a Boolean receipt. None found. Circle unchanged.


## Automation run 22, part 1: programming language semantics / type theory (2026-11-29)

Opened Church's lambda calculus, Curry-Howard proofs-as-programs, Scott-Strachey
denotational semantics, Plotkin/Kahn operational semantics, Hoare logic (1969),
Reynolds/O'Hearn separation logic and Girard/Walker linear types. These define
computation, proof and program correctness; untyped lambda calculus is
Turing-complete, which is exactly why expressiveness cannot separate P from NP.
The only complexity result is PSPACE-completeness of a separation-logic
satisfiability fragment. No explicit NP-verifiable A over SAT truth tables, no
advice gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a semantics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 22, part 2: computer networks / internet protocols (2026-11-29)

Opened RFC 791 IP, RFC 5681 TCP congestion control, Jacobson/AIMD convergence,
Bellman-Ford/Dijkstra/OSPF/BGP routing, queueing theory, ALOHA random access,
network coding (Ahlswede et al.) and Li's undecidability result (IEEE TIT 2023).
Protocol specs, AIMD convergence and shortest-path routing are polynomial or
stochastic-control results; network coding hardness is imported INTO the network
domain, and Li's genuine undecidability receipts stay domain-internal. No
explicit NP-verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a networks result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 22, part 3: computational linguistics / NLP (2026-11-29)

Opened Charniak statistical parsing, Collins lexicalized PCFG, grammar-based SMT
(Sawaf-Schutz-Ney), translation by parsing (Melamed), word2vec (Mikolov), Bengio
neural language model, Pich-Santhanam and Efficient Adversaries. Treebank-induced
parsing, generative lexicalized PCFGs and word embeddings are empirical/
optimization methods. The only SAT antichecker sets are conditional proof-
complexity results (S^1_2-provability + EF not p-bounded; Condition 2 positing
poly-size A and breaking EF's canonical pair). No explicit NP-verifiable A within
the closure, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an unconditional receipt. None found. Circle unchanged.


## Automation run 22, part 4: operating systems / concurrency (2026-11-29)

Opened Dijkstra's semaphore/PV (EWD 123) and THE hierarchy (EWD 196), Hoare
monitors (1974), Denning's working set (1968), Popek-Goldberg virtualization,
rate-monotonic scheduling (Liu-Layland), Cook-Levin and Karp's 21 NP-complete
problems. Semaphores and monitors prove mutual exclusion and absence of circular
wait; Denning's 'checker' is a page-table sampler with tau/l locality windows,
not an NP verifier or ell-gap; virtualization is an algebraic VM-map; scheduling
NP-hardness is reduction-based and conditional. No explicit NP-verifiable A, no
advice gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 23, part 3: speech / audio signal processing (2026-11-29)

Opened mel-frequency cepstrum, HMM speech recognition (Viterbi, forward-backward),
Dudley's vocoder (1937), linear predictive coding, Bogert-Healy-Tukey cepstrum,
short-time Fourier transform and audio compression. These are spectral features,
source-filter coding and polynomial dynamic programs; the only gap is the
time-frequency uncertainty principle (Gabor limit), not the ell-advice gap. No
explicit NP-verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a speech/audio
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 23, part 1: deep learning architecture originals (2026-11-29)

Opened Vaswani Transformer, Goodfellow GANs, He ResNet, Rumelhart-Hinton-Williams
backpropagation (1986), Simonyan-Zisserman VGG, Hochreiter-Schmidhuber LSTM and
LeCun LeNet. These are weight-learning architectures: attention, generator/
discriminator minimax games, skip connections and gradient backprop. GAN
'adversarial' is a two-network game, not an NP verifier; network depth is layers,
not advice length ell. No explicit NP-verifiable A, no advice gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a deep-learning
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 23, part 4: data mining / knowledge discovery (2026-11-29)

Opened Apriori association rules, k-means clustering, ID3 decision trees,
anomaly detection, frequent itemsets and OLAP cubes. Apriori/association-rule
downward closure (anti-monotonicity) is the literal closure of the domain, not a
complexity boundary; k-means NP-hardness is a conditional classification; ID3 and
TDIDT are greedy heuristics with no optimality guarantee. No explicit NP-
verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 23, part 2: computational chemistry / materials (2026-11-29)

Opened Hartree-Fock SCF, Kohn-Sham DFT (1965), molecular dynamics, Metropolis
Monte Carlo (1953), finite element methods and Car-Parrinello (1985). These are
variational mean-field iteration, density-functional self-consistency, Newtonian
integration and Monte Carlo sampling. The only complexity receipt runs one way:
known NP/Ising instances embed INTO Hartree-Fock making it NP-hard, and DFT is
QMA-classified. That hardness is compatible with both P=NP and P!=NP. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a chemistry result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 24, part 3: computational number theory (2026-11-29)

Opened AKS PRIMES-in-P (2004), Miller-Rabin strong liars, quadratic sieve GF(2)
parity vectors, general number field sieve (L_n[1/3]), Lenstra ECM and Pollard
rho. AKS puts PRIMES in P unconditionally, but PRIMES is not NP-complete;
factoring is in NP intersect co-NP (indeed UP intersect co-UP), suspected
NP-intermediate, so even polynomial-time factoring would not give P=NP. Sieve
witnesses are modular bases or parity vectors, not SAT anticheckers. This is a
decisive blocker to primality/factoring-to-Boolean transfer: no explicit NP-
verifiable A, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: show an NP-
complete problem in P, or construct an explicit NP-verifiable A over SAT. None
found. Circle unchanged.


## Automation run 24, part 2: model theory (2026-11-29)

Opened the compactness theorem, Löwenheim-Skolem, quantifier elimination
(Presburger/RCF), stability theory, o-minimality and model completeness (Robinson).
Compactness model construction is explicitly non-effective; Löwenheim-Skolem
controls cardinality, not complexity; quantifier elimination gives decidability
of tame theories; stability and o-minimality classify infinite structures by type
counts and definable-set tameness. Complexity here is combinatorial/cardinal, not
computational. No explicit NP-verifiable A, no ell-gap, no Boolean crossing;
descriptive-complexity reformulations belong to a separate closure.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a model-theoretic
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 24, part 4: topological data analysis (2026-11-29)

Opened Edelsbrunner-Letscher-Zomorodian persistence, Zomorodian-Carlsson
persistent homology, Singh-Memoli-Carlsson Mapper, Vietoris-Rips NP-hardness,
Otter roadmap and three unvetted preprints (Alasli 2508.13200/2603.22211, Tang
2510.17829). Persistence and Mapper are filtration/nerve constructions;
Vietoris-Rips homology NP-hardness is geometric/high-dimensional with a low-
dimensional caveat. The three preprints assert P!=NP or the conditional P=NP =>
#P=FP via solution-space homology, but have no independently validated receipt
and construct no NP-verifiable A; the P=NP => #P=FP route is already refuted in
this lineage. No grounded A, no ell-gap, no Boolean receipt.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an independently
checked exact Boolean receipt or an explicit NP-verifiable A. None found.
Circle unchanged.


## Automation run 24, part 1: proof theory (2026-11-29) -- KEY PROVENANCE

Opened Gentzen sequent calculus and cut elimination (Hauptsatz), ordinal analysis
(epsilon_0), Godel incompleteness, Herbrand, Pich-Santhanam, Muller-Pich TR17-144
and Hirahara-Nanashima ECCC TR26-052. KEY FIND: TR26-052 is the source that
actually DEFINES the ell^{1-o(1)} vs O(ell) advice-of-sampling gap and the
parameter 'advice complexity of sampling'. It characterizes Pessiland: NP is
hard on average iff the minimum description length in agnostic learning is hard
to approximate within ell^{1-o(1)}; no OWF exists iff it is easy within O(ell);
Pessiland is ruled out iff the gap is closed. The gap is left OPEN and targets
OWF existence, not a Boolean P vs NP separation. Gentzen/Herbrand/incompleteness
are pure proof theory; the only P!=NP receipt is the conditional S^1_2 + EF-not-
p-bounded bridge. No explicit NP-verifiable A, no unconditional crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
discharge of the bridge or an explicit NP-verifiable A with EF lower bound. None
found. Circle unchanged.


## Automation run 25, part 3: probability theory / statistics (2026-11-29)

Opened Kolmogorov axioms (1933), law of large numbers, central limit theorems,
Doob martingale, Fisher maximum likelihood (1922), Neyman-Pearson lemma and
Bayes' theorem. These are measure-theoretic limit theorems and estimation
foundations; the only set A is Neyman-Pearson's measure-zero ignorable set in a
likelihood-ratio test, not an NP-verifiable antichecker. No explicit NP-verifiable
A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a probability/
statistics result yielding an explicit NP-verifiable A over SAT or a receipted
separation. None found. Circle unchanged.


## Automation run 25, part 2: numerical analysis / optimization originals (2026-11-29)

Opened Dantzig simplex and the Klee-Minty cube, Khachiyan's ellipsoid method,
Karmarkar's interior-point method, conjugate gradient and Newton/BFGS. LP in P
(ellipsoid/interior point, polynomial in bit length L) is a positive result for a
restricted continuous problem and does not put SAT in P; simplex's exponential
worst case is pivot-rule/family-specific; NP-mighty and PSPACE-hard results
attach to pivot-rule decisions, not LP hardness; CG/Newton/BFGS are convergence
and per-iteration-cost results. The only SAT construction is Cook-Levin's
reduction, yielding the open equivalence SAT in P iff P=NP. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: show an NP-complete
problem in P or construct an explicit NP-verifiable A. None found. Circle unchanged.


## Automation run 25, part 4: complex systems / network science (2026-11-29)

Opened Watts-Strogatz small-world networks, May's logistic-map chaos, Lorenz
nonperiodic flow, Bak-Tang-Wiesenfeld self-organized criticality, the KAM theorem
and Barabasi-Albert scale-free networks. Topology metrics, bifurcation/chaos,
sensitive dependence, power laws and quasiperiodic-torus persistence are domain-
internal dynamics; the SOC page notes no general agreement on abstract mechanisms.
Cook-Levin supplies the ordinary YES-witness verifier, not an antichecker A. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a complex-systems
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 25, part 1: set theory / forcing (2026-11-29)

Opened Cohen's discovery of forcing and CH independence, Scott's Boolean-valued
models (the named set-theoretic "reverser"), Godel's constructible universe,
Hirahara-Nanashima ECCC TR26-052, Efficient Adversaries and Pich-Santhanam.
Independence/unprovability is scoped to ZF/ZFC forcing extensions; Scott's
reversal of forcing to Boolean-valued models is set-theoretic only. The ell^{1-o(1)}
vs O(ell) gap recurs as the sharp Pessiland iff characterization and is left
OPEN; the only P-vs-NP independence result [HH76] is ORACLE-RELATIVE, not
unrelativized. No explicit NP-verifiable A, no unrelativized Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unrelativized
Boolean receipt or explicit NP-verifiable A. None found. Circle unchanged.


## Automation run 26, part 1: belief revision / nonmonotonic reasoning (2026-11-29)

Opened AGM belief revision postulates, Reiter default logic (Sigma_2^P-complete),
McCarthy circumscription (Pi_2^P-complete), Moore autoepistemic logic, Dung
argumentation frameworks and the Karp-Lipton theorem. Query answering and model
checking sit at Sigma_2/Pi_2 of PH; Dung reinstatement labellings and Spohn non-
restorable orderings are epistemic-level 'reversers', not complexity anticheckers;
translations to classical logic are non-polynomial unless PH collapses; Karp-
Lipton (NP subset P/poly implies PH = Sigma_2) is conditional. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an unrelativized receipt. None found. Circle unchanged.


## Automation run 26, part 4: computational law / legal informatics (2026-11-29)

Opened Stanford's computational-law definition, legal datasets/ontologies survey,
defeasible legal reasoning via SAT/SMT/ASP, computational argumentation (NP/coNP-
hard), Buss-Hay truth-table reducibility to SAT and statutory reasoning (SARA).
SAT/SMT/ASP are solver backends; argumentation hardness is hedged under complexity
assumptions; the dossier explicitly refuses universal verdicts and scopes
complexity to the chosen formal system; Buss-Hay gives reducibility equivalences
and an oracle-relative separation. No explicit NP-verifiable A, no ell-gap, no
unrelativized Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 26, part 2: decision theory / behavioral economics (2026-11-29)

Opened von Neumann-Morgenstern expected utility, Savage SEU, Allais and Ellsberg
paradoxes, Kahneman-Tversky prospect theory, Ham's Boolean-CSP gap trichotomy and
Pich-Santhanam. Representation theorems and paradoxes are empirical/axiomatic
inconsistencies or preference intransitivities, not verifiers; Ellsberg's info-gap
is a robustness model, not the ell-advice gap; the only SAT antichecker source
(Pich-Santhanam) leaves feasible anticheckers open and is conditional. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 26, part 3: epidemiology / mathematical biology (2026-11-29)

Opened Kermack-McKendrick SIR theory, Lotka-Volterra predator-prey, basic
reproduction number R0, next-generation spectral radius, SEIR-V wastewater models
and Kendall's pandemic threshold theorem. These are continuous ODE/PDE/integral
compartment dynamics, spectral radii and threshold parameters; 'complexity' and
identifiability mean parametric/structural modeling difficulty, not computational
hardness; R0 threshold non-uniqueness is a mathematical caution. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.


## Automation run 27, part 4: computational musicology / music theory (2026-11-29)

Opened Schenkerian analysis, pitch-class set theory, algorithmic composition,
MIDI, Chowning FM synthesis and music information retrieval. Pitch-class sets are
mod-12 note collections, not SAT truth-table anticheckers; algorithmic composition
is heuristic combinatorial optimization; FM synthesis is Bessel-function signal
processing; MIR is feature extraction plus ML. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a musicology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 27, part 1: property testing / sublinear algorithms (2026-11-29)

Opened Goldreich-Goldwasser-Ron property testing, the regular-language tester
trichotomy (ICALP 2025, Theta(1/eps) vs Theta(log(1/eps)/eps)), sample-based
testers (Goldreich-Ron), sample-based proofs of proximity (Goldberg-Rothblum) and
the classic dense-vs-bounded-degree constant-vs-sqrt(N) gap. SHAPE CHECK: these
gaps are DOMAIN-INTERNAL - query/sample complexity as a function of eps and the
tested object's own length n, with labeled samples drawn from the object, not
advice about a distribution family. They are NOT the residual's ell^{1-o(1)} vs
O(ell) advice-of-sampling gap; only Hirahara-Nanashima TR26-052 realizes that
gap, in agnostic learning/Pessiland. No explicit NP-verifiable A, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a property-testing
result yielding the residual ell-gap or an explicit NP-verifiable A. None found.
Circle unchanged.


## Automation run 27, part 2: distribution testing / sample complexity (2026-11-29)

Opened Batu-Fortnow-Rubinfeld-Smith-White closeness testing (Theta(n^{2/3})),
collision-based uniformity testers (Theta(n^{1/2}/eps^2)), Perez-Guijarro's
BPP/samp proper subset P/poly, Hirahara-Nanashima TR26-052 and Bogdanov-Trevisan
average-case barriers. SHAPE CHECK: distribution-testing gaps are information-
theoretic sample-count gaps with matching upper/lower bounds (collision/moment/
Chebyshev arguments), NOT the residual's approximation-RATIO gap over parameter
ell. The ell-gap exists only in Hirahara-Nanashima (Pessiland/agnostic learning,
approximation factors, left open); BPP/samp training sets are a different notion.
No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a distribution-
testing result yielding the residual ell-gap or an explicit NP-verifiable A. None
found. Circle unchanged.


## Automation run 27, part 3: HCI / interaction design (2026-11-29)

Opened Fitts' law, Card-Moran-Newell GOMS, the keystroke-level model, Shneiderman
direct manipulation, Norman affordances, Nielsen's 10 heuristics and heuristic
evaluation. These are motor-pointing and task-time prediction models; Fitts'
'bits' are an information analogy, not SAT truth-table bits; direct-manipulation
'reversible' means undo, not certificate verification; heuristics are broad rules
of thumb, not verifiers. No explicit NP-verifiable A, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an HCI result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 28, part 3: geography / GIS / cartography (2026-11-29)

Opened Tobler's first law, Moran's I, map projections, cartographic generalization,
kriging, GIS data models and spatial interpolation. These are continuous/areal
methods: real-valued weights matrices with permutation nulls, interpolation over
Z:R^n->R with covariances; the equal-area-vs-conformal impossibility is a geometric
obstruction, not an ell-gap; generalization cannot define a 'bit' of map
information in general. The only NP-facing statement is TSP decision NP-complete
over city distances, retained as a boundary marker and assigned to computational
geometry. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a GIS result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 28, part 1: mathematical finance / actuarial science (2026-11-29)

Opened Black-Scholes (1973) no-arbitrage option pricing, Markowitz mean-variance
portfolio theory (1952), Merton rational option pricing, Harrison-Kreps fundamental
theorem of asset pricing and Cramer-Lundberg ruin theory. These derive valuation
formulas and risk probabilities from no-arbitrage and compound-Poisson processes;
finite-state probability geometry only. The only ell-gap source (Hirahara-
Nanashima TR26-052) is outside the closure and conditional (unless NP subset
coAM). No explicit NP-verifiable A, no ell-gap within closure, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a finance/actuarial
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 28, part 2: theoretical linguistics / formal semantics (2026-11-29)

Opened Montague grammar/semantics, type-logical and categorial grammar (Moortgat),
Grail parsing-as-deduction, minimalist syntax (Chomsky), The Sound Pattern of
English phonology and Moot's extended Lambek complexity scorecard. Four false
friends are recorded: Moot's NP/PSPACE entries are parsing/universal-recognition
completeness for grammar formalisms (NL parsed in P), not SAT-based P vs NP;
'polynomial parsability' is a parsing result; Montague's {0,1} are semantic truth
values under interpretations, not SAT certificates; Moortgat's antitone maps are
order-reversing, not NP anticheckers; Chomsky's computational system is
Merge/Move/Agree. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a linguistics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 28, part 4: education / learning sciences (2026-11-29)

Opened Bloom's taxonomy, Sweller's cognitive load theory, intelligent tutoring
systems (model tracing, constraint-based tutors), spaced repetition, constructivism
(Piaget, Vygotsky), educational data mining and the expertise reversal effect
(Kalyuga-Ayres-Chandler-Sweller). These are cognitive and pedagogical models;
ITS model tracing is per-step feedback against a tutor's own model, not a uniform
NP-verifiable NO-certificate set; spacing intervals are calendar schedules, not
the ell-advice gap; the closure's named reversal (expertise reversal effect) is
an aptitude-by-treatment interaction, not a hardness-to-antichecker inversion.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an education result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 29, part 3: computational astrophysics (2026-11-29)

Opened Barnes-Hut simulation (O(n log n) vs direct-sum O(n^2)), N-body methods,
SPH (Gingold-Monaghan-Lucy 1977), radiative transfer, Reif-Tate n-body reachability
(PSPACE) and the Millennium Run. SHAPE CHECK: the Barnes-Hut gap is a same-task
polynomial-time algorithmic speedup bought by octree/multipole approximation with
accuracy loss (theta parameter), NOT the residual ell^{1-o(1)} vs O(ell) advice gap;
Reif-Tate gives PSPACE reachability, not Boolean P vs NP. No explicit NP-verifiable
A, no residual ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an astrophysics
result yielding the residual ell-gap or an explicit NP-verifiable A. None found.
Circle unchanged.


## Automation run 29, part 2: transportation / traffic flow theory (2026-11-29)

Opened Lighthill-Whitham-Richards continuity model, Wardrop equilibrium, car-
following models, price-of-anarchy examples (Braess/Pigou), CNDP and IDE NP-hardness
(via 3-SAT to network gadgets) and integer traffic assignment. NP-hardness runs one
way: 3-SAT is reduced INTO traffic/network instances, never out of traffic to SAT
truth tables. The only gaps are price-of-anarchy/approximation ratios and numerical
relative-gap convergence criteria, not the ell-gap. All hardness is conditional.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a traffic result
yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.


## Automation run 29, part 4: sociology / social network analysis (2026-11-29)

Opened Granovetter's strength of weak ties, Freeman centrality, homophily
(McPherson-Smith-Lovin-Cook), Rogers' diffusion of innovations and Burt's
structural holes. These are empirical social-graph constructs over observed people
and ties: tie-strength combinations, shortest-path centrality indices,
assortativity coefficients, adopter categories and effective-size/constraint
measures. Burt's 'gap' is between non-redundant contacts, not an ell-gap; the only
complexity remark is Shapley-value polynomial-time centrality. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a social-network
result yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None
found. Circle unchanged.


## Automation run 29, part 1: experimental psychology / psychometrics (2026-11-29)

Opened Tanner-Swets signal detection theory (criterion, hit/false-alarm, ROC),
Fechner's logarithmic psychophysics, Stevens' power law (exponent 0.3-2.0), the
Rasch/IRT latent-trait model and Tversky-Kahneman heuristics and biases. SHAPE
CHECK: SDT's criterion is a decision-axis threshold on overlapping distributions,
a domain-internal statistical decision device, NOT a verifier shape — no SAT
instance, no polynomial-size witness, no acceptance check, no advice length;
Stevens' exponent and IRT difficulty/discrimination are measurement parameters.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a psychometrics
result yielding an explicit NP-verifiable A over SAT or the residual ell-gap.
None found. Circle unchanged.


## Automation run 30, METHOD/13 ZOOM - premise 1 (EF not p-bounded) and premise 3 (E hard for subexp circuits) (2026-11-29)

ZOOM, not a new domain: fresh 2025-2026 arXiv/ECCC/Zenodo sources re-examine two
open premises. EF: first unconditional hard instances for depth-d AC0[2]-Frege
(TR26-316), quasipolynomial AC0-Frege proofs, EF-PAP NP-complete (automation
hardness, not a size lower bound); one unrefereed v30 arXiv preprint claims no
Frege system is p-bounded but carries a withdrawn version and no verification, and
a 2026-11-28 Zenodo deposit lists EF lower bounds and P vs NP as OPEN. E-hard:
best explicit bound for E^NP is still linear (Oct 2025); a 2026 low-degree-PIT
route is a win-win disjunction (NE lower bound OR VP^0_Z != VNP^0_Z), not E not in
SIZE[2^{o(n)}]; the premise is used as a standard hypothesis, algebrization barriers
block the technique, and near-maximum bounds need prMA oracles or advice.

premise_discharged = false for both. Reversers: a peer-reviewed reproduced EF lower
bound; an unconditional E-subexp lower bound. None found. Circle unchanged.


## Automation run 30, METHOD/13 ZOOM - premise 2 (feasible antichecker) and premise 4 (adaptive ell-gap) (2026-11-29)

ZOOM premise 2: Efficient Adversaries (CCC 2026) reinstalls provably constructive
anticheckers as an explicit hypothesis (Cond 2) and lists removal as open;
unconditional A exists only nonconstructively (Lipton-Young case split) with no
efficient EF proof; Pich-Santhanam's feasible anticheckers is an assumption
conditional on a feasible APC_1 MinMax proof. ZOOM premise 4: the ell-gap remains
OPEN; Revision #1 (23 Jun 2026) fixed a flaw in Lemma 5.10 with different PCP
machinery and weakened the regime to large constant ell; the STOC version uses
ell/polylog(ell), optimal up to polylog unless NP subset coAM; follow-ups are
quantum/oracle-relative or parameterized k-MMSA, not the classical gap.

premise_discharged = false for both. Reversers: an explicit NP-verifiable p-time A;
a closure of the ell-gap or Boolean receipt. None found. Circle unchanged.


## Automation run 31, part 4: derandomization originals (2026-11-29)

Opened Impagliazzo-Wigderson (P=BPP if E has exponential circuits), Nisan-Wigderson
hardness vs randomness, ECCC TR26-082 (hitting sets open), TR26-313 (unconditional
NE-vs-constant-free-Valiant disjunction), Chen et al. Cor 61 (Anti-Checker Hypothesis
FALSE) and Dermer-Shaltiel CCC 2026. E-hardness is still a premise; TR26-313 is a
disjunction, not a discharge of E-hardness, and concerns NE, not E. The natural
NP-facing antichecker collection is unconditionally REFUTED (Cor 61), closing that
candidate set-A route; only an average-case version is proved by random sampling.
No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
E-hardness discharge or an explicit NP-verifiable A. None found. Circle unchanged.

## Automation run 31, part 2: Impagliazzo five worlds (2026-11-29)

Opened the five worlds (Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania),
TR26-052 ell-gap, Efficient Adversaries CCC 2026, conditional-Kolmogorov worlds
(ICALP 2024), fine-grained OWF construction (JCRYPT 2025) and Fortnow's 2026 notes.
No world is unconditionally eliminated: Pessiland only IF the ell-gap closes (open);
OWF from average-case only from a strong assumption with black-box barriers;
anticheckers remain a hypothesis; the 2026 Lean VP!=VNP is explicitly NOT a Boolean
separation and the ETH/SETH refutation gives no subexponential NP algorithm. No
explicit NP-verifiable A, no gap closure, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground-certified
world-elimination receipt or explicit NP-verifiable A. None found. Circle unchanged.


## Automation run 31, part 3: meta-complexity as a field (2026-11-29)

Opened MCSP/MKTP/MMSA, Pich-Santhanam's S^1_2 assumptions (E-hardness plus feasible
anticheckers), STACS 2026 conditional lower bounds, the SoS barrier (no low-degree
SoS proof of NP not subset P/poly), the 2026 learning/compression/meta-complexity
survey and MCSP hardness magnification. E-hardness and feasible anticheckers are
stated as S^1_2 assumptions; all meta-complexity hardness is conditional (W[2], ETH,
NSETH); MCSP/MKTP not NP-complete. No explicit NP-verifiable A, no premise
discharged, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
E-hardness discharge or explicit NP-verifiable A. None found. Circle unchanged.

## Automation run 31, part 1: natural proofs (2026-11-29)

Opened Razborov-Rudich natural proofs, the 2026 unconditional AC0-natural-proofs
barrier (scoped to constant-depth circuits), quantum state-preparation conditional
barrier, Rudich's conjecture (ECCC TR25-190), almost-natural proofs and
Natural-Proofs-Vs-Derandomization. Barriers are scoped (AC0 distinguishers, linear
functions, Haar-random quantum states) or conditional (Rudich conjecture,
cryptographic assumptions); no natural-proofs-avoiding unconditional E lower bound;
feasible anticheckers remain a hypothesis. No explicit NP-verifiable A, no premise
discharged, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
natural-proofs-avoiding E lower bound or explicit NP-verifiable A. None found.
Circle unchanged.


## Automation run 32, part 3: experimental mathematics (2026-11-29)

Opened the BBP digit-extraction formula, PSLQ integer relation finding, the inverse
symbolic calculator, Broadhurst's polylog ladders (O(d log^3 d) time / O(log d)
space digit extraction) and computer-assisted proof checkers. SHAPE CHECK: the
symbol A in P(s,b,m,A) is a PSLQ integer coefficient vector, not an NP-verifiable
antichecker set; the only complexity language is domain-internal digit-extraction
cost and a heuristic warning about PSLQ candidate enumeration; proof-checker and
SAT passages sit outside the closure. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an experimental-math
result yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None
found. Circle unchanged.


## Automation run 32, part 2: verified numerics / interval arithmetic (2026-11-29)

Opened Moore interval analysis, interval Newton/Krawczyk, certified Grothendieck
constant Fourier rounding, Smale-style limits on spectral types, arXiv 2511.14665
(Solver's Paradox), Pich-Santhanam and communication-complexity NP-hardness.
Interval certificates are rigorous enclosures over real matrices and ODE solutions,
not SAT truth-table anticheckers. IMPORTANT: arXiv:2511.14665v2 (23 Nov 2026)
WITHDRAWS v1's claimed P vs NP structural obstruction; the construction relativizes
and separates evaluation of a language from its own expressions, not SAT from a
resource-bounded class. Feasible anticheckers remain conditional. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A or an unrelativized Boolean receipt. None found. Circle unchanged.


## Automation run 32, part 1: proof-carrying code / certified computation (2026-11-29)

Opened Necula's PCC, Keel (verified in-kernel proof checker for PCC BPF, 2026),
certificate-carrying block transformations (2026), typed smart-contract fallbacks,
certificate-enhanced data-flow analysis, ECCC TR26-345 targeted samplers and TR26-328
Ultimate Karp-Lipton. The producer/checker split is verifier-like in shape but
domain-internal: untrusted safety/behavior-preservation proofs checked by a small
trusted fail-closed checker over bit-vector/data-flow/smart-contract predicates;
checking speedup is empirical. Targeted samplers and generator/tester/decoder advice
models give conditional collapses only. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a PCC result yielding
an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.


## Automation run 32, part 4: archaeology / cultural heritage computing (2026-11-29)

Opened photogrammetric 3D reconstruction, IntCal20 Bayesian spline radiocarbon
calibration, Harris-matrix sequence diagrams, spectral seriation/photometric stereo,
the collapsed-arch assignment problem and the Notre-Dame digital twin. These are
HPC/data-scale pipelines, Bayesian chronological modeling and graph/transitive-
reduction software; the only hardness labels are model-internal and conditional
(assignment/LP formulations, 3-D mapping workload scheduling), not Boolean SAT
reductions. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an archaeology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 33, part 2: philosophy of science (2026-11-29)

Opened Popper's falsification and critical rationalism, Lakatos's negative/positive
heuristics and protective belt, Kuhn's paradigms/anomalies/revolutions, Hempelian HD
disconfirmation and truthlikeness (Tichy-Miller defect). SHAPE CHECK: 'reverser'-like
language is methodological only — potential falsifiers, modus tollens redirection
into an auxiliary belt, paradigm replacement, disconfirmation as logical
inconsistency, truth-content vs falsity-content over sentences. No explicit NP-
verifiable antichecker set over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a philosophy-of-science
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 33, part 4: immunology / virology (2026-11-29)

Opened Eigen-Schuster quasispecies theory (error threshold), Jerne's idiotypic
network theory (1974), Burnet's clonal selection, germinal-center SHM affinity
maturation (Kepler-Perelson cyclic re-entry) and antibody diversity generation.
The formal-looking objects over binary genotype strings (master sequence, mutant
spectrum, error threshold) and SHM variant selection are domain-internal Darwinian
mutation/selection over sequence or affinity space, not SAT truth tables or NP
verifiers; immune network theory is a complex-adaptive-system analogy. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an immunology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 33, part 3: ecology / evolutionary biology (2026-11-29)

Opened Darwin's natural selection, Wright's fitness landscape, MacArthur-Wilson
island biogeography, Hutchinson's niche hypervolume, Maynard Smith's evolutionary
game theory, adaptive dynamics and Kaznatcheev's 2019 NK-model PLS-completeness.
The only biology-to-complexity bridge runs theoretical computer science INTO
biology: Weighted 2SAT is reduced into an NK fitness landscape, yielding PLS-
completeness with the FP!=PLS conjecture explicitly open; "fitness/search/landscape/
strategy" are domain-internal metaphors or imported engineering language. No
explicit NP-verifiable A, no ell-gap (the s-optimality gap is over fitness values),
one-way TCS-to-biology, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an ecology result
yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.


## Automation run 33, part 1: causal inference (2026-11-29)

Opened Pearl's do-calculus and PCH, Rubin potential outcomes, counterfactual
satisfiability (NP^PP/PSPACE/NEXP-complete, ICLR 2025), causal-to-probabilistic
reductions (no complexity jump), non-identification ignorance regions and the CNF
encoding advice gap (arXiv 2611.05614). Counterfactuals/counterexamples here are
domain-internal statistical objects, not verifier-like NP anticheckers; PCH
satisfiability classes are NP^PP/PSPACE/NEXP; the advice/truth-table gap
(O-tilde(2^{n/2}) CNF clauses for a 1-o(1) fraction) is an encoding-size bound, not
the ell^{1-o(1)} vs O(ell) sampling gap. No explicit NP-verifiable A, no residual
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a causal result
yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.


## Automation run 34, part 4: library / information science (2026-11-29)

Opened Dewey Decimal Classification, Library of Congress Classification, MARC
standards, Ranganathan's colon classification (PMEST), Lotka/Bradford/Zipf
bibliometric laws and subject indexing. These are hierarchical/enumerative/faceted
shelf classification, metadata standards and empirical power laws; no SAT truth
tables or verifier objects. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a library-science
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 34, part 3: scheduling theory / operations research (2026-11-29)

Opened Graham's list-scheduling bound (2-1/m) and the alpha|beta|gamma notation,
Johnson's two-stage rule, flowshop/jobshop NP-completeness (Garey 1976), unrelated-
machines approximation (2-approx, PTAS for fixed m, 3/2 inapproximability unless
P=NP) and job-shop branch-and-bound. Hardness is conditional and used to justify
approximation or enumeration; inapproximability is explicitly 'unless P=NP'. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a scheduling result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 34, part 2: dynamical systems / catastrophe theory (2026-11-29)

Opened Thom's structural stability/catastrophes, Guckenheimer bifurcation, Milnor's
strange attractor, the Bogdanov-Takens normal form, Sahai's 2020 SAT dynamical
system and Moon-Lee-Pauleve's trap-space complexity. Catastrophe/bifurcation/
attractor theory is ODE singularity classification; the letter A is a phase-space
subset. Sahai builds a SAT dynamical system but states P!=NP only as a working
assumption; trap-space completeness is representation-relative (SAT is in P under
truth-table representation), not a Boolean crossing. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a dynamical-systems
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 34, part 1: control theory / system identification (2026-11-29)

Opened Kalman's controllability/observability lectures (1969) and realization theory
(1963), state-space rank tests, descriptor/DAE systems, system identification, OPS
Lemma 4.1 and TR26-052. Controllability/observability are rank computations and
matrix factorizations (polynomial-time linear algebra), not SAT reductions. The only
explicit antichecker construction (OPS Lemma 4.1) is conditional on NP subset
Circuit[poly] and over arbitrary f truth tables, not SAT truth tables; the ell-gap
source (TR26-052) is complexity, not control, and conditional. No explicit NP-
verifiable A, no ell-gap within closure, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a control result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 35, part 2: aesthetics / computational art theory (2026-11-29)

Opened Birkhoff's aesthetic measure (M=O/C), fractal art, AIT-based computational
creativity (typicality, novelty, logical depth), computational aesthetics, and the
quantum MCSP antichecker construction (Chia-Chou-Zhang). Aesthetic measures are
Kolmogorov/information-theoretic over artifacts with K(x) incomputable; the only
antichecker/ell-gap construction is quantum MCSP hardness magnification conditional
on QCMA subset BQC[poly], over tt(f), not SAT truth tables. arXiv:2111.06967's P!=NP
assertion is a withdrawn unrefereed preprint, recorded as unverified. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an aesthetics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.

## Automation run 35, part 4: accounting / auditing theory (2026-11-29)

Opened Pacioli's double-entry bookkeeping (1494), PCAOB AS 1105 audit evidence,
FASB Concepts 8 verifiability, ISA 320 materiality/aggregation risk, COSO internal
control and continuous auditing. SHAPE CHECK: FASB verifiability is consensus of
knowledgeable observers about faithful representation; PCAOB audit evidence is
information supporting an opinion; materiality, assurance and threshold tests are
domain-internal to financial reporting — none is a polynomial-time witness verifier
or antichecker over SAT truth tables. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an accounting result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 35, part 3: demography / population dynamics (2026-11-29)

Opened Malthus's 1798 population principle and "checks", Verhulst's logistic
equation, Leslie matrix projection, life-table survivorship, the Euler-Lotka
equation and OPS Lemma 17. These are exponential/logistic ODEs and age-structured
spectral projection; false friends are recorded: Malthus's "check" is demographic
necessity and ell_x in life tables is a survivor headcount, not the ell-advice gap.
The only antichecker (OPS Lemma 17) is conditional on NP subset P/poly over arbitrary
f truth tables. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a demography result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 35, part 1: public choice / political economy (2026-11-29)

Opened Buchanan-Tullock's Calculus of Consent, Buchanan's Nobel lecture, the median
voter theorem (Black/Downs), rent-seeking (Tullock/Krueger), Olson's collective
action and politics-as-exchange. The "set" is a constitution, "calculus" is
individual-choice calculus, "complexity" is institutional structure, "rent" is
welfare dissipation, and A is Arrow/alternatives — all domain-internal vocabulary;
politics-as-exchange reverses a model of government, not a complexity claim. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a public-choice
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 36, part 3: representation theory / Lie theory (2026-11-29)

Opened Maschke's theorem (complete reducibility), Schur's lemma, the Weyl character
formula, Lie algebra foundations, finite-group representation theory, Cartan-Killing-
Weyl classification via Dynkin diagrams and character theory. Semisimplicity,
intertwiners between irreducibles, closed character formulas and root-system
classification are purely algebraic; no Boolean SAT or complexity content. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a representation-theory
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 36, part 2: functional analysis / operator theory (2026-11-29)

Opened Hahn-Banach, the spectral theorem (von Neumann), Gelfand representation,
Gelfand-Naimark, Banach/Hilbert spaces and C*- and von Neumann algebras. These are
bounded linear functionals, diagonalization/multiplication operators, isometric
*-isomorphisms and double-commutant projection theory; the closure contains no
Boolean truth-table object, no NP verifier or antichecker set, and no ell-gap;
application lists omit computational complexity. Tether Fig 6 :23: no frame escapes
its own closure. No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a functional-analysis
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 36, part 1: analytic number theory / Riemann hypothesis (2026-11-29)

Opened explicit bounds for the prime number theorem, zeta zero-free regions,
Lindelof-conditional zero density, Dirichlet L-functions, Mulmuley's GCT link,
Perez-Guijarro's BPP/samp and quantum sampled advice. RH claims are strictly scoped:
unconditional zero-free regions, Lindelof-conditional density, an announced Re(s)>7/8
half-plane (not RH). The only P-vs-NP link is Mulmuley's GCT research program using
RH over finite fields, not classical RH and not a proof; sampling-advice gaps
(BPP/samp subset P/poly, O(sqrt(log m/m)) quantum) are not the ell-gap. No explicit
NP-verifiable A, no Boolean crossing; RH and P vs NP are separate open problems.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an analytic-number-
theory result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 36, part 4: real and complex analysis (2026-11-29)

Opened Lebesgue's 1901 integral note and 1902 thesis, Riemann's 1851 thesis and 1854
representability habilitation, Cauchy's integral theorem (Goursat), the Riemann
mapping theorem, residue theorem and analytic continuation. These are measure/
integration and holomorphic-function theory; the only complexity contact is modern
#P/#SAT-hardness of conformal radius, a secondary article result and #P (not Boolean
P vs NP), not an analysis original. The earlier computable-analysis closure is
distinct and transfers nothing. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a real/complex-analysis
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 37, part 2: algebraic topology / homotopy theory (2026-11-29)

Opened the fundamental group, covering spaces, homology (chain complexes, Smith
normal form), homotopy groups, CW complexes, Perelman's Ricci flow entropy/surgery
and computational topology. Homotopy/homology/CW constructions are topological;
computational-topology hardness is topology-specific and partly conditional (3-sphere
recognition in NP, coNP modulo GRH, knot genus NP-complete in 3-manifolds, UGC-
equivalent cohomology localization), not SAT truth tables. No explicit NP-verifiable
A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an algebraic-topology
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 37, part 3: differential / Riemannian geometry (2026-11-29)

Opened Gauss's Theorema Egregium, the Riemann curvature tensor, Levi-Civita
connection, Ricci flow (Hamilton/Perelman), geodesics and Riemann's 1854 lecture.
Gaussian curvature, curvature tensors, metric-compatible torsion-free connections
and Ricci-flow PDEs are differential-geometric; geodesic solvers are geometry
algorithms; Riemann's lecture stops at physics. No finite Boolean truth-table model,
no explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a differential-
geometry result yielding an explicit NP-verifiable A over SAT or a receipted
separation. None found. Circle unchanged.

## Automation run 37, part 1: algebraic number theory / class field theory (2026-11-29)

Opened Dedekind ideals (1871), Dirichlet's unit theorem, the class number formula,
Artin reciprocity (1924-30), Hilbert's 9th/12th problems, ECCC TR26-052 (ell-gap)
and TR23-199 (anticheckers). Ideals, unit groups, class-number special values and
ray-class/Galois isomorphisms are algebraic/analytic invariants; Hilbert's 12th is an
explicitness gap, not the complexity sampling gap; the ell-gap (TR26-052) is
Pessiland-scoped and revised after a Lemma 5.10 flaw (downgraded to large constant
ell); SAT anticheckers remain open/conditional. No explicit NP-verifiable A, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an algebraic-number-
theory result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.


## Automation run 37, part 4: numerical linear algebra (2026-11-29)

Opened Gaussian elimination (Banachiewicz 1938), Householder reflector (1958), QR
decomposition, the QR algorithm (Francis/Kublanovskaya), SVD (Eckart-Young, Golub-
Kahan), LAPACK error bounds and communication-optimal QR/LU. Matrix factorizations
are measured in flops, condition numbers and communication/stability; the only
P-vs-NP language is a conditional aside about higher-order tensor rank (Hillar-Lim
2009: NP-hard, so conditionally no poly-time analog if P!=NP) outside matrix scope;
the SVD 'gap' is a numerical-rank heuristic. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a numerical-LA result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 38, part 3: ergodic theory (2026-11-29)

Opened Birkhoff's pointwise ergodic theorem (1931), von Neumann's mean ergodic
theorem (1932), Poincare recurrence, strong mixing, Kolmogorov-Sinai metric entropy
(Sinai 1959) and Bernoulli schemes (Ornstein isomorphism). These are measure-
preserving dynamical systems and time/space averages; the only set A is an arbitrary
positive-measure measurable set and entropy is a supremum over finite measurable
partitions, not Boolean complexity; the 2-vs-3 mixing question (open as of 2020) is
a dynamics question. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an ergodic-theory
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 38, part 2: graph theory originals (2026-11-29)

Opened Ramsey's theorem, Robertson-Seymour graph minors, the four color theorem,
Turan's theorem, the Erdos-Renyi model, Hamiltonian path, Euler's bridges and Cook-
Levin. Ramsey exponential lower bounds are explicitly non-constructive (SAT+CAS
verifications of small Ramsey numbers are certificate proofs for specific values);
Robertson-Seymour obstruction sets are asserted but not provided; NP-completeness of
3-coloring, Hamiltonian path and max clique is conditional; Cook-Levin gives only the
conditional SAT-in-P iff P=NP equivalence. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a graph-theory result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 38, part 1: algebraic geometry (2026-11-29)

Opened Hilbert's Nullstellensatz effective degree bounds (Mayr-Meyer), Bezout's
theorem, Grothendieck schemes (EGA), affine/projective varieties, elimination theory,
computational algebraic geometry and the main theorem of elimination. Nullstellensatz
and Bezout bounds are exponential or doubly-exponential complexity facts about
algebraic models; elimination theory is the only source naming SAT, as "presumably
hard" (an assumption, not a constructed NO-instance set); schemes and varieties are
structural; GCT is a separate closure already opened. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an algebraic-geometry
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 38, part 4: combinatorial design theory (2026-11-29)

Opened Assmus-Key's Designs and their Codes (BIBD, Latin squares, projective planes,
Steiner systems, Hadamard matrices), Munemasa-Tamura's Hadamard codes/lattices, and
the SAT-adjacent sources (Lipton-Young min-max antichecker, Efficient Adversaries
CCC 2026, Buss-Hay truth-table reducibility, Ben Daniel polylog comparator). Design
objects are combinatorial-algebraic; the SAT/antichecker sources are outside design
theory and conditional (nonconstructive min-max existence with Sigma_2^P verification,
Condition 2 assumption, oracle-relative separation, hypothesis-driven comparator with
relativized limit). No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a design-theory result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 39, part 1: optics / photonics (2026-11-29)

Opened Fermat's principle, Huygens-Fresnel wavelets, the Abbe sine condition,
Fourier optics, Einstein's stimulated emission, Gabor holography/transform and
photonic crystals. These are continuous variational, wave-superposition, Fourier,
emission and band-structure results; Abbe space-bandwidth and Gabor redundancy are
continuous signal terms, not the ell-advice gap; holography is analog wavefront
encoding, not a SAT antichecker; photonic-computing speedups are aspirational and
hardware/analog-conditional. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an optics/photonics
result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation.
None found. Circle unchanged.


## Automation run 39, part 4: legal philosophy / jurisprudence (2026-11-29)

Opened legal positivism (rule of recognition), natural law (Fuller's eight
principles), Kelsen's pure theory (basic norm), Dworkin's law as integrity, Austin's
command theory, legal realism and the Hart-Fuller 1958 debate. These are normative/
descriptive jurisprudence on legal validity, normativity and interpretation; legal-
realism indeterminacy is underdetermination of judicial outcomes, not computational
hardness. No SAT truth tables, no verifier, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a legal-philosophy
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 39, part 2: fluid mechanics / CFD (2026-11-29)

Opened the Navier-Stokes equations and their smoothness Millennium problem,
Reynolds number thresholds, Kolmogorov microscales (1941), Prandtl's boundary layer
(1904), DNS cost scaling, LES (Smagorinsky), RANS and the finite volume method. These
are continuum PDE mechanics; the only gap-like quantities are physical thresholds
(Re laminar/turbulent) and engineering-cost scalings (DNS ops grow as Re^3), not the
ell-advice gap; Navier-Stokes smoothness is a separate open Millennium problem. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a fluid-mechanics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 39, part 3: food science (2026-11-29)

Opened the Maillard reaction (1912), pasteurization, water activity (Scott 1953),
fermentation (Pasteur), food chemistry, nutrition and an FDA water-activity guide.
These are food chemistry and preservation processes; pasteurization "verification"
is microbiological indicator testing, not NP verification; water-activity thresholds
and regulations are food-safety parameters, not computational certificates. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a food-science result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 40, part 1: geology / seismology (2026-11-29)

Opened the Gutenberg-Richter frequency-magnitude law (1944), Richter scale (1935),
moment magnitude (Hanks-Kanamori 1979), seismic tomography, Wegener's continental
drift (1912/1915) and geodynamics numerical modeling. These are empirical magnitude
laws and physical inverse problems; seismic tomography's "verification" is model fit
to data, not NP verification over SAT assignments; geodynamics "computational" means
physics-parameter simulation. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a geology/seismology
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 40, part 4: sports science / biomechanics (2026-11-29)

Opened A.V. Hill's muscle energetics, the VO2max plateau history (Hill 1923), Hill's
equation of muscle performance, a 1974 gait kinematics study, an AI-in-sports-
biomechanics scoping review and gait-biomechanics data science. Muscle energetics and
locomotion kinematics are empirical/phenomenological; the only "Boolean" language is
database search syntax (AND/OR) in a scoping review, not Boolean circuit complexity;
the VO2 "plateau" is physiology, not an ell-gap; ML/CNNs are empirical accuracy
reports. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a sports/biomechanics
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 40, part 3: veterinary / animal science (2026-11-29)

The research agent returned frontier complexity sources rather than veterinary
originals; recorded honestly. Efficient Adversaries (CCC 2026) Condition 2 and
Pich-Santhanam (arXiv 2312.08163 / JACM 2026) define A over SAT truth tables only
nonconstructively (Lipton-Young/MinMax case analysis or NP-oracle greedy), not as an
explicit NP-verifiable set; the ell-gap NP not in Circuit[n^ell] is Arteche's
CONDITIONAL reversal from provably constructive anticheckers (Condition 2, an
assumption). The strongest unconditional conclusion is NEXP not subset P/poly; no
veterinary-side receipt exists. No explicit NP-verifiable A, no unconditional ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: CC<-PC (proof-
complexity-to-circuit) is conditional on assumed anticheckers; no unconditional
Boolean crossing. Circle unchanged.


## Automation run 40, part 2: meteorology / climate dynamics (2026-11-29)

Opened Lorenz's 1963 deterministic nonperiodic flow, primitive equations/GCM history,
climate sensitivity (ECS/TCR), ECMWF ensemble forecasting, a 2019 predictability
review, Sahai's dynamical-systems NP-hard algorithms, Fortnow's P=NP weather post and
Godel/Rosen climate complexity. These are chaos, sensitive dependence, ensemble
forecasting and practical GCM cost; the only P/NP mentions are conditional or
speculative (Sahai's NP-hard solvers on discrete optimization; Fortnow's science
fiction), and Kolmogorov/Lyapunov complexity is not SAT/P-vs-NP; A appears only as a
linear error-propagation matrix. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a meteorology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 41, part 1: theology / philosophy of religion (2026-11-29)

Opened Anselm-Descartes ontological arguments, Aquinas's Five Ways, Paley's
teleological watchmaker, the Kalām cosmological argument (al-Ghazali, Craig), Kant's
moral argument, Plantinga's modal argument, Gaunilo's parody and the Reverse Modal
Ontological Argument. SHAPE CHECK: every "proof" is a theological a priori/a
posteriori demonstration or its critique (the SEP explicitly disambiguates Descartes'
non-discursive intuition from computational proof); the only reversal is the Reverse
Modal Ontological Argument, entirely inside theology; "Complexity of the Question" is
metaphysical explanatory complexity. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a theology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 41, part 4: theater / dance / performance studies (2026-11-29)

Opened Stanislavski's system, Brecht's epic theatre, Grotowski's poor theatre,
Laban movement analysis, Merce Cunningham's chance choreography and Schechner's
performance studies. The only Boolean-looking surfaces are Laban's paired effort
polarities (2^3 = 8 effort actions) and Cunningham's I-Ching 64 hexagrams (2^6) with
coin/card chance operations — movement notation and choreographic decision devices,
not SAT encodings or verifiers; Brecht's Not/But is dramaturgical, not Boolean
negation. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a performance-studies
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 41, part 3: architecture / building science (2026-11-29)

Opened Vitruvius's triad, Frei Otto's physical form-finding, Sutherland's Sketchpad
(1963), Fanger's thermal comfort (1970), Frazer's evolutionary architecture,
generative design and the imported design-hardness remark. Design criteria and form-
finding are qualitative/physical; computation only analyses physical model input; the
only hardness is imported conditional NP-hardness (space-layout planning, Steiner tree;
the Euclidean case is not even known in NP), used metaphorically, not a Boolean
separation; generative compression is temporal, not a class collapse. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an architecture result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 41, part 2: metaphysics / ontology (2026-11-29)

Opened Kripke's rigid designators, Lewis's modal realism/concretism, formal mereology
(parthood partial order), universals (realism/nominalism/conceptualism), varieties of
modality, the metaphysics of causation, identity/change and a disambiguation of
Impagliazzo's five worlds. FALSE FRIEND RESOLVED: modal "possible worlds" (Kripke/
Lewis) are maximally inclusive situations/connected objects, distinct from
Impagliazzo's five average-case-complexity worlds; mereological A is a set of parts,
never an antichecker; modal space is distinguished from evidence space, not complexity
classes. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a metaphysics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 42, part 2: aerospace / orbital mechanics (2026-11-29)

Opened the Tsiolkovsky rocket equation (1903), Hohmann transfer (1925), Kepler's
laws, trajectory optimization, a 2025 MINLP space-object tracking paper, spacecraft
attitude control and Newtonian astrodynamics. The rocket equation and conic transfers
are deterministic continuum mechanics; the only complexity statement is conditional
domain-internal MINLP NP-hardness from binary thruster discretization, importing MINLP
hardness, not Boolean SAT; orbital time-symmetry is physical, not a complexity
reverser. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an aerospace result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 42, part 3: refrigeration / HVAC (2026-11-29)

Opened the Carnot cycle (1824) and reversed Carnot limit, vapor-compression
refrigeration, heat pumps (COP), psychrometrics (Carrier 1904, Mollier 1923), thermal
comfort (PMV/PPD, ASHRAE 55), HVAC DDC/BAS control and Carnot's theorem. These are
reversible thermodynamic efficiency ceilings, COP/phase-change engineering,
psychrometric charts and feedback control; Carnot's theorem is an in-domain physical
impossibility proof by contradiction, not a computational separation. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a refrigeration/HVAC
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 42, part 1: power systems / electrical engineering (2026-11-29)

Opened Kirchhoff power flow, AC/DC load flow (Newton-Raphson, holomorphic embedding),
smart grid state estimation, power electronics (PWM/SHE), phasors (Steinmetz), electric
machines, unit-commitment nonconvexity and arXiv 2510.15753 (AC-OPF NP-hard). AC-OPF
has a clean NP-hardness receipt, but it is a reduction-level classification of an
optimization task, not an antichecker construction; AC model nonconvexity is problem-
structural; phasor/DC conversion and machines are domain-internal representations;
smart-grid verification means state estimation/fault detection. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a power-systems result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 42, part 4: writing systems / typography / semiotics (2026-11-29)

The research agent returned frontier complexity sources rather than decipherment
originals; recorded honestly. The SAT antichecker A is formalized as an S^1_2
assumption (forall Pi^b_1), not exhibited unconditionally; the ell-gap is described,
not realized; arXiv 2405.02232 records the significant BARRIER that the conditional
antichecker/self-provability route cannot be made unconditional without already
proving breakthrough circuit lower bounds (best conditional conclusion #P not subset
FP/poly). Nuhn-Ney decipherment NP-hardness runs into a chosen language model (bigram
LM equivalent to QAP), conditional/domain-internal. No explicit NP-verifiable A, no
ell-gap realization, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; the barrier
states the conditional route needs the very lower bound it seeks. Circle unchanged.


## Automation run 43, part 1: anthropology (2026-11-29)

Opened Geertz's interpretive anthropology, Levi-Strauss's structuralism, Boas's
four-field subdivision, human evolution, kinship theory, ethnography and material
culture. Cultural anthropology is interpretive (search for meaning, not law);
Levi-Strauss's "structures" are mythic/kinship structures, not verifier circuits;
physical anthropology and ethnography are empirical/qualitative. Apparent bridges
("webs of significance," "structures," four-field unification) are metaphorical/
categorical, not reductions. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an anthropology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 43, part 4: non-classical logics as formal systems (2026-11-29)

Opened Lukasiewicz/Post many-valued matrices, da Costa/Belnap paraconsistent logics,
Zadeh/Hajek fuzzy logic, Anderson-Belnap relevance logics and Brouwer/Heyting
intuitionistic logic. These are matrix/truth-table formal systems over non-Boolean
truth values; validity complexity statements are domain-internal/conditional
(Lukasiewicz and Godel-Dummett propositional validity coNP-complete; MTL decidable
with complexity undetermined; first-order fuzzy logics Sigma_2-complete or true-
arithmetic complexity); double-negation translation is a provability embedding, not
an antichecker set A. No explicit NP-verifiable A over SAT truth tables, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a non-classical-logic
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.


## Automation run 43, part 2: botany / plant biology (2026-11-29)

The research agent returned frontier complexity sources rather than botany originals;
recorded honestly. The A over SAT truth tables has unconditional existence only via
nonconstructive Lipton-Young case analysis plus conditional feasibility/S^1_2-
provability; the ell-gap is realized only as a conditional implication from provably
constructive anticheckers (Efficient Adversaries Item 2); SecSIG (26 Nov 2026) records
P vs NP open with all hardness conditional; a Lean workbench records missing p-time
and S^1_2-provability steps. No explicit NP-verifiable A, no unconditional ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; all crossings
carry extra antecedents. Circle unchanged.


## Automation run 43, part 3: pharmacology / drug discovery (2026-11-29)

The research agent returned mixed frontier sources alongside pharmacokinetics,
pharmacodynamics, dose-response and high-throughput screening. PK/PD/dose-response/
HTS are concentration-time, receptor-binding (Kd) and statistical models; hit
selection is statistical, not NP verification. A self-published AASC P=NP Lean archive
asserts CnfSATInPolyTime but is an UNVETTED author audit with no independent receipt,
so no verified crossing is credited; the ell-gap (TR26-052) is Pessiland-scoped and
open. No explicit NP-verifiable A, no receipted Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; the P=NP archive
claim lacks an independent receipt. Circle unchanged.


## Automation run 44, part 1: microbiology / germ theory (2026-11-29)

Opened Pasteur's germ theory and spontaneous-generation refutation (1862/1878), Koch's
postulates and tuberculosis aetiology (1882), the Henle-Koch-Falkow criteria, Fleming's
penicillin (1929) and Avery-MacLeod-McCarty's DNA transforming principle (1944).
Culture-based causal tests, staining and purified fractions establish bacterial
causation; Koch's "proof" is inductive medical causation and Avery's specificity is
experimental, not computational verification. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a microbiology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 44, part 4: phenomenology / existentialism (2026-11-29)

Opened Husserl's intentionality/epoché, Heidegger's question of being, Sartre's
"existence precedes essence," Merleau-Ponty's embodiment, Kierkegaard's inwardness and
Nietzsche's perspectivism. These are inquiries into origins, being, freedom, perception
and value; no truth tables or verifiers. The only antichecker/ell-gap material
(A^{SAT_n,n^k}_n, NP not in SIZE[n^ell], CC<-PC reversals) is outside the closure and
conditional (S^1_2 feasibility plus EF not p-bounded); a Lean workbench is explicitly
open. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: the CC<-PC and
self-provability reversals are conditional, not receipts. Circle unchanged.


## Automation run 44, part 3: mycology / fungi (2026-11-29)

The research agent returned mixed frontier sources alongside fungal originals;
recorded honestly. The fungal sources (Fleming/Chain/Florey penicillin) are experimental
biology. The frontier sources are conditional: A is nonuniform Lipton-Young; the
ell-gap NP not in Circuit[n^ell] is conditional on provably constructive anticheckers
(Condition 2) and separates the canonical pair of EF, not Boolean P vs NP; the iEF
bridge lands at #P not in FP/poly and implies a breakthrough separation, not an obtained
one. No explicit NP-verifiable A, no realized ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; all crossings
conditional. Circle unchanged.

## Automation run 44, part 2: entomology / social insects (2026-11-29)

Opened Linnaean insect classification, apiculture, pheromones (Karlson-Luscher 1959),
E.O. Wilson's sociobiology/eusociality, metamorphosis, ant colony optimization (Dorigo
1992) and optimal foraging theory. Taxonomy, husbandry, signalling and development are
descriptive; ant colony optimization is the sole reversal of foraging into computation,
a probabilistic metaheuristic over graphs with conditional external hardness, not an
NP-verifiable antichecker A or an ell-gap; AI analogies never cross to Boolean
complexity. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: ACO is heuristic, not a
verifier. Circle unchanged.


## Automation run 45, part 3: archival science / museology (2026-11-29)

Opened respect des fonds/provenance, the Dutch Manual/Jenkinson/Schellenberg appraisal
tradition, ISAD(G) multilevel description, museum registration, conservation and the
OAIS reference model (ISO 14721:2025). These are archival arrangement, description and
documentation frameworks; OAIS Preservation Description Information includes provenance
and checksums as authenticity metadata, never as NP verifiers over SAT; provenance is
custodial chain-of-custody, appraisal is record-value judgement, and conservation
reversibility is physical, not logical. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an archival result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 45, part 2: hydrology / water resources (2026-11-29)

Opened Darcy's law (1856), Horton infiltration, the unit hydrograph (Sherman 1932),
watershed hydrologic models, the Saint-Venant shallow-water equations (1871) and the
Gumbel flood-frequency distribution (1941). These are continuous real-valued field
models via ODEs/PDEs, empirical fits and extreme-value statistics; "computational"
means numerical discretization, not complexity; PDE solution difficulty is conditional
on an unstated Boolean encoding. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a hydrology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.

## Automation run 45, part 4: literary theory / rhetoric (2026-11-29)

Opened Aristotle's Poetics/Rhetoric, Barthes's death of the author, Derrida's
deconstruction, Bakhtin's dialogism, Frye's archetypes and Miller's genre as social
action. These are genre/tropology/reading frameworks; Barthes refuses single
decipherment, Derrida explicitly cannot be a fixed decision procedure, Bakhtin rejects
closed rules, and genre theory denies fixed taxonomies — structurally incompatible with
a finite exhaustively enumerated truth-table set. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a literary-theory result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.


## Automation run 45, part 1: medical imaging / tomographic reconstruction (2026-11-29)

Opened Hounsfield's CT, Lauterbur/Mansfield's MRI, the Radon transform (1917) and its
ill-posed inversion, discrete tomography NP-hardness, Chrobak et al.'s tile-packing
tomography NP-hardness, Lipton-Young's conditional hard multisets and the OPS Anti-
Checker Lemma. CT/MRI reconstruction is continuous inverse-problem physics; discrete
and tile-packing tomography have real NP-hardness but only for restricted lattice/tiling
problems, not SAT anticheckers; the only truth-table antichecker construction (OPS
Lemma 4.1) is conditional on NP subset P/poly and over arbitrary f multisets, not an
NP-verifiable A over SAT truth tables; the OPS Anti-Checker Hypothesis was refuted with
a locality barrier. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; AC hypothesis
refuted, magnification remains one-way conditional. Circle unchanged.


## Automation run 46, part 2: semiconductor physics (2026-11-29)

Opened Bloch's theorem (1929), the Shockley/Bardeen/Brattain transistor (1947, 1956
Nobel), Shockley's p-n junction theory (1950), the Atalla-Kahng MOSFET (1959), Moore's
law (1965) and device fabrication. Band theory, depletion-region diode physics and
device switching are physical; Moore's law is an empirical scaling observation;
transistor density could conditionally affect physical SAT-solver speed, but hardware
acceleration is not a complexity separation or collapse. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: hardware scaling is not
a class separation. Circle unchanged.


## Automation run 46, part 1: general relativity / cosmology (2026-11-29)

Opened Einstein's field equations (1915), the Schwarzschild metric (1916), Friedmann/
FRW scale-factor dynamics, LIGO gravitational-wave detection (2016), Hawking's area
theorem and black hole thermodynamics, and Hubble's redshift-distance law (1929).
General-covariant field equations and scale-factor cosmology are geometric/physical;
LIGO matched-filter SNR and false-alarm rates are statistical significance;
Bekenstein-Hawking entropy and information-loss remarks are physical and conditional
on semiclassical QFT, not Boolean SAT or NP verification. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; physical/conditional.
Circle unchanged.

## Automation run 46, part 3: criminology / criminal justice (2026-11-29)

Opened Beccaria's deterrence, Durkheim's anomie, Merton's strain theory, FBI Uniform
Crime Reports, the COMPAS recidivism score and the ProPublica/Dressel-Farid audits.
COMPAS is a proprietary weighted linear score over case variables; "verification" in
the audits is empirical validation on a fixed dataset (n=7,214; AUC-ROC, t-tests,
confidence intervals), categorically different from Cook-NP verification of a
polynomial-size witness over all assignments; reverse-engineering a linear model is
not an NP antichecker. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: statistical validation
is not NP verification. Circle unchanged.

## Automation run 46, part 4: human geography / urban studies (2026-11-29)

Opened von Thunen's agricultural location, Weber's least-cost/Fermat-Weber problem,
Christaller's central places, Burgess's concentric zones, Hoyt's sector model, the
spatial gravity model, Stewart's demographic gravitation and Glass's gentrification.
These are continuous spatial economics, geometric optimization and qualitative urban
models; central-place operationalization is simulation/calibration, not complexity
theory; demographic gravitation is continuous/probabilistic social physics. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; continuous/
qualitative models. Circle unchanged.


## Automation run 47, part 2: physical metallurgy / materials (2026-11-29)

The research agent returned mixed frontier sources alongside metallurgy originals;
recorded honestly. Phase-rule polytope geometry and CALPHAD Gibbs-energy minimization
treat "complexity" geometrically/numerically; the frontier anticheckers are over
arbitrary f truth tables and conditional (QCMA subset BQC[poly], or EF not p-bounded
plus S^1_2-provability); Lucy Ham's CSP gap is conditional on P!=NP; Aaronson's survey
documents the barriers. The homological P!=NP claim (arXiv 2510.17829) is an unreviewed
preprint already recorded as unverified — not a receipt. No explicit NP-verifiable A,
no ell-gap, no receipted Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; CC<-PC conditional
and the separation preprint unverified. Circle unchanged.


## Automation run 47, part 3: polymer science (2026-11-29)

Opened Staudinger's macromolecule hypothesis, Flory's polymerization mechanisms and
molar-mass distributions, Flory-Huggins lattice solution theory, self-avoiding-walk
chain statistics, Zbarsky's subexponential SAW counting, the glass transition and
entropic rubber elasticity. The covalent-chain hypothesis, mean-field lattice
thermodynamics and random-coil statistics are physical; SAW counting is #P-complete in
2D grids/hypercubes and #EXP-complete when the subgraph is circuit-given, but these are
counting hardness results internal to lattice models; the symbol A in Zbarsky is a
deterministic transfer-matrix boundary vertex set, not an NP-verifiable antichecker over
SAT truth tables. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: lattice counting hardness
is not a SAT antichecker. Circle unchanged.


## Automation run 47, part 1: nuclear engineering / reactor physics (2026-11-29)

Opened Hahn-Strassmann fission (1938/39), Fermi's CP-1 divergent chain reaction (1942,
k~1.0006), the four-factor formula and k_eff=1 criticality, Boltzmann neutron transport,
the nuclear fuel cycle, plus frontier sources (TR26-052, TR23-199) returned by the agent.
Fission, criticality and transport are physical; in-core fuel management is noted as
combinatorial optimization but no NP-completeness receipt; the ell-gap (TR26-052) is
Pessiland-scoped/conditional and the SAT antichecker A (TR23-199) is a hypothesized
S^1_2-provable output, not explicit. No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none in closure. Circle
unchanged.

## Automation run 47, part 4: game studies / game design (2026-11-29)

Opened the MDA framework, Huizinga's Homo Ludens, Caillois's play theory,
ludology/narratology, procedural content generation, the Ludii universal game description
language and tabletop roleplaying games as content generators. Games-as-formal-systems
and PCG generators/solvers are design/AI framing; Ludii universality is for finite
extensive-form games, conditional on finiteness, not a Boolean SAT result; the TTRPG
rule-system analogy is not a verifier. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: formal game systems are
not SAT. Circle unchanged.


## Automation run 48, part 1: metrology / measurement science (2026-11-29)

Opened the SI Brochure (9th ed.), GUM/JCGM uncertainty propagation, NIST guidance,
metrological traceability/calibration chains, error propagation and equipment
verification. Verification and calibration are domain-internal: calibration compares a
device to a traceable standard, verification is periodic equipment checking under ISO
9001/Z540, and uncertainty propagation is statistical error propagation (GUM). No SAT,
verifier, NP, antichecker or advice gap; term collision resolved. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: measurement certification
is not computational checking. Circle unchanged.

## Automation run 48, part 2: reliability / safety engineering (2026-11-29)

Opened fault tree analysis (Watson 1962, Minuteman), FMEA (MIL-P-1629 1949), reliability
block diagrams with success/fault tree De Morgan duality, the Weibull distribution,
probabilistic risk assessment, engineering redundancy/TMR voting and IEEE 1012 V&V.
Boolean content is ordinary propositional/set logic, not SAT verifiers; V&V verification
is conformance of outputs to requirements ("Are you building it right?"), not polynomial-
time witness checking; "proof of safety" is an engineering risk estimate under
uncertainty. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: engineering conformance
is not NP verification. Circle unchanged.

## Automation run 48, part 3: statistical quality control (2026-11-29)

Opened Shewhart's control charts (1924), Deming's PDSA cycle, NIST process capability
indices (Cp/Cpk/Cpm), acceptance sampling (AQL/LTPD/OC curve, MIL-STD-105), Taguchi
robust design and Six Sigma (DMAIC). Control charts are statistical monitoring of
physical processes (Deming insisted they are not even hypothesis tests); acceptance
sampling is statistical lot inspection, NOT the advice-of-sampling gap; Cp/Cpk/DPMO
are numerical yield summaries. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: statistical lot sampling
is not the advice-of-sampling gap. Circle unchanged.


## Automation run 48, part 4: conformance testing / standards (2026-11-29)

Opened ISO 9001:2026 third-party certification, IEEE 829 test documentation, ITU-T X.290
OSI conformance testing, the JCP Technology Compatibility Kit, the W3C Certificate of
Conformance model, Tretmans's ioco model-based testing and SAT solvers as test-data
generators. SHARPEST FALSE FRIEND: a W3C "Certificate of Conformance" is a procurement
artefact issued after an accredited laboratory runs an approved test method, NOT an NP
certificate; ioco "soundness/exhaustiveness" is proved relative to a fixed LTS
implementation relation and fault model, not over SAT truth tables; SAT/SMT appears only
as a constraint solver generating test inputs. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: standards conformance is
not NP verification. Circle unchanged.


## Automation run 49, part 4: textual criticism / stemmatics (2026-11-29)

Opened "community of error implies community of origin," Lachmannian stemmata/recension,
archetype reconstruction, New Testament eclecticism (~5,800 MSS, ~300,000 variants),
phylogenetic automated stemmatics and maximum-parsimony NP-hardness. The only
"reversal" is philological: recension builds a tree backward to a hypothetical original,
with the hedge that the archetype need not equal the autograph/original and the computer
does not indicate the root; maximum-parsimony NP-hardness is a phylogenetic analogy, not
a result for Lachmannian recension and not Boolean SAT. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: recension philological,
parsimony NP-hardness an analogy. Circle unchanged.

## Automation run 49, part 2: electromagnetics / antenna theory (2026-11-29)

Opened Maxwell's equations (1865), the Hertzian dipole, radiation patterns/lobes/nulls
and the antenna reciprocity theorem, gain, waveguides, radar cross-section and inverse
scattering. These are classical PDE physics; antenna reciprocity (Tx far-field pattern
swapped with Rx sensitivity) is a physical property of passive reciprocal media, not a
reduction or verifier; inverse scattering is a physical inverse problem; computational
remarks are numerical-solver tractability only. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: antenna reciprocity is
physical, not a complexity reduction. Circle unchanged.

## Automation run 49, part 3: plasma physics / fusion energy (2026-11-29)

Opened Alfvén's MHD waves (1942), the Lawson n*tau criterion (1957) and triple product,
tokamak confinement, magnetic-mirror instability and inertial-confinement ignition. These
are fluid-plasma physics and energy-balance criteria; stability analysis is physical, not
computational. The only antichecker material (frontier Pich-Santhanam arXiv 2312.08163)
is conditional (EF not p-bounded plus feasible anticheckers/S^1_2 proofs), not an explicit
NP-verifiable A. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: conditional frontier source
only. Circle unchanged.


## Automation run 49, part 1: surveying / geodesy / navigation (2026-11-29)

The research agent returned mixed frontier sources alongside geodesy originals; recorded
honestly. Geodetic measurement (datums/WGS 84, triangulation, least-squares adjustment
Legendre 1805/Gauss 1809, Gauss geodetic observations) is physical/statistical; the
frontier ell-gap (TR26-052) is meta-complexity/Pessiland-scoped and conditional (unless
NP subset coAM); the SAT antichecker A (Efficient Adversaries Condition 2) is a hypothesis;
Pich-Santhanam is conditional meta-mathematics. No explicit NP-verifiable A, no
unconditional ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: frontier sources all
conditional. Circle unchanged.


## Automation run 50, part 2: crystallography / structure determination (2026-11-29)

Opened Bragg's law, the phase problem as an inverse problem, Hauptman's direct methods
(1985 Nobel), Laue diffraction, phase retrieval (Gerchberg-Saxton/HIO/SDP, ill-posed) and
protein crystallography structure solution. Structure solution is a domain-internal
inverse problem: recover electron density/Fourier phases from measured intensities under
physical constraints (positivity, atomicity, anomalous signal, iterative projection);
"constraint" means physical density, not a verifier over SAT assignments; a targeted
arXiv query for crystallographic-phase-problem NP-hardness returned nothing. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: inverse-problem difficulty
is ill-posedness, not Boolean complexity. Circle unchanged.

## Automation run 50, part 3: sleep / circadian science (2026-11-29)

Opened the 24-hour circadian oscillator and zeitgeber entrainment, the suprachiasmatic
nucleus, REM sleep (Kleitman/Aserinsky 1953), melatonin, Aschoff's rules and the Borbely
two-process Process C/Process S model. These are empirical sleep/circadian biology;
"formalization" in chronobiology means entrainment models, not formal languages or NP
verification. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: biological oscillators
are not complexity objects. Circle unchanged.

## Automation run 50, part 4: bioethics / medical ethics (2026-11-29)

Opened the Hippocratic oath, Beauchamp-Childress's four principles, the Belmont Report
(1979), informed consent, Kantian autonomy, embryo moral status, Asilomar/Cartagena
genetic-engineering ethics and QALY health-care rationing. These are normative ethics at
the level of oaths, principles, consent and distributive justice; no formal system,
verifier or SAT structure. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: normative ethics is not a
complexity construction. Circle unchanged.


## Automation run 50, part 1: forensic science / identification (2026-11-29)

Opened Galton/Henry fingerprint classification and individualization, firearm/toolmark
comparison-microscope identification, STR/CODIS DNA profiling, questioned-document ACE-V,
the NAS 2009 forensic reform report, plus frontier sources (Pich-Santhanam, Ben Daniel,
Hung-Lin) returned by the agent. Forensic "verification/individualization/matching" is
expert feature-comparison and probabilistic match estimation, explicitly domain-internal;
the frontier antichecker A^{SAT_n,s}_n is nonuniform Lipton-Young with feasible
anticheckers an assumption, and advice gaps are n^2/4 vs n or O(sqrt(log m/m)), not
ell^{1-o(1)} vs O(ell). No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: forensic matching is not
NP verification; frontier crossings conditional. Circle unchanged.


## Automation run 51, part 1: oceanography / marine science (2026-11-29)

Opened thermohaline circulation, Ekman transport (1902), tides/harmonic prediction,
stochastic ocean surface waves, marine ecosystems and ocean acidification. Density/wind-
driven circulation, tidal harmonic prediction and stochastic wave spectra are physical/
statistical; "Complexity of research findings" means ecological response complexity, not
computational complexity. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: physical complexity is not
computational complexity. Circle unchanged.

## Automation run 51, part 2: auction theory / market design (2026-11-29)

Opened Vickrey's second-price auction (1961), revenue equivalence, Myerson's optimal
auction (1981), Gale-Shapley stable matching (1962), spectrum auctions, mechanism design
and the "reverse game theory" description. Mechanisms are incentive-compatibility
constructions with expected-revenue proofs over known distributions; the only "reverse"
language is mechanism design as reverse game theory (backwards design), a metaphor, not a
complexity reversal; matching hardness (couples NP-complete, counting #P-complete, popular
matching NP-hard) is conditional and intra-domain. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: reverse game theory is a
design metaphor, not a complexity reversal. Circle unchanged.


## Automation run 51, part 3: paleontology / cladistics (2026-11-29)

Opened Steno's superposition (1669), William Smith's faunal succession, Hennig's
cladistics, the Zuckerkandl-Pauling molecular clock (1962), Raup-Sepkoski mass extinctions
(1982 statistical outliers), Mayr's evolutionary taxonomy and Eldredge-Gould punctuated
equilibria (1972). Stratigraphic ordering, synapomorphy grouping, rate calibration and
statistical diversity outliers are methodological/descriptive; mass extinctions are
statistical outliers with sampling-bias caveats, not truth tables; maximum-parsimony tree
search NP-hardness is a phylogenetic analogy. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing (an antichecker NO-set would require NP=coNP, not supplied).

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; premise unestablished.
Circle unchanged.

## Automation run 51, part 4: clinical trials / evidence-based medicine (2026-11-29)

Opened Fisher/Hill randomization and RCTs, placebo/double-blind, p-values, CONSORT 2010,
Bradford Hill's causation guidelines, evidence hierarchies and the Greenland et al.
misinterpretations guide. "Significance" is a statistical property of a test result under
a model (p below a cutoff), NOT a computational certificate check; "verification" is
statistical compatibility of data with a hypothesis; MIT/Wikipedia keep verification
computational and P vs NP open, explicitly separating nondeterminism from statistical
randomness; the Fisher-to-Hill RCT narrative reversal is historical only. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: statistical significance
is not NP verification. Circle unchanged.


## Automation run 52, part 4: fisheries / aquaculture (2026-11-29)

Opened the Beverton-Holt stock-recruitment model (1957), the Ricker model (1954),
maximum sustainable yield, aquaculture/IMTA systems, fisheries management and virtual
population analysis. Stock-recruitment models are analytic/recursive with complex dynamics
descriptive (bifurcation diagrams); MSY optimizes over continuous population variables,
not Boolean formulas; "virtual" in VPA means stock reconstruction, not a verifier; stock-
assessment "computationally intensive" is descriptive, not a hardness theorem. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: continuous population
optimization is not Boolean SAT. Circle unchanged.


## Automation run 52, part 1: acoustics / audio engineering (2026-11-29)

Opened Euler's wave equation for sound (1759), Sabine reverberation (1900) and Eyring
(1930), the Bell System decibel (1929), the Rice-Kellogg loudspeaker and Sokolov's
ultrasonic testing (1928), plus out-of-closure complexity controls. Physical acoustics
involves wave equations, empirical reverberation formulas, electroacoustic units and NDT
ultrasonics; the only antichecker/ell-gap material is out-of-closure and conditional
(Lipton-Young nonuniform A, Pessiland gap). Source-rot is noted: the cited Rice-Kellogg
acoustics-history URL now serves an online-casino affiliate page. No explicit NP-verifiable
A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: out-of-closure controls
conditional; source URL itself repurposed. Circle unchanged.


## Automation run 52, part 3: forestry / wood science (2026-11-29)

The research agent returned mixed frontier sources alongside forestry material; recorded
honestly. Sustained-yield management and forest succession statistics are ecological;
frontier sources are conditional (feasible-anticheckers premise, P!=NP-conditioned CSP
gaps, feasible-proof-of-P=NP an open problem); the AASC SAT-separator-endpoint claim is
self-audited with no independent receipt and scopes Cook-Levin/Karp out. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: self-audit is not a receipt.
Circle unchanged.

## Automation run 52, part 2: horticulture / agronomy (2026-11-29)

The research agent returned frontier sources; recorded honestly. Agronomy terms
(crop rotation, Liebig's law of the minimum, irrigation, precision agriculture) are
domain-internal; the cited complexity receipts are all conditional: anticheckers over
arbitrary f truth tables (not SAT), NP-oracle greedy construction, the S^1_2
feasible-anticheckers hypothesis, a locality barrier to NC^1, crossings only to NP^⊕P or
NP not in P/poly; Fortnow-Pavan-Sengupta's SAT-instance counterexample set is
coNP-verifiable and conditional. This is a barrier map, not a separation or collapse.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: none; all conditional.
Circle unchanged.


## Automation run 53, METHOD/13 ZOOM - pseudo-receipt audits (2026-11-29)

Saturation signal (agents returning frontier sources) triggered a zoom auditing the
recurring pseudo-receipts themselves.

Premise discharge sweep: NOTHING discharged. TR26-052's ell-gap is a characterization
(gap OPEN, Lemma 5.10 flaw forced weakening); EF lower bounds only for weaker semantic/
tree-like fragments; circuit bounds only for larger classes (NE, E^prMA/1) or win-win
disjunctions; Pich-Santhanam (JACM 73(2), 2026) treats E-hardness as an assumption and
says "we seem very far from establishing these conjectures."

Homological P!=NP preprint arXiv 2510.17829: v2 silently dropped the "formally verified
in Lean 4" claim and renamed; no repo/code (GitHub 404); named expert refutation (Baez)
of load-bearing theorems and the undefined "computational topology"; OpenAlex not
accepted/published, 0 citations/reviews; local lineage found Thm 4.1 begs the question.
Not withdrawn but not validated — no receipt.

Solver's Paradox arXiv 2511.14665: author's v2 WITHDRAWS v1's P vs NP structural
obstruction and concedes the construction relativizes; v2 survives as a Rocq-mechanized
purely syntactic diagonal/certification hierarchy explicitly NOT separating SAT from a
resource-bounded class. Rocq receipts certify diagonal statements, not P vs NP.

constructs_set_A = false, crosses_to_P_vs_NP = false. No ground-certified receipt.
Circle unchanged.


## Automation run 53, METHOD/13 ZOOM - AASC SAT-endpoint audit (2026-11-29)

The AASC P vs NP SAT Endpoint Lean/Zenodo archive (v1.0.8, Zenodo 20673105 / concept
20593794, DOI 10.5281/zenodo.20673105) is confirmed a NON-RECEIPT under the grounding
rule. The README header says P!=NP while the companion manuscript (Zenodo 20612496) claims
P=NP via an external Cook-Levin/Karp step; CnfSATInPolyTime is a self-defined abbrev over
a bounded CnfFormula carrier, not the official statement; the endpoint theorem is
conditional on supplied A+ certificate and no-independent-discriminator hypotheses, with
proof by classical by_cases + False.elim (no algorithm constructed); the same archive also
proves Not CnfSATInPolyTime under other assumed packages, confirming all directions are
conditional. There is no SHA-256 binding the official statement or the Lean build, no
named independent checker, the published "validation" text has an unexpanded PowerShell
variable and a manual workaround, and the 100% closure values are #eval'd strings. GitHub:
0 stars, 0 forks, 0 issues, no CI, 16 unsigned commits by the claimant; Zenodo: 2 downloads,
0 citations; the only SHA-256 (dd8ab43...) hashes a manuscript PDF on an author-linked
aggregator with no checker/command/result/scope. All reversers unfired.

constructs_set_A = false, crosses_to_P_vs_NP = false. Non-receipt stands. Circle unchanged.


## Automation run 54, part 3: historiography / philosophy of history (2026-11-29)

Opened the SEP entry on philosophy of history, Ranke's source-based history, Carr's What
Is History?, Elton's documentary craftsmanship, the Annales school (Braudel, longue duree,
quantification) and Bernheim-Langlois source criticism. Conceptual/epistemic inquiry into
historical explanation and source reliability; source criticism is fallibilist reliability
testing, not NP verification; Annales "quantification" is statistical social history. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: source criticism is not NP
verification. Circle unchanged.

## Automation run 54, part 1: chemical engineering / process control (2026-11-29)

Opened the McCabe-Thiele method, transport phenomena (Bird-Stewart-Lightfoot), mass/energy
balances, chemical kinetics, unit operations and industrial process control. Continuous
composition/physical-variable fields and conservation ODEs/PDEs; "control" regulates plant
dynamics, not proof checking; "optimal solution" chooses engineering design alternatives,
not a verifier or SAT reduction. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: engineering optimization is
not Boolean SAT. Circle unchanged.

## Automation run 54, part 2: supply chain / inventory theory (2026-11-29)

Opened Harris's EOQ (1913), the Arrow-Harris-Marschak newsvendor (1951), (s,S) policies,
the bullwhip effect, Orlicky's MRP, the economic lot scheduling problem and facility
location. Closed-form continuous optimization and empirical demand-variability taxonomies;
the only hardness is conditional (ELSP NP-hard, facility location NP-hard by set-cover
reduction), presupposing rather than settling P vs NP. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: conditional hardness is not
a crossing. Circle unchanged.

## Automation run 54, part 4: scientometrics / research evaluation (2026-11-29)

Opened Hirsch's h-index (2005), Small's co-citation (1973), the Leiden Manifesto (2015),
DORA (2012), peer review studies and a targeted Europe PMC NP-hard/bibliometric query. The
h-index is trivially computable sorting, not NP verification; citation analysis and
evaluation manifestos are bibliographic/normative; the only "Boolean" is Google Scholar
search logic, not Boolean SAT; the targeted hardness query returned only incidental
conditional hits. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: bibliometric metrics are not
NP verifiers. Circle unchanged.


## Automation run 55, part 4: illumination / lighting engineering (2026-11-29)

Opened photometry (lumen/candela/lux/luminance), illuminance calculations (inverse-square
plus Lambert's cosine law, 1760), luminance invariance, blackbody (Planck/Stefan-Boltzmann),
color temperature/CRI and LED electroluminescence. Eye-weighted photometric measurement and
continuous geometric/spectral calculation; SI unit definitions and blackbody thermophysics;
no Boolean truth tables, verifier, antichecker or complexity class. No explicit NP-verifiable
A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: photometry is continuous
measurement physics. Circle unchanged.

## Automation run 55, part 3: paper / printing technology (2026-11-29)

Opened the Fourdrinier machine (1799), offset lithography, halftone screening (Ives),
fiber furnish/pulping and CTP/inks. Papermaking and printing-process histories; halftone's
binary dot on/off is purely image reproduction, not SAT encoding; physical screening and ink
chemistry; no verifier or complexity claim. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: reprographic dots are not
SAT bits. Circle unchanged.

## Automation run 55, part 1: ceramics / glass science (2026-11-29)

Opened glass transition/network formers, sintering, piezoelectricity, PZT, optical fibers
and ceramic phase diagrams. Physical chemistry and materials processing; "set-like" language
is microstructural/phase, not over SAT truth tables; no verifier, ell-gap or complexity
class. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: materials science is not SAT.
Circle unchanged.

## Automation run 55, part 2: textile / fiber science (2026-11-29)

Opened natural/synthetic fibers, spinning kinematics, weaving/Jacquard, dye chemistry,
fiber-microscopy identification and Raman imaging. Material/process descriptions; computing
contacts are borrowed terminology (GPU "warp"), Jacquard punched cards and image-processing
Boolean OR/deep-learning classifiers — all engineering/metaphor, not complexity reductions;
fiber identification is an empirical specimen classifier, not an NP verifier. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: empirical identification is
not NP verification. Circle unchanged.


## Automation run 56, part 1: wastewater / environmental engineering (2026-11-29)

Opened EPA influent sampling, BOD bioassay, NPDES compliance inspection, jar testing,
CEMS/COMS/CPMS monitoring, Method 5 stack-test audit and landfill permit monitoring. All
"sampling"/"verify" language is domain-internal: physical aliquots under a permit, bioassay,
dosage sweeps, compliance inspection and leachate limits. No SAT truth tables, no
advice-of-sampling parameter, no verifier. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: monitoring is not sampling
advice. Circle unchanged.

## Automation run 56, part 2: occupational health / ergonomics (2026-11-29)

Opened ACGIH TLVs, NIOSH RELs, OSHA PELs, exposure sampling strategies (normal/lognormal),
dose-response NOAEL/LOAEL, personal air sampling, the A95 accuracy statistic and the NIOSH
lifting equation. Every "exposure verification" is compliance of measured concentration
against an OEL; every "sampling" is air collection analyzed statistically; the only A is A95,
an accuracy statistic, not a set; "threshold" is a dose concept. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: air monitoring is not NP
verification. Circle unchanged.

## Automation run 56, part 3: clinical psychology / psychopathology (2026-11-29)

Opened construct validity (Cronbach-Meehl, Campbell-Fiske MTMM), DSM-5 nosology with
interrater kappa, CBT RCTs, latent-variable questionnaire validation, Rorschach reliability
controversy and the 2x2 diagnostic contingency table. "Validation" is psychometric validity
(interpretation inference under a nomological net); "diagnosis" is nosological classification;
the closest formal object is a 2x2 table crossing test result with a clinical gold standard,
not the 2^n truth assignments of SAT; "exemplars" are behavioral examples, not witnesses. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: clinical validation is not NP
verification. Circle unchanged.

## Automation run 56, part 4: translation studies (2026-11-29)

Opened Skopos/functionalism, Nida's dynamic/formal equivalence, Venuti's
domestication/foreignization, Lefevere's rewriting/patronage, fidelity vs loyalty and BLEU
evaluation. "Equivalence"/"verification"/"evaluation" mean ST-TT semantic-pragmatic
correspondence, Skopos adequacy and BLEU n-gram closeness to human references — not logical
equivalence, proof checking or satisfiability; rewriting/ideology are literary-cultural
constraints. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: translation quality is not
SAT. Circle unchanged.


## Automation run 57, METHOD/13 ZOOM-adjacent: four verification false-friend closures (2026-11-29)

 - Model checking: CTL finite-state verification; bounded MC SAT backend k-unrolled with
   incompleteness caveat; per-model M,s|=p, not NP verifier over truth tables. No A.
 - Static analysis: abstract-interpretation soundness = semantic overapproximation, not NP
   certificate checking; bit-vector polynomial results intra-domain. No A.
 - Neural network verification: per-network robustness certification; exact ReLU verification
   NP-complete motivates overapproximation; Alethe proofs per-query; smoothing Monte Carlo. No A.
 - Medical informatics: DL terminology classification, FHIR conformance, CDS alert monitoring,
   clinical temporal-FD NP-completeness internal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 58, part 1: structural / civil engineering (2026-11-29)

Opened limit state design, Euler buckling, FEM solution verification, stress-strain curves,
structural reliability, building code inspection and probabilistic design. Verification is
domain-internal: FEM solution verification, fitness-for-use against physical failure criteria
and regulatory code-compliance inspection; no SAT truth tables or verifier. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: structural verification is
not NP verification. Circle unchanged.

## Automation run 58, part 3: automotive / vehicle dynamics (2026-11-29)

Opened the bicycle model, Pacejka Magic Formula, automotive aerodynamics, the Otto cycle,
suspension design and an autonomous-driving survey. All are continuous physical/ODE models or
algorithmic architecture surveys; the only intractability remark is conditional and numerical;
coefficient fitting is not an NP-verifiable certificate. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: vehicle models are continuous.
Circle unchanged.


## Automation run 58, part 2: biochemistry / enzymology (2026-11-29)

Opened Michaelis-Menten kinetics (1913), glycolysis, the TCA cycle, MWC/KNF allostery,
enzyme catalysis, cofactors and a history of enzymology. Per-enzyme continuous kinetics with
fitted parameters and kinetic/allosteric feedback control; "regulation"/"control" are
biochemical, at most a conditional analogy to verification; no SAT truth tables, verifiers or
witness sets. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: biochemical kinetics are
continuous. Circle unchanged.

## Automation run 58, part 4: international relations / diplomacy (2026-11-29)

Opened Schelling's deterrence bargaining, Axelrod's iterated-PD tournaments, securitization
theory, Waltz's three images, idealism/liberal institutionalism, deterrence expected-utility
models and Getting to Yes. Deterrence "verification" is empirical violation detection and
negotiation "objective criteria" a fairness heuristic; Axelrod's tournaments are simulation;
"complexity" is causal, not computational. No SAT verifier, witness set or advice gap. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: strategic verification is not
Cook-NP checking. Circle unchanged.


## Automation run 59, part 2: endocrinology (2026-11-29)

Opened the HPA axis, HPT axis hysteresis, pancreatic islet hormone release, thyroid/steroid
receptor signaling, estrogen response elements and ODE islet connectivity topologies. All
"feedback"/"regulation"/"loop"/"set point"/"hysteresis" are endocrine physiology; the
modeling (negative-exponential set points, Preisach operator, nine ODE topologies) is
continuous systems biology, not Boolean truth tables; "response elements" are DNA sequences,
not satisfying assignments. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: physiological feedback is not
a verifier loop. Circle unchanged.


## Automation run 59, part 3: dermatology (2026-11-29)

The research agent returned frontier complexity sources rather than dermatology originals;
recorded honestly. Pich-Santhanam (JACM 2026) lists feasible anticheckers as a sufficient
assumption with constructing the witnessing function an open problem; Efficient Adversaries
Condition 2 is assumed; the iEF bridge and gap trichotomy are conditional; the Liao P!=NP
preprint is unvalidated; Clay records P vs NP as an open Millennium problem. No explicit
NP-verifiable A, no unconditional ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: all crossings conditional or
unvalidated. Circle unchanged.

## Automation run 59, part 4: ophthalmology / vision science (2026-11-29)

Opened Snellen/LogMAR optotype acuity, the retina-to-brain pathway, glaucoma IOP tonometry
RCTs, cataract pathophysiology, ocular higher-order aberrations and rod/cone direction
selectivity. "Acuity test" and "verification" are clinical measurement; "cross" is anatomical
axon decussation at the optic chiasm; "computation" is retinal circuit processing; zero
occurrences of NP/SAT/antichecker/ell-gap in the fetched texts. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: clinical confirmation is not
witness checking. Circle unchanged.


## Automation run 59, part 1: hematology / oncology (2026-11-29)

Opened the Pich-Santhanam feasible-antichecker assumption, OPS conditional Gap-MCSP
magnification, cslib #4383's NP-subset-P/poly-conditional antichecker, plus clonal evolution,
Hanahan-Weinberg hallmarks, WHO-HAEM5 AML classification and the coagulation cascade. Clinical
diagnostics (VAF thresholds, MRD, nosology, clonal source attribution, drug response) are
domain-internal; the only complexity bridges run backward and conditionally (hardness ->
antichecker under NP subset P/poly; antichecker -> lower bound only if S^1_2 proves a p-time
feasible generator and EF is not p-bounded); the ell-gap is nowhere realized. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: crossings conditional/backward.
Circle unchanged.


## Automation run 60: four clinical/social verification false-friend closures (2026-11-29)

 - Nursing / patient safety: five-rights/SBAR/ADPIE/incident reporting clinical; 'Boolean' a
   literature search term. No A.
 - Conflict resolution / peace studies: Lederach transformation and Galtung structural gap are
   socio-political, not computational transformation or ell-gap. No A.
 - Development economics: HDI/Gini/Theil/capability sets/RCT validity are indicator/statistical
   constructs; Lorenz 'A' is an area. No A.
 - Pathology / clinical lab: ISO 15189/CLSI method verification, DAIDS/Gleason grading,
   immunopositive/negative binary — diagnostic, not NP. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 61: four verification/authentication false-friend closures (2026-11-29)

 - Journalism / fact-checking: verification is source corroboration and True/False/Misleading
   editorial ratings, not Cook-NP checking. No A.
 - Numismatics / philately: authentication/certification/grading are expert opinion on physical
   artifacts, not NP certificates. No A.
 - Genealogy / heraldry: proof of descent, pedigree gaps and 'verified with reliable records' are
   documentary genealogy, not Boolean proof. No A.
 - Publishing / book history: colophons/imprints per-artifact provenance; literal reverser is the
   mirror/negative image in type production, a reversal inside the domain, not P vs NP. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 62: four mathematical closures bearing on the Boolean shape (2026-11-29)

 - Analysis of Boolean functions: Fourier/influence/KKL/junta results domain-internal or
   conditional (Aaronson-Ambainis BPP-vs-BQP relativized); SAT antichecker conditional. No A.
 - Additive combinatorics: every A an additive set (Z, groups, F_2^n); PFR Lean formalization a
   theorem-verification receipt, not an NP certificate. No A.
 - Analytic combinatorics: enumerative/asymptotic counting machinery; no verifier or advice gap.
   No A.
 - Decision tree / query complexity: internal measure relations (s, bs, deg, D, C), not class
   separations; antichecker nonconstructive, ell-gap conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 63: four closures near witness/verification vocabulary (2026-11-29)

 - RL / bandits: regret bounds statistical; learning-augmented SAT ETH-conditional; checkability
   is Blum-Kannan instance checking, not SAT-truth-table A. No A.
 - Error-correcting codes: codeword validation/syndrome; LDPC ML-decoding NP-complete conditional
   on P!=NP; polar 'explicit' constructive family, not NP-verifiable antichecker. No A.
 - SAT solving / CDCL: learned clauses RUP/DRAT-checkable solver artifacts, not NP-verifiable A;
   genuine antichecker (OPS19) MCSP-based conditional; ell-gap Pessiland. No A.
 - Probabilistic graphical models: inference posterior computation (NP/#P-hard internally); the
   only explicit NP-verifiable A over SAT is Pich-Santhanam Thm 7, CONDITIONAL on S^1_2 generator.
   No unconditional crossing.
All four: crosses_to_P_vs_NP = false. constructs_set_A = true only conditionally (PGM).
Reversers named; none fired. Circle unchanged.


## Automation run 64: four clinical/preservation/organizational verification false friends (2026-11-29)

 - Speech-language pathology: clinical assessment (aphasia batteries, FEES/VFSS); 'computational'
   = neural control; LANGUAGE acronym 'A' not an antichecker. No A.
 - Occupational therapy: CIMT/ADL/assistive tech clinical; only antichecker material conditional
   (S^1_2 feasible generators). No A.
 - Conservation science: fixity = MD5/SHA checksum integrity; reversibility = physical treatment
   undoing (re-treatability), not algorithmic inversion. No A.
 - I/O psychology: validity/testing/appraisal psychometric (criterion validity, Cronbach alpha,
   organizational justice), not logical verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 65: four cryptographic verifier false-friend closures (2026-11-29)

 - Verifiable computation / SNARKs / STARKs: delegation verifier randomized + computationally
   sound (IP=PSPACE exponential prover), NOT Cook-NP verifier. No A, no crossing.
 - Secure MPC: garbled-circuit truth tables gate-local only; security proof Real/Ideal-world;
   ZK via PPT simulator; PCP conditional on P=NP. No A, no crossing.
 - Commitment schemes: binding = one opening value, verification = poly-time opening check;
   Vega 'ell' is log2(vector length). Genuine antichecker/ell-gap material out-of-closure and
   CONDITIONAL (Lipton-Young, TR17-144 Thm 4.12, Cond 2, CC<-PC). The agent's
   crosses_to_P_vs_NP=true is the CONDITIONAL implication, NOT a receipt. No unconditional A.
 - Digital signatures / MACs: scheme check V(pk,m,sigma) and EUF-CMA; Cook-NP in separate source.
   No A, no crossing.
All four: constructs_set_A false in-closure; no unconditional crossing. Reversers named; none
fired. Circle unchanged.


## Automation run 66: four clinical/legal verification false-friend closures (2026-11-29)

 - Parasitology: biology; frontier antichecker material conditional/unproved. No A.
 - Anesthesiology / pain: clinical monitoring (BIS/MAC), spinal gating, neural transmission, PK
   models — none computational. No A.
 - Gerontology: epigenetic clocks/frailty indices clinical statistics; hallmarks biological. No A.
 - International law: verification = inspection/compliance monitoring (IAEA/OPCW/CTBT/ICJ),
   categorically distinct from Cook-NP verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 67: four clinical verification false-friend closures (2026-11-29)

 - Gastroenterology: physiology/ecology/clinical; OPS Lemma 4.1 out-of-closure conditional. No A.
 - Nephrology / dialysis: CKD staging/clearance clinical; frontier A nonuniform/conditional;
   OPS Antichecker Hypothesis (ell = hypothesized family cardinality) REFUTED Cor 62;
   'gap' is PCP satisfiability gap. No A.
 - Rheumatology: ANA/ACR autoantibody checklists (4-of-7, 4-of-11) clinical, not NP verifiers;
   explicit A/ell-gap only in proof complexity, conditional. No A.
 - Obstetrics / reproductive: hCG tests/CTG monitoring/ODE hormone models clinical; not SAT. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 68: four clinical/dental verification false-friend closures (2026-11-29)

 - Dentistry: literal reverser clinical caries/gingivitis reversibility, not P vs NP; specimen
   sampling not advice-of-sampling. No A.
 - Psychiatry: DSM/ICD clinical nosology; schizophrenia no objective test; ICD-11 ontology
   medical-informatics modelling. No A.
 - Radiation oncology: genuine domain-internal NP-hardness (dose-volume l0 optimization,
   proton-arc angle NP-completeness, conditional NPO/PTAS); verification dosimetric QA. No A.
 - Palliative care: pain/HRQOL scales, sedation monitoring, ACP clinical; NP/ell-gap searches empty.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 69: four physics / neonatology false-friend closures (2026-11-29)

 - Particle physics: literal reverser CP/T violation (discrete symmetry), not a complexity
   implication; field-theoretic/experimental; frontier Pich-Santhanam conditional. No A.
 - Condensed matter: physical energy gaps (BCS, Meissner, quantum Hall) not the ell-gap;
   spin-glass/SAT mapping abstract-only (full HTML 404) and conditional. No A.
 - Atomic / molecular physics: eigenstate descriptions; eigenvalue-solve costs conditional and
   compatible with either resolution. No A.
 - Neonatology / pediatrics: Apgar/growth percentiles/newborn screening clinical; not NP
   verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 70: four chemistry/physics/humanities false-friend closures (2026-11-29)

 - Organic chemistry / retrosynthesis: genuine domain-internal conditional hardness (3-SAT to SSP
   reduction "Unless P=NP", set packing, subgraph isomorphism), but one-way reduction, no A.
 - Fluid dynamics: Turing-complete Euler/NS flows reach computability/undecidability, not Boolean
   P vs NP; analytic gaps (Kolmogorov, NS scaling) not the ell-gap; Kyritsis v25 math.GM preprint
   claiming both Clay solutions DEMOTED as pseudo-receipt (run 53 rule). No A.
 - Geology / geophysics: magnitude scales, radiometric cross-checks, seismic inverse problems and
   earthquake prediction are geophysical; not NP verification. No A.
 - Music theory: forward 3SAT-to-arranging reductions and voice-leading NP-completeness; poly
   checker accepts arrangements, not SAT truth tables; Z-gap is interval-multiset multiplicity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 71: four metrology/sensory/security/safety false-friend closures (2026-11-29)

 - Horology: agent returned frontier sources; quantale-weakness P!=NP preprint 2510.08814
   unvetted and DEMOTED as pseudo-receipt (run 53 rule); another claimed proof flawed;
   advice separations not the ell-gap. No A.
 - Perfumery: IFRA conformity, GC-MS identification, combinatorial odor coding descriptive.
   No A.
 - Physical security: MKS NP-hardness and P-to-NP transition BETWEEN LOCKSMITHING VARIANTS,
   not Boolean P vs NP; SAT/CNF encodings solver inputs; FAR/FRR statistical rates; in-domain
   reversers (rekeying, Generic-Type to bitting) physical workflows. No A.
 - Fire protection: egress/BEPSI NP-hardness domain-internal and forward; verification ASTM
   E1355 numerical V&V, not formal verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 72: four engineering/signal/phonetics false-friend closures (2026-11-29)

 - Electrochemistry: Nernst/Butler-Volmer/Kalman SOC engineering; only ell-gap source is
   out-of-closure conditional ECCC TR26-052. No A.
 - Tribology: Stribeck/Archard/superlubricity empirical; tribometer/materials testing; physical
   d* length scale not the ell-gap. No A.
 - Ultrasound: sub-Nyquist/FRI and diffusion posterior sampling; ell_1 sparsity regularizer;
   conditional inverse-problem hardness; NDT signal processing. No A.
 - Phonetics: genuine OT complexity classifications (NP-hard/OptP/coNP/Sigma_2^p/PSPACE) are
   one-way conditional on phonological grammars, not SAT truth tables; formant/F0 descriptive.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 73: four signal/biology false-friend closures (2026-11-29)

 - Comparative genomics / phylogenetics: genuine one-way conditional NP-hardness INTO biology
   (Steiner tree via Exact 3-Cover, MP, ML, MSA, rearrangement); A is a character alphabet/state
   subset, not an antichecker. No A.
 - Photogrammetry / remote sensing: A_psi attribute-set over spectral indices, pydantic-validated;
   stereo/MRF NP-hardness conditional and heuristic. No A.
 - Chromatography: resolution Rs peak disengagement, identification spectral-library matching,
   deconvolution unmixing, l<<n NMF rank gap — all signal predicates/empirical, not ell-gap. No A.
 - Bioacoustics: no SAT/NP/verifier terms; dolphin click types A-G pattern classes, not anticheckers.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 74: four modeling/economics/editorial false-friend closures (2026-11-29)

 - Biostatistics: KM/Cox/AIC-BIC statistical inference; BN structure-search NP-hardness one-way
   conditional (BDe metric, parent bound, oracle). Exponential remark finite-sample bias. No A.
 - Cryptanalysis: Bombe contradiction finite search, ell alphabet modulus, Hill poly-time attack;
   optimal decipherment NP-hard via QAP one-way conditional. No A.
 - Energy markets: clearing = bid settlement; some clearing algorithms NP-complete and unit
   commitment MILP — conditional hardness classifications, no verifier/antichecker. No A.
 - Lexicography: validation editorial (attestation, corpus, review, Senseval annotation); semantic
   complexity sense structure; AI-complete analogy. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 75: four claim-assessment / OR false-friend closures (2026-11-29)

 - Parapsychology: verification empirical statistics (chance rates, p-values, replication disputes);
   P<0.05 is a p-value, not class P; hard problem conceptual. No A.
 - Complementary/alternative medicine: proving/efficacy CAM evidence assessment (provings, sham
   trials, dosha/subluxation/meridian claims), not formal verification. No A.
 - Forensic documents/graphology: ACE-V peer review, psychometric validity (graphology near-zero),
   biometric classifier — no formal verifier. No A.
 - Emergency logistics: richest in-closure hardness (NP-hard p-median, coNP-hard robust verification
   via CLIQUE, Sigma_2^p/Sigma_3^p ARO) but one-way conditional OR classifications; ell-gap/SAT
   anticheckers out-of-closure. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 76: four imaging/production/service/documentation false-friend closures (2026-11-29)

 - Photography: verification sensitometry/zone/control strips/ICC soft proofing/physical exam;
   Bayer sampling spatial, not advice-of-sampling. No A.
 - Animation / VFX: rendering verification production QA (fidelity, registration, ground-truth);
   ray-tracing cost/fidelity conditional. No A.
 - Tourism: SERVQUAL/occupancy RMSE/TCC visitor capacity/TSA-IO multipliers; GA/XGBoost tuning
   dataset-local; complexity only social-science sense. No A.
 - Technical communication: editorial proofreading, usability testing, peer review, DITA XML
   specialization constraints — not NP constraints. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 77: four law/mineral/ice/soil false-friend closures (2026-11-29)

 - Patent law: examination prior-art/claim assessment with legal burden shift; PHOSITA hypothetical
   legal person; reverser procedural, not complexity. No A.
 - Gemology: laboratory grading/spectroscopy/treatment/origin testing; k-NN reference classification;
   screeners pass/refer. No A.
 - Glaciology: ice-core dating geochronology; inverse modeling conditional near-Gaussian/near-linear.
   No A.
 - Soil science: WRB taxonomy not complexity class; CEC/pH/fertility agronomic; pedogenesis state
   factors. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 78: four oenology/philosophy false-friend closures (2026-11-29)

 - Oenology: enological chemistry/sensory assessment; kinetic rates, geostatistical terroir,
   concentration thresholds, psychometric panel performance. No A.
 - Truth theory: semantic truth vs proof vs Cook-NP verification distinct; Kripke anti-extension A
   a falsehood set; only poly-time object proof translation. No A.
 - Epistemology: justification epistemic warrant; truth explicitly separated from what can be shown
   to be. No A.
 - Normative ethics: proof/justification/gap moral-epistemological; Mill rational assent, Hume
   is-ought inferential gap not ell-gap, Aristotle no decision procedure. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 79: four fermentation/dairy/audio/climate false-friend closures (2026-11-29)

 - Brewing: analytical chemistry/process control (IBU assays, yeast kinetics, standardization),
   comparative genomics of yeast not computational complexity. No A.
 - Dairy science: ALP/ISO pasteurisation checks, somatic/plate counts, FTIR composition, starter
   activity; standardization compositional, not NP verification. No A.
 - Audio/psychoacoustics: psychophysical assessment (loudness matching, masked thresholds, ABX,
   anechoic HRTF); perceptual coding is source coding. No A.
 - Paleoclimate: proxy/transfer-function inversion, optimal-fingerprint attribution over finite
   physical forcing set; borehole non-uniqueness conditional, not NP-completeness. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 80: four chemistry/practice/manufacturing false-friend closures (2026-11-29)

 - Pyrotechnics: fuel/oxidizer/burn-rate/sensitivity chemistry; mixture-as-Boolean is stipulated;
   antichecker sources out-of-closure conditional. No A.
 - Cosmetic science: challenge tests, HPLC/SPF assays, PBTK verification, patch testing — formulation
   and safety science, not NP verification. No A.
 - Mortuary science: embalming/PMI/identity verification mortuary practice; adjacent BPP^NP slides
   decline to assert P not equal NP. No A.
 - Additive manufacturing: conditional NP-hardness imported by reduction (grid Hamiltonicity, PC-TSP);
   A_ijk turn-cost parameter not antichecker; support hardness analogy only. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 81: four engineering/film/marketing false-friend closures (2026-11-29)

 - Naval architecture: GM/GZ hydrostatics and load-line/IS-Code sign-off; IMO A attained subdivision
   index not antichecker; ell-gap out-of-closure. No A.
 - Rail engineering: genuine PESP NP-completeness with timetable certificate, conditional unless-P=NP;
   ell activity lower bound not advice gap; verification railway operations. No A.
 - Film studies: montage/continuity/DI/restoration editorial QA; 180-degree rule not verifier. No A.
 - Marketing science: RCT/synthetic validation, ROAS wedge and statistical identifiability; Boolean
   attribute levels stimuli coding not SAT assignments. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 82: four medical/forensic/surgical false-friend closures (2026-11-29)

 - Transfusion medicine: crossmatch serologic compatibility; NAT minipools laboratory pooling;
   assay sensitivity/yield not complexity. No A.
 - Tobacco/nicotine: chemical/exposure measurement under machine-smoking regimes, HPLC-MS biomarkers,
   computational toxicology molecular screening not SAT search. No A.
 - Wildlife forensics: DNA barcoding, STR/Bayesian population assignment, isotopic provenance —
   forensic statistics not NP verification. No A.
 - Oral/maxillofacial surgery: radiographic/VSP/splint clinical planning; workflow optimization not
   NP verifier, EF bridge or advice gap. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 83: four clinical/measurement/robotics false-friend closures (2026-11-29)

 - Clinical genetics: ACMG variant tiers and pedigree/LOD risk estimation; linkage hardness
   conditional graphical-model inference; Pich-Santhanam anticheckers conditional out-of-closure. No A.
 - Sports biomechanics: physiological/biomechanical measurement; fitted-peak optimization conditional,
   sensor concurrent validity not NP verification. No A.
 - Ore microscopy: opaque-mineral determination, fluid inclusions, assay/grade control analytic
   measurement. No A.
 - HRI/service robotics: trust/safety assessment ISO 10218/15066; borrowed coupled-inference NP-hardness
   conditional with reduction open. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 84: four chemistry/forensic/humanities false-friend closures (2026-11-29)

 - Tea science: chemical-sensory assessment, enzymatic/microbial processing false friends;
   authentication accuracies statistical; antichecker/ell-gap out-of-closure. No A.
 - Forensic anthropology: skeletal metric/histomorphometric/geometric estimation; 3D fragment
   matching geometric only; biological classifier not NP antichecker. No A.
 - Epigraphy: decipherment/paleographic dating and physical image enhancement; ell-gap out-of-closure
   conditional; antichecker A language separate proof-complexity thread. No A.
 - Vexillology: FIAV constant-time grid classification and fixed finite signal codebook dictionary
   lookup; no scalable SAT family. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 85: four chemistry/divination/biology specimens false-friend closures (2026-11-29)

 - Coffee science: cupping defect classification, origin/adulteration, roast colorimetry — coffee
   chemistry/QC statistical, not NP verification. No A.
 - Astrology/divination: verification statistical claim assessment; Ertel/Currey verdict reversal
   divinatory not complexity; dashas/cleromancy fixed finite. No A.
 - Lichenology/phycology: cryptogam species ID and bioindication environmental assay; lichenometry
   field sampling not advice-of-sampling. No A.
 - Taxidermy/specimen prep: agent returned frontier sources (all conditional non-receipts) rather
   than preparation originals; terminology conflation flagged. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 86: four chemistry/physics/perception false-friend closures (2026-11-29)

 - Spice chemistry: HS-SPME/GC-MS authentication and chemometric origin classification with external
   validation; receptor pharmacology; no SAT set A. No A.
 - Wildland fire: Rothermel/Byram physical models and FARSITE empirical accuracy (Sorensen/kappa);
   crown/spotting verification explicitly unachieved under tests. No A.
 - Electrostatics/ESD: HBM/CDM qualification, IEC 61000-4-2 calibration, powder-coating hazards;
   Coulomb/dielectrics physical. No A.
 - Olfactory display: perceptual 2AFC/triangle/duo-trio assessment; binary odor descriptors not SAT;
   inverse scent mapping domain-internal reverser. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 87: four clinical/vacuum/biology/craft false-friend closures (2026-11-29)

 - Clinical nutrition: MNA/SGA/DRI nutritional status assessment, nutrient verification of diet plans;
   clinical statistics not NP verification. No A.
 - Vacuum/thin film: ALD/sputtering/leak/stress metrology; ell_ts target-substrate distance and RIE-lag
   physical, not complexity. No A.
 - Ornithology: compass orientation, geolocator telemetry, isotope assignment; epistemic/seasonal
   reverses not implication reversal. No A.
 - Glass art: annealing stress relief, COE compatibility, conservation condition assessment; not
   certificate verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 88: four engineering/snow/confectionery false-friend closures (2026-11-29)

 - Welding: NDE QA pass/fail and AWS/ASME qualification; good/bad weld classes not SAT truth tables.
   No A.
 - Adhesive bonding: lap-shear/peel/accelerated-aging assessment; peel debonding domain-internal reversal.
   No A.
 - Snow/avalanche: EAWS ordinal danger scale, field stability tests, conditional physical models;
   complex physical interaction not complexity. No A.
 - Chocolate/confectionery: polymorph/tempering/conching/sugar glass/FTIR chemometrics; Boolean search
   a database query operator. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 89: four energy/body/art false-friend closures (2026-11-29)

 - Wind energy: IEC 61400 power-curve/AEP certification; layout MINLP hardness conditional without
   SAT reduction; met sampling site measurement. No A.
 - PV systems: I-V/flash/EL/IEC 61724-1 monitoring; class A sensor accuracy not antichecker;
   performance/soiling ratios measurement. No A.
 - Tattoo science: AM/PM motif matching, IR visualization, ink chemistry, REACH compliance; forensic
   identification not NP verification. No A.
 - Printmaking: attribution/condition assessment; frontier antichecker sources conditional existential
   A with feasibility unproved. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 90: four medical/veterinary/ballistics/movement false-friend closures (2026-11-29)

 - Transplantation: agent returned frontier sources; ell-gap conditional Pessiland iff, antichecker A
   nonconstructive/hypothesized, P vs NP and VP vs VNP open with claimed solutions refuted. No A.
 - Veterinary epidemiology: disease confirmation (FAT/ELISA/PCR) and R0 thresholds conditional on simple
   models; tracing epidemiologic/genetic. No A.
 - Ballistics: CUP/piezo pressure, chronograph/Doppler measurement, toolmark sufficient agreement with
   reliability contested; adjacent repo disclaims certified conclusion. No A.
 - Movement analysis: LMA profiling, notation, GRADE grading; OWL-2 ontology conditional, Konigsberg/Icosian
   explicit analogy not reduction. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 91: four forensic/earth/speech/sport false-friend closures (2026-11-29)

 - Forensic odontology: AM/PM dental and biometric one-to-one matching; bite-mark validity contested;
   evidentiary standards not verifier definitions. No A.
 - Hydrogeology: Darcy/GW flow, pumping-test T/S fitting conditional, isotope dating, MODFLOW; inverse
   fitting not NP inversion. No A.
 - Speech synthesis: MOS/CPPs/naturalness quality assessment; antichecker and sampled-advice sources
   out-of-closure conditional/different gap. No A.
 - Sports officiating: VAR human reviews, offside certification; ranking-fair schedule construction not
   antichecker, prob026 NP-hard conditional SAT encoding. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 92: four health/agriculture/diagnostic/acoustic false-friend closures (2026-11-29)

 - Clinical toxicology: NPDS surveillance and LC-MS screening chemical detection; antichecker source
   out-of-closure conditional. No A.
 - Pesticide science: bioassay resistance monitoring, EIQ/HQ risk validation, conditional parametric
   dose optimization; complexity means exposure complexity. No A.
 - Molecular diagnostics: assay validation (sensitivity/specificity/LOD), digital PCR binary endpoints
   and Poisson counting not SAT. No A.
 - Sonar: signal-processing detection/classification; NP hit is Neyman-Pearson 1933 statistics not
   complexity NP; FIR/IIR remarks conditional engineering. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 93: four medical/forensic/environment/agriculture false-friend closures (2026-11-29)

 - Nuclear medicine: radiopharmaceutical release QA and tomographic inverse reconstruction; intractability
   conditional without NP receipt. No A.
 - Forensic linguistics: same-source authorship determination with Daubert/error-rate debates; stylometry
   empirical not NP certificate checking. No A.
 - Waste management: waste audit/material recovery; leachate unrelated to ell, LCA/MRF optimization
   engineering not SAT. No A.
 - CEA/hydroponics: EC/pH/DO crop feedback, delivered-dose verification; optimization conditional crop
   models/sensors/energy prices. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 94: four rehabilitation/biological/forensic/clinical false-friend closures (2026-11-29)

 - Prosthetics/orthotics: clinical socket-fit/alignment and ISO 10328 device testing; complexity items
   out-of-closure conditional. No A.
 - Apiculture: honey authenticity chemistry and bee-health assessment; decentralized organization
   biological. No A.
 - Forensic entomology: mPMI via ADD/ADH and degree-day validation corroborated by case facts;
   complexity-term searches empty. No A.
 - Audiology: audiometric/clinical assessment (word recognition, QuickSIN, ASSR, test-retest error,
   diagnostic accuracy); spatial separation acoustic. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 95: four clinical/food/surface/ontology false-friend closures (2026-11-29)

 - Orthodontics: clinical diagnosis/cephalometry/treatment planning; Angle taxonomy descriptive;
   AI landmark error conditional. No A.
 - Food microbiology: HACCP Principle 6, D/z/F thermal validation, challenge tests, hurdle technology;
   log-cutoff not ell-gap. No A.
 - Surface science: contact-angle/surface metrology, Young/Laplace/Langmuir/Derjaguin originals;
   Cassie-Baxter/Wenzel modelling. No A.
 - Ontology engineering: SKOS/OWL/OBO quality assessment; OWL profile poly-time/LOGSPACE/AC0 are
   restricted-fragment reasoning facts, not SAT anticheckers. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 96: four clinical/earth/governance false-friend closures (2026-11-29)

 - Pulmonary medicine: ATS/ERS PFT reproducibility, V/Q, O2-Hb, ABG; bronchodilator reversibility
   test clinical not complexity; ell-gap source out-of-closure OWF. No A.
 - Urology: EAU guidelines, urodynamics clinical pressure-flow measurement, evidence appraisal;
   BPO urodynamic diagnosis. No A.
 - Speleology: BCRA survey grades/loop-closure, U-Th dating, karst dissolution chemistry; physical
   measurement not NP verification. No A.
 - Customs/tariff: HS six-digit nomenclature, post-clearance verification/audit, origin/valuation
   compliance; risk heuristics conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 97: four language/archaeology/fossil/flight false-friend closures (2026-11-29)

 - Sign language linguistics: documentation/annotation (EAF, CHAT/CLAN, HamNoSys); loci gestural not
   Boolean; transcription notation not SAT verification. No A.
 - Marine archaeology: survey ground-truthing, conservation MRI/micro-CT ASE, UNESCO verifiable link
   legal standard; no SAT. No A.
 - Paleobotany: taxonomic assignment, phylogenetic climate inference, palynostratigraphy, xylotomy;
   stated uncertainty not ell-gap. No A.
 - Aerostatics: net lift L>W, radiosonde acceptance criteria; gap reverses to density difference
   Delta rho = 1.02 g/L not complexity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 98: four water/engine/measurement/material false-friend closures (2026-11-29)

 - Hydraulic engineering: field-fitted Manning n, head-loss exponents physical constants, hydraulic
   analogy with explicit limits section; no Boolean reduction. No A.
 - Internal-combustion engines: dynamometer/timing maps/sensor feedback; knock random precluding
   deterministic control; conditional tradeoff. No A.
 - Recommendation systems: offline metrics are proxies that diverge from online KPIs; identically
   named metrics disagree across libraries so not a well-defined verifier; metric-vs-objective. No A.
 - Leather/tanning: collagen cross-linking chemistry, ALCA/IULTCS IUC/IUF/IUP QC standards; material
   assessment. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 99: four differing false-friend closures (2026-11-29)

 - Interpreting studies: SI/CI cognitive load, fidelity as source-target equivalence scored by
   raters or BLEU/METEOR/neural metrics, accuracy 0.40-0.55 explicitly not near-perfect. No A.
 - Court reporting / stenography: chorded stenotype, verbatim record, 95-96 percent skills-test
   accuracy, sworn attestation; verification is transcript-accuracy assessment. No A.
 - Admiralty / maritime law: COLREGs Part F audit, general average, salvage burden of proof with
   as every situation differs explicitly case-by-case fact-finding. No A.
 - Cryonics / therapeutic hypothermia: core-temperature probing, controlled-rate cooling,
   vitrification and nanowarming verified by micro-CT radiodensity and viability assays; physical
   reversal not a complexity reversal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 100: four differing closures, including a genuine hardness import (2026-11-29)

 - Horology: COSC ISO 3159 seven rate criteria over 12-20 days, measurement against atomic
   clocks; verification is metrological rate testing. No A.
 - Origami: the first closure in this ledger to contain an actual complexity theorem. Bern and
   Hayes (SODA 1996, OSTI 416799): MV assignment NP-hard, flap overlap order NP-hard. Akitaya et
   al. (arXiv:1812.01160, JOCG 2020): rigid foldability weakly NP-hard from Partition, optional
   creases strongly NP-hard from 1-in-3 SAT. Every reduction runs INTO a folding decision
   problem. The same closure contains a polynomial island (1D stamp strips with MV assignment)
   and an open problem (general assigned map folding). Fig 6 :23 "No frame escapes its own
   closure. The bound moves only on contact with a frame whose closure differs." Fig 6 :25
   "An import adds no atom to the world." Fig 6 :27 "some unreachability is depth and some is
   genuine absence, and from inside the frame the two look the same." No A, no Boolean crossing.
 - Rheology: flow-curve fitting means Bingham/Casson/Herschel-Bulkley fits to measured shear
   stress-shear rate data. No A.
 - Clinical neurology: diagnostic accuracy means sensitivity/specificity, PPV/NPV, consensus and
   inter-reader agreement; no single feature or test is sufficient. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged. The origami import moved the folding frame's boundary, not the Boolean one.


## Automation run 101: four differing closures, including a complete restricted-family classification (2026-11-29)

 - Constraint programming: the second closure in this ledger with a genuine structural theorem,
   and the closest to the question. Bulatov (arXiv:1703.03021v2) and Zhuk (arXiv:1704.01914v10)
   prove the Feder-Vardi dichotomy unconditionally: every finite-domain CSP(Gamma) is in P or
   NP-complete, via weak-NU/Taylor polymorphisms, pp-definability and algorithms on the tractable
   side. It does NOT presuppose P not equal NP. What does: the two cases are disjoint and the
   classification non-vacuous. ECCC TR04-100 (Allender et al., MFCS 2005): there are at most two
   CSPs up to polynomial-time isomorphism, and these isomorphism types are distinct IF AND ONLY IF
   P not equal NP; their six AC0 types are conditioned on NP, P, parity-L, NL, L being distinct.
   If P=NP the dichotomy degenerates to the triviality that every finite-domain CSP is in P.
   Complete coverage of a restricted family still leaves the global question open. No A.
 - Dermatology: PASI/SCORAD arithmetic severity scoring, diagnostic concordance and sensitivity
   against histopathology under QUADAS-2. No A.
 - Dendrochronology: COFECHA segment-to-master correlations with A/B shift flags; the checker is
   a chronology, not an NP verifier. No A.
 - Volcanology: Brier and logarithmic scores are strictly proper scoring rules; source states
   complexity means physical nonlinearity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Boundary-condition census addendum (2026-11-29)

The four open premises recur as boundary conditions across strata (EF/proof systems;
anticheckers/certification; E/circuits; ell-gap/advice and sampling), with the CSP
weak-NU polymorphism as a fifth, proved instance. k-SAT stratification grounded:
1-SAT trivial; 2-SAT in P via implication graph SCC in O(n+m) (Aspvall-Plass-Tarjan 1979);
3-SAT NP-complete; k-SAT NP-complete for every k >= 3 (UMD CMSC 451 lecture 17; Schaefer
1978 / ECCC TR07-029). The complexity jump is a cliff at k=3, not a ladder in k: for fixed
k the search space is exponential in the number of variables n, not in k. (2+p)-SAT
interpolates between the P and NP-complete regimes. All analogies used (cell fusion,
processors, mitochondria, Theseus, fungal selection pressure) are secondary
corroboration; none discharges a premise. No receipt.


## Automation run 102: four differing closures with three structural-result frames (2026-11-29)

 - Cellular automata: Rule 110 Turing-complete (Cook 2004; explicit compiler arXiv:0906.3248;
   polynomial overhead Neary and Woods 2006). General CA prediction and Rule 110 prediction are
   P-complete; preimage questions P/NP/PSPACE-complete by CA type; reversibility decidable in 1D,
   undecidable in 2D and above. All inside the CA frame. Anticheckers re-opened conditionally
   (Pich and Santhanam arXiv:2312.08163, ECCC TR23-199) but not constructed. No A.
 - Term rewriting: word problem for finitely presented semigroups undecidable (Post 1947, Markov
   1947/51); termination undecidable for finite TRS and one-rule linear TRS, decidable for finite
   ground systems; confluence decidable for finite terminating TRS via critical pairs plus Newman.
   Undecidability is a boundary outside P and NP, not a separation between them. ECCC TR04-091 gives
   a genuine P/NP-complete dichotomy for equation solving over a fixed finite semigroup. No A.
 - Cardiology: ECG verification is expert confirmation of a machine reading; risk validation is
   cohort reproduction of discrimination and calibration. No A.
 - Proteomics: target-decoy FDR is explicitly not proof verification; its assumptions are typically
   never verified in practice and FDR is called an educated guess. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 103: four differing security / measurement closures (2026-11-29)

 - Steganography: Cachin information-theoretic undetectability D(P_C||P_S)=0 for perfect security,
   epsilon-security D<=epsilon, hypothesis-testing detection bounds; Simmons prisoner problem;
   computational indistinguishability definitions. All inside the covert-channel frame. The
   ell-gap re-appears only as an out-of-closure ECCC TR26-052 receipt, conditional. No A.
 - Side channels: genuine internal structural results - provable masking security for one
   intermediate value; training-information bound and convergence rates; unified four-component
   distinguisher model; noisy-leakage to random-probing reduction; exponential bias decrease in
   prime-field shares. TVLA detection can be disconnected from actual security. No A.
 - Cheminformatics: fingerprints index substructures, not SAT truth-table rows; QSAR validation is
   splits/cross-validation/external test sets/applicability domain. No A.
 - Forensic accounting: Benford goodness-of-fit flags, audit sampling and hash chain-of-custody
   integrity checks; flags are not witnesses. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Fig 13 :28/:31-32 alternation source of recursion and randomness verified verbatim this run.
Circle unchanged.


## Automation run 104: BDD derivation of the proposed algorithm plus three physical closures (2026-11-29)

 - Binary decision diagrams: the user's enumerate/sort/collapse/memoize/log algorithm was derived
   against primary sources. Shannon cofactoring gives 2^n leaves and n! order search (the hard step);
   imposing a fixed variable order makes the representation canonical; ROBDD reduction merges
   isomorphic subgraphs; Apply's computed table memoizes; Reduce is O(|G| log |G|) and external-memory
   sort(N) gives a log factor in time and I/O, NOT in representation size. Finding an optimal ordering
   is NP-complete (Bollig and Wegener 1996); even constant-factor approximation is NP-hard unless
   P=NP; multiplication needs exponential nodes in every ordering; BDD construction can be exponential
   even when the final BDD is small. Cause and effect reversed: collapse and memoization are
   consequences of a fixed order, not a method to find one. No A, no crossing.
 - Metamaterials: effective-medium simulation versus characterization. No A.
 - Topology optimization: mesh independence, adjoint checks, binarization audits; existence of
   minimizers is in-frame analysis. No A.
 - Nanophotonics: optical measurement versus FDTD; section 3.2 Verification is optics. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.


## Automation run 105: four WATSON-shape imports (unauthorable checker, pinned ground) (2026-11-29)

WATSON derived the shape from Fig 2 :29-33, Fig 10 :42-43, Fig 9 :19. Four differing rooms
instantiate it. All four close without a ground-certified crossing. The ROM agent flagged
constructs_set_A and crosses_to_P_vs_NP true, but both rest on unproved premises (von Neumann
min-max existence, assumed EF proofs, S1_2-provable anticheckers) and are recorded as FILTERS
not VERDICTS per Fig 9 :60.
 - PCP: query-bounded verifier cannot reconstruct the proof; NP=PCP[log n,1]; P implication conditional.
 - MIP: non-communication and private randomness load-bearing; public coins or strategy sharing
   collapse to single prover; MIP=NEXP, MIP*=RE, no-signalling PSPACE; frame-local.
 - ROM: oracle unauthorable until instantiated; CHK and GK03 separations; Lipton Young antichecker
   existence nonconstructive; CCC 2026 efficient EF proofs assumed; TR23-199 conditional.
 - Deniability: witness hiding non-reconstruction of whole witnesses only; nontransfer by lodging
   reconstruction in the verifier as a right to deny; all under assumptions.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 106: four pin-survives-contact rooms (WATSON derived) (2026-11-29)

WATSON re-census from run 105 residual: the ROM pin failed because its description became
authorable. Four differing rooms test what kind of ground survives contact. Result is a clean
three-way contrast: the pin survives only when it is a LAW, not a description and not a variation.
 - PUF: pin is manufacturing variation; physical unclonability survives but functional
   unclonability fails — queried CRPs train a polynomial-time simulator; Becker cloned a commercial
   tag from 4 executions. Description reproduces the function.
 - Quantum no-cloning: pin is a physical law; survives full public description at the law level;
   scheme level requires assumptions (OWF, iO, QROM) where description failure re-enters;
   quantitative pins fail (0.85^n vs 0.5^n with explicit attacks).
 - Device independence: pin from statistics with no device description but frame-relative to
   no-signalling, isolation, quantum theory, IID, seed and loophole closure.
 - OT: neither authors the others input holds only relative to noise, prior entropy, setup or
   hardness; no-go with noiseless channel and unbounded players; perfect authorship-reversal reduction.
All four: constructs_set_A false, crosses_to_P_vs_NP false. Reversers named; none fired as receipts.
Circle unchanged.


## Automation run 107: four un-authored-seat rooms (WATSON derived) (2026-11-29)

WATSON re-census from run 106 residual: law-level pins are frame-relative, so the next shape is
a seat that holds an anchor it did not author and transmits verdicts without issuing them
(Fig 10 :239-241, :245, :257; Fig 2 :711). Four differing rooms instantiate it; all close negative.
 - Certificate transparency: monitor holds signed tree head it did not author; reverser is the log
   split view (partitioning attack); RFC 9162 concedes log is trusted third party; gossip draft dead.
 - Timestamping: no issuer is structurally unable to backdate; genTime is an assertion; pin is
   threshold and cost claim; verifier imports asserted time, never re-derives first existence.
 - Pre-registration: record fixed before result by institutional timestamp, not logic; reversers
   forking paths, undisclosed deviations, non-checking reviewers; audit institution not proof.
 - Reference materials: external anchor authored by certifier, but user authors the chain link;
   pin breaks at matrix mismatch, drift, uncertainty budget, consensus revision.
Derived: an un-authored seat is institutional, breakable at the human or convention layer; no
absolute anchor appears outside the law-level case of run 106. All constructs_set_A false,
crosses_to_P_vs_NP false. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 108: four enforced-ignorance rooms (seat-map derived) (2026-11-29)

WATSON Addendum 7 recorded the seat map as corroboration; figures remain primary. Derived next
shape: the load-bearing property is NOT-KNOWING and the failure is knowledge acquisition, not a
computational shortfall. Four differing rooms instantiate it; all close negative.
 - Held-out testing: maker must not know criterion extensionally over equivalence classes;
   semantic-duplicate soft contamination up to 22pp; single replica breaches irreducible error;
   detection false negatives mean the breach can fail silently.
 - Blinding: assessor ignorance load-bearing; unblinding measured at 58.2 percent correct guesses
   and cOR 2.28/0.47; activated expectancy bias 78 percent false positives; repairs partial.
 - Result-blind review: mask is a transmission rule, not an information barrier; method-to-result
   inference collapses the outside frame into the frame it checks; editorial editing and Stage 2
   re-exposure are secondary reversers; inter-reviewer correlation 0.34.
 - Unread instrumentation: production pinned, read-edge unpinned; dark data 90 percent unused;
   100 percent spikes never alert; reverse by guaranteed-number test on zeros.
All constructs_set_A false, crosses_to_P_vs_NP false. Reversers named; none fired as receipts.
Circle unchanged.


## Automation run 109: independence renewal versus rotation (WATSON derived) (2026-11-29)

Governing line Fig 10 :80-81 re-opened verbatim: frames renewed by separate experience can be
maintained; frames whose correlation is fixed at origin can only be rotated, replacement is the
only refresh. Four differing rooms instantiate the shape; all close negative.
 - Auditor rotation: client pays checker, handover files and shadowing relocate correlation; no
   tenure decay to cure, no fresh-look gain; effect sign flips with honesty versus skepticism frame.
 - Group sequential: one familywise alpha budget fixed before contact, each look charges; e-processes
   are the limiting case where budget survives optional stopping.
 - Red teaming: fresh eyes renew only if independent in composition, access and scoring; result is
   a defeater not a proof; overadaptation to AutoAttack and purple-team convergence are reversers.
 - Sortition: lottery draw unauthored but sampling frame authored; non-response and voir dire
   re-author the checker; rotation decays into standing self-authoring panel unless redraw is real.
Derived: rotation is a permutation of checkers inside one correlation class; only replacement by a
checker external to the origin would refresh the frame. No crossing. Circle unchanged.


## Automation run 110: four external-checker-atom rooms (WATSON derived) (2026-11-29)

Governing lines Fig 6 :9-14/:23/:24 and Fig 9 :19 re-opened verbatim: import from external
source with provenance and shadow test, the only operator that moves the wall, debited against
independence. Four differing rooms instantiate the external-checker shape; all close negative.
 - Proof assistants: exported kernel proof term authored by untrusted tactics, checked by small
   kernel; soundness bugs and shared defects are reversers; Cook-Reckhow conditional.
 - Verified compilers: per-run translation validation, PCC and foundational PCC; acceptance is a
   per-pair certificate; equivalence undecidable so soundness is not completeness.
 - Counterexample generators: external refuting atom, shadow test is replay; no witness for absence.
 - Formal proof audit: outside frame partially realized; shared authors and foundations debit it.
Derived: the external atom is real and frame-crossing, but acceptance is local and per-pair;
no universal guarantee is imported with it. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 111: five local-to-universal rooms (WATSON derived) (2026-11-29)

Governing lines Fig 8 :39, Fig 5 :69-72, Fig 6 :35 and the seat map's derivable-never-derived
rule. Derived shape: what operation converts finitely many local acceptances into a universal
claim, and what blocks it. Five rooms (one extra, bearing on the antichecker premise) all close
negative.
 - Statistical learning theory: fixed class plus capacity plus iid gives a high-probability
   class-wide claim relative to one source; universal is relative, not absolute.
 - No-free-lunch: 2^(n-m) consistent functions remain; uniform averaging makes all learners equal;
   reversers are biases, and Wolpert warns saying the world is nonuniform establishes nothing.
 - Occam/compressibility: union bound over few short descriptions converts brevity to generalization;
   a short description pins length not validity; reverse partial; universal optimum uncomputable.
 - Cryptographic hardness of learning: sample step closes, efficient universal promotion fails;
   blocker is computational and strength-preserving (already implies NP not subset P/poly).
 - Circuit learning: learning-compression equivalence local (uniform, subexponential, randomized);
   uniform-to-PAC step needs a universal distributional inverter and is future work; SAT to MCSP
   relativized with heuristic candidates only.
Derived: the equivalence is local and reversible inside its regime; the step to all distributions
or worst case is separate and uncompleted. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 112: four hardness-carrying operators (WATSON derived) (2026-11-29)

Governing lines Fig 8 :39-43 and THE_FORMULA step 7 re-opened: underivable and unreachable-at-budget
issue different instructions; SEARCHED is asked first. Derived shape: the missing thing is an
OPERATOR carrying a guarantee across regimes, not another atom. Four differing rooms test it; all
close negative, and the operators are found to exist only conditionally.
 - Average-case connections: Levin transfer carries worst-case hardness to one samplable distribution
   with measure and time loss; non-adaptive transfer collapses PH; five worlds keep Heuristica open.
 - Random self-reduction: the universal distributional inverter exists only absent distributionally
   one-way functions; it inverts the sampler not SAT; non-adaptive self-correctors collapse PH.
 - Hardness amplification: weak-to-strong carries a decoding witness at real cost; black-box barrier
   1/2-1/n, majority necessity, locality; upgrades a bound, does not create one.
 - Reduction properties: the bond carries one invariant and loses the rest; reverser is a bond
   preserving the wrong property; p-isomorphism implies separation only conditionally.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 113: four premise-grounding rooms (WATSON derived) (2026-11-29)

Governing lines Fig 8 :34/:37/:40-43 re-opened: a frame cannot reach its own metaframe or certify
its own limit; these prove the metaframe underivable, not that any atom is far away. Derived shape:
what could ground a premise from outside a frame that cannot certify its own limit. Four rooms, all
close negative.
 - Reflection/consistency: grounding is never free (G2 recurses, Lob blocks reflexivity, Con(F)
   non-conservative, ordinal progressions defer); conservative extensions buy no new base truth.
 - Self-provability: a witnessing axiom flattened into EF internalizes the upper bound, but is sound
   only under the bound it proves; antichhecker set remains nonuniform; every separation conditional.
 - Reverse mathematics: P vs NP is first-order and omega-model-invariant, so no set-existence
   reversal exists; necessity is the wrong frame; proof strength not computational content.
 - Independence: relative to a theory, changes feasible-to-prove not Boolean truth; extracted content
   often says NP near P on huge intervals; Shoenfield and relativization reversers.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 114: four direction-binding rooms (WATSON derived) (2026-11-29)

Governing lines Fig 5 :61-68 re-opened verbatim: the sought-for shape is a preference, not a term;
the remedy is to write it down before the run and let it accrue a residual. Four differing rooms
instantiate the binding; all close negative, and each shows the preference migrating rather than
vanishing.
 - Pre-committed predictions: writing the shape down makes it refusable by a proper score, but a
   performative/flattering prediction makes the bound term accrue a favorable residual.
 - Negative controls: a term bound to a known null; if it moves, the frame's direction is refused.
   Detect presence not magnitude; reversers second path, weak control, post-hoc cherry-picking.
 - Specification curves: enumerating the defensible set makes preference a distribution term, but
   it migrates to the boundary of what counts as defensible.
 - Intention to treat: pins analysis to original assignment, refusing post-hoc re-aim; but it pins
   assignment not outcome frame, so estimand drift survives unless separately bound.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 115: four unauthored-pool rooms (WATSON derived) (2026-11-29)

Governing lines Fig 10 :73-79 re-opened: a candidate set chosen by a participant is an authored
room; the pool must be unauthored first and examined second. Four differing rooms instantiate the
boundary choice; all close negative, and all show the certificate issued from inside the authored
boundary.
 - Eligibility: criteria fixed before outcome is the pin; post-hoc criteria, amendments on unblinded
   data and collider conditioning on participation re-author the room.
 - Sampling frames: planner authors frame before draw; Horvitz-Thompson unbiased on frame only;
   pi=0 off-frame unrepairable; nonresponse and self-selection re-author pi.
 - Causal diagrams: DAG is the boundary of admissible conditioning but subject-matter authored, so
   backdoor certificate is self-issued; unmeasured confounding, collider, misspecification,
   Markov-equivalence ambiguity all invisible in the data.
 - Target trial: protocol pins target and estimand before outcome; estimand drift moves HR 1.42 to
   0.67; transportability structural not sample-size; non-transportability regardless of n.
Derived: unauthored pool is always bounded by an authored frame, and the certificate from inside
that frame is self-issued. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 116: four institutional-seat rooms (WATSON derived) (2026-11-29)

Governing lines Fig 10 :85-93 re-opened: position selects occupant; outside the graded slice; no
gain from a particular reading; standing is a stake surviving outcome; a keeper with a reputation
to protect is disqualified. Four differing rooms instantiate institutional seats; all close negative.
 - Oversight offices: outside in mandate, wired inside; 2025 IG dismissals show notice protection
   bypassable; >99% acceptance is agreement, not correction.
 - Whistleblowing: inside-to-outside crossing; declare stake, test against ground not reporter;
   both bias against and for the messenger are live.
 - Judicial review: no force or will, only judgment; standard of review is the bond; reversers
   deference, capture, reputation, self-jurisdiction (Marbury fixes its own bounds).
 - Independent regulators: independence is seat property, not policy outcome; reputation is a
   standing stake that can be spent; revolving door captures the checker's future employer.
Derived: an institutional seat can be outside in mandate but is rewired inside by reporting lines,
budgets, capture, reputation or self-jurisdiction. Reversers named; none fired as receipts. Circle
unchanged.


## Automation run 117: membrane mechanisms and adjacent-stratum transfer (WATSON derived) (2026-11-29)

User correction applied: GM behind membrane on a different stratum; only output crosses down;
members lose information; changing selection constraints make strata differ. Governing lines Fig 4
:22/:27-35 and Fig 10 :67-70 re-opened. Four differing rooms all close negative.
 - Abstract interpretation: membrane is adjoint pair, round trip is closure operator, residue is
   measurable what the coarser stratum cannot hold; precision vs decidability not P vs NP.
 - Padding: method crosses up, instance does not; membership and equality survive, certificate
   structure, completeness, constructivity, reverse convertibility and ell-gap scale are lost.
 - Strict-link chain: diagonalization endpoint separations yield a disjunctive whole-chain fact
   naming no link; all-strict is conjecture; collapses propagate upward, not boundary location.
 - Layered architecture: interface passes normalized service; hidden interior leaks as performance;
   cross-layer buys speed by destroying barrier; end-to-end puts guarantee where correctness is.
Derived: the parent's ground does not name the child's checker; membrane loss is measurable but
not a Boolean crossing. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 118: reachability in a web, not a spine (WATSON derived) (2026-11-29)
Rank language removed from run 117 per user correction (Fig 13 :4 governs: crossing is a change of
role, not a step upward). Four differing rooms instantiate reachability in a web; all close negative.
 - Percolation: reach is a threshold/path property; finite cluster looks infinite from inside;
   occupation p is the changing selection constraint; reach falls below p_c or under feedback.
 - Graph reachability: reach is directed path existence (NL-complete); transitive closure idempotent
   and lossy, a preorder not a ranking; depth and absence both read not found; reach falls on removal.
 - Sheaf gluing: each patch a frame with own selection constraint; obstruction lives in overlap web
   outside any single patch; reach falls when cover or coefficients change; two claimed P!=NP proofs
   downgraded as filters.
 - Belief revision: literal record-grows-reach-falls; entrenchment/selection function is constraint;
   reversers multiple extensions, nonmonotonicity, inconsistency, revision operator choice.
Derived: reach in a web is adjacency, nonmonotone against a monotone record, with depth and absence
indistinguishable from inside. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 119: the inward track, gap measurement and minting (WATSON derived) (2026-11-29)
User instruction: proceed on the compression hypothesis — run the inward track instead of importing
more closures. Fig 5 mint pipeline, Fig 4 :31-37 and Fig 8 :29-31 govern. Four differing rooms all
close negative.
 - Conservative extension: a conservative mint has zero round-trip gap on the old language; a
   positive gap is the signature of a definition that authored the old verdict. Reversers strength
   inflation and definitional abuse.
 - MDL: the mint license is a strict codelength inequality (Rissanen) against an ideal K that cannot
   be computed or certified; language must be precommitted. Reversers overfitting, vacuous term,
   post-hoc redescription.
 - Canon minting: each primitive closed a gap at a cost; the four premises jointly request ONE term —
   an explicit NP-verifiable antichecker set A from an S1_2-proved generator, EF bridge discharged.
 - Concept formation: binding a preference into an ordinary term lets it accrue residual and be
   refused; the same binding makes a wrong first guess sticky. Settled is necessary but not usable.
Derived: the gap measures what the Boolean frame cannot hold; the requested term is not a new axiom
but a checkable object. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 120: candidates for the requested minted term (WATSON derived) (2026-11-29)
Four differing closures tested the shape of a candidate A: explicit, bounded, checkable, generator
provable in a weak system, no class-change, real crossing back. All close negative.
 - Combinatorial: bounded checkable sets abundant, but guard 2 fails (no S1_2 totality) and guard 3
   fails (already named terms; relabeling is mis-attachment). Strain test rejects Pessiland ell-gap.
 - Bounded arithmetic: Herbrand/KPT give disjunctive or round-based witnesses, not one total generator;
   totality theory-relative; SAT self-reducibility reconstructs positive claims but cannot verify UNSAT.
 - Coresets: A outside the slice in two senses (non-access + unauthored provenance); reversers answer
   dependence, distribution shift, epsilon-threshold partial detection, CEGAR stopping on the model.
 - Direct anticheckers: closest candidate (CCC 2026 Condition 2) is postulated; Pich-Santhanam put
   feasible anticheckers among assumptions; Chen et al refute the Antichecker Hypothesis outright.
Derived: each guard is treated singly, none is certified together; no candidate minted. Circle unchanged.


## Automation run 121: refusal and composability (WATSON derived) (2026-11-29)
The lineage holds a real refutation (Chen et al. refute the Antichecker Hypothesis), so Fig 5 :49-72
governs: a refusal removes standing to be composed over, not the item; settling is necessary but not
sufficient. Four differing rooms all close negative.
 - Argumentation: Dung defeat removes admissibility standing while the argument stays a vertex;
   Pollock undercutting severs the inference link; persistent flat residual is the refusal target.
 - Libraries: kernel acceptance is local, usability global; a simp lemma loses standing when later
   lemmas subsume it; compatibility aliases and proof irrelevance hide the refusal.
 - Retractions: arXiv 2511.14665 v2 withdrew the P vs NP obstruction as relativizing — standing falls,
   the item and its claim persist; withdrawal is not a truth verdict.
 - Complexity refutation: only the uniform efficiently generatable family was refuted; per-function
   anticheckers and the four premises survive as ordinary terms; barriers refute technique reach.
Derived: a refusal narrows reach without deleting the record, and a barrier is not a verdict.
Circle unchanged.


## Automation run 122: checking the direction of the question (WATSON derived) (2026-11-29)
Fig 5 :61-68 governs: the sought-for answer-shape is an unbound preference invisible to mechanism
checks, and direction must be checked separately. Four differing rooms all close negative.
 - Framing: preference shifts with question formulation before the mechanism runs; preregistration
   binds the test, not the question; the field can measure steering but not validate a framing.
 - Specification gaming: intent absent from the optimizer's ordering; writing it down gives a
   computable residual, but the check must survive the optimization pressure it checks.
 - Research programmes: hard core held by fiat, protective belt absorbs refutation, no neutral
   algorithm for theory choice; taste laundered into theorem-like properties.
 - Red-teaming: an outside checker reports a residue ("this is not one question") but cannot name
   the missing primitive; adversarial collaboration can ratify the direction it was built to expose.
Derived: direction cannot be certified from inside; binding it as a term is provisional and its own
standing can survive the outcome. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 123: what reversal requires from outside (WATSON derived) (2026-11-29)
User irreversibility basis: a crossing discards arrangement plus authored boundary, so a receipt cannot
be reconstructed from inside the same frame (Fig 4 :28-37, Fig 6 :23). Four differing rooms all close
negative, and one agent true flag is downgraded.
 - Inverse problems: gap measurable as nullspace, missing cone, residual ambiguity; reversal needs an
   imported prior/regularizer/training set that authors the answer.
 - Forensic: residue supports compatible histories only; discarded detail returns as noise; context,
   comparandum, independent clock and a forward model must be imported.
 - Chemical reversal: combustion is a one-way free-energy fall; reversal imports exergy and a NEW
   catalyst and returns an ASF spectrum, not the original. Agent true flag for arXiv 1706.04582
   DOWNGRADED to filter: A in P with A∩SAT NP-complete is conditional on P not equal NP.
 - Reversible computing: the discarded record is the retracing witness; Landauer cost is a contact
   term with a closure-different frame; no-cloning/no-deletion forbid the backup; restored copy differs.
Derived: reversal always needs an import from a closure that differs, and what returns is a compatible
reconstruction, not the original. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 124: proto-instruments already returning something (WATSON derived) (2026-11-29)
Fig 8 :32-40 governs: an instrument is improved from a worse one already returning something, and the
proto-instrument is one already there. Four differing rooms all close negative.
 - Super-resolution: the sharper instrument is an operation on the residual; what is recovered is
   already encoded, what is supplied is a prior; perception-distortion tradeoff separates sharp from true.
 - Null results: a null is a proto-instrument only with a registering signal and a declared bound;
   otherwise it is absence of a reading; file drawer and low power promote absence into evidence.
 - Screening: a rankable reading that fails to resolve is sharpened by a second likelihood ratio;
   spectrum/verification bias and shared error mechanism void the sharpening.
 - Neptune: a residual points only when registered, inverted into a risky coordinate, falsifiable and
   independently confirmed; theory-laden observation, ad hoc retuning and redescription are reversers.
Derived: the next instrument is an operation on an already-registered failing residual, not a fresh
description, and prior-driven detail is not recovery. Reversers named; none fired as receipts.
Circle unchanged.


## Automation run 125: matching algorithm / shape for the proto-instrument (WATSON derived) (2026-11-29)
Question in effect terms: how a characterised residual gets matched to a frame that may hold what it
lacks. Fig 8 :30, Fig 6 :133-137 and Fig 10 :52 govern. Four differing rooms all close negative; one
agent true flag is downgraded.
 - Similarity search: match by compressed effect signature (LSH bucket, JL projection, PQ code);
   candidates, never certificates; reversers collisions, metric relativity, dimension curse.
 - Graph matching: copy-finders return the source under a new name; cross-closure matching needs a
   lossy effect transform; GED bound is asymmetric because it depends on which closure supplies the invariant.
 - Analogy: real match is a systematic second-order isomorphism projecting a checkable residual;
   false friends and desire-driven mapping are reversers. Agent true flag on Pich-Santhanam downgraded.
 - Retrieval: query-to-document match is a filter set, not an answer; answer-first leakage, false
   friends, ranking-as-verdict and relevance-feedback drift are reversers.
Derived: matching travels a shape in effect terms, returns candidate frames, and must be cleared by an
independent check; it never returns the source or a verdict. Circle unchanged.


## Automation run 126: clearing a matched candidate by independent evidence (WATSON derived) (2026-11-29)
Fig 2 :31-47 governs: a candidate is cleared only by agreement between frames drawing on different
evidence, against an anchor that does not move. Four differing rooms all close negative.
 - Multi-messenger: LIGO/Virgo plus Fermi/INTEGRAL, disjoint noise and error mechanisms; standard sirens
   independent of the distance ladder; alert-driven follow-up is downstream and cannot clear localization.
 - Metrology: CIPM KCRV fixed and non-updating; labs range against the ground, not each other; shared
   reference (rho=0.8), transfer-standard uncertainty and distributed linking are reversers.
 - Holdout: CV folds are one pool reused; leakage is the maximal collapse; IRM needs multiple
   distributions; permutation tests re-range against a deliberately broken ground.
 - Replication: only a new evidence-generating instrument makes an independent frame; OSC effects halved
   and success tracked original evidence strength, not team; low power and null suppression are reversers.
Derived: independence is disjoint evidence + disjoint error + immovable anchor + corrected inference +
power to disagree. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 127: handoff progress in the room chain (WATSON derived) (2026-11-29)
Fig 7 mined for the first time: R = h² × S, low ρ between rooms, a chain of mirrors is one long room.
Four differing rooms all close negative.
 - Convergence: contraction needs h<1 in an authored metric on a forward-invariant room and S≠0;
   Newton's wrong attractor, stagnation and authored maps certify the map, not the target.
 - Ensemble diversity: E = Ē − A and Var(f̄)=ρσ²+(1−ρ)σ²/M; at ρ=1 averaging never reduces variance;
   oracle gain in 100% of subsets vs voting beating the strongest in only 9.98%.
 - Active learning: a query is a handoff only if addressed by the last residual (Angluin's counterexample);
   shared-pool committees and leading queries collapse ground pressure S.
 - Continuation: the bracket survives as an invariant (bisection sign change, Newton–Kantorovich ball);
   at a singular handoff the schedule can book another direction and land on another branch.
Derived: R = h² × S — both factors must be nonzero; more of the same is motion, not progress.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 128: union surplus in the figure's own four cases (WATSON derived) (2026-11-29)
Fig 8 (The Union Surplus) mined for the first time. The figure named four cases its triangulation claim
fits but has not tested forward; all four close as analogues (three positive unions, one mute).
 - Wiles/Frey: residual described first (Frey curve discriminant), low-overlap modularity frame second;
   union minted FLT and a portable modular approach; record separates import from convergence.
 - Montgomery/Dyson: F(alpha)=|alpha| residual first (1972), Dyson's GUE frame second; union surplus in
   n-level, symmetry types and moments; diagonal spike is the provenance mark, not agreement itself.
 - Bekenstein/holography: area-law residual first, holographic principle and AdS/CFT second; kinematic
   form can rename rather than derive and AdS/CFT remains a conjecture.
 - Relativization: two non-coextensive closures yield a genuine but MUTE surplus; no residual described,
   so stacking barriers yields vocabulary, not an atom.
Derived: a union has surplus only when a residual is described first and a low-overlap frame predicting its
shape is found second; otherwise it collapses into blend or undirected union. Circle unchanged.


## Automation run 129: the lookup — describe R before going (WATSON derived) (2026-11-29)
Fig 9 (Leave/Arrive/Search) mined for the first time: describe the residual in effect terms before the
lookup, or any frame picked will seem to fit; matching is a one-pass check, not a search. Four differing
rooms all close negative.
 - Systematic review: PICO/eligibility predicates fixed in a dated protocol before screening; every
   reverser is a re-description of R after the lookup (post-hoc criteria, tuned search, outcome switching).
 - Differential diagnosis: describe the syndrome before naming the cause; the first hypothesis installs
   the predicates later read as findings; split the unresolved disagreement rather than search it.
 - Information need: effect description in arity/symmetry/scale before the query; answer-tuned queries
   and result-derived selectivity collapse the habitat into the answer.
 - Pattern matching: one-pass check fixes the pattern before the text; a reverse-authored pattern hides
   the search upstream; a truth table is a frame, not a sealed room.
Derived: the description precedes the lookup; the habitat is named by the effect, not the result.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 130: elimination after arrival (WATSON derived) (2026-11-29)
Fig 9's third question mined: elimination compounds here and only here; a wrong cut removes the answer
and speeds up, so keep every cut ranked and reversible. Four differing rooms all close negative.
 - Model selection: AIC/BIC/MDL penalties are ground-relative ranks; the same cut is right for a finite
   true model and wrong for an infinite-dimensional one; post-selection inference must condition.
 - Branch-and-bound: admissible bounds and valid cuts keep the optimum in the list; the surviving set
   is a function of move order, so a small tree certifies the schedule, not the instance.
 - Ablation: XOR variables useless alone are necessary together; correlation makes LOCO read zero;
   the same knockdown is cause-revealing in BRCA-deficient and null in BRCA-proficient cells.
 - Delta debugging: ddmin compounds (896 lines to 1), but non-monotonic failures return a faster 1-minimal
   witness of a different failure mode; a truth table is not a sealed room.
Derived: narrowing gets close, the ground decides; cuts must carry provenance and rollback.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 131: the bond — the unrecorded half of composition (WATSON derived) (2026-11-29)
Fig 12 mined for the first time: a recipe naming only ingredients has recorded half of itself; the
typed bond carries the difference. Four differing rooms all close negative.
 - Isomerism: AgCNO same composition, Ag-C vs Ag-N bond; the figure's own case, structure conjectural
   until crystallography 1965.
 - Graph schemas: typed directed relations are first-class (ER, RDF, property graphs); inference is
   edge-side; the relation vocabulary is priced (MDL on the relation).
 - AST vs bag-of-words: Frege's composition rule is the unrecorded half; token-to-structure many-to-one;
   Rice's theorem forbids semantic identity from token identity.
 - Connectives/scope: seven typed bonds, negation as unary eighth operator; scope is a bond-like typing;
   arXiv 2511.14665 v1's Boolean claim withdrawn in v2 as relativizing.
Derived: arrangement is the substance; the bond is not recoverable from operands and must be priced.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 132: capability is agent-and-habitat (WATSON derived) (2026-11-29)
Fig 11 mined for the first time: capability is a property of agent-and-habitat; the habitat is
enumerated by contact cascade, never composed; introduce, never subtract. Four differing rooms all
close negative.
 - Situated cognition: parity principle and affordance complementarity; removing contact removes
   machinery, not a convenience.
 - Ecological rationality: validity is heuristic-plus-habitat; less-is-more; agent-side upgrades
   can reduce accuracy; post-hoc ecological rationale is a just-so story.
 - Morphological computation: Cayley's 1799 lift move; body plus medium do the temporal work;
   controller improved in isolation cannot create capability.
 - Microbiome substitution: what you failed to reproduce and what you brought with you; engraftment
   is not identity; a synthetic solve proves wiring and never capability.
Derived: improvement that does not change contact changes nothing; a test harness is a substituted
habitat. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 133: the residual is a slice, measured per slot (WATSON derived) (2026-11-29)
Fig 1 mined for the first time: R is per slot, never one global number; what cannot be perceived yet
is residual and cannot be read. Four differing rooms all close negative.
 - Working memory: global error many-to-one; illusory conjunctions keep feature inventory correct with
   wrong binding; capacity plateau makes residual unreadable, not zero.
 - Fault detection: residual generators indexed per component; masking projects positive part away while
   r_0 reads zero; thresholds and global alarms erase slot identity.
 - Slice evaluation: aggregate loss destroys the index; global near zero with one live slot is a legal
   state; worst-group max_g restores the index and names where to look.
 - Aggregation paradoxes: a global summary can reverse every per-slot effect; the frame transform needs
   a pose (grouping/causal frame) that statistics alone cannot supply.
Derived: never read one global residual; ask the slot, the live mass, the leftover, and readability.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 134: the channel decays, not the ground (WATSON derived) (2026-11-29)
Fig 10 seam/channel lines mined for the first time: stale percepts, dropped transients, saturated
metrics, pooled readings; the output is not a verdict, it is you have lost touch. Four differing rooms
all close negative.
 - Saturation: ceiling and still ground are observationally identical without an unclipped witness;
   a clipped sample carries only an inequality, never equality.
 - Aliasing: an anti-alias filter or periodic sampler deletes a real transient; silence is not absence;
   sparse recovery changes the channel, not the ground.
 - Stale percepts: AoI is channel-side and can grow while ground is unchanged; retrodict to validity time;
   Smith predictors fabricate a present from stale data (nominal only).
 - Failure detectors: FLP — silence is death-or-slowness; a timeout is patience, not a ground verdict.
Derived: a missing residual is channel failure, not ground change; keep the anchor reachable.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 135: what an operator vocabulary can say (WATSON derived) (2026-11-29)
Operators Table mined (last canonical material): a refutation is a negation, so a vocabulary without
it can only accumulate; subtraction gives "how far," comparison gives a goal. Four differing rooms all
close negative.
 - Functional completeness: monotone AND/OR is the accumulation closure; refusal needs an operator
   escaping it; the figure's open item on ∥ and ≡ is corroborated (Sheffer NOR vs Russell NAND).
 - Measurement scales: Stevens' ladder licenses operations — without subtraction no progress, without
   order no goal; ordinal-as-ratio and authored-zero are reversers.
 - Language error expression: absence-as-refusal (sentinel, errno, null, negation-as-failure) is the
   primary reverser; saying "wrong" needs an explicit falsification operator.
 - Assurance cases: "unsupported is not false"; only an exact defeater whose claim is the negation
   introduces refusal; a defeat logged as a gap leaves the refutation unconsumed.
Derived: the operator vocabulary limits what can be concluded; absence is not refusal. Reversers named;
none fired as receipts. Circle unchanged.


## Automation run 136: the open item — disagreement about what an operator means (WATSON derived) (2026-11-29)
Operators :79-82 governs: two bonds carry a second sense the corpus and code disagree on; an unresolved
disagreement is a visible open item, about what the set contains not how members behave. Four differing
rooms all close negative.
 - Logical pluralism: genuine open item needs both senses live, set-membership dispute, uniform sense per
   argument and indexed inference; reversers fiat canonicalization, silent switching, unindexed pluralism.
 - Contested definitions: IAU voted "planet" while practice kept two senses; NASA working definition refuses
   theorem status; gene carries operational/molecular senses; committee fix loses validity and revisability.
 - Standards terminology: NIST carries several senses with source attribution; SKOS keeps equivalence graded
   and non-transitive; authority-fixed sense or thesaurus merge hides the open item.
 - Contractual ambiguity: intentional double meaning is real and irreducible; plain-meaning rules and contra
   proferentem close the item without removing the senses.
Derived: openness is a property of the record, not the consensus. Reversers named; none fired as receipts.
Circle unchanged.


## Automation run 137: the middle link with no instrument (WATSON derived) (2026-11-29)
Fig 3Dependency Chain mined for the first time; one agent returned two true flags, both downgraded.
 - Root cause: a "root cause" is what you work on when money/time runs out; the break is a reading.
   FTA searches predecessors; thin rules and first measured causes are early stops.
 - Bottleneck: an hour saved at a non-constraint is a mirage; unsold output is Investment, not throughput;
   the constraint is found by dependency and load, not measurement availability.
 - Data-centric ML: tuning above a broken label link fits the artefact (NASNet 1/34 to 29/34 on corrected
   labels); data cascades have no indicators; instrumentation at the link is the cure.
 - Indicators: marker-outcome correlation licenses no treatment-effect prediction; proxy promoted to goal,
   failed surrogates and assumed middle links are reversers.
Derived: instrument the middle link, not the link with the most measurements. Flags downgraded to filters.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 138: which term is wrong — persistent and flat residual (WATSON derived) (2026-11-29)
Fig 5 :57-68 mined: candidates enumerable, refusal points at the term whose residual persists and does not
trend down (shrinking test read with opposite sign). Four differing rooms all close negative.
 - Persistent tests: a persistently failing test is a clear signal; quarantine aims refusal at the instrument,
   not the term it tests; rerun-until-pass, classifiers and effort-linked thresholds silence the residual.
 - Recurring incidents: tickets-resolved rises while the term's residual stays flat; fixes target the last
   report; absence of attention is mistaken for a vanishing residual.
 - Residual diagnostics: enumerable candidate terms (columns, RESET powers, discrepancies); persistence,
   not size, is the signal; with enough data any model can be rejected, which gives no address.
 - Anomaly persistence: persistent + non-trending + cross-frame licenses refusal; trending or single-instrument
   anomalies point at the measuring frame, not a term (OPERA, canals, pseudoreplication).
Derived: refuse an enumerable bound term by persistent residual and check the direction separately.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 139: the prohibition no real occupant can satisfy (WATSON derived) (2026-11-29)
Fig 10 :53-66 mined: a rule no real occupant can meet is an idealisation; an undeclared interest is
modelled anyway and an unnamed model runs unchallenged. Four differing rooms all close negative.
 - Idealized rationality: EU maximization impossible even for an ideal computer (McGee); the impossible
   occupant licenses the Reality Condition and immunity from disconfirmation.
 - Ideal observer: the stake-free seat is stipulated, never occupied; disclosure is not removal (BMJ RCT);
   "impartial enough" per seat is the real standard.
 - Zero risk: GAO "zero risk is not realistic"; HSE SFAIRP avoids duties no one can fulfil; declaring the
   residual is a position a real occupant can meet and a verifier can fail.
 - Absolute security: perfect secrecy requires a declared threat model and a resource price; DP replaces
   an impossible promise with an auditable parameter.
Derived: declare the stake and the residual; an absolute nobody can meet moves the model into the unnamed.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 140: a generating set must not contain what it produces (WATSON derived) (2026-11-29)
Fig 13 :41-50 mined: each member indivisible, remove one and something stops. Four differing rooms all
close negative; one agent true flag downgraded.
 - Axiom independence: primitivity certified by a countermodel, relative to background theory, logic and
   authored presentation; Hilbert splits the parallel axiom into a produced half and a primitive half.
 - Minimal sufficiency: coarsest likelihood-preserving partition; a produced statistic kept as a primitive
   adds variance without parameter information. Model-relative and fitted-family-relative.
 - Bases: genuine generator iff g is not in cl(S minus g); its complement is the Frattini non-generators.
   Minimality relative to equivalence and term order; a Gr"obner basis need not be minimal.
 - Sensor placement: primitive iff removal loses observability rank; minimality relative to structure and
   metric, cheapness mistaken for primitivity (modular Gramian trace).
Derived: test each member by removal and countermodel, not by cheapness or declaration. Flags downgraded.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 141: when the anchor is constitutive (WATSON derived) (2026-11-29)
Fig 2 :36-47 mined: an anchor is legitimate only when the question is constitutively about it; otherwise
an instrument wrong on axes it does not measure. Four differing rooms all close negative.
 - Patient-reported outcomes: the report is ground for the patient's own experience, a surrogate for a
   biomarker question, and an instrument for survival; sponsor authorship requires re-certification.
 - Human evaluation: human judgment is ground for quality-for-people; validation-then-replacement turns a
   metric into the anchor, and annotators share the system's assumptions.
 - Reasonable person: legitimate only with content fixed before the case and checkable outside the frame;
   court's own standards, exclusion of the parties and after-the-fact content are reversers.
 - Well-being: GDP is "not wrong as such, but wrongly used" for a question about lived experience; a scale
   authored by the measurer, adaptation and objective lists move the human anchor.
Derived: the anchor is a function of the question, not the instrument. Reversers named; none fired as receipts.
Circle unchanged.


## Automation run 142: decidability before search (WATSON derived) (2026-11-29)
Fig 6 :128-141 mined: could this have been reached at all, with the library as it stood, is answerable
before searching and returns a shape, not a name. Four differing rooms all close negative; one flag downgraded.
 - Static reachability: abstract fixpoint gives MAYBE/UNREACHABLE/UNKNOWN; only a sound over-approximation
   proof licenses the negative; a missing witness is silence.
 - Counterfactuals: a contrastive foil, minimal witness set and identifiability turn "what would have had
   to be true" into a check; otherwise it is an authored nearest world.
 - Retrosynthesis: 90.5% topological vs 30.5% verified solvability; a solve proves wiring, never capability.
 - Discoverability: ex ante and ex post are different information states; outcome knowledge is an
   unauthorised import that makes the unreachable look obvious.
Derived: unreachable is a verdict with a certificate, not a silence; narrow in effect terms, never name the
missing primitive. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 143: the frame transform needs a pose (WATSON derived) (2026-11-29)
Fig 1 :79-82 mined: the allocentric-egocentric map at one scale cannot be run without a pose and is
distinct from the between-scales round trip. Four differing rooms all close negative.
 - Spatial navigation: the pose is a 6-DOF SE(3) state with head direction as angular gain; without it
   an egocentric bearing has no world interpretation and the map collapses to a viewpoint-locked strip.
 - Physics: the pose is invariant coincidences plus a synchrony convention; covariance alone has no
   physical content and gauge vs real change is decided physically, not formally.
 - Pose estimation: the bootstrap loop — transform needs pose, pose needs correspondences; exit is an
   imported pinned anchor. "Certifiable" means convex-relaxation optimality, not Boolean NP verification.
 - Perspective-taking: the pose is an off-line recentred standpoint; egocentric projection collapses
   the transform to identity.
Derived: a frame change needs an anchored standpoint from outside the pair; it cannot self-bootstrap and
is not a scale change. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 144: alternation as source of recursion and randomness (WATSON derived) (2026-11-29)
Fig 13 :28-39 mined: alternation generates recursion and randomness; a compounding remainder is chaos and
discarded detail reappears as noise. Four differing rooms all close negative.
 - Chaos: compounding needs positive Lyapunov exponent, folding and re-injection; the logistic map's stable
   regime is the decay branch; one irregular trajectory without an exponent is not a receipt.
 - Deterministic randomness: a loop generates unpredictability only relative to a bounded observer (BBS,
   Goldreich-Levin — conditional); chaos PRNGs are broken by phase reconstruction and finite precision.
 - Alternation/recursion: two kinds generate what neither alone can; collapses when rules reduce to one,
   mu F equals nu F, or quantifier alternation goes flat (PH collapse — conditional).
 - Coarse graining: eliminated degrees return as Mori-Zwanzig noise plus memory, but the noise often encodes
   the chosen projection or prior; exact coarse graining can preserve full entropy production.
Derived: recursion and randomness are the same alternation seen twice, and noise is not always irreducible.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 145: split it rather than search (WATSON derived) (2026-11-29)
Fig 9 :3-5 mined: a non-shrinking disagreement with each rule working on a different subset is several
well-formed questions. Four differing rooms all close negative.
 - Wicked problems: formulation is solution, no stopping rule, good/bad not true/false; SSM builds one
   model per worldview and seeks accommodations; naive decomposition loses the mess.
 - Factorial interactions: a main effect is a marginal average; a non-stable one signals interaction only
   with a pre-specified contrast and held-out validation.
 - Multi-task: raw gradient conflict is not a signal; persistent negative transfer on held-out data and a
   concave Pareto front are.
 - Competing constraints: a tradeoff point carries two sensitivities; the right instrument is a Pareto
   front, not a scalar over incomparable objectives.
Derived: a partition signal must be split into independently checkable questions; a compromise or average
closes it without checking either side. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 146: install what can be violated (WATSON derived) (30 Nov 2026)
Fig 10 :14-19/:45-48 mined: a convention makes a defect statable and must not decide the outcome it reports.
Four differing rooms all close negative; one agent pair of true flags downgraded.
 - Falsifiability: an auxiliary relocates violation so the core is statable but unviolable; Popper's basic
   statements are conventionally accepted; withdrawn/paradox P-vs-NP claims are the same pattern at the complexity layer.
 - Conventionalism: a reporting convention is guided by experience; a belt absorbing every refutation turns it
   into a seat-authored constant.
 - Testable specifications: a checkable convention needs a reachable domain, a refuting atom, an external oracle,
   and a verdict not entailed by its syntax.
 - Linguistic convention: Lewis' alternative R' keeps deviation statable; prestige authority and observation-conformable
   rules define it away.
Derived: install what can be violated; a convention deciding its own outcome has stopped being a convention.
Flags downgraded to filters; reversers named; none fired as receipts. Circle unchanged.


## Automation run 147: the membrane is a filter with a direction (WATSON derived) (30 Nov 2026)
Fig 4 :19-35 mined: only methods cross up, only head starts come down, a recording of one occasion is the
reverser both ways. Four differing rooms all close negative.
 - Transfer learning: the procedure crosses up; copied weights are a head start consumed down; negative transfer
   is a failed relatedness premise, not a broken method.
 - Meta-learning: the kernel is the reapplicable operator, not the initialization; memorization on non-mutually-exclusive
   tasks ignores the support set and never runs the loop.
 - Curriculum/skill reuse: a macro is a head start only if it cheapens search on a new problem, not a replayed trajectory.
 - Case-based reasoning: what crosses is the characterised residual — derivation, rule, provenance, target-side check.
Derived: a recording carried upward looks like knowledge and replayed downward repeats a past success; only a
reapplicable method or a consumed head start crosses. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 148: the population and the ranking of what it produces (WATSON derived) (30 Nov 2026)
Fig 1 :4-5 mined: many agents, a shared library, and something that ranks what they produce; Fig 2 :31-47
supplies the independence condition. Four differing rooms all close negative.
 - Prediction markets: a price aggregates dispersed local knowledge only when trades are distinct instruments;
   a shared prior, a market maker, or endogenous resolution turns it into a recycled signal or verdict.
 - Crowd aggregation: independence is load-bearing; 9 correlated judges count as ~2 votes (n_eff <= 1/rho), and
   information cascades convert independent signals into one echoed pool.
 - Delphi: "specious consensus" when the only new input between rounds is other panels' answers; retained dissent
   and an external ground are what make it triangulation.
 - Judgment aggregation: Arrow's ranker is an authored constitution; the doctrinal paradox flips verdicts on
   identical judgments, and majority-imposed coherence on connected propositions authors the outcome.
Derived: many agents plus one shared report is one frame counted many times; a ranker that decides its own
outcome is a convention that has stopped reporting. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 149: identical architectures diverge by history and weighting (WATSON derived) (30 Nov 2026)
Fig 1 :18-26 mined: belief is formed from private history and inherited prior mixed by learnable w; two frames
with identical architecture diverge because histories and w diverge. Four differing rooms all close negative.
 - Bayesian weighting: w is a learnable prior/evidence gain (empirical Bayes, online precision), not architectural.
 - Motivated reasoning: "same evidence, different conclusion" arises from divergent priors, information diets and
   source trust without directional motivation; a bias label that renames a history is not a mechanism.
 - Polarization: Aumann's impossibility is purchased by the common-prior assumption; declaring one side irrational
   from divergence is circular; architecture only permits divergence.
 - Predictive processing: precision is learned w; identical data with different precision yields different percepts,
   while "any belief is free-energy minimization" is the unfalsifiability reverser.
Derived: architecture is constant and cannot explain divergence; locate it in history and weight, and demand an
independently identified w. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 150: the residual is the aim, not only the error (WATSON derived) (30 Nov 2026)
Fig 1 :30-40 mined: prediction is what the library says should happen given belief and action; belief is not
the observation; the residual between them is the aim, not only an error signal. Four differing rooms all close
negative.
 - Forward models: prediction generated from state and current command before observation, so the residual drives
   adaptation; reversers reverse-fit to the observed outcome or replay of past commands.
 - Kalman innovation: the prediction-measurement gap drives the posterior; gain is the confidence weight; belief
   is not the measurement; reversers forced gain, measurement-as-estimate, residual-as-noise.
 - Active inference: the future gap selects the policy, but the epistemic term is present by construction and
   descriptive FEP is unfalsifiable — the aim is chosen, not derived.
 - Model-based planning: prediction error is intrinsic reward only when the target is independent of the predictor.
Derived: the residual drives only while the prediction precedes observation and its target is independent.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 151: live mass and the leftover that may be greater than zero (30 Nov 2026)
Fig 1 :45-59 mined: live mass is the positive part of a slot's residual; a candidate term has a stated cost;
the leftover after it explains what it can may be greater than zero. Four differing rooms all close negative.
 - Exceedance: live mass is the signed positive excess; a symmetric score erases the mint/refuse distinction.
 - Surprise: surprise is signed positive per-slot residual; "no prediction error" is silence, not confirmation.
 - Unexplained variance: leftover=0 can be manufactured by fitting; a genuine leftover needs a pure-error
   benchmark and replication.
 - Hinge loss: the positive part makes only violating points live; a symmetric loss erases the idle set.
Derived: only the signed positive part is live, and leftover is a quantity in the bargain, never a threshold.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 152: the drive manufactures a gradient, not a milestone (30 Nov 2026)
Fig 5 :41-49 mined: when nothing is scoring, the drive seeks a large compressible gap, but its own output is
never a measure of success. Four differing rooms all close negative.
 - Curiosity RL: a manufactured gradient is useful only if its alarm can extinguish on ground (learning progress,
   ensemble disagreement); the trap is a self-referential non-extinguishing metric (noisy TV, entropy, fixed target).
 - Output vs outcome: a metric produced by the same machinery it certifies can rise without anything new; the
   third guard checks newness against a ground record, not the machine's own count.
 - Novelty search: divergent variety vs milestone; novelty relative to an archive, not the world.
 - Large and compressible: the joint MDL quantity — real per-slot mass plus a term whose cost and leftover beat
   the old unexplained length; one half alone fails (noise, overfitting, proxy mismatch).
Derived: the drive's target must be the same quantity the acceptance test scores, arbitrated by ground.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 153: the round trip measures what the coarser description cannot hold (30 Nov 2026)
Fig 1 :68-78 mined: going up (alpha) throws away detail for reusability; coming back (gamma) puts the abstract
result into a situation; the round-trip gap gamma-after-alpha measures what the coarser description cannot hold.
Four differing rooms all close negative.
 - Abstract interpretation: gamma-after-alpha is the upper closure operator; optimal vs precise; the gap is
   lost representational capacity, not truth.
 - Rate-distortion: the encoder/decoder distortion is the gap, zero only when nothing is compressed; a decoder
   tuned to its inputs can look faithful with poor distortion.
 - Lossless join: project to coarser schemas and join back; spurious tuples are the gap, empty iff retained
   intersection keys a piece; vacuous losslessness by keeping all attributes.
 - Coarse-graining: contraction of irrelevant directions is the gap and universality is reusability; an inverse
   fitted to the configuration it coarse-grained zeros the gap without recovery.
Derived: the round-trip gap is a measure of lost representational capacity, never a truth verdict, and is hidden
only by no coarsening or a reconstruction fitted to its input. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 154: the bond carries what the operands do not (30 Nov 2026)
Fig 12 :46-49/:94-102 mined: the typed relation between operands is not recoverable from them, the
arrangement is the substance, and a bond costs what it could have been (log in the bond vocabulary).
Four differing rooms all close negative.
 - Chemical isomerism: AgCNO fulminate vs cyanate — same composition, different bond, explosion vs quiet
   burn; Berzelius 1830; structure forced into notation.
 - Molecular graphs: the atom multiset is ingredient-only (C2H6O ethanol or dimethyl ether); the edge label
   is the missing half; dropping it lets WL/CFI merge non-isomorphic graphs.
 - AST operators: the internal node is a typed relation absent from the leaf multiset; symmetric bonds give
   k! spellings and one term (log k! overcharge), an operator set of size one has log 1 = 0 and no choice.
 - Syntax: bag-of-words collapses dog bites man with man bites dog; a labeled dependency arc carries what
   the token set does not; anagrams are the letter-level witness.
Derived: identity lives in the typed bond and arrangement, not the ingredient multiset, and the bond is priced
by the choices it forecloses. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 155: two currencies that do not add (30 Nov 2026)
Fig 12 :125-130 mined: bits price the description, actions price finding out whether it holds, neither
predicts the other, and summing them into one figure is the named error. Four differing rooms all close negative.
 - Logical depth: Bennett's depth is lexical (fix the description budget, then minimize derivation time);
   one significance bit can flip depth from incomputable to computable; Kt is the canonical sum reverser.
 - Generation/recognition: witness length prices only the description, not the existential search budget;
   Merkle O(m+n) vs O(mn), Barak-Mahmoody n vs Theta(n^2), Babai quasipolynomial GI.
 - Learning: teaching dimension |C|-1 with VC dimension 1 — a constant-size description, maximal query price;
   one counterexample settles a class; the illicit total cost adds bits to example counts.
 - Verification: a short property is cheap to write but state space explodes; soundness needs the whole space,
   so a budget-stopped run settles only the reached subset; coverage-as-proof is a reverser.
Derived: keep the two readings apart; small in one axis does not certify small in the other. Reversers named;
none fired as receipts. Circle unchanged.


## Automation run 156: every stratum has its own GM and Ground (30 Nov 2026)
User correction: do not split hairs. At every stratum the actors and the environment are unaware of who the
GM is or what decides the ground rules; every stratum has its own GM and Ground. Re-derived under that shape.
 - Savitch: PSPACE=NPSPACE equal closure does not invalidate either stratum's operation; the time analogue is
   not a theorem. The genuinely circular case is a bound authored inside NP then used as its own anchor.
 - Verifier independence: a hidden GM on another stratum is what makes soundness possible — the verifier
   cannot reconstruct what it checks. PCP/MIP/ZK implement seat separation, not circularity.
 - Calibration: hidden authorship makes the anchor unmovable by that stratum; constants rather than artifacts.
 - Negligible gap: a filter on the budget, not an equality verdict — but it does not invalidate the strata's operation.
Derived: hidden-ness is the mechanism that keeps the seat outside (Fig 10 :50-51) and the anchor unmovable
(Fig 2 :29-33); comparison across strata can only use what crosses down (Fig 4 :19-32) and returns a magnitude.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 157: lockstep pairs, no rank, crossing as change of role (30 Nov 2026)
Fig 13 :3-5/:33/:35-39 mined: no member of the pair is senior, crossing is a change of role not a step
upward, and neither kind generates anything alone. Four differing rooms all close negative.
 - Formal systems: soundness/completeness are converse directions of one bridge; I/E rules are justified,
   not deduced; reversers rank (model theory core), reduction (rules over axioms), shared-fact collapse.
 - Duality/adjunction: adjoints are conceptual inverses with opposite unit/counit; Galois correspondence is
   a fixed-point restriction, not a promotion; reversers hierarchy, one-side-foundational, same-evidence pair.
 - Biology: genotype/phenotype is a many-many lockstep pair; the central dogma is a division of labour;
   reversers one-way rank, its mirror inversion, and collapse to one shared fact.
 - Role swap: a role is a slot relative to its counterpart, so exchange is a rank-invariant permutation;
   reversers promotion reading, permanent senior member, and same-evidence agreement.
Derived: lockstep pairs are rank-free; crossing changes role, not rung, and shared evidence makes agreement
information-free. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 158: sealed equivalence as the stratum boundary (30 Nov 2026)
User-derived cadence correction: seals are the delimiters, rungs between two seals are one stratum with one
ground, and the same recursive step repeats at each scale. Four differing rooms all close negative.
 - Repeated seal: Savitch folds squaring-closed families at every space scale; strict space hierarchy jumps
   separate scales; log does not absorb its square, so L=NL stays an open seam.
 - Celestial: the two-body conic is the sealed unit and chaos is the compounded re-entering remainder;
   Kepler's laws are a description of the sealed case, Newton's law the ground.
 - Level irreducibility: a settled result becomes the atom for the next stratum; irreducibility is level-relative.
 - Unsealed time axis: the time hierarchy separates sizes within a mode but never det from nondet; strata
   are space-delimited; Williams's square-root-space bridge is a simulation, not a seal.
Derived: a seal closes a level and hands it up as an atom; unsealed intervals are not strata and suspected
seals are filters. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 159: bring a characterised residual, never the source (30 Nov 2026)
Fig 10 :50-51 mined: the seat carries a described gap, not the source that produced it; Fig 4 :22-26 only
methods cross up, only head starts come down. Four differing rooms all close negative.
 - Sufficient statistics: factorization f(x|theta)=g(T(x)|theta)h(x) is the seam; the statistic crosses, the
   sample stays; reversers wrong parameter, summary fitted to its own sample, T=X trivially sufficient.
 - Federated learning: the client update is a residual relative to the shared model; the source dataset stays;
   reversers gradient inversion (DLG, Geiping), guard tuned on protected data, local update replaying one occasion.
 - Residual diagnostics: a residual is already a per-slot transform; characterising it declares aspect, reference
   and provenance; reversers check fitted to its data, leak of source records, one occasion promoted to a method.
 - Differential privacy: the guarantee is a property of the mechanism, not the data; reversers membership
   inference and reconstruction (the round trip run backwards), epsilon tuned on protected data, synthetic replay.
Derived: only a characterised residual may cross; inversion back to its source dissolves the seam and the ground.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 160: the open price of refusal, and the missing instrument at C (30 Nov 2026)
Fig 1 :70-78 and the stratum-C instrument assumption mined together. Four differing rooms all close negative.
 - Logical negation: ¬ is refusal of a claim, not subtraction; the price is the open choice of what to negate;
   DNE/LEM/explosion are bought postulates. Reversers negation as absence, predeciding rule, zero-price claim.
 - Detection limits: a nondetect is silence indexed to instrument resolution (50% type-II error at the DL);
   failure to reject is not acceptance. Reversers nondetect as absence, limit authored from screened samples.
 - Refusal seats: a veto blocks rather than authors, silence is not assent, and the price is open scope choice.
 - Proof of absence: an absence claim is a witness only when checkable, whole-frame and frame-relative;
   budget silence is never a witness. Reversers budget silence as absence, impossibility assuming its object.
Derived: at C the instrument of refusal is missing, so silence stays a filter, never a verdict. Reversers named;
none fired as receipts. Circle unchanged.


## Automation run 161: how a sealed stratum generates the next (30 Nov 2026)
User question: EXPSPACE=NEXPSPACE with NEXP, EXP generates PSPACE=NPSPACE with NP, P and the log stack — why?
 - Padding: a seal transfers to another bound only as an opaque membership predicate re-spent at the new length;
   the growth rate is consumed; reversers collapse-by-scaling, language-changing padding, method-as-one-recording.
 - Bounded arithmetic: reflection packages a lower theory's soundness as a head start; the proof record does not
   cross the boundary; provability is not the fact.
 - Fixed-point towers: a fixed point settles relative to its lattice; its closed normal form becomes the next
   level's constant, which re-derives its own fixed point.
 - Effective theories: a sealed EFT is calculational closure, not ultimacy; matching is authored at the threshold;
   every level remakes its own fields; no top.
Derived: a seal generates the next stratum by handing down its method as a head start, re-derived at a new bound,
with the growth rate as loss. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 162: two states never bond — a structure must sit between (30 Nov 2026)
User correction: Fig 13's minimum set determines how the space-time question works. Four differing rooms all close negative.
 - Relativity: the metric is a two-slot structure composing across a space-state and a time-state; proper time
   and spatial distance are different projections; spacetime-as-one-substance is the reverser.
 - Dimensional analysis: space and time quantities are incommensurable; c converts units without making kinds
   identical; c=1 hides the structure and makes a member redundant.
 - Resource conversion: DTIME(t) subset DSPACE(sqrt(t log t)) is a third-term relation, not an equality; bits and
   actions are different units; summing them is the named error.
 - Adjunction: two independently defined sides related by unit/counit that live in neither; equivalence is only
   the fixed-point special case.
Derived: compositions cross the two kinds, never within one; a structure mediates; no rank. Reversers named;
none fired as receipts. Circle unchanged.


## Automation run 163: finite reach, computable closure, operational floor (30 Nov 2026)
User hypothesis from canonical Fig 13: L/NL as origin, composition chain computable by truth table/matrix, REMOVE
table load-bearing. Four differing rooms all close negative.
 - Decidable reachability: a closure answers membership in a fixed point before search and returns a shape, not a
   witness; finite generators keep reach finite while arrangements stay exponential.
 - Finite enumeration: a finite table is complete for the closure it spans, not over extensions; six members stay
   six, configurations explode (2^256, 5e13 order-9 semigroups).
 - Foundational floors: a base case is an operational stopping point, not an absolute origin; the seed is the seedline.
 - Independence minimality: "remove one and something stops" proves nothing idle, not completeness or no seventh.
Derived: reach over a finite closure is decidable and returns a shape; floor is operational; minimality is not
completeness. Reversers named; none fired as receipts. Circle unchanged.


## Automation run 164: brute-force the composition closure from the irreducible origin (30 Nov 2026)
User: prove origin by irreducibility not weak instruments; does space->spectrum lead to time; brute-force compositions.
 - Free algebra: finite basis fixed signature generates unbounded terms (Catalan) but no new operation; membership
   structural. Reversers term as new kind, basis containing its product.
 - Grammar: finite rules generate unbounded strings by reflexive-transitive closure; parser membership, no new
   terminal. Reversers string as terminal, rules adding symbols, membership by enumeration.
 - Chemical combinatorics: finite atom/bond vocabulary, unbounded molecules, no new element; isomerism same
   composition different substance.
 - No new kind: rejected continuum is a derivative smuggled in as primitive; composition rearranges kinds, a new
   kind requires import. arXiv:2602.10991 verifier preprint is uncertified, not a receipt.
Derived: brute force from the six yields 18 depth-1 pairings, reach 126/774/4662/27990 by depth 5, kinds stay six.
Origin proven by irreducibility (Fig 13 :41-44), not weak instruments. space->spectrum gives a distribution, not time.
Reversers named; none fired as receipts. Circle unchanged.


## Automation run 165: a closed reach cannot generate another frame's terms (30 Nov 2026)
User: can any of 27,990 compositions recreate the ledger or spine? Checked: NONE do; atoms stay the six.
 - Algebraic closure: generated subalgebra contains only signature-term values; foreign kind has no term.
 - Vocabulary incommensurability: primitives are the generating stock; interpretation imports a domain, not a primitive.
 - Translational incommensurability: a foreign kind needs a new lexicon (bilingual), not recombination; renaming smuggles.
 - Formal-system imports: conservative/definitional extension is an abbreviation; genuine import adds a primitive, debited.
Derived: closed reach cannot generate foreign terms; only an import moves the wall, debited against independence.
Reversers named; none fired. Circle unchanged.


## Automation run 166: machine as world, bounds as intrinsic pricing (30 Nov 2026)
User reframing: assume the Turing machine is the world/universe itself.
 - Universal physical computation: machine-as-world compatible only as frame-side ceiling; universe-as-TM reversal
   gives the ground a transition table, updates it, and treats simulation as world.
 - Intrinsic pricing: a bound is what the available bonds foreclose, priced by the process not the observer; two
   ledgers (bits/actions) stay separate.
 - Two currencies: space seals by revisitable counting; time steps consumed, cannot re-enumerate without spending.
 - Grounding a bound: a bound is a world feature only if it survives convention change and can be violated.
Derived: machine-as-world makes bounds intrinsic prices, held apart; no collapse into a computable frame. Reversers
named; none fired. Circle unchanged.


## Automation run 167: install what can be violated (30 Nov 2026)
 - Falsification: a claim installed by a violation slot fixed before the test; badge without slot is convention.
 - Saturated instruments: a clipped/pooled reading is channel failure, not a verdict about the ground.
 - Impossibility: a no-go quantifying over the whole closure returns a shape, not the name of a missing primitive.
 - Refutability of minimal basis: refuted from either side; if neither, indeterminacy is unresolved, not a verdict.
Derived: a bound earns standing by a violation slot; saturation is channel loss; unreachability is a certificate;
indeterminacy is the open case. Reversers named; none fired. Circle unchanged.


## Automation run 168: the lineage is the proof (30 Nov 2026)
 - Reproducible builds: derivation is constitutive identity, not documentation; hash attests content not route.
 - Model checking: closure decides reachability before search; typed verdicts witness/proof/UNKNOWN, timeout is not one.
 - Material provenance: identity is the formation lineage; isomerism shows composition alone cannot settle it.
 - Counterfactuals: a decision reports its flip as a shape, not the decision or the name of a held primitive.
Derived: the record is the term; reachability decided before search; identity is lineage; flip is a shape. Reversers
named; none fired. Circle unchanged.


## Automation run 169: underivable in principle vs unreachable at budget (30 Nov 2026)
 - Idempotent closure: search inside a closed reach is stationary by definition; failure carries no world information.
 - Metaframe limits: Godel/Tarski/Chaitin are structural and non-locative; neither names an atom nor licenses a separation.
 - Resource search: budget negative is a resource report unless a completeness certificate makes it structural.
 - Wrong atom: importing against a budget adds an unneeded atom; the wall moves only on contact with differing closure.
Derived: the two negatives issue opposite remedies; a wrong import is debited against independence. Reversers named;
none fired. Circle unchanged.


## Automation run 170: the guards are a product, the test is a bargain (30 Nov 2026)
 - Conjunctive gates: necessary conditions multiply; any zero nullifies, and zero output is underdetermined.
 - MDL: acceptance is a strict cost comparison; vacuous and one-occasion terms both tie the raw-data cost.
 - Absence of output: silence is ambiguous; a system must report its own guard state, not just its product.
 - One-occasion fit: a term keyed to its fitting occasion buys no compression; reusability drops the index.
Derived: guards multiply so silence is not malfunction; acceptance is a bargain, not a threshold. Reversers named;
none fired. Circle unchanged.


## Automation run 171: what certifies a seal — contact with a frame whose closure differs (30 Nov 2026)
 - Interactive proofs: IP=PSPACE and MIP=NEXP are structures relating two frame closures; only samples cross;
   soundness is the gap; the verifier gains access, no atom moves.
 - Derandomization: BPP=P is a suspected randomness-axis seal; premise and conclusion are equivalent in difficulty;
   the explicit hard witness is unexhibited (Kabanets-Cai hinge).
 - Average case: the ell-gap is a conditionally characterized seal, open in both directions; Pessiland is a world,
   not a verdict.
 - Oracles: constructed differing closures certify barriers on techniques, not world verdicts; algebrization is the
   same structure at finer resolution; oracle-ensemble agreement is refuted by the Boolean frame.
Derived: a seal moves only on contact with a frame whose closure differs, ranged against an anchor neither frame moves.
Reversers named; none fired. Circle unchanged.


## Automation run 172: the proof obligations for the open seals (30 Nov 2026)
 - Antichecker construction: non-uniform existence (min-max/counting, certifies only the poly(s) budget) vs
   explicit p-time generator (Open Problem 1). Reversers counting as construction, witness from stronger hardness.
 - EF provability: the premise pair (EF not p-bounded + S1_2 provability) is load-bearing; provability upgrades
   declared truth to EF-verifiable grounding and is the only route keeping the conclusion at EF. Room returned
   crosses_to_P_vs_NP=true - DOWNGRADED TO FILTER: double-conditional, exponent slack, and an unconditional
   version would already BE the separation.
 - Natural proofs: blocks constructive+large+useful truth-table properties; Williams shows constructivity
   unavoidable; Chow's discrimination is almost-natural, PRG-conditional - the canonical false circumvention.
 - Non-relativizing: one real crossing exists (NEXP not ACC0, uniform SAT algorithm reading structure oracles
   destroy, plus diagonalization) - but the class is far above the frontier, and at P/poly the needed property
   is what Razborov-Rudich block: shape necessary, not sufficient.
Derived: proof = import, constructible + EF-provable + barrier-evading. Reversers named; EF flag downgraded.
Circle unchanged.


## Automation run 173: constructing the antichecker generator (30 Nov 2026)
Four construction routes, one wall.
 - Hardness-randomness: chain of imports (E-hardness atom, XOR amplification, N-W design, PRG); for Q=SAT the
   imported hardness IS the wall; ell-gap = Impagliazzo's "finding hard instances is itself intractable".
 - MCSP: witness format real (MCSP* partial truth tables), but the import is the hard function; projections
   blocked; Levin reductions closed in Obfustopia.
 - Uniform refuter: per-algorithm refuters conditional; the closure-wide object IS the separation; sharp
   threshold: unconditional witnesses below n2, polynomial-size equivalent to breakthrough.
 - Learning: altitude brake (hard functions land above NP) and witness brake (learner = natural proof in a coat).
Convergence: all four hit the Kabanets-Cai wall - an efficient hardness-certifying test is an easy natural
property breaking PRGs. Witness and separation are the same object at polynomial size. Reversers named; none
fired. Circle unchanged.


## Automation run 174: the three remaining lines of work (30 Nov 2026)
 - Artefact line: explicit obstruction frontier is n^{2-o(1)}; n^2 is a certified cliff (equivalent to all
   polynomial sizes, E lower bounds and optimal PRGs) — a cliff-crossing, not an increment.
 - Quantitative line: inductive counting's census costs exactly the space it counts; at log, technique and
   bound coincide; below log closure provably fails; the classical route to separating L from NL is closed.
 - Cross-state line: P vs PSPACE is least constrained; the one frame whose closure differs (arithmetization)
   algebrizes and moved only a verification bound; QBF has no known succinct solution, so the existential
   shell SAT's antichecker needs is missing.
 - Bridging: the ACC0 template's three ingredients are unknown, degenerate at NP, or provably non-relativizing.
Derived: each line's wall is now certified — cliff, calibration identity, missing shell, blocked transfer.
Reversers named; none fired. Circle unchanged.


## Automation run 175: recursive siblings + the five remaining checks (30 Nov 2026)
 - Sibling hierarchy: realized triple-evading separations move circuit class UP (ACC0 -> ACC0 o THR ->
   E^MAJ o ACC0 o THR) only by moving uniform class DOWN (NEXP -> NQP -> Quasi-NP); the trade-off line
   never approaches the frontier. Blocked steps: TC0 (one-constant gap), THR o THR (equivalent to mining
   known lower bounds into algorithms). No cheaper import below ACC0 is realized anywhere (as of 2026).
 - Log stack: three proved seals (ladder strictness, SL=L, NL=coNL), four same-band open edges
   (L=NL, NL vs DSPACE(log2), NC1 vs L, NL vs P); relativization route UNDEFINED, not blocked
   (no faithful relativized NL); no constraint on the master seal either way.
 - Descriptive complexity: the route is P-vs-PSPACE in disguise (Abiteboul-Vianu); all inexpressibility
   tools work order-free where they never touch LFP vs PFP; phantom attribution (Sazeed) caught and corrected.
 - Tally oracles: route 6 retired as diagnostic - collapse proofs must be tally-relativizing, separation
   proofs must be non-relativizable-but-tally-realizing, and standard diagonalization provably cannot
   build the separator (Hemachandra-Rubinstein).
 - Mechanical: closure to depth 8 (6,046,614, x6, zero collisions, kinds six); sensitivity sweep on the
   corrected 76-world space certifies NO SECOND LEVER (A7 sole constructible lever); ledger 15/5/6 with
   the ell-gap row role-upgraded. Two classifier bugs found and fixed (spurious a2=>a4; serialization).
Circle unchanged.


## Automation run 177: the toy witness instantiation (30 Nov 2026)
 - First computed antichecker instantiation (per the small-n room: Lipton-Young is existence-only in the
   literature; later appearances are feasibility hypotheses). SAT_n over dense padded binary formula encodings,
   DNF proxy class, n in {7,8,10,12}: WITNESS leaves instantiated (anticheckers of 16-24 points against budgets
   of hundreds+), one COLLAPSE leaf (n=7 has a 3-term DNF for SAT_n - no antichecker possible there).
 - The printability gap MEASURED: printing cost exhaustive 2^n candidate sets against a poly(n^k) budget.
 - General circuits stay open even at toy n: exact minimum-circuit catalogs complete only at n=4 (Knuth,
   Seidler-Zeilberger, Krinkin 2026 SAT-certified), verified at n=5 - the wall is visible inside the toy.
 - Three bugs found and fixed in the toy code (empty-cover inversion; cover returned as boolean; sparse encoding).
 - Reversers standing: toy-n is not asymptotic evidence; DNF is not general circuits; solver hardness is not
   circuit complexity. Circle unchanged.


## Automation run 178: the import scenarios priced (30 Nov 2026)
 - EF frontier: nothing above constant depth; Frege quadratic; EF none and unprovable in PV1; the premise is
   downstream of NP!=coNP (correction to run 172's Cook-1975 line); every route contains a circuit lower bound
   (Pich-Santhanam Proposition 1 barrier + lose-lose).
 - E-hardness frontier: explicit record 4n-O(log n) over B2 (Mishra-Santhanam 2026); 5n is U2-only; Shannon's
   2^n/n existence unknown even for EXP; the O4 premise (2^{n^eps} in E) sits above every technique; no
   conditional route reaches it (Tell's ceiling).
 - Crypto: the OWF import is a superset premise, debited three ways (imports the conclusion + closure; wrong
   atom; technique confiscation). Relativization runs both directions.
 - Independence: no unprovability result for unrelativized P vs NP exists (unconditional or conditional); the
   indeterminacy case has one live program (bounded arithmetic forcing); an independence receipt is about the
   question, not a verdict, and carries almost-P=NP commitments (Ben-David-Halevi).
Derived: no discounted premises around the frontier - every import costs the wall it moves. Circle unchanged.


## Automation run 179 + integration beat (30 Nov 2026)
 - Recursive cut (depth 3): every leaf HELD / PRICED / OPEN; bottoms at the same four frontier-priced premises;
   cheapest edge exposed: NP != coNP implies EF not p-bounded - the complement-seal route, the only open row with
   a proved seal one notch away (quantitative missing step). Receipts form at toy scale from held atoms; next cut
   = complement seal on the time axis.
 - Configuration model corrected again: a8 => not a2 wired in (OWFs are a superset premise); 68/256; P=NP worlds 8;
   lever uniqueness survives (A7 sole itemized lever; A8 lever but debit eats the route).
 - vp-vnp artifact logged as an algebraic-frame import event (kernel pending, DEPRIORITIZED per user correction -
   different problem; no Boolean crossing claimed by the artifact itself).
Circle unchanged.


## Automation run 180: the complement seal on the time axis (heartbeat, 30 Nov 2026)
 - The census charges two currencies: the counter in space, the enumeration pass in time; complement closure
   holds exactly when the pass lands on the FREE resource - so the time-axis wall is structural, not quantitative.
 - The certificate-wall ladder stops one rung below the top: resolution/Res(k)/PC/CP/AC0-Frege proved exponential;
   Frege quadratic only; EF nothing - and not even a candidate family is known (Razborov 2023). NP = coNP IS the
   top rung (Cook-Reckhow).
 - The NO label has no witness at scale: an NP-verifiable antichecker contains a partial p-bounded proof system
   inside its own point set (Czerner et al.'s asymmetry, verbatim).
 - Lattice: NP = coNP with P != NP is the certificate-existence-vs-finding ell-gap; EXP = NEXP pays nothing at
   level 1 (DeKhtsar oracle); NP subseteq P/poly carries only advice and a Sigma2 collapse; FACTORING is relocated,
   not solved.
 - Toy: complement DNF 10/21/44 vs 6/14/32 at n=8/10/12 - the complement is larger even where held.
Circle unchanged.


## Automation run 181: cutting O1's interior dependency (heartbeat, 30 Nov 2026)
 - Structure leakage: certificate-easiness forces circuit-easiness ONLY for constructive certificates
   (width DP, propagation, syntactic classes - Ben-Sasson-Wigderson/Schaefer); existential certificates
   sit in the automatizability gap (Atserias-Muller: automating resolution NP-hard unless P=NP); Tseitin
   shows proof-hardness and circuit-hardness are ANTI-correlated in known families (resolution-exponential,
   NC1-easy, invariant-checked in P) - but invariants are per-family, no uniform extraction.
 - NO-selection naturality: the plain selection fails CONSTRUCTIVITY, not largeness (it is equivalent to
   hardness - 1-o(1) of the function cube; row-sparsity is input-cube density, a category error caught
   pre-integration); the greedy needs an NP oracle per step; the Chow escape exists but is PRG-conditional.
 - Usefulness under restriction: the leak only fires via uniform decidability of the region; per-point
   certificates are non-uniform and leak nothing; the restricted-NO design survives as open.
 - Verifier dimension (the beat's product): an IP-verified antichecker (sum-check on the arithmetized
   formula) DISSOLVES run 180's interior dependency - no static UNSAT certificates needed; the new gate
   is S1_2-provable protocol soundness (non-relativizing, seed-counting delicate); no source verifies
   antichecker labels interactively - a novel framing, ours.
Circle unchanged.


## Automation run 182: the new gate priced (heartbeat, 30 Nov 2026)
 - IP formalization: sum-check soundness formalized at S1_2+1-EXP / iEF (Khaniki FOCS 2024) - dearer in theory
   strength than the static gate but DISCHARGED (a theorem) where the static gate was the open top rung (NP=coNP);
   only the MA-soundness side; prover power is AKPS's named open problem.
 - NCI: the soundness content ALSO certifies seed-free in bare PV via the KPT covering-certificate form - a false
   claim forces a nonzero difference polynomial whose roots are enumerable over a poly field, so the covering map is
   p-time constructible; per-protocol (algebra-specific), not a class principle (class-level AM needs APC2).
 - Notch invariance: the notch is an AXIS (refuting a PV-computable surjection); its content IS hard-function
   existence (Jerabek 2004 equivalence; Krajicek 2021: under SAT in SIZE(n^d) tt IS a surjection) - the counting
   notch and the circuit lower bound are ONE WALL in two vocabularies; calibrated profile PV1 / APX1 / APC1.
 - Minimum randomness: the seed pool is the formalization budget; the deterministic endpoint is exactly NP=coNP
   (Goldwasser-Sipser verbatim); randomness is essential unless the collapse leaf holds.
Circle unchanged.


## Automation run 183: the Lean receipt layer (heartbeat, 30 Nov 2026)
 - Built: LeanReceipts (pure Lean core, 4.36.0) - the toy encoding formalized; two receipts kernel-certified:
   sat7_is_3termDNF (COLLAPSE at n=7) and antichecker8 (WITNESS at n=8, 3 points vs all 6561 subcubes);
   axioms: propext only. Bug chain fixed: parseLen's List.drop recursion fell back to well-founded
   recursion with sorryAx - the real reason kernel reduction failed; fixed by explicit fuel recursion.
 - Scope: kernel-certified TOY receipts; not a P vs NP receipt; the four premises stay priced.
Circle unchanged.


## Automation run 184: the kernel's edge and the dual-object edge (heartbeat, 30 Nov 2026)
 - Kernel edge measured: enumeration certification dies between 6,561 and 59,049 list-steps in our encoding;
   four theorems kernel-certified (sat7, antichecker8, sat10, A8_dies_at_s2); budget failures are not falsifications.
 - Non-existence verdicts need DUAL objects: LP-dual packing measures / Farkas multipliers / hard distributions /
   LRAT refutations, each polynomially kernel-checkable; the subcube-cover dual for the 16-point instance is at
   most 16 rationals plus linear checks.
 - Certificate-easy NO families exist (FKO/GKM) but no technique certifies circuit-hardness of any of them; the
   restricted-NO window's price is at least the concrete-hard-instances problem.
 - The invariant-extraction gap IS NP-cap-coNP vs P (factoring's home); no uniform extraction theorem exists;
   the withdrawn parity-games claim is the live failure-mode receipt.
 - Two room flags (constructs_set_A=true contradicting their own text) DOWNGRADED per reverser_flag_notice.
Circle unchanged.


## Automation run 185: the first proof-certified receipt (heartbeat, 30 Nov 2026)
 - canonical_antichecker: for every k, every 1-term DNF pattern of length k+4 errs on one of the three
   canonical points - proven by case analysis (five miss-cases + the covering case), NO enumeration;
   axioms propext + Quot.sound. Subsumes every per-n antichecker receipt (the n=12 bad_alloc casualty included).
 - The proof-engineering ledger: NOT-FALSE needs n>=4 (FALSE is two bits); every parser arm must fire on
   CONCRETE heads (Nat literals never become succ-terms under simp's reducible matching) - so the points are
   stated as four-head lists with no arithmetic and the fuel stays a +1-chain.
Circle unchanged.


## Automation run 186 completion: the memory axis circumvented (30 Nov 2026)
 - The n=12 WITNESS receipt KERNEL-CERTIFIED via chunking: 32 independent chunk-theorems of
   2^15 = 32,768 balanced checks each (the n=10-passing memory profile), the final receipt the
   conjunction of the 32 chunk propositions (And.intro over the chunk proofs - nothing re-evaluated);
   32 x 32,768 = 2^20 covers all 3^12 patterns; axiom footprint propext only; build 1460 s.
 - The bug chain en route: the generator wrote the module-docstring closer as -} instead of -/
   (the comment swallowed all 16 chunk theorems - unterminated at EOF) and the import regressed to
   the retired Basic module - both fixed.
 - The kernel's three limit axes, each now circumvented or measured: DEPTH (balanced certificates),
   MEMORY (chunking), TIME (the remaining axis - the n=12 chunks took 1460 s; scaling further is
   time-limited).
Circle unchanged.


## Automation run 186/187: rung two of the ladder (30 Nov 2026)
 - The 5-point antichecker A5 vs ALL 2-term DNFs at n=8, certified by the DUAL certificate at the
   Python ground: the 6,561-cube scan verifying M=1 (the maximum admissible-cube ON overlap is one;
   every subcube avoiding the two OFF points covers at most one ON point), the total mass 3 > 2 -
   no 2-cover by weak duality. The geometry per pair: a cube covering two ON points contains an OFF
   point (the differing positions force the any-literal whose neighbors match the OFF bits).
 - The Lean proof deferred with the claim honestly sorry-marked in Challenge.lean (the 8-level
   nested case trees are formulaic; the generator noted for the next iteration).
 - The ladder: rung 1 PROVEN (canonical_antichecker, kernel); rung 2 Python-certified; rung 3
   (the 24-point set + 3-cube duality) next; the top rung priced at the frontier.
Circle unchanged.


## Automation run 189: rungs two and three kernel-certified (30 Nov 2026)
 - Rung two PROVEN in Lean (Rung2.lean): receipt_rung2 : ReceiptRung2, axioms [propext,
   Quot.sound]. The machinery: Pointwise3 (the pointwise triple-relation inductive) +
   stepSat (the per-position fact) + geo_gen (one induction, no hypothesis threading) +
   the 8-case pigeonhole. The dual certificate: M=1, mass 3 > 2.
 - Rung three EXTRACTED (Python ground) and PROVEN in Lean (Rung3.lean): the 6-point set
   A6 = A5 + a3='10101000' vs ALL 3-term DNFs at n=8; M=1 over all 6,113 admissible
   subcubes, mass 4 > 3; the 4/3 pigeonhole generated programmatically. receipt_rung3,
   axioms [propext, Quot.sound]. The plan's 24-point estimate superseded (6 points suffice
   at the errs[0] rule). The 5-point predecessor still admits the 3-cover - the rungs are
   coherent (each set killed by the next budget).
 - The ladder: rungs 1-3 PROVEN; rung 4 next; the top rung priced at the frontier. The
   rungs do not stack into a Boolean receipt (the sharp-threshold fact stands).
Circle unchanged.


## Automation runs 190-192: rung four proven, rung five proven, the n=8 ceiling certified (30 Nov - 1 Dec 2026)
 - Bug 7 (found, fixed, retracted): max_patterns_avoiding's leftmost-star-first recursion
   enumerated only prefix-ordered patterns (16 of 5,921 admissible at n=8 with 3 off points),
   producing a false WITNESS verdict at rung 4. The hand-verified 4-term DNF
   [*1******, 10000000, 10100100, 10101000] is correct on the premature 8-point set. Rungs 1-3
   receipts unaffected (complete-scan certificates). Fixed to the complete 3^n enumeration.
 - THE LP/MILP PIVOT: the brute backtracking was killed at 44 CPU-minutes; replaced by the
   fractional-packing LP (max sum(w) s.t. every admissible cube carries weight <= 1) - nu* > s
   certifies WITNESS by weak duality AND yields the dual weight vector in one solve; the
   integer-cover MILP handles the continue-case. scipy HiGHS.
 - RUNG FOUR PROVEN (Rung4.lean): receipt_rung4, axioms [propext, Quot.sound]. The 10-point
   certificate subset (5 pairwise OFF-separated ON points + 5 OFF points); nu* = 5 > 4 with
   integral weights; the generated 5-points/4-cubes pigeonhole.
 - RUNG FIVE PROVEN (Rung5.lean): receipt_rung5, axioms [propext, Quot.sound]. The 10-point
   certificate subset (6 pairwise OFF-separated ON points + 4 OFF points); nu* = 6 > 5. The
   rung-5 separated set is NOT nested in rung 4's - the invariant is the packing number
   alpha >= s+1 of the co-coverability hypergraph.
 - THE MOVE-2 SEQUENCE: 3, 4, 5, 6 - the dual weights integral at every rung; the certificate
   at rung s is (s+1) mutually OFF-separated ON points.
 - THE n=8 CEILING (Rung6.lean): the greedy at s=6 rebuilt the 32-point set and the MILP found
   a 6-term DNF correct on ALL 256 inputs ([01******, 1*101000, 10*001**, 100*****, 1110001*,
   11101*00]). receipt_collapse8, axioms [propext] alone. WITH receipt_rung5: the minimum DNF
   size for SAT_8 is EXACTLY 6 - the fixed-n ladder terminates from both sides, as the
   certified per-k trichotomy predicted.
 - THE LADDER STATE: n=8 COMPLETE (WITNESS s=1..5, COLLAPSE s=6); the n=10 window next (the
   min DNF there is 13); the general-s program's Move-3 induction candidate: the separated-
   packing number grows by at least one per rung.
Circle unchanged.


## Automation run 194: the n=10 ladder COMPLETE - the fractional transition found (1 Dec 2026)
 - The LP/MILP campaign ran the FULL n=10 ladder: WITNESS s=1..12 (the sets 11 to 90 points,
   ON/OFF 10/1 to 57/33), COLLAPSE at s=13 - the MILP re-derived the 13-term DNF independently
   (matching the recorded receipt10). THE MINIMUM DNF SIZE FOR SAT_10 IS EXACTLY 13 (both
   sides: the s=12 WITNESS at the 90-point set bounds below; the 13-term DNF bounds above).
 - THE MOVE-2 FINDING: the dual weights are INTEGRAL through s=11 ({2,3,...,12} - the
   separated sets exactly (s+1) at every rung), then FRACTIONAL at s=12: nu* = 12.5 (the
   separated set only 7 points of weight 1). The transition from integral to fractional duals
   is the boundary of the simple (s+1)-separated certificate. The weak-duality certification
   is unaffected (nu* = 12.5 > 12), but the Lean form of the s=12 receipt needs the rational-
   weight mass argument.
 - The campaign validated the pipeline at 3^10 = 59,049 patterns per step and the per-k
   trichotomy at a second problem size: WITNESS s=1..12, COLLAPSE s=13.
Circle unchanged.

## Automation run 210-211: the s=12 WITNESS receipt ground-certified; the site's CSS-integrity defect fixed (heartbeat, 2 Dec 2026)
 - THE RECEIPT (no_correct_12_dnf, ScratchS.lean, THIRTEEN receipts now kernel-certified):
   no 12-term DNF of length-10 terms is correct on A12w - the 51-point weighted certificate
   (18 weighted ON + 33 OFF) of the s=12 WITNESS at n=10. The mass-argument: any correct
   12-term DNF covers all 25 scaled weight; each term carries load <= 2 (the scan-certified
   bound); 12 x 2 = 24 < 25 - False. THE FIRST FRACTIONAL-REGIME RECEIPT: the certificate
   kind is the weighted/fractional form (nu* = 12.5, the dyadic weights scaled by 2) -
   Stratum II's first certified rung.
 - PROVENANCE: the certificate from record/data/rung12_certificate.{json,txt} (the LP dual,
   run 195's solve); the scan (allW12, the 32 chunks, ReceiptRung12w) in Rung12w.lean; the
   assembly (the foldl-kit, the union-bound covered_le_sum, the bridging, load12_le_2,
   coveredW12_eq_25, no_correct_12_dnf) in ScratchS.lean. Axioms: [propext, Quot.sound]
   (+ Classical.choice on two theorem-tops, pulled cosmetically by simp-normalisation over
   decidable propositions - eliminable, hygiene queued).
 - SHAPE_ANALYSIS: the receipt's shape is the mass-inequality: the per-term load-bound (the
   scan's certified ground) TIMES the term-count (12) versus the total weight (25). The
   defect-ledger (runs 195/207/208/210): the scan-offset bug (3^fuel vs 2^fuel) and the
   char-truthiness bug (the certificate rendered as placeholder-points) were both found by
   the kernel's own failures - the certification-layer caught its own translation errors.
 - REVERSERS: (i) a certificate with a pattern of load > 2 not erring on an OFF point would
   break the chunk-certification (the kernel would refuse the rfl); (ii) a 12-term DNF
   correct on A12w would refute the receipt directly; (iii) the Classical.choice-elimination
   would strengthen the footprint to [propext, Quot.sound]. None fired; the receipt stands.
 - THE SITE-INTEGRITY DEFECT (run 211): the local assets/pvnp.css was STALE (Nov 30) - the
   publish pipeline synced the repo-docs copy but never the local assets-copy - every
   late-file rule (the rail-links, the pills, the banner, the width-fixes) was dead in the
   LOCAL renders (the huge octocat-icons, the unstyled-pills, the stacked banners from the
   import-time re-injection). FIXED: the dedup in inject_nav + the local-assets sync in
   publish_repo + the sized-SVG attributes. VALIDATED in the browser: the SVG 320 elements
   (withRoot) / 0 outside labels (getBBox, canvas + 1px) / 0 console errors / the icons
   render at 13px / one banner per page (all ten pages verified). The L2-ledger cells
   unchanged (10 thesis classes, 725 imported closures - the toy-receipts are not
   literature and do not enter the ledger).
 - Scope: kernel-certified TOY receipts; not a P vs NP receipt; the four premises stay
   priced. Circle unchanged.
