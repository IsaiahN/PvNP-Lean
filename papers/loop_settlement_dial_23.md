# Loop settlement_dial_23: settlement-route diversity — proof complexity, GCT, monotone, SETH implication skeletons (opened sources)

Scope: Tier C frontier link + settlement-route diversity.
No P=NP/P!=NP claim anywhere below. HEAD at start: dial_22
§28 present uncommitted in tree (built jointly this round),
dial_21 `7e8751dd` last commit. Provenance grades: FETCHED =
full page opened this room; SEARCH-TEXT = search-return body
text, not independently fetched (labelled per quote).

DECIDES: for three non-estimator routes (proof complexity,
GCT, other): the exact implication shape that would settle
(Route A poly SAT / Route B SAT∉P/poly per census), current
best-known bounds from opened sources, and the named missing
theorem per route. Formalized in Lean §29 as conditional
skeletons only.

## 1. PROOF-COMPLEXITY ROUTE (Cook–Reckhow / Krajíček program)

Implication graph (opened):
- Cook–Reckhow (SEARCH-TEXT, arXiv:2312.08163 abstract):
  "NP = coNP (and hence P = NP) iff all propositional proof
  systems have hard sequences of tautologies that require
  superpolynomial proof size" — i.e. ¬∃ p-bounded proof
  system ⇔ NP≠coNP. A lower bound against *every* system
  (M6) settles NP≠coNP hence P≠NP (Route B shape); a lower
  bound against one system (EF) does not.
- Pich–Santhanam 2023 direction (FETCHED via Arteche et al.
  abstract, arXiv:2405.02232): formalizing a connection
  EF-hardness → circuit hardness "would imply the
  breakthrough separation NEXP ⊄ P/poly, as recently
  observed by Pich and Santhanam (2023)".
- Arteche–Khaniki–Pich–Santhanam, ICALP 2024 (FETCHED
  abstract): conditionally for Krajíček's iEF: "if iEF
  proves efficiently the standard derandomization assumption
  that a concrete Boolean function is hard on average for
  subexponential-size circuits, then any superpolynomial
  lower bound on the length of iEF proofs implies
  #P ⊄ FP/poly (which would in turn imply, for example,
  PSPACE ⊄ P/poly)" — via formalized sum-check soundness.
  So the usable implication is: (iEF superpoly LB) +
  (iEF-efficient derandomization hardness) ⇒ #P⊄FP/poly
  ⇒ PSPACE⊄P/poly (Route-B-grade milestone, not full
  Route B literal P≠NP without further transfer §29 field).
Ground test (most promising family, per dial_17 §3): EF
lower bounds currently known are for weak systems
(Resolution/AC0-Frege exponential bounds classical; Frege
superpolynomial open; EF superpolynomial open — no opened
source this room states an EF superpolynomial lower bound
for any explicit family; SEARCH-TEXT Simons slides list
"EF lower bounds ⇒ P≠NP" as conditional implication, not
result). Exact missing theorems: `efLB` (superpoly iEF/EF
proof-size lower bound for explicit tautology family, e.g.
circuit lower-bound tautologies ||φ||_n of Pich–Santhanam)
and `simLemmas` (iEF efficiently proves average-case
hardness of a concrete function + sum-check formalization
at the needed parameters). §29 `ProofComplexityRouteHyp`
binds exactly (efLB, simLemmas → SepTC0-shape conclusion;
the #P⊄FP/poly landing form is the paper-level claim of
Arteche et al., skeleton grade here is the TC0 separation
shape — scope recorded, not overstated).

## 2. GCT ROUTE (Mulmuley–Sohoni program)

Shape (SEARCH-TEXT, arXiv:1911.03990): occurrence
obstructions are partitions λ with
`mult_λ C[perm_n] > 0 = mult_λ C[det_n]` (multiplicity in
coordinate rings of orbit closures, padded permanent vs
determinant); existence of occurrence obstructions for all
large n would prove VP≠VNP (determinant vs permanent
separation in algebraic complexity), thence circuit lower
bounds for permanent — an intermediate separation, not
literal P≠NP without further transfer (permanent ∉VP
does not by itself give SAT∉P/poly). Status (SEARCH-TEXT,
arXiv:2311.17019): "all relevant λ have strictly positive
d_λ, so occurrence obstructions are not sufficient to prove
Mulmuley and Sohoni's conjecture" — multiplicity gap
(d_λ > 0 with growing gap) is the needed strengthening;
no multiplicity obstruction with required bounds is opened
as proved. §29 `GCTRouteHyp` binds (obstruction,
paddingLemmas → ¬∀ memNEXP→memPPoly) as the conditional
shape; both premises open. Honest scope: even landed, GCT
gives VP≠VNP-grade separation; the Route-B landing needs
the padding/transfer lemmas as named fields, not automatic.

## 3. OTHER ROUTES SWEEP (opened only)

- Monotone circuits (SEARCH-TEXT): Razborov 1985
  superpolynomial monotone lower bound for clique/matching;
  Cavalar et al. 2025/STOC: "Match requires monotone
  circuits of size at least 2^{n^{1/3−o(1)}}... gap between
  general and monotone circuit complexities is exponential"
  (matching ∈ P). Implication: monotone LB does NOT imply
  general LB (exponential gap is the refutation of any such
  transfer in general); route settles nothing for SAT
  general circuits. §29 `MonotoneRouteHyp` concludes only
  against the monotone predicate.
- Fine-grained / SETH (SEARCH-TEXT): SETH := ∀ε>0 ∃k:
  k-SAT has no O(2^{(1−ε)n}) algorithm (lecture-note quote).
  SETH is an assumption (implies OV/3SUM-style hypotheses
  per notes); falsifying SETH gives faster SAT algorithms
  but still exponential — neither Route A (poly) nor B
  (lower bound) follows. §29 `SethRouteHyp` binds
  seth → speedupFalse shape only.
- Communication complexity: not opened this room beyond
  banked dial_16 context (no new quote); recorded as
  NOT-OPENED (no claim), next-round candidate only if a
  specific implication (e.g. log-rank style) is sourced.
- Shannon/Lupanov expansion: classical exact representations
  (2^n/n size upper bounds) — no separation implication
  opened; NOT-OPENED this round.

## DOPPLER

Cluster: route-diversity terms. N_before 3 (EF route, GCT
route, other-routes sweep); N_after 3 (efLB+simLemmas field
pair; obstruction+padding field pair; monotone-gap scope
term) — contents sharpened to exact premises, count
unchanged; net 0; zoom +1 (implication-graph level);
error_named yes (occurrence-obstruction insufficiency quote;
exponential monotone gap quote). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §28+§29 jointly (first joint build; §28 was
  appended in dial_22 round but unbuilt/uncommitted until now —
  this commit lands both sections and both records).
- Axioms: all `#print axioms` (131 incl. §28 two + §29 four new
  prints) subsets of trio or none (`nexpNpTransfer_conditional`,
  `cookReckhowForall_conditional` axiom-free); `sorryAx` none;
  source grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `266bad90` (sister tip; dial_21 `7e8751dd`
  beneath); finish-check tip in room report.
- Opened sources: arXiv:2405.02232 abstract FETCHED (Arteche
  et al. ICALP'24); DROPS CCC'23 abstract FETCHED in dial_09
  (reused); GCT/monotone/SETH quotes SEARCH-TEXT labelled in
  text; Simons PDF and Landsberg survey fetches FAILED this
  round (recorded, not relied on). No new numerics.
