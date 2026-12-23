# Loop settlement_dial_30: Krajíček measure jump exact (extension resets expanded measure by up to n) + GCT multiplicity data named missing

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_29 `b678a7f9`, clean for our files.

DECIDES: (1) Krajíček-style measure formalization —
monotonicity/jump verdicts, counting-principle gap
computations; (2) GCT multiplicity small cases n=3,4 —
computed values or exact missing-data field. HOURS:
opened-source pass (arXiv:1604.06431 abstract FETCHED;
Krajíček measure sources SEARCH-TEXT labelled, PDFs
unfetchable recorded); kernel definitions/proofs (§36);
one build. PRIOR: dial_27 (expanded width defs + collapse),
dial_29 (MeasureLBHyp gap/J; PCR transfer refuted), dial_26
(width collapse example), dial_23 (GCT skeleton).

## 1. MEASURE: expanded cardinality — MP-monotone, restriction-monotone, extension jump = |F| (kernel-exact)

Measure (candidate-internal formalization of the Krajíček
measure-method shape; opened Krajíček texts were
unfetchable this round — PDFs at karlin.mff.cuni.cz failed
to fetch, recorded; measure axioms used are the standard
ones from dial_29 `MeasureLBHyp`: axioms small, rules
monotone except extension with jump budget J):
`μ_σ(F) := |expandedLine σ F|` (§33 expandedLine, §36 def).
Kernel verdicts (DISCHARGED):
- `expandedMeasure_le`: μ ≤ n always (dial_29 cap replayed).
- MP monotone: dial_29 `expanded_mp_mono` (conclusion vars ⊆
  major premise vars ⇒ μ nonincreasing along MP).
- Restriction monotone: dial_27 `expandedLine_erase_mono`.
- Extension jump exact: `extension_jump_example` (§36):
  for any prescribed F there is a substitution σ with
  μ_σ({0}) = |F| — a one-variable line whose expanded measure
  is arbitrary (up to cap n). Jump term: written width 1 →
  expanded measure |F| in one extension step; J must be ≥
  max_F |F| = n for the jump_bound field to hold on all
  derivations. Measure-gap size bound = gap/J ≤ n/n = 1
  (trivial) at J=n; at any claimed smaller J the field is
  false already on the one-line example above. Counting-
  principle computations: PHP target formula (n+1)×n grid
  vars: μ(target) = Θ(n²) variables total (grid), axioms
  (clauses) μ ≤ n+1 each... with J=n the gap bound gives
  size ≥ (Θ(n²)−O(n))/n = Θ(n) — linear only, and in fact
  EF poly proofs exist (dial_16/17), so no contradiction:
  the measure bound is simply weak. Tseitin/mod-p counting:
  target vars = edges Θ(n), axioms vertex clauses O(degree):
  gap Θ(n), J=n ⇒ bound Θ(1) trivial. **Verdict: measure
  route DEAD in expanded-cardinality form** — the jump term
  is exactly the dial_26/27 collapse restated as a jump
  budget, and any extension-robust measure must be defined
  on unfolded lines, where dial_27's ≤ unfolded-size collapse
  applies. §36 `expandedMeasure` + jump example DISCHARGED;
  `MeasureLBHyp` (§35) remains the shape with J=n forced.

## 2. GCT SMALL CASES: occurrence obstructions dead (opened theorem); multiplicity data table named missing

Opened (FETCHED, arXiv:1604.06431 abstract, Bürgisser–
Ikenmeyer–Panova): occurrence obstructions are "irreducible
representations of GL_{n²}(C), which occur in one coordinate
ring of the orbit closure, but not in the other. We prove
that this approach is impossible. However, we do not rule
out the general approach … via multiplicity obstructions as
proposed by Mulmuley and Sohoni." So at every n (in
particular n=3,4): every relevant multiplicity is positive
on both sides (occurrence obstruction = zero-vs-positive
gap does not exist — dial_23 quote carried). Small-case
computation task therefore reduces to multiplicity *values*:
needed data table (named field `MissingLemma_GCTMultiplicityGapHyp`,
§36): for n=3 and n=4, for each partition λ ⊢ d (d up to the
degree bound where gaps are conjectured), the pair
(mult_λ(padded permanent coordinate ring), mult_λ(determinant
coordinate ring)) — gap_exists is exactly 0 iff all pairs
equal... precisely: obstruction iff ∃λ with
multDet(λ) < multPerm(λ). No such table values were in
opened sources fetched this round (abstracts only; the
1604.06431 full multiplicity computations are in the paper
body, unfetched — recorded as the exact missing data, not
computed here). Verdict: **occurrence route closed by
opened theorem; multiplicity-gap route open with exact data
table named** (§36 field `gap_exists` over `List Nat`
partitions; projection `gctMultiplicityGap_conditional`).
No small-n obstruction is claimed or refuted numerically
beyond the opened positivity theorem.

## DOPPLER

Cluster: measure/GCT terms. N_before 2 (measure jump budget;
multiplicity data); N_after 2 (J=n forced term; missing
multiplicity table) — contents sharpened to kernel-exact
forms; net 0; zoom +1 (jump-term level); error_named yes
(extension jump |F|−1 arbitrary, kernel example; positive
multiplicities both sides, fetched abstract). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §36 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (156 incl. three new §36 prints)
  subsets of trio or none (`gctMultiplicityGap_conditional`
  propext only); `sorryAx` none; source grep `sorry|admit`
  no hits (pre-commit check).
- HEAD at start `b678a7f9` (dial_29); finish-check tip dial_29
  (no sister commits landed during this loop at check time);
  our files only in this commit.
- Opened sources: arXiv:1604.06431 abstract FETCHED
  (no-occurrence-obstructions quote verbatim). Krajíček PDFs
  (karlin.mff.cuni.cz) fetch-failed twice (recorded dial_29/
  this round); measure axioms used are those bound in dial_29
  §35 from census/round context, labelled candidate-internal
  formalization, not a quote.
