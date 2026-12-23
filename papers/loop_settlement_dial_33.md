# Loop settlement_dial_33: algebraic span measure dead (jump |F|−1, cap n+1) + GCT n=3 values unverified-only (Kronecker diagnostics computed, border formula missing)

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_32 `c8e760c5`, clean for our files.

DECIDES: (1) algebraic span measure for EF — jump/cap/gap
exact terms; (2) GCT n=3 multiplicity verification attempt
from opened formulas. HOURS: kernel definitions/proofs (§39);
Murnaghan–Nakayama character computations for S₆ Kronecker
coefficients (recomputed, dims validated); opened-source
pass (Hexagon PDF sign-in gated — abstract only, recorded).
PRIOR: dial_29 (MeasureLBHyp gap/J), dial_30 (expanded
cardinality jump), dial_32 (subfunction count jump), dial_31
(GCT body fetched, values missing).

## 1. ALGEBRAIC SPAN MEASURE: extension jump |F|−1 exact — dead with dial_30/32 family

Measure (§39): `algMeasureExp σ F = |expandedLine σ F| + 1`
— in the Finset-line encoding, nested AND subformulas of an
expanded line are linearly independent evaluation vectors
(prefix ANDs are triangular under inclusion), so span
dimension = |expanded vars| + 1 (candidate-internal
identification, stated for the AND-line encoding; general
formula trees are not represented in this encoding — scope
limit recorded).
Kernel verdicts (DISCHARGED):
- `algMeasureExp_le`: cap ≤ n+1 always.
- `algMeasure_mp_mono`: conclusion ≤ major premise
  (expanded_mp_mono dial_29 + add_le_add_right).
- `algMeasure_extension_jump`: ∃σ, μ_σ({0}) = |F|+1 for any
  prescribed F (σ constant F; singleton biUnion = F):
  written measure of {0} is 2, jump = |F|−1, arbitrary up
  to n−1 at |F|=n.
Gap computation: counting-principle target (all-vars line)
μ = n+1 (cap attained), axiom clauses μ = width+1 ≤ n+1:
gap ≤ n − width ≤ n; jump budget J ≥ n−1 forced by the
jump example ⇒ gap/J ≤ n/(n−1) ≈ 1. **Dead**: no superpoly
gap is possible in this encoding (cap n+1, jump n−1 — same
ratio wall as dial_30 expanded cardinality, now kernel-
proved for the span variant). The Krajíček triple
(small cap + small jump + large gap) remains missed at
every candidate tested (dial_29 semantic, dial_30 expanded
cardinality, dial_32 subfunction count, dial_33 span):
extension steps break exactly one leg of any triple.
§39 `MissingLemma_AlgRankMeasureHyp` (cap_le/jump_bound
fields) retained as shape; J=n−1 forced by jump example
instantiation (any J < n−1 field is false on that example).

## 2. GCT n=3: candidate λ not named in opened Hexagon text; ordinary Kronecker diagnostics computed (no 6 found); border formula missing from opened text

Fetch outcome: Hexagon PDF sign-in gated (recorded);
abstract (fetched dial_32) claims "explicit gaps in every
size at least three" and "the cubic example of Landsberg,
Manivel and Ressayre, six against five" without naming the
partition λ or degree d in the fetched text. Independent
computation (this room, Murnaghan–Nakayama characters for
S₆, dims validated against hook-length values
1,5,9,10,5,16,10,5,9,5,1): ordinary Kronecker coefficients
k(λ,λ,λ): (2,2,2)→1, (3,3)→0, (4,2)→2, (3,2,1)→5,
(6)→1, (1⁶)→0; mixed k((2,2,2),(3,3),(3,3))=1. No candidate
tested gives 6; the (3,2,1) value 5 matches the "five" side
only coincidentally at ordinary-Kronecker level. Border
multiplicities multDet₃(λ)/multPerm₃(λ) are *symmetric
rectangular* Kronecker coefficients (BIP dial_31 fetched:
K_n(λ) ≤ k_n(λ), equality form not in fetched text) — the
formula converting ordinary Kronecker data to border
multiplicities is the exact missing opened datum.
Verdict: **insufficient opened data** — Hexagon 6-vs-5 claim
remains UNVERIFIED grade (AI-generated, unchecked, dial_32
provenance), no λ identified, no verified computation
possible from fetched formulas alone.
`MissingLemma_GCTMultiplicityValuesHyp.values_at_n3` (§38)
and `MissingLemma_GCTMultiplicityGapHyp.gap_exists` (§36)
stand as the sole named fields; occurrence route remains
closed (BIP Thm 1.4, dial_31). No P=NP/P!=NP claim.

## DOPPLER

Cluster: span-measure/GCT terms. N_before 2 (span-measure
viability; n=3 values); N_after 2 (jump |F|−1 kernel term;
missing symmetric-Kronecker formula term); net 0; zoom +1
(measure invariance level); error_named yes (jump example
DISCHARGED; Kronecker table computed, no 6). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §39 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (170 incl. four new §39 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `c8e760c5` (dial_32); finish-check tip dial_32
  (no sister commits during loop at check time); our files only.
- Numerics: S₆ characters by Murnaghan–Nakayama rim-hook
  recursion in scratch python (temp, uncommitted), dimensions
  validated vs hook-length table; Kronecker values quoted are
  ordinary (not border) coefficients — labelled diagnostics,
  not multiplicity values. Hexagon PDF fetch sign-in gated
  (recorded); abstract fetched dial_32 carried.
