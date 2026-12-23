# Loop settlement_dial_07: decision-tree runtime Θ(2^n/√n) lower bound + read-structure profile classification

Scope: Tier C frontier link, manufacture round 7. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: `f34579d1` (dial_06), clean for our files.

DECIDES: (1) decision-tree-partition estimator runtime on
F_repMaj^d — saving exponent bound or escaping construction;
(2) read-structure classification of profile counts with the
saving iff. HOURS: derivations + exact cell-count arithmetic
(recomputed this room); one kernel build. PRIOR: dial_03
(decision-tree cells 2·C(n,(n+1)/2), s_DT table), dial_05
(summary exit), dial_06 (profile dichotomy brute force s=6).

## 1. DECISION-TREE RUNTIME: ≥ 2·C(n,(n+1)/2) cells on F_repMaj^d, saving Θ(log n) only — check 4 FAIL

Model (precise): estimator fixes input coordinates adaptively
(decision tree), stopping at a leaf only when the circuit output
is decided on the leaf subcube; per-cell cost ≥ 1 (output the
decided value / evaluate the restricted circuit, cost
Θ(size) ≥ 1). Runtime ≥ #cells. F_repMaj^d computes Maj_n
(n odd) at every level, any fixed d ≥ 2.

Theorem (candidate-internal). #cells ≥ 2·C(n,(n+1)/2), exactly,
for every such decision-tree partition (adaptive order
included), hence runtime ≥ 2·C(n,(n+1)/2) =
2^n·Θ(1/√n) and saving exponent
`s = n − log₂(#cells) ≤ (1/2)·log₂(πn/2) + O(1) = O(log n)`.
Proof. A Maj-constant-1 subcube contains at most one point of
the middle layer M⁺ = {wt = (n+1)/2}: if its fixed ones number
a, const-1 forces a ≥ (n+1)/2 (else the all-live-0 point has
weight a ≤ (n−1)/2); an M⁺ point in it needs live-ones
= (n+1)/2 − a ≤ 0, forcing a = (n+1)/2 and live-ones = 0 —
exactly one point. Symmetrically const-0 subcubes contain ≤1
point of M⁻. Leaves partition M⁺ ∪ M⁻ disjointly, so
#cells ≥ |M⁺| + |M⁻| = 2·C(n,(n+1)/2). ∎
Exact savings (recomputed): s_DT = 1.148 (n=11), 2.665 (n=101),
3.652 (n=401), 5.309 (n=4001), matching
(1/2)·log₂(πn/2) − 1 + o(1). Against the required shape
`2^{n−n^δ}`: for every fixed δ > 0, n^δ / log n → ∞, so
runtime/required → ∞. Check 4 FAIL, exact term: saving
`s = O(log n)`, runtime ≥ 2^n/poly(n). No escaping
decision-tree family exists in this model (bound is over ALL
adaptive orders and all stopping-at-decision trees).

General depth-d per-cell cost (stated for scope): a leaf is a
partial assignment; decided-leaf evaluation is Θ(size) gate
evaluations on the restricted circuit (size-`n^c` ⇒ total
Θ(n^c · #cells), still ≥ 2^n/poly); a leaf stopped before
decision (outside the model) costs exact distribution over
ℓ live variables, Θ(2^ℓ · size) by enumeration in general.
Scope note (escape outside the model, not claimed): splitting
by the first (n+1)/2 coordinates gives 2^{(n+1)/2} mixed cells
whose Maj_n distribution is binomial-computable in O(n) per
cell — total O(n·2^{n/2}) on F_repMaj specifically, because
the function is Maj_n. For a general depth-d threshold circuit
the per-cell distribution over ℓ live variables has no such
shortcut (enumeration term 2^ℓ), so the escape does not
transfer; recorded as Maj-specific algebra, not a
decision-tree estimator improvement.

## 2. READ-STRUCTURE CLASSIFICATION THEOREM

Setup: shared block S, |S| = s, read-sets A₁,…,A_m ⊆ S;
profile P = #{(Σ_{A_j}σ)_j : σ ∈ {0,1}^S}.
Theorem (candidate-internal):
(i) `P ≤ min(2^s, ∏_j (|A_j|+1))` (profile map domain size;
coordinate ranges).
(ii) If T ⊆ S is singleton-read (∀i∈T ∃j: A_j = {i}), then
`P ≥ 2^{|T|}` (profile determines σ|_T, projection injective).
(iii) If the subset-sum map is injective (generic read-sets;
dial_06 brute force: random 2- and 3-subsets at s=6 already
injective), `P = 2^s` — naive enumeration recovered exactly.
(iv) If all read-sets equal S (whole-block), `P = s+1` exactly
(dial_05 summary states).
(v) In general `P` equals the number of distinct subset-sum
patterns, between `max_j`… and (i); coincident read-sets
collapse the product in (i) to distinct read-sets only.
Saving criterion: over independent blocks b with profile
counts P_b, total states = ∏P_b, and profile-enumeration
runtime ≤ 2^{n−n^δ}·poly(n) iff
`Σ_b log₂P_b ≤ n − n^δ + O(log n)` (log slack labelled).
Quantified on nested families (per-level shared block s_ℓ = s):
whole-block reads: Σ = d·log₂(s+1) (dial_05 exit
`d·log₂(s+1) ≥ n−n^δ`); singleton reads: Σ = s·d = w_d
(dial_04 naive exit); mixed (t_ℓ singleton-read coordinates at
level ℓ): `Σ_ℓ t_ℓ ≤ Σ ≤ Σ_ℓ min(s, Σ_j log₂(|A_j|+1))` by
(i)–(ii) per level. Boundary: saving holds iff the read
structures are whole-block/laminar enough that Σlog₂P_b stays
below n−n^δ; generic read structure saturates (iii) and exits
at the naive boundary. Lean §13 binds the two endpoint fields:
`MissingLemma_ProfileCountBoundHyp.upper` (P ≤ 2^s),
`.lower_singleton` (t ≤ log₂P), plus
`accMajProfileEstimator_of_summary` (summary ⇒ profile under
guard implication). Checks: classification PASS as stated
(exact endpoints (iii),(iv) + bounds (i),(ii)); profile
estimator remains PASS-restricted exactly when the saving
criterion holds, FAIL by #profiles term at generic reads.

## DOPPLER

Cluster: decision-tree runtime + read-structure terms.
N_before 2 (decision-tree runtime unproved as bound;
profile-count classification informal); N_after 1 (read-set
laminar-vs-generic quantitative boundaryterm: profile count
for intermediate structured read families beyond the endpoints
(i)–(iv)); net +1 (runtime term closed by exact cell bound;
classification term narrowed to intermediate read structures);
zoom +2 (cell-count model, then read-set combinatorics);
error_named yes (s = O(log n) exact: 2.665 @101, 5.309 @4001;
P = 2^s generic). ETA undefined.

## STOP

Decision-tree estimators on F_repMaj^d: runtime
≥ 2·C(n,(n+1)/2) = Θ(2^n/√n) for ALL adaptive orders —
check 4 FAIL, no escaping decision-tree construction; the
coordinate-split binomial escape is Maj-specific algebra
outside the model. Read structure: profile count classified
by endpoints + bounds (i)–(v); saving iff Σlog₂P_b ≤ n−n^δ,
quantified on nested whole-block vs singleton families.
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §13 append. Warnings linter-only.
- Axioms: all `#print axioms` (63 incl. three new §13 prints)
  subsets of trio or none (`decisionTreeCells_conditional`
  axiom-free); `sorryAx` none; source grep `sorry|admit` no
  hits (pre-commit check).
- HEAD at start `f34579d1`; unrelated sister commits landed
  during the loop (finish-check tip `3e84e7fc`); our files only.
- Numerics: s_DT exact savings n=11/101/401/4001 via lgamma +
  exact binomial cells n≤401; profile/saving tables from
  dial_06 values — scratch python in temp, recomputed.
