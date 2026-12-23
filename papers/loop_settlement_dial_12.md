# Loop settlement_dial_12: pattern-realization construction — fits trivial families, identity-pattern count 2^n refuses general runtime; construction lower bound ≡ estimator field

Scope: Tier C frontier link, manufacture round 12 (targets the
dial_11 `.fast` support-construction field). No P=NP/P!=NP claim,
no TC0 claim; milestone-only labels carried. HEAD at start:
dial_11 `1c8b1667`, clean for our files.

DECIDES: (1) pattern-realization support construction —
formal runtime decomposition, family computations; (2) a
construction-runtime lower bound attempt — counting argument
formalised or refuted by exhibiting the constructor.
HOURS: derivations + exact family arithmetic (recomputed);
one kernel build. PRIOR: dial_11 (white-box meta-barrier:
support size vacuous, uniform construction ≡ SepTC0Hyp),
dial_08 (pattern counting = original counting problem),
dial_07 (decision-tree cell bound, subcube-specific).

## 1. PATTERN-REALIZATION CONSTRUCTION: exact on low-pattern families, enumeration ≥2^n off them

Construction (precise). For circuit C with m intermediate
gate outputs, a *pattern* is a realizable vector
y ∈ {0,1}^m. Estimator: enumerate realizable patterns; for
each find one witness input x_y with gate outputs y
(backtracking/DPLL search over the gate constraints); weight
w_y = Pr_uniform[gate outputs = y]; estimate = Σ_y w_y·out(y).
Runtime decomposition (named fields §18):
`T = #patterns × (per-pattern search) + (pattern-frequency
counting)`, required `T ≤ 2^{n−n^δ}·poly` shape.
Named search-cost field needed exactly:
`MissingLemma_PatternSearchHyp`: per-pattern witness search
cost function with `#patterns·search + counting ≤ runtime`
inside Tc0RuntimeShape (Lean §18 `total_bound` field).
Family computations (exact, recomputed):
- F_repMaj^d: level-1 gates are n^c copies of the *same*
  Maj_n, upper levels majority over copies — every gate
  output equals Maj_n(x), so realizable patterns =
  {(0,…,0), (1,…,1)}: **#patterns = 2**. Witnesses 0^n, 1^n
  by evaluation O(n); weights 1/2, 1/2 by symmetry (binomial
  count O(n)). Total O(n·size): fits any budget. Estimator
  exact (error 0). This is the dial_11 escape restated in
  pattern language — the construction succeeds because
  pattern count collapses by gate redundancy.
- Threshold-shift family Maj^{(t)} copies (dial_11:
  acceptances 0.500000 / 0.421191 / 0.159864 / 0.023022 at
  t=0/1/5/10, n=101): patterns = 2 again; witness search by
  weight construction O(n); weights = binomial tail sums
  (O(n) terms, t read from description). Total poly: fits.
  Pattern enumeration *resolves* the shift family within
  budget — the dial_11 uniformity obstruction does not arise
  here because t is readable and weights are binomial.
- Identity-gate family (depth 2: g_i = Maj₁(x_i) = x_i,
  top Maj over copies): patterns = all of {0,1}^n,
  **#patterns = 2^n**; per-pattern search trivial (pattern
  is its own witness), but enumeration alone costs
  ≥ 2^n·1 > 2^{n−n^δ}·poly for every fixed δ>0 (ratio
  ≥ 2^{n^δ}/poly → ∞; at n=101 the excess exponent is
  already 101^0.1 ≈ 1.59 in log₂, growing). Pattern-frequency
  counting by bottom-up DP over inputs has the same state
  count (after k identity gates, 2^k partial patterns;
  final 2^n states). Exact failing term: **#patterns = 2^n**
  on a poly-size depth-2 circuit. Check 4 FAIL general;
  checks 1–2 PASS only on low-pattern families (F_repMaj,
  shift — where the estimator is near-trivial); check 3:
  search/counting fields have no opened general bound (DPLL
  on threshold pattern constraints is SAT search; counting
  is #P-hard in general — candidate-internal refusal, same
  level as dial_08 IE per-subset evaluation); check 5 PASS
  (§18 fields + compositions `sepTC0Hyp_of_patternRealization`,
  `sepTC0_of_patternRealization`).
Disposition: **pattern-realization is a conditional survivor
exactly on low-pattern-count circuit classes** (redundant
gate copies / few distinct gate-output patterns — a
structural subclass, milestone-only), and FAILS general by
the 2^n pattern term. The needed field verbatim:
`MissingLemma_PatternSearchHyp.total_bound` (patterns ×
search + counting ≤ runtime in shape) — refused by identity
family at the stated bound.

## 2. CONSTRUCTION LOWER BOUND ATTEMPT: counting argument formalised — and collapses to dial_11 equivalence (refuted as independent barrier)

Attempted counting proof. Deterministic constructor A with
runtime T = 2^{n−τ} (τ=n^δ) reads the circuit description
(≤ O(n^{c+1}) bits for size-n^c) and outputs support+weights.
Adversary family: depth-2 circuits Maj_m over m=n^c majority
gates Maj_{S_j} over subsets S_j ⊆ [n] — descriptions carry
Θ(mn) bits, 2^{Θ(n^{c+1})} distinct circuits, acceptances
quantized to multiples of 2^{−n} (≤ 2^n+1 values). Counting
attempt: A runs T steps ⇒ at most T evaluations; distinct
acceptance behaviors needed across family ≈ up to 2^n values
at resolution 2^{−n}... but required accuracy is only o(1):
distinct *distinguishable* acceptance classes at o(1)
resolution number Θ(1/o(1)) — polynomially many at error
n^{−ω(1)}, and A reads the full description (Θ(n^{c+1}) bits,
poly-time readable), so information-theoretically A can
encode acceptance distinctions ≫ needed. Formalisation
attempt therefore fails at exactly this step: **runtime-state
counting bounds information extracted, but white-box A
extracts Θ(n^{c+1}) bits in poly time from the description;
the obstruction is computational (counting acceptance from
description is the original problem), not informational.**
Exhibited constructor on the test families: pattern
enumeration (§1) resolves F_repMaj and the shift family in
poly time — so no lower bound separates those families.
General statement (exact scope, = dial_11 theorem restated
for construction): a uniform constructor in shape working
∀ size-n^c depth-d circuits ⟺ SepTC0Hyp estimator
(§18 construction `sepTC0Hyp_of_patternRealization` is the
pattern-form instance); a lower bound against all such
constructors is therefore equivalent to non-existence of the
estimator field — the open manufacture problem, not a
counting theorem. Verdict: **construction lower bound
REFUTED as an independent barrier** (shift/F_repMaj resolved
by exhibited pattern constructor within budget); the
counting argument's failure point is named above. This
closes the .fast loophole attempt from dial_11: naming
construction runtime does not by itself yield a barrier —
it restates the estimator field in pattern-search terms
(`MissingLemma_PatternSearchHyp` + counting), whose general
instance is refused by the identity-pattern 2^n term, not by
information counting.

## DOPPLER

Cluster: construction-runtime terms. N_before 2
(pattern search bound; counting bound for weights);
N_after 2 (pattern-count term — closed negatively by identity
family 2^n; counting term — refined to "weights = original
counting problem", §8 classes only); net 0 (search term
closed on low-pattern families, spawned as pattern-count
condition); zoom +2 (pattern decomposition, then adversary
information step); error_named yes (#patterns=2^n exact;
shift weights O(n) binomial terms). ETA undefined.

## STOP

Pattern-realization: survivor only on low-pattern classes
(#patterns small by gate redundancy — F_repMaj/shift exact,
poly runtime); general FAIL by #patterns=2^n identity term.
Construction lower bound: counting attempt refuted at the
information step (description bits Θ(n^{c+1}) readable in
poly time); uniform version ≡ SepTC0Hyp field (open).
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §18 append. Warnings linter-only.
- Axioms: all `#print axioms` (84 incl. five new §18 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start/finish-check: dial_11 `1c8b1667` (no sister
  commits landed during this loop at check time); our files only.
- Numerics: pattern counts (2 / 2 / 2^n families), DP state
  counts, shift-family binomial weight cost — scratch python
  in temp, recomputed (one trailing f-string `%`-format error
  in the scratch script after all quoted values printed;
  no quoted value affected).
