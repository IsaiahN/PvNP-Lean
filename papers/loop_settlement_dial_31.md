# Loop settlement_dial_31: semantic measures extension-invariant by construction — both saturate at tautologies (gap 0); GCT body fetched, multiplicity table still missing

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_30 `ba501430`, clean for our files.

DECIDES: (1) two semantic measures (model count; restriction
count) — definitions, extension invariance, MP/monotonicity,
caps, gap computations on counting principles; (2) GCT
multiplicity data fetch attempt on arXiv:1604.06431 body.
HOURS: kernel definitions/proofs (§37); opened-source fetch
(arXiv HTML body fetched this room); one build (with in-room
proof repairs, receipts). PRIOR: dial_26/27 (width collapse,
expanded width ≤ unfolded size), dial_29 (measure cap n,
jump J=n), dial_30 (GCT field named).

## 1. SEMANTIC MEASURES: extension-invariant by construction (kernel), both DEAD by tautology saturation

Definitions (§37, DISCHARGED theorems):
- `modelsCount f = #{x : f x = true}` (Finset filter card).
  `modelsCount_le : ≤ 2^n` (filter ⊆ univ, card univ = 2^n).
  `modelsCount_mp_mono`: models(g) ⊆ models(f→g) pointwise
  (g true ⇒ f→g true), card monotone — MP jump ≤ 0 in the
  nonincreasing direction.
- `restrictCount f = #{restrictFun f S a}` over all pairs
  (S ⊆ Fin n, a : Fin n → Bool) (image card).
  `restrictCount_le : ≤ 4^n` (image of univ over pair type,
  card 2^n·2^n). `restrictCount_const_le`: constant-true
  function has restrictCount ≤ 1 (every restriction is the
  constant function — Finset.card_le_one by funext).
- Extension invariance (`evalLine_extension_invariant`):
  with σ = identity on original vars and σ(e)=F, evalLine
  σ {e} = evalLine σ F as functions (both expanded sets = F),
  so any measure factoring through the evaluation function
  has jump 0 at extension steps — by construction, proved.
Gap computations (exact terms):
- Tautologies (PHP target, F_repMaj acceptance statements):
  modelsCount(target) = 2^n (cap attained), restrictCount
  (constant-true target) ≤ 1. Axioms for PHP are clauses
  (disjunctions): modelsCount(clause of width k) =
  2^n(1−2^{−k}) < 2^n — gap to cap is 2^{n−k}: measure-gap
  argument would need MP/extension steps to *increase*
  modelsCount from axiom level to 2^n, but MP is
  nonincreasing (proved) and extension jump is 0
  (semantic) — so no derivation connects them; the measure
  is simply not a proof-complexity measure for this system:
  lines in a real EF derivation are arbitrary formulas whose
  model counts move both ways under conjunction/disjunction
  introduction rules not in our MP-only fragment. Within
  the MP+extension fragment formalized here, the step set is
  closed the wrong way: saturation exact term —
  tautology axioms (logical axioms) have modelsCount = 2^n
  = cap, gap 0.
- Restriction count: tautology target restrictCount ≤ 1
  (proved), axioms (clauses) restrictCount ≥ 1: gap ≤ 0 in
  the needed direction. Dead by saturation at the target.
Verdict: **both semantic measures DEAD for size lower
bounds** — extension invariance is bought by factoring
through the computed function, and computed functions of
tautologies/contradictions are extremal (cap/minimum),
killing every gap. Any viable Krajíček measure must depend
on syntactic structure beyond the function while remaining
extension-robust — dial_27's collapse (expanded width ≤
unfolded size) plus dial_30's jump example bound that space
from both sides; no candidate in between survived this
round's tests. §37 field `MissingLemma_SemanticMeasureHyp`
(cap_le + mp_jump) retained as the shape with saturation
warrant recorded.

## 2. GCT DATA FETCH: body opened (Thm 1.4, Props 2.3/2.4, K_n ≤ k_n); small-n multiplicity *values* still not tabulated in fetched text

Fetch outcome: arXiv HTML v3 body FETCHED this room
(previously abstract-only). Extracted exact statements:
- Thm 1.4: "Let n,d,m be positive integers with n ≥ m^25
  and λ ⊢ nd. If λ occurs in ℂ[Z_{n,m}], then λ also occurs
  in ℂ[Ω_n]" — occurrence obstructions impossible at scale.
- Prop 2.3: row-extended rectangles (k×ℓ)^{♯nk} occur in
  ℂ[Ω_n]_k for n ≥ kℓ, ℓ even — positivity constructions.
- GCT coefficients: "K_n(λ) ≤ k_n(λ)" (multiplicity in
  coordinate ring bounded by rectangular Kronecker
  coefficient) — definitions, not values.
- Intro: "best known lower bounds are only Ω(n²)" for
  dc(per_n); "for n=3, the boundary of Ω_3 has been
  determined recently [22], but for n=4 it is already
  unknown" — boundary determination at n=3 is cited, but no
  multiplicity *value table* for partitions λ at n=3,4
  appears in the fetched body sections (positivity results
  are qualitative: a_ν(d[n]) > 0 / occurs / does-not-vanish).
Verdict: **fetch PARTIAL** — body opened, occurrence route
closed with full theorem text now cited, but the exact
missing data remains numeric pairs
(multPerm(λ), multDet(λ)) for λ ⊢ nd at n=3,4 beyond
positivity; `MissingLemma_GCTMultiplicityGapHyp.gap_exists`
(§36) stands as the sole named field, now with Thm 1.4 +
Prop 2.3/2.4 + K_n≤k_n as the opened context. No small-n
obstruction computed or claimed.

## DOPPLER

Cluster: semantic-measure/GCT terms. N_before 2
(extension-invariant measure viability; GCT small-n data);
N_after 2 (tautology-saturation terms; missing multiplicity
table) — contents sharpened to kernel/fetch-exact terms;
net 0; zoom +1 (function-level vs syntactic level);
error_named yes (restrictCount(const)≤1 kernel; Thm 1.4
n≥m^25 threshold). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §37 append (attempt 4; failures: extension-
  invariance statement missing identity-substitution hypothesis
  (fixed), pow_mul rewrite direction in restrictCount_le
  (fixed + norm_num finish), const-function type annotation —
  all in-room proof engineering, disclosed). Warnings
  linter-only on final build.
- Axioms: all `#print axioms` (162 incl. six new §37 prints)
  subsets of trio or none (`semanticMeasure_conditional`
  axiom-free); `sorryAx` none in final build; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `ba501430` (dial_30); sister tip `5af85b55`
  at finish-check; our files only in this commit.
- Opened sources FETCHED this room: arXiv:1604.06431v3 HTML
  body (Thm 1.4, Props 2.1–2.5, K_n≤k_n, dc(per_n) Ω(n²)
  best-known quote). Krajíček PDFs remain fetch-failed
  (recorded dial_29/30; measure axioms are candidate-internal
  formalizations labelled as such).
