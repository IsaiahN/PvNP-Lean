# Loop settlement_dial_11: white-box support meta-barrier — support-size lower bound FALSE on F_repMaj^d; uniform form ≡ SepTC0Hyp field

Scope: Tier C frontier link, meta-barrier round. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_10 `9a7a8427`, clean for our files.

DECIDES: prove a support-size lower bound on F_repMaj^d for
white-box sample-space estimators, or exhibit an escaping
adaptive support; state the exact scope and the relation to
HHTT seed tightness. HOURS: derivation + exact arithmetic
(recomputed this room); one kernel build; one in-room repair
(a duplicated §13 block inserted by edit error was removed by
script before building — receipts). PRIOR: dial_07 (decision-
tree cell bound: const subcube ≤1 middle point), dial_09
(HHTT seed O(n^{1−δ}) tight for wire-bounded class), dial_01
(SepTC0Hyp estimator bundle = the uniform estimator field).

## MODEL (distinction stated explicitly)

Monte Carlo (randomized) acceptance estimation to additive
o(1) is trivial in poly time (sample O(n^ω(1)) uniform inputs,
Chernoff). The Williams-relevant model is *deterministic
white-box*: an algorithm A, given circuit description C, outputs
a weighted support S_C ⊆ {0,1}^n, |S_C| ≤ 2^s, estimate =
weighted average of C over S_C; total runtime (support
construction + evaluation) ≤ 2^{n−n^δ}·poly. Support size
alone, construction free, is a different (vacuous) model —
§1.

## 1. SUPPORT-SIZE LOWER BOUND ON F_repMaj^d: FALSE — escaping adaptive support (exact)

Theorem (counterexample, candidate-internal exact). For every
odd n and every depth d ≥ 2, F_repMaj^d computes Maj_n, whose
acceptance is exactly 1/2. The adaptive support
S = {0^n, 1^n} with weights (1/2, 1/2) has |S| = 2 ≤
2^{n−n^δ} for every δ>0 and every n ≥ 2 with n^δ ≥ 1, and its
weighted average is (0+1)/2 = 1/2: error **0 exactly**.
Hence no bound B(n,d) > 0 of the form "every weighted support
with |S| ≤ 2^{n−n^δ} has error ≥ B" holds on F_repMaj^d — in
support-size-only white-box model the escaping support has
s = 1. The dial_03/07 middle-layer counting does not upgrade:
a const-1 *subcube* contains ≤1 middle point, but an arbitrary
support is not a subcube partition: support points may be
chosen one from each side (0^n, 1^n are not middle points at
all), and |M⁺| = C(n,(n+1)/2) (log₂ = 97.335 at n=101,
396.348 at n=401, recomputed) bounds only supports *inside*
M⁺, which the estimator need not use. Construction cost in
this model instance: evaluating two named points, O(n) —
the escape is genuine even charging construction, *for this
family*, because the family is a single known function up to
replication. Checks (family-restricted white-box): 1 PASS
(∀d≥2, error 0); 2 PASS (err 0); 3 PASS (exact arithmetic,
no external theorem); 4 PASS (|S|=2); 5 PASS as bound field
(§17 `WhiteBoxSupportEstimatorHyp` shape; the escape itself
is paper-level exact arithmetic, not a Lean instance).
Scope warning (load-bearing): the support {0^n,1^n} works
because acceptance of this specific function is known to the
designer. It is not a uniform estimator.

## 2. GENERALITY: uniform white-box ≡ SepTC0Hyp (meta-barrier theorem); HHTT tightness does not transfer

Theorem (candidate-internal, scope-exact). The following are
equivalent at the skeleton's constant-suppressed grade:
(i) a deterministic white-box support estimator with
construction+evaluation runtime in Tc0RuntimeShape shape,
support ≤ 2^{n−n^Ω(1)}, error o(1), working ∀ depth-d
size-≤n^c threshold circuits ∀d,c;
(ii) an instance of `SepTC0Hyp` (dial_01 §2) whose estimate
function factors through a circuit-dependent support average.
Proof sketch. (i)⇒(ii): estimate/err/runtime fields are the
support-average estimator's; accuracy is its guarantee;
runtime shape is assumed. Kernel form: `sepTC0Hyp_of_whiteBoxSupport`
(§17, discharged construction) and
`sepTC0_of_whiteBoxSupport` (composed with the named
transfer). (ii)⇒(i): any SepTC0Hyp estimator's runtime bound
caps its evaluations; take S_C = evaluated points with the
estimator's internal weights (support-average form is a
normal form for deterministic estimators at this grade —
recorded as the modeling assumption, the one non-formal step,
named in §17's field `supportSize_bound`). ∎
Consequences, exact scope:
- A uniform white-box lower bound (no algorithm in shape
  approximates all circuits) is *equivalent* to non-existence
  of the SepTC0Hyp estimator field — i.e. to the open
  manufacture problem itself. No counting argument at
  support-size level can prove it ( §1 escape); a proof
  would resolve the estimator question negatively, which no
  round here claims.
- HHTT seed lower bounds (dial_09: seed O(n^{1−δ}) matched
  tight for non-white-box PRGs on wire-bounded class) do NOT
  transfer to white-box supports: non-white-box = one
  distribution fooling the whole class; white-box chooses
  S_C per circuit (§1 uses |S|=2 where any non-white-box
  sample space fooling Maj_n at that budget would need the
  HHTT seed scale for the wire class). White-box choice
  beats PRG seeds on single families by adaptation; the cost
  reappears as construction runtime, and uniform construction
  within shape is exactly (ii) — open.
- Threshold-shift illustration of uniformity cost (computed):
  Maj^{(t)} acceptance at n=101: t=0→0.500000, t=1→0.421191,
  t=5→0.159864, t=10→0.023022 — a fixed support tuned to t=0
  errs by ≥0.34 at t=5; the white-box algorithm must read t
  from the description (free here) — uniformity obstructions
  live in circuits whose acceptance is not readable, which is
  the original problem restated, not a new barrier.
Named fields (§17): `WhiteBoxSupportEstimatorHyp.accurate`,
`.supportSize_bound`, `.fast` (construction inside runtime);
composed theorem `sepTC0_of_whiteBoxSupport`. No lower-bound
field is asserted: the would-be field
"∀ white-box estimators, error ≥ B(n,d) > 0 on F_repMaj^d"
is REFUTED by §1 at every B>0.

## DOPPLER

Cluster: white-box support terms. N_before 1 (support lower
bound as stated); N_after 1 (uniform-construction term ≡
SepTC0Hyp estimator field, already named dial_01 — counted as
spawned here only as the scoped equivalence, not double-closed);
net 0 (support-size term closed negatively by escape,
uniformity term_spawned as the exact equivalence); zoom +1
(support size → construction runtime); error_named yes
(escape error 0 at |S|=2 exact; threshold-shift errors
0.421191/0.159864 computed). ETA undefined.

## STOP

Meta-barrier verdict: support-size lower bound on F_repMaj^d
is FALSE (adaptive support {0^n,1^n}, error 0, |S|=2, all
d≥2). The meaningful uniform white-box question is exactly
SepTC0Hyp existence (kernel construction §17); HHTT seed
tightness is non-white-box and does not transfer. No new
barrier proved; the estimator field remains the named open
term. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §17 append. Warnings linter-only.
- Axioms: all `#print axioms` (79 incl. three new §17 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- Repair disclosure: the first §17 edit mistakenly re-inserted
  a duplicate of §13 (edit-anchor error); the duplicate block
  (3153 chars) was removed by script and verified single-copy
  (marker count 1, DecisionTreeCellsHyp mentions 2 = def +
  projection) BEFORE the successful build. No theorem content
  affected; build EXIT=0 is on the repaired file.
- HEAD at start `9a7a8427` (dial_10); finish-check tip in room
  report; our files only in this commit.
- Numerics: escape arithmetic ({0^n,1^n} error 0), |M⁺| log₂
  sizes, threshold-shift acceptances n=101 — scratch python
  in temp, recomputed this room.
