# Loop bridgecoding_21 (Phase 2 fortify): progAll injectivity REFUTED in general; exact injClean fragment characterization

DECIDES: injectivity of `c |-> progAll acode c` (fixed
acode) as required by CodingInjectiveHyp
(TransferDecompShadow: Function.Injective coding, with
progAll_onImage_of_injective conditional on it):
proved, refuted with kernel counterexample, or refuted
with fragment characterization.
HOURS: one injectivity pass.
PRIOR CASE: loop_bridgecoding_20 (61882f86: BridgeTransfer
fix, queue of this loop), loop_18 (fuelOf,
progAll_evalT_at_fuelOf), loop_17 (progAll list-exact),
loop_16 (indexSelKCode), loop_11 (indexSelCode parity).
ANALOGUE: syntax-directed coding collisions (const vs
input-bit; oracleOf-of-const vs oracleLeaf).
CORRECTION NOTE (user 2026-12-22): literal P=NP settlement
is the critical path; the v4 asserted theorem is a
milestone, not the endpoint. This loop finishes progAll
injectivity to its done-when, then STOPs: no loop_22 is
started from this room. The injectivity outcome may feed
the settlement census via ProgAllCloneAlignHyp relevance
assessment by main; slot priority belongs to the
settlement census room.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): ZOOM beyond progAll class in the
sense that the coding function itself is the object;
no dial component.
STOC: not attempted (provenance unchanged from loop_06).

QUESTION (effect terms): loop_17/18 give progAll exactness
and a uniform fuel. Does exactness-era structure also give
injectivity of the coding, as CodingInjectiveHyp needs for
the on-image retraction (progAll_onImage_of_injective in
the sister file)? Candidates for collision: input i versus
constF/constT (only the assign bit enters the code);
oracleOf over a const-shaped circuit versus oracleLeaf;
equal-branch iteC; notC double negation.

DOMAIN CENSUS (actors: progAll constructor shapes
(constNat leaves, query-after-const, notProg/andProg/orProg
compositions, query-after-subcoding, lazySelCode dispatch);
`constNat_inj` (constant injectivity);
`progAll_eq_constNat` (constant-valued codes classified);
`injClean` fragment; `collapseInput` retraction; currency:
code equalities (kernel rfl/decide), constructor
discrimination):

- Collisions live exactly where progAll forgets input
  identity (only assign bit retained) and where
  oracleOf-over-const coincides with oracleLeaf.
- Constructor tops after unfolding prog kit: .zero,
  .comp .succ .zero, .comp .query _, .comp notProg' _,
  .comp andProg' _, .comp orProg' _, .comp choice' _ are
  pairwise discriminated except the query overlap.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: injectivity bound as an
ordinary term (`Function.Injective (progAll acode)`) is
refuted by the same kernel test that would have proved it;
the fragment predicate injClean is the refined sought
shape. Fig 8 :40-42: collision is not underivability of a
retraction in principle; on the injClean fragment the
retraction exists (subtype injectivity below), off it the
coding genuinely forgets input identity. Fig 6 :32:
constructor-discrimination machinery from the loop_15/16
assembly work is reused, not rebuilt.

## RESULT: refuted in general, exact fragment (kernel)

Section 46 (new):

- `constNat_inj`: constNat k = constNat k' -> k = k'
  (induction with comp/succ injections).
- `progAll_oracleOf_constF_collision` (COUNTEREXAMPLE 1,
  all acode): `progAll acode (.oracleOf .constF)
  = progAll acode (.oracleLeaf 0)` by rfl (both
  `.comp .query .zero`).
- `progAll_constF_input_collision` (COUNTEREXAMPLE 2, acode 0):
  `progAll 0 .constF = progAll 0 (.input 0)` by rfl
  (both constNat 0; assign 0 0 = false computes).
- `progAll_not_injective`: for every acode,
  `¬ Function.Injective (progAll acode)` (counterexample 1
  plus decide on constructor inequality). Hence
  CodingInjectiveHyp for progAll (any acode) is NOT
  inhabited, and progAll_onImage_of_injective does not
  apply to progAll unconditionally. Outcome A is false.
- `progAll_eq_constNat`: if progAll acode c = constNat k
  then (k=0 and c constF or input-false) or (k=1 and c
  constT or input-true). This classifies the
  oracleLeaf/oracleOf overlap exactly.
- `injClean` (fragment predicate): no input nodes anywhere;
  oracleOf only over non-const-shaped (not constF/constT)
  subcodes; other constructors propagate.
- `collapseInput acode`: replace input i by constT/constF
  per assign bit; oracleOf over collapsed constF/constT
  becomes oracleLeaf 0/1; structural otherwise.
- `progAll_collapseInput`: progAll (collapseInput acode c)
  = progAll acode c for all c (induction; oracleOf case by
  collapsed-shape cases).
- `collapseInput_eq_iff_injClean`: collapseInput acode c = c
  iff injClean c. `not_injClean_has_collapse_mate`: every
  non-clean c has the distinct mate collapseInput acode c
  with identical progAll code (fragment maximality
  witnesses, kernel).
- `progAll_injClean_injective` (FRAGMENT INJECTIVITY):
  injClean c1 -> injClean c2 -> progAll acode c1 =
  progAll acode c2 -> c1 = c2, all acode (constructor
  induction with prog-kit unfolding discrimination;
  oracleLeaf/oracleOf cross case closed by
  progAll_eq_constNat against injClean).
- `progAll_injClean_subtype_injective`: the coding
  restricted to {c // injClean c} is Function.Injective —
  the CodingInjectiveHyp.injective field for the fragment
  coding (sister on-image retraction then applies to the
  subtype coding by its own theorem, not reproved here).

Equivalence classes, characterized: c1 ~ c2 (same progAll
code) iff collapseInput-normal forms are related by the
two local identifications (input-bit collapse and
oracleOf-const/oracleLeaf collapse), recursively; the
injClean fragment is exactly the fixpoints of
collapseInput, injective, and every class meets it
(collapseInput image subset injClean by the iff +
progAll_collapseInput). Candidates checked and absent:
equal-branch iteC does not collide with the branch itself
(lazySelCode top shape is comp-of-choice, distinct);
notC (notC x) vs x codes differ syntactically (double
notProg composition not the identity code);
andC/orC commutativity swaps give distinct pair codes.

## VERDICT

- Injectivity of progAll (fixed acode, any acode):
  REFUTED (kernel counterexamples above,
  progAll_not_injective). CodingInjectiveHyp is not
  inhabited by progAll; progAll_onImage_of_injective
  remains conditional and inapplicable to progAll.
- Fragment characterization DONE: injClean iff
  collapse-fixpoint; progAll injective exactly there
  (injective on fragment proved; every non-clean circuit
  has a distinct same-code mate). The on-image retraction
  for progAll therefore exists only after restricting to
  injClean circuits (subtype injectivity proved).
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: serialized builds through the global build slot
wrapper (owner bridgecoding): `lake env lean
BridgeCodingShadow.lean` EXIT=0 at current pins (file was
rebuilt green before the append; v4.37 pin breakage in
pre-existing sections: none observed); #print axioms
appended for all new theorems (section 46): standard trio
or subsets; 0 sorryAx. Sister files read only.

Closures searched: rfl/decide collision candidates on
small circuits (const/input at acode 0; oracleOf-const vs
oracleLeaf at all acode); constNat injectivity by
induction; progAll_eq_constNat by constructor cases with
prog-kit unfolding; collapseInput structural recursion
and its two inductions (code preservation, fixpoint iff,
oracleOf match cases); injClean injectivity by
constructor induction with full prog-kit unfolding
discrimination (81 constructor pairs reduced by simp
injections plus IH/diagonal handling and the
oracleLeaf/oracleOf cross case via progAll_eq_constNat).
Not closed: CodingInjectiveHyp for other banked codings
(progL/kWayCoding injectivity not assessed here; progL
non-surjectivity at loop_03 suggests similar input-bit
collisions); a decision procedure for the equivalence
relation (collapseInput is computable, so equality of
progAll codes is decidable by decide on codes, but no
canonical-form theorem beyond collapseInput fixpoints is
packaged); injectivity of progAll as a function of acode
jointly (acode, c) |-> progAll acode c (input bits vary
with acode; not assessed).
