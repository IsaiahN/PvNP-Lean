# WATSON loop 13b (candidate track) - Higgs-style candidate imagining for item 1 (SPECULATION/DESIGN, no existence claim)

Status: SPECULATION/DESIGN. The object sketched below is imagined on paper
to organize the proved necessity bounds. It is not constructed, not claimed
to exist, and must not be cited as a filler. Counter-evidence against the
sketch is listed with the same weight as support.

QUESTION: Given the proved necessity bounds on any TMBarrierSlot, what
mathematical object could satisfy all of them simultaneously, what would
falsify the sketch, and what is the first Lean shadow test at honest grade?
Effect terms: a necessity package without a candidate shape leaves search
unaimed; a candidate shape misread as existence papers over GAP_REAL_PPT.
The sketch below is an aiming device only (Fig 6 :32: improve the instrument
already returning something; the instruments here are the proved bounds).

DOMAIN CENSUS: D3 existence (actors: Alg classes, costO/costA behavior,
Qb violator properties; currency: class strength vs oracle sensitivity;
anchor: BarrierFree.summary at SlotIIAtom.lean:1379-1389). D1/D2 unchanged
from loop 13 and loop 13b checker record; this pass works D3 by imagining.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- lean-complexity-theory Williams module (actually opened this pass; see
  audit section 3 below): headline conditional shape corroborates that a
  transfer theorem can be proved from a model structure while its frontier
  instance stays open. Prediction: our first shadow test should expect the
  same split (conditional transfer provable, instance open). Corroborates.
- Williams algorithmic method at source (loop records 2-5): fast
  Circuit-SAT for a class implies a lower bound against that class.
  Prediction: an ACC0-grade shadow will pass its own test and still fail
  the slot spec on class strength. Corroborates the grade-gap warning in
  section 2 below. No circuit lower bound is banked by this record.

## 1. The necessity package the sketch must satisfy (all proved in file)

For a BarrierFree slot over an OracleSlot (SlotIIAtom.lean:254), with
TMBarrierSlot (SlotIIAtom.lean:688) as the TM-grade restatement:

- N-A non-factoring algebraic access: barrierFree_requires_nonfactoring_
  algebraic_access (SlotIIAtom.lean:639) gives an algebraic oracle Atild
  agreeing with the empty Boolean oracle on 0/1 points (AlgAgreement
  SlotIIAtom.lean:285) with costA Atild A different from costO empty A.
  BarrierFree.not_of_alg_factorization (SlotIIAtom.lean:1624) is the dual:
  if costA factors through Boolean oracles at every agreeing Atild, no
  BarrierFree slot exists there. The filler must depend on non-Boolean
  algebraic values essentially.
- N-B oracle-dependent Boolean cost: requires_oracle_dependent_cost
  (SlotIIAtom.lean:758), dual not_of_costO_oracle_independent
  (SlotIIAtom.lean:2393). Some Boolean oracle must change the cost.
- N-C non-large violator: not_large (SlotIIAtom.lean:1038) via
  not_natural_of_bounded_violators (SlotIIAtom.lean:346) and
  isNatural_iff_large (SlotIIAtom.lean:746). Concretely boundedViolators
  (SlotIIAtom.lean:367-368,694-695): exists N, for all c with
  N <= bits c + actions c, Qb c = true. Violators live only below N,
  including the cheap exhibited f (bits f <= 1, actions f <= 1,
  f not equal (0,0), Qb f = false).
- N-D not TM-constructively natural: not_of_isNaturalTM
  (SlotIIAtom.lean:3034). IsNaturalTM (SlotIIAtom.lean:1022) is the
  conjunction Large AND TMConstructive AND universalProof. So a filler may
  still be TM-constructive (even TMConstructivePoly) provided it fails
  largeness; N-C already forces that failure. Constructivity is NOT
  excluded by N-D alone. This nuance kills any sketch that makes Qb
  undecidable for effect: decidable Qb is allowed, large Qb is not.
- N-E anti-trivialization at TM grade (TMCodeSlot SlotIIAtom.lean:652):
  tm_consistent (SlotIIAtom.lean:658-659) fixes oracleCost to tmCost at a
  single fuel field; two_codes and cost_nonconstant
  (SlotIIAtom.lean:664-666) require at least two code/input pairs with
  different empty-oracle costs.

Derived constraint (from definitions, checkable): tmCost
(SlotIIAtom.lean:606-609) returns (fuel, q) on success and (fuel, 0) on
failure, at the single fuel field. Hence a tm_consistent slot whose codes
are all query-free has constant empty-oracle cost (fuel, 0) for every
input: query-free evaluation is oracle-independent
(embed_eval_independent SlotIIAtom.lean:554, queryFree_eval_independent
SlotIIAtom.lean:1101) and counts zero queries. That violates
cost_nonconstant. Therefore any TMBarrierSlot filler must use codes whose
empty-oracle query count (the actions coordinate q) varies across inputs,
i.e. query nodes must occur even at the empty oracle, or tm_consistent
must be inhabited by a cost function not of the tmCost-at-fixed-fuel form
the field prescribes. The sketch in section 2 takes the first horn.

## 2. SPECULATION: candidate shape on paper (design only)

Imagine Alg = OCode x Nat (as TMCodeSlot fixes, SlotIIAtom.lean:673), with:

- Boolean cost: oracleCost O p = tmCost O' fuel p.1 p.2 where O' n =
  O (OCode.query, n) per tm_consistent (SlotIIAtom.lean:659). Choose the
  filler codes p.1 to contain query nodes on the evaluation path even at
  the empty oracle, so actions = q varies with p.2 (input), satisfying
  cost_nonconstant through the actions coordinate while bits stays at
  fuel. Choose at least one oracle O* whose answers flip some query
  outcome to fuel exhaustion or to a different query count, landing the
  cost at a small pair c* with Qb c* = false (breakRel,
  SlotIIAtom.lean:689-690). This is N-B by construction of the sketch.
- Algebraic cost: algCost Atild p must satisfy costA_bool
  (SlotIIAtom.lean:667-668) and depend on Atild values outside {0,1}:
  sketch a cost that reads Atild a as an integer weight and breaks
  (lands below the violator threshold) exactly when some queried weight
  exceeds 1 in absolute value, while on 0/1-valued Atild it reduces to
  costO by costA_bool. This is N-A by construction: factoring through
  Boolean oracles is refused because the 0/1 restriction is a proper
  subset of the agreeing oracles (AlgAgreement allows other values).
- Property: Qb c = true iff bits c + actions c >= N, or c = cost-range
  cost at the empty oracle for some p, with N >= 2 fixed. Then: bounded
  violators hold by the threshold clause (N-C); the cheap violator is any
  small pair below threshold outside the empty-oracle cost range, e.g. a
  pair with bits + actions < N that no empty-oracle evaluation returns
  (candidate f: (1,0) or (0,1), boundary-priced by currencyBits/
  currencyActions SlotIIAtom.lean:208-209, provided the empty-oracle
  costs all have sum >= N or equal f only under O*); universalProof
  requires every empty-oracle cost to satisfy the clause, which the
  sketch arranges by making empty-oracle costs either large (sum >= N)
  via the actions coordinate, or explicitly listed. Qb is then decidable
  by a threshold test plus a cost-range membership test; at OCode grade
  the threshold test is poly (a sum comparison, cf. the addition checker
  pattern evaln_addCode SlotIIAtom.lean:1817), so TMConstructivePoly is
  not excluded (consistent with N-D nuance). Cost-range membership for
  arbitrary codes is the expensive clause and the sketch's soft spot.

What would falsify the sketch (each checkable against the definitions):
- F1: if empty-oracle costs cannot all reach sum >= N while a breaking
  oracle lands below threshold, because tmCost bits coordinate is the
  fixed fuel (sketch must put all variation in actions). If the required
  fuel also bounds q below threshold for all p, universalProof or
  cost_nonconstant fails.
- F2: if cost-range membership for the sketched codes is not
  TMConstructivePoly-decidable, Qb as sketched is not checkable at poly
  grade; the threshold-only variant Qb c = (bits+actions >= N) survives
  F2 but then universalProof forces every empty-oracle cost to have
  sum >= N, and breakRel forces some oracle cost below N: both must be
  exhibited, and F1 applies with no membership clause to hide in.
- F3: if algCost's dependence on values outside {0,1} cannot be made
  consistent with costA_bool on the embedded subcase (SlotIIAtom.lean:667),
  the sketch contradicts its own structure fields.
- F4: if the sketched codes' query counts at the empty oracle are in fact
  input-independent (e.g. every code queries a fixed finite set), the
  derived constraint in section 1 refutes the sketch directly.

First Lean shadow test (grade gap named explicitly): the Williams shape
at ACC0 grade. Williams module (section 3) proves a general-class
transfer: hypotheses packaged in a model structure imply
NEXP not in class, for any class closed under fixPrefix/neg/substInputs/
composeLocal. The ACC0-grade shadow test for our slot: state the sketch
with Alg restricted to constant-depth/circuit-like codes and Qb the
threshold property, and check which TMBarrierSlot fields survive.
Expected outcome by analogy with Williams: the conditional transfer
pieces (bounded violators, non-relativizing witness) shadow-pass, and
the test FAILS the slot spec on exactly one coordinate: class strength.
The slot quantifies over ALL OCode x Nat (TMCodeSlot Alg,
SlotIIAtom.lean:673); an ACC0 restriction quantifies over a proper
subclass, so universalProofTM (SlotIIAtom.lean:660) at ACC0 grade does
not discharge the frontier instance. Grade gap, stated plainly:
ACC0-grade shadow reaching NEXP not in ACC0 is strictly weaker than a
TMBarrierSlot over all codes with a poly checker; passing the shadow
test is evidence about proof shape only, never about existence at
frontier grade. The frontier shadow (class = all codes, the analogue of
ppolyCircuitClass with mem = True in the Williams file) is expected to
fail at its fast-CircuitSAT hypothesis, which is the open content.

## 3. Williams lead audit (only what was actually inspected this pass)

Actually opened this pass:
- https://github.com/mcmorrod-web/lean-complexity-theory (repo page and
  README module inventory, fetched this pass): lists
  LeanComplexity/WilliamsCircuitLowerBound.lean at 3,473 lines, describes
  the headline as Fast Circuit-SAT implies NEXP not in P/poly, and states
  the library targets Lean v4.33.1 / Mathlib v4.33.1.
- https://raw.githubusercontent.com/mcmorrod-web/lean-complexity-theory/
  main/lean-toolchain (fetched this pass): contents leanprover/lean4:v4.33.1.
  This project's lean/lean-toolchain reads leanprover/lean4:v4.36.0.
  Toolchain mismatch confirmed by direct read of both files.
- https://raw.githubusercontent.com/mcmorrod-web/lean-complexity-theory/
  main/LeanComplexity/WilliamsCircuitLowerBound.lean (fetched this pass;
  header, circuit algebra head, and headline sections inspected; middle
  sections read only as far as the fetch rendered them): confirms module
  style (module keyword, public imports), structures WilliamsNExpModel
  (zak_upper, succinct_rep, speedup_closure, ikw fields),
  IKWBridge, CircuitClass (closed_fixPrefix, closed_neg,
  closed_substInputs, closed_composeLocal fields), and headline theorems
  williams_circuitsat_implies_nexp_not_in_ppoly and
  williams_general_class_lower_bound, both conditional on model/hypothesis
  fields. The general-class theorem takes HasFastClassCircuitSAT as a
  hypothesis; no unconditional frontier instance was seen in the portions
  inspected.
Not done: the module was not cloned, built, or kernel-checked here;
claims of zero sorry in its README are its own, unverified by us.
NOT FOUND never ABSENT: whether an ACC0 CircuitClass instance is
constructed in the uninspected middle of the file is NOT SEARCHED at
full grade; absence is not claimed.

VERDICT (from the figures), increment taken this pass:
- D3 narrowed to a falsifiable sketch: threshold Qb, query-count actions
  variation, non-Boolean-weight algebraic cost, with falsifiers F1-F4
  each tied to a structure field. Fig 6 :32: the sketch improves the
  zero-pair instrument (bounded violators, poly checker) toward the
  necessity package; it does not build a filler from a description.
- Fig 8 :40-42: existence remains unreachable-at-budget, not underivable.
  The budget items are F1/F2 (tmCost variation and cost-range
  decidability) and the Williams frontier hypothesis (fast general
  Circuit-SAT), none of which is an impossibility proof.
- Remaining blocked on existence: a TMBarrierSlot instance (any sketch
  above must still be inhabited and kernel-checked); the fast
  Circuit-SAT hypothesis at frontier grade; the TM2 compilation bridges
  B1-B4 from the checker record.

Closures searched: SlotIIAtom.lean sections 9, 12-14, 16-17, 19, 24-25;
docs/slot_ii_atom.html Gaps that remain; loops 3-6, 13 records;
lean-complexity-theory repo page, lean-toolchain, and Williams module
raw text as itemized above. No P=NP or P not equal NP claim; no circuit
lower bound attempted, banked, or attributed to this project.
