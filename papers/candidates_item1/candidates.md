# Item 1 filler candidates (design/shadow grade only)

Room: Item 1 of the slot (ii) atom. Every candidate below is a design
sketch against the fixed form in `lean/SlotIIAtom.lean`. No candidate
is claimed to exist as a filler. No P=NP or P!=NP claim, and no circuit
lower bound, is made anywhere in this file. Algorithmic-method and
algebraic-geometry names below are design inputs and metaphors only.

## Scoping amendment (loops item1_03 onward, binding on all below)

Two textual facts now scope every verdict in this file:

1. Simultaneity is spec, not modelling. The seven parts holding for
   ONE Q at once is grounded in RUN 1607
   (`record/TETHER_VPVNP_TRANSFER_RECORD.md:24457`, "NOTHING banked
   satisfies the conjunction"), RUN 1610 (:24460, "seven parts must
   hold for ONE Q"), and RUN 1617 (:24467,
   "SLOT-II-NOT-FILLED-BY-STAGING", "universalProof : forall A, Q(A)
   on ONE Q"). Splitting the seven parts across Qs, stages, or clocks
   is a SPEC CHANGE relative to slot (ii), not a reading of it.
2. The single global fuel is modelling. `TMCodeSlot.fuel` pinning
   the bits coordinate of every cost to one constant is OUR TM-grade
   modelling choice in SlotIIAtom.lean, not part of RUN 1607. The
   pump lemma exploits exactly that choice.

Accordingly every verdict below is scoped as one of:

- SIMULTANEOUS SINGLE-FUEL: the original form. All C1-C5 kills there
  stand unchanged (kernel fact `no_tmBarrierSlot`); not relitigated.
- V1 per-code clock: SPEC-CHANGE only where simultaneity of clock is
  dropped (one Q retained). Loop item1_03.
- V2 staged fuels: universal and breakRel at different fuels.
  SPEC-CHANGE (staging, RUN 1617). Loop item1_04.
- V3 clocked subclass: quantifiers restricted to a subclass.
  SPEC-CHANGE (class restriction). Loop item1_05.
- Behaviour grade (free oracleCost): toy evidence only, as before.

Docs amendment needed (sister simulation room owns
`docs/slot_ii_atom.html`; not edited here): the docs gap list should
state that `TMBarrierSlot` emptiness under the single-fuel modelling
choice is kernel-checked in the item-1 shadow, that the choice is
modelling rather than RUN 1607 spec, and that phase variants are
SPEC-CHANGES per RUN 1617. Until that lands, this section is the
record of the needed amendment.

## Common form (TM grade)

`TMBarrierSlot` extends `TMCodeSlot`. Every field, with the role a
candidate must fill:

| field | requirement |
|---|---|
| `fuel` | one fixed `Nat`, the clock for all code/input pairs |
| `oracleCost` | forced by `tm_consistent`: `oracleCost O p = tmCost (fun n => O (OCode.query, n)) fuel p.1 p.2` |
| `algCost` | free except `costA_bool`: bool-embedded algebraic access equals `oracleCost` |
| `Qb` | `Cost -> Bool`, statable from the cost pair alone, no slot (i) reference |
| `f` | fixed cost, `Qb f = false`, `bits f <= 1`, `actions f <= 1`, `f != (0,0)` |
| `universalProofTM` | for all `p`, `Qb (oracleCost (fun _ => false) p) = true` |
| `two_codes`, `cost_nonconstant` | two distinct codes; empty-oracle cost nonconstant |
| `breakRel` | some Boolean oracle and code with `Qb (oracleCost O p) = false` |
| `breakAlg` | some `Int` oracle agreeing with the empty Boolean oracle on values 0/1, with `Qb (algCost Atild p) = false` |
| `boundedViolators` | some `N` with `Qb c = true` whenever `bits c + actions c >= N` |

Two consequences of `tmCost` drive every test below:

1. Every TM cost is `(fuel, q)` for some query count `q`, success or
   fuel exhaustion (`none` gives `q = 0`).
2. Pump lemma (kernel-checked in `lean/CandidateShadow.lean` as
   `pump_tmCost`): for `fuel >= 1` and every `q`, the unconditional
   pair-of-queries code `pumpCode q` on input 0 has empty-oracle cost
   `(fuel, q)`. So the empty-oracle spectrum at fixed fuel is the whole
   vertical line `{fuel} x Nat`, and `universalProofTM` forces
   `Qb (fuel, q) = true` for all `q`, contradicting `breakRel`.
   At `fuel = 0` every cost is `(0,0)`, contradicting
   `cost_nonconstant`. Hence `no_tmBarrierSlot : not Nonempty
   TMBarrierSlot` (kernel-checked, 0 `sorryAx`).

The necessity bounds from SlotIIAtom section 24 and `BarrierFree.summary`
are also checked per candidate: `not_large`, `not_of_alg_factorization`,
`not_of_costO_oracle_independent`, `not_of_isNaturalTM`, plus genuine
oracle dependence of both costs. All of them follow once
`BarrierFree` data exists, and all of them are moot if `breakRel`
contradicts `universalProofTM`, which is the pump failure.

Checker obligation: `TMConstructivePoly` asks for an `OCode` checker
deciding `Qb` within a polynomial fuel bound in `c.1 + c.2`. Every
candidate here has a finite false set (forced by `boundedViolators`),
so a finite-table checker is plausible on paper; the exact `OCode`
and polynomial are named UNKNOWN below where relevant. Note the checker
decides `Qb` only. It does not compute `oracleCost`.

The algebraic evaluator (`AEvalnQ`, an `Int`-oracle analogue of
`OEvalnQ` whose query branch can sense values outside `{0,1}`) is not
in the tree. Candidates use it as a named design component:
`algCost At p = (fuel, q_AE)` on success, `(fuel, 0)` on failure, where
`q_AE` counts queries of the `Int` evaluation. On bool-embedded inputs
(values in `{0,1}`) `AEvalnQ` coincides with `OEvalnQ` clause by
clause, which is exactly the `costA_bool` field. Constructing `AEvalnQ`
in Lean is a named UNKNOWN, not assumed proved.

## Candidate C1: counting/compression spectrum

- `fuel = 3`; `oracleCost` forced by `tm_consistent`;
  `algCost` via `AEvalnQ` with one extra-query branch on value 2.
- `Qb c = false` iff `c = (1,0)` or `c = (3,2)`; `true` otherwise.
  Compression story (design input only): `(3,2)` is the single
  unreachable-at-budget point. The story adds nothing formal.
- `f = (1,0)`. Universal strategy (intended): empty-oracle query
  counts avoid 2, so only `(3,0)` and `(3,1)` occur and both pass.
- BreakRel intended: an oracle/code pair reaching `(3,2)`.

Tests: universal FAIL (pump lemma at `q = 2`: `pumpCode 2` at the empty
oracle already costs `(3,2)`). `breakRel` alone PASS (any oracle, the
same pump code reaches `(3,2)`), but jointly inconsistent with
universal. `breakAlg` PASS on paper given `AEvalnQ` (constant-2 oracle
triggers the extra-query branch, agreement vacuous). Bounded
violators PASS with `N = 6` (false sums 1 and 5). `f` cheap, nonzero,
not in empty range PASS given universal at `(3,0),(3,1)` only, moot
after the universal FAIL. Two codes and nonconstant cost PASS (`q=0`
vs `q=1` pump codes). Checker: finite false set, exact `OCode` and
polynomial UNKNOWN (deciding lemma: exhibit a Mathlib code deciding
equality to two fixed pairs, then `TMConstructive.of_code`). Verdict:
KILL. Cause: pump spectrum saturation at `(3,2)`.

## Candidate C2: algorithmic-method shape (design input only)

- `fuel = 4`; `oracleCost` forced; `algCost` via `AEvalnQ` (value-2
  branch adds queries).
- First version: `Qb c = false` iff `c = (0,1)` or (`c.1 = 4` and
  `c.2 >= 2`). Bounded violators FAIL for this version: falsity at
  arbitrarily large `c.2` makes the property large, and
  `not_natural_of_bounded_violators` / `BarrierFree.not_large` kill it.
- Tinker: bound the false band, `2 <= c.2 <= 5`. Bounded violators
  then PASS with `N = 10`. `f = (0,1)`.
- Universal strategy (intended, from the algorithmic method being
  mimicked as a shape only): every empty-oracle algorithm is sped up
  below 2 queries at clock 4. No runtime claim is made here.

Tests: universal FAIL (pump codes at `q = 2,3,4,5` attain every false
point at the empty oracle). `breakRel` alone PASS (pump code, any
oracle), jointly inconsistent. `breakAlg` PASS on paper given
`AEvalnQ`. Not-large PASS after tinkering. Checker finite-table,
UNKNOWN exact code as in C1. Structural note: the method content
itself (a diagonalizer, a speedup) cannot be encoded in
`Qb : Cost -> Bool`; only the cost spectrum is visible to the form,
and the spectrum is saturated by pump codes that are not method
instances at all. Verdict: KILL. Causes: pump saturation, and
method-invisibility at this grade.

## Candidate C3: self-reference/diagonal

- `fuel = 5`; `oracleCost` forced; `algCost` via `AEvalnQ`.
- Design: a fixed code `D` and an oracle `O_D` read off `D`'s own
  query trace, with `Qb` false at `(5, q*)` where `q*` is `D`'s query
  count under `O_D`, plus `f = (1,1)`.

Tests: statability FAIL as designed. `Qb` sees only the cost pair, so
the self-reference must collapse to a concrete numeral `q*`; there is
no field that can see code identity. UNKNOWN named: an OCode-grade
recursion theorem for query traces (deciding experiment: formalise a
fixed point for the trace function of `OEvalnQ`, or show the fuel
guard `n <= k` blocks it). Even granting that, universal FAIL by the
pump lemma at the numeral `q*`. `breakAlg` PASS on paper given
`AEvalnQ`. Bounded: `N = 7 + q*` once `q*` is a numeral, PASS.
Checker finite-table UNKNOWN. Verdict: KILL. Causes: statability
collapse to a numeral, then pump saturation.

## Candidate C4: algebraic-geometry-flavoured (label only)

- `fuel = 6`; `oracleCost` forced; `algCost` via `AEvalnQ` where the
  value-2 branch is the "border" branch adding queries up to 7.
- `Qb c = false` iff `c = (1,0)` or `c = (6,7)`. `f = (1,0)`.
  The geometric name is a metaphor for the extra-query branch; no
  algebraic structure enters any field.

Tests: universal FAIL (pump at `q = 7`). `breakAlg` PASS on paper
given `AEvalnQ` (constant-2 oracle, agreement vacuous, cost `(6,7)`).
`breakRel` alone PASS, jointly inconsistent. Bounded PASS with
`N = 14`. Checker finite-table UNKNOWN. Necessity bounds: algebraic
non-factoring holds by the value-2 branch design, but moot. Verdict:
KILL. Cause: pump saturation at `(6,7)`; flavour invisible to the form.

## Candidate C5: oracle-separation transplant (BGS shape)

- `fuel = 2`; `oracleCost` forced; `algCost` via `AEvalnQ`.
- `Qb c = false` iff `c = (1,0)` or `c = (2,9)`. `f = (1,0)`.
  Intended `breakRel`: a diagonal oracle that stops a search loop
  after exactly 9 queries, giving `(2,9)`.

Tests: universal FAIL (pump at `q = 9` at the empty oracle). The
diagonal content of the oracle is invisible to `tmCost`, which counts
queries only. Bounded PASS with `N = 12`. `breakAlg` PASS on paper
given `AEvalnQ`. Checker finite-table UNKNOWN. Verdict: KILL.
Cause: pump saturation; oracle identity invisible to the cost.

## Tinkers after the first kills

- T1 fuel 0: every cost `(0,0)`; `cost_nonconstant` FAIL. KILL.
- T2 restrict `Alg` to exclude pump codes: not available. `TMCodeSlot`
  fixes `Alg = OCode x Nat` in both `tm_consistent` and
  `universalProofTM`. A restriction is a form repair (R1 below), not
  a candidate.
- T3 larger fuel, or false point at huge `q`: pump lemma is for all
  `fuel >= 1` and all `q` (code size grows, code size is unbounded in
  `Alg`). KILL.
- T4 false point reached only on fuel exhaustion: exhaustion costs
  `(fuel, 0)`, attained at the empty oracle by the zero code. KILL.
- T5 move to behaviour grade (`CodeBarrierSlot`, free `oracleCost`):
  an explicit engineered inhabitant is kernel-checked in the shadow
  (`engineeredCodeBarrierSlot`). It passes every `CodeBarrierSlot`
  field, but its `oracleCost` is stipulated, not machine-computed:
  `tm_consistent` FAIL, no TM evaluator, no PPT reading. Verdict:
  KILL as a filler candidate; KEEP as evidence that the behaviour
  grade alone is too weak and that `tm_consistent` with a single
  global fuel is the load-bearing joint (and, as shown, too strong).
- T6 form repairs (not candidates in the current form):
  - R1 per-code clock: replace the single `fuel` field by a clock
    `B : OCode x Nat -> Nat` (for example code size plus input plus
    1), cost `(B p, q)`. Pump code for `q` then has a larger clock, so
    the spectrum is no longer a vertical line. The spectrum-gap
    question becomes real and UNKNOWN. Deciding experiment: exhaustive
    small-clock spectrum computation in Lean (`#eval` over bounded
    code size) for the empty spectrum versus oracle spectra at fixed
    bits coordinate.
  - R2 TM2 grade (sister room A territory): cost from `tmStepQ`
    steps and queries, where pumping queries also raises steps.
    UNKNOWN spectrum question, same deciding experiment shape.
  - R3 clocked subclass: restrict `Alg` to codes clocked within a
    polynomial of input size with code size bounded likewise. Pump
    codes for large `q` then need large inputs, moving the bits
    coordinate. UNKNOWN.

## Survivors (simultaneous single-fuel scope)

None at TM grade. The single sharpest surviving direction is the
repaired-form spectrum question R1/R2/R3: with a per-code or
per-input clock, is some oracle-attainable cost absent from the
empty-oracle spectrum at the same bits coordinate? That question is
open, is not a candidate in the current form, and is decided by the
named spectrum computation, not by further Q invention. Q invention
is finished at this grade: the pump lemma shows no `Qb` choice helps.

## Phase retest: V1 per-code clock (loop item1_03)

Form (SPEC-CHANGE where clock simultaneity is dropped; ONE Qb
retained): `clock : (OCode x Nat) -> Nat` replaces the global fuel;
`oracleCost O p = tmCost (fun n => O (OCode.query, n)) (clock p)
p.1 p.2`; all other fields as in TM grade. Kernel shadow:
`lean/CandidatePhaseShadow.lean`, EXIT=0, 0 sorryAx.

Conditional pump (kernel): `v1_pump_imp` - impossibility returns
exactly under the extra hypothesis that the clock has one value
`>= 1` on the whole pump family and on the breaking code.
`v1_zero_imp`: clock identically 0 kills `cost_nonconstant`.

Spectrum method: `OEvalnQ` is well-founded recursion, so kernel
`decide` over `tmCost` gets stuck. The shadow defines a structural
replica evaluator `evalB` (budget recursion) and proves
`evalB_eq_OEvalnQ` (equal at sufficient budget) and
`costB_eq_tmCost`; spectrum `decide` runs over `costB`. Table
completeness (generated `codesUpTo n` equals all codes of size
`<= n`) is NOT proved: named UNKNOWN, deciding lemma is the
generation-completeness induction on codes. Spectrum verdicts below
are over the generated table.

Natural clock `size(c) + input + 1`, per candidate:

- C1 point (3,2): PASS-TOY (upgraded item1_14). Kernel over generated table:
  `spec_clock3_C1` - (3,2) empty-unattainable and oracle-attainable
  (mask 1, code rfind'(query)). Completeness over ALL codes at clock 3
  proved item1_14 (`clock3_complete` via `mem_codesUpTo_self`),
  gap genuine, evasion instance `clock3EvasionBarrier` kernel.
  breakAlg uses the stipulated value-2 override (toy), AEvalnQ
  machine design still UNKNOWN, unchanged.
- C2 band (4,2..5): FAIL. Kernel `spec_clock4_C2`: (4,2) IS
  empty-attainable at clock 4 (pair of queries, size 3, input 0).
  A tinkered band starting at q=3 is UNKNOWN (named experiment:
  clock-4 empty spectrum maximum).
- C3 (numeral q* at clock 5): UNKNOWN as stated (q* never fixed;
  statability collapse unchanged). If q*=3, FAIL by the prec pump
  below.
- C4 point (6,7): UNKNOWN. Kernel `decide` over the clock-6 table
  failed to reduce (no theorem claimed). Compiled #eval evidence
  (not kernel): (6,7) absent from the empty clock-6 spectrum.
  Oracle side over all 128 masks at clock 6 is the named experiment.
- C5 point (2,9): FAIL. Kernel `spec_clock2_C5`: unattainable under
  every mask oracle at clock 2 (only size-1 codes).
- T1 zero clock: FAIL (`v1_zero_imp`).
- T3 (huge q at fixed clock): the original pump argument fails, but
  a prec pump replaces it at clock 5 (next item). UNKNOWN in general.
- T4 exhaustion-only falsity: FAIL on paper. The zero code at input
  `clock-2` attains `(clock,0)` at the empty oracle (guard passes),
  so exhaustion costs are empty-attainable at every clock reached.

New candidate C6 (branching code): `branchCode = rfind'(comp query
right)`, input 0. Natural clock 5: FAIL. Empty cost (5,1); oracle
true at 0,1 gives fuel exhaustion `(5,0)` because the rfind guard
`Nat.pair 0 m <= fuel-1` fails at m=2 (pair 0 2 = 4 > 3 at fuel 4
level... precisely: at fuel 5 the m=2 level needs pair 0 2 <= 2).
And the intended point (5,3) is empty-attainable anyway by the prec
pump `prec(query,query)` at input 1: kernel `spec_clock5_prec_pump`
((5,3) in empty spectrumCosts 5, explicit witness). Prec recursion
is a second pump mechanism the per-code clock does not block,
because its codes are small.

Engineered-clock toy (kernel): `engineeredClockBarrierV1` passes
every V1 field with machine-computed costs: clock singles out
branchPair `(branchCode,0)` at clock 7 (fuel 7 guards pass:
pair 0 2 = 4 <= 4), bumps every other natural-clock-7 pair to 8,
Qb false exactly at (1,0) and (7,3), breakRel oracle true at query
values 0,1 gives (7,3), breakAlg via the value-2 override in
`algCostEng`. Labelled TOY: clock and Qb stipulated (finite), costs
machine-computed. This is an evasion of `v1_pump_imp` by violating
its constancy hypothesis, not a filler.

Checker obligation under V1: unchanged finite-table UNKNOWN
(exact OCode checker and polynomial not exhibited); moot for the
natural-clock FAILs, open for C1/C6-toy.

## Phase retest: V2 staged fuels (loop item1_04, SPEC-CHANGE)

Form: `fuelU` for the universal field, `fuelB` for breakRel cost,
ONE Qb, machine costs `tmCost` at the respective fuel. This is
staging in the RUN 1617 sense: SLOT-II-NOT-FILLED-BY-STAGING applies
verbatim, so every PASS below is toy-grade under a SPEC-CHANGE,
never a slot (ii) filling.

Conditional pump (kernel): `v2_pump_imp` - impossibility returns
exactly when `fuelU = fuelB >= 1`. `v2_zero_imp`: `fuelU = 0` kills
U-side `cost_nonconstant`.

Toy inhabitant (kernel): `engineeredStagedV2`, fuels 3 (U) and 5
(B), Qb false at (1,0),(5,3), breakRel by pumpCode 3 at fuelB,
breakAlg by the value-2 algCost override, machine-computed oracle
costs throughout. Labelled TOY.

Retest C1-C6 + T1/T3/T4 under V2 (fuelU fresh, distinct from every
false-point bits value; fuelB = the candidate's original fuel;
breakRel by the pump code for the false query count at fuelB;
universal holds because U costs have bits fuelU, off every false
point; bounded/checker as before):

- C1 (3,2): PASS-TOY (fuelU 6, fuelB 3). SPEC-CHANGE.
- C2 bounded band q=2..5 at bits 4: PASS-TOY (fuelU 7, fuelB 4,
  pump 3 in band). The original unbounded version still FAILS
  bounded violators under every variant. SPEC-CHANGE.
- C3 numeral q*: PASS-TOY conditional on fixing a numeral
  (fuelU fresh, fuelB 5, pump q*). The self-reference content still
  collapses to the numeral (statability failure unchanged); the
  OCode recursion-theorem UNKNOWN is moot under V2. SPEC-CHANGE.
- C4 (6,7): PASS-TOY (fuelU 8, fuelB 6, pump 7). SPEC-CHANGE.
- C5 (2,9): PASS-TOY (fuelU 9, fuelB 2, pump 9). SPEC-CHANGE.
- C6 branchCode: PASS-TOY (fuelU 3, fuelB 7, branch_oracle_cost
  (7,3) at fuelB; universal bits 3). SPEC-CHANGE.
- T1 both fuels 0: FAIL (`v2_zero_imp` for fuelU=0; fuelB=0 break
  cost is (0,0), already U-attained). Staging with fuelB>=1 is no
  longer T1.
- T3 huge q: PASS-TOY staged (pump at fuelB attains any q).
  SPEC-CHANGE.
- T4 exhaustion-only (false at (fuelB,0)): PASS-TOY staged
  (fuelU != fuelB, U costs never have bits fuelB). SPEC-CHANGE.

Checker under V2: finite-table UNKNOWN as before. breakAlg under
V2 uses the stipulated algCost override (value 2), not an
AEvalnQ machine; labelled toy.

## Phase retest: V3 clocked subclass (loop item1_05, SPEC-CHANGE)

Form: global fuel, but universal/breakRel range only over a stated
subclass predicate on codes. Class restriction is a SPEC-CHANGE
(the RUN 1607 universal runs over ALL PPT algorithms).

Conditional pump (kernel): `v3_pump_imp` - impossibility returns
exactly when the pump family lies inside the subclass (fuel >= 1).
`v3_zero_imp`: fuel 0 kills subclass cost-nonconstancy.

Toy inhabitant (kernel): `engineeredSubclassV3`, fuel 5, subclass
the finite list codes of size <= 2 with inputs 0/1 (20 pairs),
point (5,2) via `rfind'(query)` at input 0 under the oracle
"query value 0" (`rfindQuery_oracle_cost`); universal over the
list by kernel `decide` (`subListV3_all_ok`, propext only);
machine-computed costs, stipulated Qb/algCost override. TOY.

Retest under V3 (per candidate, subclass choices as stated):

- C1 (3,2), fuel 3, subclass size<=2, input 0: PASS-TOY. Empty
  spectrum in subclass {(3,0),(3,1)}; oracle mask bit0 gives (3,2)
  via rfind'(query) (kernel pattern as spec_clock3_C1).
- C2 band, fuel 4, subclass size<=2, inputs<=1: PASS-TOY. Empty
  subclass max q=1 avoids band 2..5; oracle gives q=2 at input 0.
  (Pair and prec pumps are size>=3, excluded.)
- C3 numeral q*, fuel 5: PASS-TOY iff q*<=2 (subclass size<=2,
  input 0, rfind'(query) oracle q=2). For q*>=3: FAIL in that
  subclass (guard caps rfind at q=2); larger subclasses admitting
  prec attain (5,3) empty (kernel prec pump). UNKNOWN for q*>=4
  in intermediate subclasses; named experiment: fuel-5 subclass
  spectrum decide over size<=S, input<=X lists, S=3..5.
- C4 (6,7), fuel 6: UNKNOWN. Size<=2 subclasses cap oracle q at 2
  (guard); pair-tree attainment needs size>=13 and is empty-side
  too. Named experiment: fuel-6 subclass spectrum over
  size<=S, input<=X for S=3..6 (kernel decide may hit the clock-6
  reduction limit; compiled #eval is the fallback evidence grade).
- C5 (2,9), fuel 2: UNKNOWN leaning FAIL. Any subclass containing
  a q=9 code at fuel 2 (pair trees, prec amplification) also
  attains (2,9) empty on the tested shapes; subclasses excluding
  them cannot break. Named experiment: fuel-2 spectrum over
  size<=18 list (kernel decide infeasible at that size; compiled
  search is the named fallback, grade labelled).
- C6 branchCode, fuel 7, subclass size<=4, input 0: UNKNOWN kernel.
  On paper empty subclass spectrum avoids (7,3) (prec at input 0
  stops at m=0; pair pumps cap at q=2 by size) and branchCode
  oracle gives (7,3). Named experiment: kernel all-decide over
  codesUpTo4 x {0} at fuel 7 (may hit reduction limits; the
  size<=2 inhabitant above is the kernel-proven analogue).
- T1 fuel 0: FAIL (`v3_zero_imp`).
- T3 huge q: scoped PASS-TOY only for branching-attainable q
  inside the subclass (q=2 at fuel 5 size<=2); FAIL beyond guard
  caps. No uniform verdict.
- T4 exhaustion (fuel,0): FAIL for natural subclasses containing
  the zero code or an exhausting code; PASS-TOY only for crafted
  subclasses excluding both (singleton-list craft, labelled toy).

Checker under V3: finite-table UNKNOWN unchanged.

## Root attempt: coverage schema and evasion (loops item1_06/07)

General schema (`lean/CandidateCoverageShadow.lean`, EXIT=0, 0
sorryAx): one Qb; clockU/clockB arbitrary clock assignments;
predU/predB arbitrary subclass predicates; oracle costs
machine-grounded by `tmCost` at the respective clock (A1);
universal over predU at the empty oracle; breakRel/breakAlg over
predB; cheap f; bounded violators; nonconstant U cost. V1, V2, V3
are instances by setting fields (equal clocks / constant unequal
clocks / proper predicates); simultaneity A3 is clockU=clockB and
predU=predB pointwise.

Conditional endpoint (kernel): under A4 attainability (for every
B-code p and count q', some U-code attains (clockB p, q') empty),
no SchemaBarrier exists (`schema_pump_imp`,
`schema_no_attainable`), for every schema instance at once.
Attainability derives when the clock is constant (original
single-fuel regime, `attainable_of_const_clock`) or input-only
with pump closure and clock>input
(`attainable_of_input_clock`); both derivations carry named
pump-closure hypotheses on the U predicate.

Evasion (kernel, loop item1_07): `evasionBarrier` is a
SchemaBarrier instance - simultaneous (A3 holds by
`evasion_simultaneous`), ONE Qb, machine-computed costs at the
two-valued singling clock (7 at branchPair, 8 elsewhere), cheap
f, bounded - and `evasion_not_attainable` proves it violates A4:
at clock 7 the only U code is branchPair, whose empty cost is
(7,1), never (7,3). Honest root verdict: the coverage theorem is
FALSE without A4. A4 is an EXTRA modelling axiom, independent of
A1+A2+A3+A5 in the schema (evasion instance is the model).
Endpoint theorem, precise form: A1 (modelling) + A2/A3/A5 (spec)
+ A4 (extra, named) jointly inconsistent with a barrier; without
A4 a machine-computed phase inhabitant exists (toy clock/Qb
stipulated, costs machine-computed, labelled toy). No deciding
experiment remains for A4's independence - the evasion instance
is the decision. What remains open is only whether A4 follows
from some further regularity on admissible clocks (e.g.
input-factoring clocks, where item1_06 derives it); that
regularity is itself a modelling choice, named here as A4'.

Scoped consequence for candidates: C6's engineered-clock toy is
the V1 face of this evasion. Phase forms admit inhabitants
exactly by violating attainability (singling clocks, staged
clocks, pump-excluding subclasses); natural-clock spectra fail
attainability only where pumps close the gap (clock 3 gap open
pending completeness, clocks 4/5 closed by pair/prec pumps).

## Attainability in real clock classes (loops item1_08-12)

Question: does A4 follow from natural clocks/costs, or is it
independent there too? Shadow: `lean/CandidateAttainShadow.lean`
(EXIT=0, 0 sorryAx; size-clock spectrum chunk carries one
disclosed native_decide axiom, everything else standard trio).

| class | verdict | kernel core | named gap / experiment |
|---|---|---|---|
| 1a clock = size | INDEPENDENT (evasion at (4,4)) | `sizeEvasionBarrier`, `sizeEvasion_not_attainable`, completeness `mem_codesUpTo_self`, witness kernel decide | spectrum chunk native_decide disclosed (kernel decide stuck on generated tables) |
| 1b clock = 2^size, size^2 | INDEPENDENT general (saturation_01 correction item1_19: s=4 gap (16,4) kernel witness pair zero (rfind' query) mask19, empty s4 exactly {0,1,2,3,5}; item1_13 "spectra coincide" held only s=3 and smart masks) | sweep spectra sizes 3,4 |
| 2 input clocks (poly, witness) | DERIVABLE | `attainable_of_input_clock_witness`, poly2/const corollaries, weakened `schema_pump_imp'` | degenerate B(x)=x boundary on paper (guard vacuity) |
| 3 TM2 costs (steps,queries) | DERIVABLE (scoped runQ model) | `tm2_attainable_breaking`, `tm2_attainable_pos` via query-chain + pop-loop padding | TM2 slot structure itself not formalized; cost convention scoped in loop item1_10 |
| 4 consumed clocks | INDEPENDENT (gap (4,16)) | `evalB2_queries_le_consumed`, `consumed_not_attainable`, `loopClock`/`loop_oracle_cost` | evalB2-to-tmCost projection lemma not proved; allotment choice named |

Reading: attainability is exactly as strong as clock regularity.
Allotted-fuel clocks that grow with input (class 2) or TM2
steps-to-halt (class 3, scoped) make padding free across the
steps/queries coordinates, so the pump lifts and the scoped
slot is empty there. Clocks tied to program text (class 1a) or
to empty-oracle consumed time (class 4) let oracle-branching
codes spend hidden iteration the empty spectrum cannot match
at the same clock; there A4 is independent and toy inhabitants
exist (machine-computed costs, stipulated clock/Qb). No class
above admits a filler: derived classes are empty by the pump,
independent classes admit only the labelled toys.
