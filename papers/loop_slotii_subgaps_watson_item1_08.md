# WATSON loop item1_08 - class 1 size clocks: attainability independent (evasion)

QUESTION: For clocks that are a computable function of syntactic
code size only (clock = size, 2^size, size^2 and kin), does
attainability follow from machine-grounding plus code padding,
or does the size spectrum separate?
Effect terms: size clocks are the most natural repair of the
single-fuel pinning (budget grows with program text). If padding
reaches every (clock, q) pair there, the pump lifts to size
clocks and padding lemmas replace the pump-closure hypotheses of
item1_06. If spectra separate at a small size, A4 is independent
in this class too and the evasion is the deciding experiment.

DOMAIN CENSUS (per object, never averaged):
- D1 size spectrum: actors codes of exact size 4, clock=size=4;
  currency queries at fixed size; anchor compiled spectrum probe
  (empty q in {0,1,2,3}, oracle q=4,5 attained) then kernel
  `size4_all_ok` (native_decide, disclosed).
- D2 completeness: actors generated table codesUpTo; currency
  coverage of all size-4 codes; anchor `mem_codesUpTo_self`
  (kernel, standard trio).
- D3 evasion instance: actors witness rfind'(prec(query,query))
  size 4; currency attainability at (4,4); anchor
  `sizeEvasionBarrier`, `witness_oracle_cost` (kernel decide),
  `sizeEvasion_not_attainable`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-07. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` probes and kernel theorems
  (this loop): compiled #eval spectra located the (4,4) gap
  (empty size-4 spectrum max q=3, oracle mask 1 attains q=4 at
  witnessCode); kernel `decide` over generated tables failed to
  reduce at whole-list and per-component chunk statements
  (stuck on beta-redex code terms from generation), so the
  spectrum chunk is `native_decide` (compiled, Lean.ofReduceBool
  axiom disclosed in file and axioms print; NOT kernel decide).
  Prediction from item1_03: prec recursion is the second pump
  mechanism; at size 3 it attains (5,3) under clock=syntactic
  size+input+1, but under clock=size alone fuel=size caps it.
  Corroborated: size-4 empty spectrum stops at q=3.
- `docs/slot_ii_atom.html` GAP_REAL_PPT paragraph (read this
  loop): amended this loop with the item1_07 scoping nuance
  (single-fuel modelling, RUN 1617 staging, A4 extra, evasions).
  Prediction: docs readers must not read TMBarrierSlot emptiness
  as RUN 1607 spec. Corroborated by amending the text.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (class 1 only, scoped):
- A4 INDEPENDENT in the size-clock class, by kernel-checked
  evasion (with one disclosed compiled component): clock =
  syntactic size, ONE Qb false at (0,1) and (4,4), witness
  rfind'(prec(query,query)) attains (4,4) under mask oracle 1
  (kernel `witness_oracle_cost` by decide over the replica),
  while no size-4 code attains (4,4) empty at inputs <4
  (`size4_all_ok` by native_decide, disclosed) and inputs >=4
  guard-exhaust to (4,0) (kernel `tmCost_guard`); table
  completeness kernel (`mem_codesUpTo_self`, standard trio).
  `sizeEvasion_not_attainable` kernel-checked modulo that one
  disclosed native_decide axiom in its dependency chain.
- Padding analysis: dummy-query pumps change size (pumpCode q
  has size 2q+1), so at fixed size s the query count is capped
  by structure, while oracle-branching codes (rfind over prec)
  spend the same size budget on oracle-dependent iteration.
  Junk-branch padding preserves query count only by adding
  constructors, i.e. by leaving the size class. Hence no padding
  lemma for size clocks in general; the (4,4) gap is the
  surviving spectrum separation, named exactly.
- Other size functions (2^size, size^2): compiled probe at
  2^size, size 3 (fuel 8) showed empty q up to 5 and oracle q
  up to 5 over masks 0..63, no separation found there; verdict
  for those functions UNKNOWN (named experiment: spectrum
  decide over exact-size tables at fuels 2^s and s^2 for s=3,4,
  kernel or disclosed compiled). The class verdict rests on
  clock=size as the stated representative; functions are
  verdicted per function, never averaged.
- Docs amended this loop (GAP_REAL_PPT paragraph).
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx (size4_all_ok chain carries Lean.ofReduceBool by
native_decide, disclosed; all other new theorems standard trio).
Design/shadow only: toy clock/Qb labelled, no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.

Closures searched: size-4 spectrum (compiled probe + disclosed
compiled kernel statement), size-3 2^size probe (compiled).
Not searched this loop: input clocks (next loop), TM2 costs,
evaluator clocks.
