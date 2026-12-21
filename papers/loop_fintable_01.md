# WATSON loop fintable_01 - finite table checkers at OCode grade (uniform, table as data)

QUESTION: Can the eq/le/zeroPair exhibits (SlotIIAtom S19, S25,
S29, S33, S34) be generalized to ONE uniform construction that
takes a finite table as data (a List) and returns an OCode-grade
checker with an explicit polynomial fuel bound, so that any slot
whose Qb agrees with the table (precisely: at every cost) is
TMConstructivePoly?
Effect terms: if the construction is uniform, every finite-table
property (generated spectra included) becomes a concrete-property
checker at TMConstructivePoly grade by one bridge theorem, with
no per-table hand proofs. If the fuel bound secretly grows worse
than polynomial in input size plus table measure, that growth is
the honest verdict and must be stated, not hidden in a constant.

DOMAIN CENSUS (per object, never averaged):
- D1 accept tables: actors `tableCode T`, `entryDistCode` (S33
  eqCode on encoded input and encoded entry), `minCode` (S33
  subCode twice); currency fuel at common `k + 1` against the
  nested-pair bound; anchor `evaln_tableCode`, degree-8 master
  bound in `(s + C)`, `s = a + b`, `C = tableMeasure T`.
- D2 reject tables: actors `rejTableCode T`, `neEntryCode`
  (`1 - min dist 1`), S19 `addCode` fold; currency same common
  fuel; anchor `evaln_rejTableCode`, output bounded by length.
- D3 bridge: actors `TMConstructivePoly.of_code_poly` (S29),
  `tablePoly T`; currency agreement hypothesis at EVERY cost;
  anchor `tmConstructivePoly_of_acceptTable`,
  `tmConstructivePoly_of_rejectTable`. A subdomain-only agreement
  hypothesis does not reach TMConstructivePoly (its quantifier is
  over all costs); the upgrade hypothesis is named in D4.
- D4 clock-3 exhibit: actors generated spectrum
  `spectrumCosts empty 3` over `codesUpTo 2` (CandidatePhaseShadow),
  compiled `#eval` this loop: `[(3,0),(3,0),(3,0),(3,0),(3,1),(3,0),
  (3,0),(3,0),(3,0),(3,1)]`, deduplicated `[(3,0),(3,1)]`;
  currency completeness of the generated table as ALL codes of
  size at most 2; anchor item1_03 C1, completeness landed meanwhile
  in sister commit a39eea76 (`clock3_complete` in
  CandidateAttainShadow, credited here, not imported), kernel
  `clock3_not_mem_32` over the explicit list.
- D5 size-4 slice: actors reject table `[(4,4)]`, sizeEvasion
  point (item1_08); currency concrete-property check at one evasion
  point; anchor `tmConstructivePoly_ne44`, labelled toy-spectrum
  exhibit, NOT a filler.
- D6 TM2 grade: actors S31 `TM2ConstructivePoly`, S34 concrete
  bridge; currency TM2 machine construction and halt uniqueness;
  anchor missing lemmas (M1) uniform `T ↦ tm_T` machine with run
  characterization at poly time in `a + b + 1`, (M2) step-none for
  `tm_T`. Neither is proved here; `evaln_tableCode_poly` supplies
  the OCode half of the S34 simulation shape only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (the table as a bindable ordinary term,
a List, with the checker accruing its fuel residual from that term)
with Fig 6 :32 (eq/le/zeroPair instruments improved into one fold
construction) and Fig 8 :40-42 (the TM2 table machine is
unreachable-at-this-budget, a named missing lemma, not
underivable-in-principle; clock-3 completeness was likewise a
named gap until the sister room landed it meanwhile, a39eea76).
TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` S19, S25, S29, S30, S31, S33, S34 at HEAD
  95e1709d+ (read this loop): `evaln_addCode`, `evaln_subCode`,
  `evaln_eqCode`, `pair_nested_le`, `evaln_comp_of`, `evaln_pair_of`,
  `TMConstructivePoly.of_code_poly`, `TM2SimByOCode` shape.
  Prediction: composing the S33 codes at one common fuel keeps
  every obligation inside one nested-pair bound. Corroborated:
  the master bound `fuelBoundNat (4 * U + 4)` dominates all
  component, slack, and guard obligations uniformly in the table.
- `lean/CandidatePhaseShadow.lean` spectrum generation (read and
  `#eval`-computed this loop on a scratch copy, deleted after):
  clock-3 empty spectrum deduplicates to `[(3,0),(3,1)]` and
  `spec_clock3_C1` (kernel, sister file) agrees that `(3,2)` is
  absent over the generated table. Prediction: the explicit clock3
  list matches the generated table. Corroborated by the compiled
  computation. Completeness as ALL size at most 2 codes landed
  meanwhile in sister commit a39eea76 (`mem_codesUpTo2_of_size_le`,
  `clock3_complete`, `clock3_gap` in CandidateAttainShadow; read
  by line search this loop, credited, not imported or reproved
  here, so this file stays standalone against SlotIIAtom).
- `lean/CandidateAttainShadow.lean` size-4 spectrum and evasion
  (read this loop; sister room live, not edited, not imported):
  `(4,4)` is the size-clock evasion point. Prediction: a
  one-entry reject table at `(4,4)` is the right toy slice.
  Corroborated by `sizeEvasion_not_attainable` there; this loop
  adds only the checker side.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per domain):
- D1/D2/D3 PASS kernel: uniform `tableCode` and `rejTableCode`
  constructions (recursion on the List, no per-table proof),
  `evaln` correctness at every fuel `k + 1` with
  `k ≥ fuelBoundNat (4 * tableU T (a+b) + 4)`, and bridges to
  `TMConstructivePoly` under the precise everywhere-agreement
  hypotheses. Fuel: explicit polynomial of degree 8 in
  `s + C` (`tablePoly T`, coefficients through the fixed table
  measure `C`); for a fixed table, polynomial in input size
  `a + b` as S25 requires. No rfind' search, no exponential fuel.
- D4 PASS with sister-credited completeness: clock-3 exhibit landed
  as data `clock3Table = [(3,0),(3,1)]`, kernel
  `(3,2) ∉ clock3Table`, and `tmConstructivePoly_clock3Table`
  under everywhere agreement with that list. Completeness
  (generated `codesUpTo 2` equals all size at most 2 codes at
  clock 3) landed meanwhile in sister commit a39eea76
  (`clock3_complete`); the identification
  `∀ c, AttainableAtClock3 c ↔ c ∈ clock3Table` is that theorem
  composed with the deduplication, credited and NOT reproved here.
  The list itself is the generated table deduplicated (compiled
  `#eval` this loop, disclosed; the membership facts used here are
  kernel `decide` over explicit data).
- D5 PASS as toy: `tmConstructivePoly_ne44` decides
  `Qb c = true ↔ c ≠ (4,4)` via the one-entry reject table.
  Labelled toy-spectrum exhibit at the sizeEvasion point, NOT a
  filler, NOT a spectrum claim.
- D6 NOT LANDED, missing lemmas named exactly: (M1) a uniform TM2
  machine `tm_T` with `tm2Run` characterization (verdict iff table
  membership, resp. nonmembership) in time polynomial in
  `a + b + 1`; (M2) halt uniqueness for `tm_T`. With (M1) and (M2),
  the S34 bridge plus `evaln_tableCode_poly` would give the TM2
  grade. OCode grade is the endpoint of this loop.
- No filler claim (table exhibits are concrete-property checkers
  like zeroPair), no P=NP or P≠NP claim, no circuit lower bound.
Shadow: `lake env lean FiniteTableCheckerShadow.lean` EXIT=0,
0 sorryAx, no native_decide anywhere; every theorem prints the
standard trio `[propext, Classical.choice, Quot.sound]` or a
subtrio (`[propext, Quot.sound]` for `fuelBoundNat_ge`,
`enc_le_tableMeasure`). Design/shadow only.

Closures searched: SlotIIAtom S19/S25/S29/S30/S33/S34 combinators;
generated clock-3 spectrum (compiled); size-4 evasion point.
Not searched this loop: TM2 machine synthesis for tables (D6
missing lemmas), clock-3 completeness reproof (sister landed
a39eea76, credited only), spectra beyond the two exhibits, any
filler existence.
