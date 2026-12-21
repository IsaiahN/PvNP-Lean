# WATSON loop item1_21 - Path B 4b: eliminate last native tables (pset symbolic route)

QUESTION: Can size3_F8_oracle_all (256 masks) and
size3_F9_oracle_all (512 masks) be reproved kernel-side, by
symbolic per-code spectrum analysis or decide+kernel, leaving
no Lean.ofReduceBool anywhere in CandidateAttainShadow?
Effect terms: these two tables are the last compiled-evaluation
theorems in the machinery file. Kernel replacements make the
whole file (including candidateN3 chain from item1_20) axiom
clean; failure would shrink-to-disclose the remaining surface.

DOMAIN CENSUS (per table/route, never averaged):
- D1 decide+kernel measurement: actors one 16-mask chunk
  (10240 costB evaluations); currency kernel whnf throughput;
  anchor probe this loop (passed within 141s total file compile;
  extrapolated full tables 531k evaluations - not attempted to
  completion, symbolic route chosen instead).
- D2 pset definition: actors budget-structural pair-set of
  exact (output,queries) pairs over all oracles; currency
  symbolic spectrum per code; anchor pset definition.
- D3 pset soundness: actors evalB executions; currency
  membership in pset; anchor pset_sound (budget induction,
  cases-on-subcall-results pattern from evalB2 bounds).
- D4 subset tables: actors exactList3 x inputs<8/9; currency
  q in {0,1,2,3,5}; anchor pset_subset_F8/F9 (decide+kernel).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-20. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Saturation_01 method (sister loop, read item1_19): exact
  consistent-assignment enumeration per code/input for oracle
  spectra. Prediction: pair-set over all oracles (pset),
  proved sound by budget induction, decides the same spectra
  kernel-side on small tables (decide+kernel worked on the
  size-4 table in item1_20). Corroborated: pset_subset_F8/F9
  by decide+kernel, standard trio [propext].
- Symbolic simp execution probe (this loop, failed/removed):
  full simp on evalB with symbolic oracle explodes steps on
  prec codes (cf duplication in prec clause); recorded here
  as the measured stall that motivated the pset route.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- REPLACED kernel-side: size3_F8_oracle_all and
  size3_F9_oracle_all now proved via oracle_spec3_mem
  (pset_sound + pset_subset tables), forward-referencing
  kernel versions renamed *_kernel in-file, original theorem
  names kept as aliases with identical statements.
  Axioms after: both [propext, Classical.choice, Quot.sound];
  pset_sound standard trio; pset_subset_F8/F9 [propext].
- Axiom inventory (whole file, this loop): grep for the
  compiled-evaluation token and its axiom name in
  CandidateAttainShadow.lean returns 0 occurrences (code and
  comments); #print axioms output likewise 0. EXIT=0 exact
  command `lake env lean CandidateAttainShadow.lean`.
- Method per table: F8/F9 oracle tables via pset (symbolic
  pair sets, budget induction soundness, subset tables by
  decide+kernel at maxRecDepth 100000). Decide+kernel chunk
  probe (16 masks) passed but was not scaled to full tables
  (estimated >20min kernel time vs symbolic route minutes).
- These theorems feed no candidate (rigor cleanup only, as
  tasked); no claim change anywhere. Docs wording updated
  (native mentions replaced with kernel-since notes).
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: decide+kernel chunk measurement, simp
symbolic execution (stall recorded), pset pair-set route.
Not searched this loop: sub-kernel mask spectra via compiled
DFS (saturation_01 territory, cited not reproved).
