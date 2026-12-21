# WATSON loop item1_20 - Path B rigor: remove candidateN3 native_decide dependency

QUESTION: Which exact native_decide chunks does candidateN3
depend on, and can they be replaced by kernel computation so
candidateN3 prints standard-trio axioms only?
Effect terms: N3 was labelled CANDIDATE-COMPLETE with a
disclosed compiled-evaluation axiom in its chain. A kernel
replacement removes the last non-kernel dependency from a
complete variant; a failed replacement would shrink and
itemize the remaining axiom surface honestly instead.

DOMAIN CENSUS (per chunk, never averaged):
- D1 inventory: actors #print axioms lines for candidateN3,
  size4_empty_ne, size4_all_ok (pre-loop att18e output);
  currency axiom surface; anchor: sole native dependency is
  size4_all_ok._native.native_decide.ax_1_1 (item1_08 chunk),
  reaching candidateN3 via size4_empty_ne -> universal.
- D2 kernel routes tried: actors plain decide (stuck on
  generation beta-redexes), rfl (maxRecDepth), normalized
  table decide (stuck), decide +kernel at maxRecDepth 100000
  (success); currency kernel reducibility; anchor probes this
  loop (removed before commit).
- D3 spillover chunks: actors size3 empty F8/F9 and size4_F16
  empty spectrum theorems (item1_13); currency same route;
  anchor replaced kernel-side this loop (propext only).
- D4 remaining native: actors size3 oracle F8 (256 masks) and
  F9 (512 masks) all-tables; currency 163k/368k compiled
  evaluations; anchor native_decide retained, disclosed.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-19. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Kernel decide experiments this loop (probes, removed):
  plain `decide` and normalized-table `decide` got stuck at
  `evalB (fun b => pair zero b) (rfind' zero)` beta-redex code
  terms (kernel whnf at reducible transparency does not force
  the generation redexes); `rfl` hit maxRecDepth; `decide
  +kernel` at maxRecDepth 100000 succeeded on the size-4 table
  (920 costB evaluations) and size-3 empty tables (640/720).
  Prediction from item1_08 stuck-term records: kernel
  evaluation needs full-transparency forcing. Corroborated.
- Sister ambient context (git log this loop): saturation,
  codeclock, richness, minfuel loops landing in parallel;
  none touch CandidateAttainShadow (checked by file ownership).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- REPLACED: size4_all_ok (the only native chunk in
  candidateN3's dependency chain) now proved by
  `decide +kernel` at maxRecDepth 100000, kernel-side.
  Axioms before: candidateN3 [propext, Classical.choice,
  Quot.sound, size4_all_ok._native.native_decide.ax_1_1];
  after: candidateN3 [propext, Classical.choice, Quot.sound]
  (standard trio, verified EXIT=0 exact command this loop).
  size4_all_ok itself now prints [propext] only;
  size4_empty_ne standard trio.
- Spillover replaced same route: size3_F8_empty_all,
  size3_F9_empty_all, size4_F16_empty_all now kernel
  [propext] (decide +kernel succeeded at 640/720/3680
  evaluations within compile).
- REMAINING native surface (itemized, not in candidateN3
  chain): size3_F8_oracle_all (256 masks x 80 codes x 8 inputs)
  and size3_F9_oracle_all (512 x 80 x 9) stay native_decide
  (Lean.ofReduceBool): kernel decide +kernel at 163k/368k
  evaluator calls was not attempted to completion (estimated
  kernel whnf blowup; compiled evaluation only). These two
  theorems feed no candidate instance; they are spectrum
  records from item1_13. Shrinking them further is the named
  follow-up (symbolic per-code oracle spectra, saturation_01
  DFS method) if ever needed.
- No filler claim change: N3 was already complete-variant;
  this loop only cleans its axioms. Docs/ledger updated.
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx, exact command re-verified this loop. Design/shadow
only: no P=NP or P!=NP claim, no circuit lower bound.

Closures searched: kernel decide variants on generated tables,
axiom inventory of N3 chain. Not searched this loop: sub-kernel
oracle-mask spectra (named above), sister TM2-slot internals.
