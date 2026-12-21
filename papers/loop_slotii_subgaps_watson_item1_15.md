# WATSON loop item1_15 - full combination matrix and closure narrowing

QUESTION: Were all combinations of the item-1 candidates tried
and tested (holds/doesn't), and can class-level theorems close
whole columns so the remaining live region is minimal and exact?
Effect terms: an exhaustive matrix with closure rules turns
fifteen loops of per-candidate verdicts into one checkable
artifact: generic theorems close the INPUT and scoped-TM2
columns (41 cells) and the SIM pump column, per-cell tests are
confined to spectra in V1nat/SIZE/1b/CONSUMED classes, and the
live region names the only experiments that can change any
verdict. Without it, the same closures get re-derived per cell.

DOMAIN CENSUS (per axis, never averaged):
- D1 Matrix A rows: candidates C1-C6, tinkers T1/T3/T4, toys
  Toy-B/V1/V2/V3/EV/SZ/CS; currency per-cell verdicts; anchor
  loops item1_01-14.
- D2 Matrix A columns: SIM, V1nat, V2, V3, SIZE, 2^SIZE, SIZE^2,
  INPUT, CONSUMED, TM2runQ, TM2full, BEHAV, FINCHK; currency
  clock/form class; anchor column-header closure theorems.
- D3 Matrix B: 7 slot-(ii) parts at SIM grade; currency which
  single part kills each row; anchor RUN 1607 parts (item1_03).
- D4 Matrix C: axioms A1-A5 x clock class; currency axiom
  status per class; anchor item1_06/07 axiom ledger.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-14. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Sister-room files in the worktree this loop `lean/TM2SlotShadow.lean`
  and `lean/FiniteTableCheckerShadow.lean` exist untracked with
  no landed loop record in git (checked by listing and git log;
  contents not used as verdicts). Prediction: TM2full and FINCHK
  columns are PENDING-SISTER until their loops land and are
  committed. Corroborated by the untracked status; cells marked
  PENDING-SISTER throughout, never filled from uncommitted work.
- Loops item1_01-14 and shadows CandidateShadow /
  CandidatePhaseShadow / CandidateCoverageShadow /
  CandidateAttainShadow (kernel records relied on): prediction -
  generic theorems (no_tmBarrierSlot, input-clock and TM2
  attainability derivations) close whole columns. Corroborated
  by the closure counts in matrix.md header.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (synthesis + closure rules, from the figures):
- Matrix written: `papers/candidates_item1/matrix.md`, 16 rows x
  13 columns (208 cells, Matrix A) + Matrix B (7 parts) +
  Matrix C (A1-A5 x classes). Controlled vocabulary only in
  cells; every cell cites loop + theorem/file.
- Closures applied: SIM candidates/tinkers by `no_tmBarrierSlot`
  (9 cells); INPUT column all rows by
  `attainable_of_input_clock_witness` + `schema_pump_imp'`
  (16 cells); TM2runQ column all rows by
  `tm2_attainable_breaking` + pump proof shape (16 cells);
  field-kills propagated (C2 boundedViolators original, T1
  cost_nonconstant, C3 statability) across columns sharing the
  field; SIZE/CONSUMED columns marked TOY-ONLY-MAX (evasion
  exists, candidates at best PASS-TOY there).
- Live region (minimal deciding-experiment set): 1b s=4
  full-mask spectra (C1-C6 x 2^SIZE/SIZE^2 UNKNOWN cells),
  CONSUMED candidate spectra (C1-C6/T3/T4), C3 numeral cells,
  TM2full + FINCHK columns (PENDING-SISTER, 32 cells),
  PASS-TOY ceiling cells (toy only, no filler promotion).
  Everything else closed by theorem or per-cell test cited.
- No new kernel work was needed: generic lemmas cited were
  proved in item1_06/09/10; matrix is labelled SYNTHESIS.
  Docs verdicts unchanged by synthesis (matrix records them;
  docs already carry per-class lines from item1_08-14).
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: candidate x class grid, parts grid, axiom
grid, sister-room landing status. Not searched: TM2full slot
design (sister room, PENDING), finite-table checker
construction (sister room, PENDING).
