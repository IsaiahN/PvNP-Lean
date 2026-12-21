# WATSON loop item1_19 - matrix closure update (sister saturation/TM2-slot/finite-table landings)

QUESTION: With sister saturation, TM2-slot, and finite-table
loops landed, which matrix cells change, and what is the final
live region after closure rules?
Effect terms: sister landings correct item1_13 (s=4 1b spectra
separate at (16,4)) and close the two PENDING-SISTER columns.
Updating the matrix once, with provenance, prevents the stale
UNKNOWN/PENDING cells from being re-litigated as open.

DOMAIN CENSUS (per object, never averaged):
- D1 saturation correction: actors s=4 empty/oracle spectra;
  currency gap (16,4); anchor loop_saturation_01 (read this
  loop, kernel receipts cited there: witness4_oracle,
  clockPow/clockSqSize_not_attainable).
- D2 TM2-full slot: actors TM2BarrierSlot2 conventions
  (cap-sentinel, halt-only); currency slot emptiness; anchor
  loop_tm2slot_01 (read this loop, no_tm2BarrierSlot2/2H).
- D3 finite-table checker: actors tmTable capped-count machine;
  currency checker obligation FINCHK; anchor loop_tm2table_01
  and loop_fintable_01 (landed commits, headers read in git log).
- D4 N2/N3/N4 completions: actors candidateN2/N3/N4 instances;
  currency toy-capped cell upgrades; anchor item1_17/18.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-18. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_saturation_01.md` lines 1-60 (read this loop):
  correction to item1_13 (empty s4 exactly {0,1,2,3,5}; oracle
  {0,1,2,3,4,5,6,8,9} compiled exact; gap witness
  pair zero (rfind' query) mask 19 at (16,4), kernel).
  Prediction: 2^size/size^2 attainability fails in general.
  Corroborated by sister kernel theorems named there.
- `papers/loop_tm2slot_01.md` lines 1-50 (read this loop):
  TM2BarrierSlot2 empty under both non-halting conventions.
  Prediction: TM2full column closes KILL-PROVED for every row
  by that theorem. Corroborated by no_tm2BarrierSlot2/2H names.
- Git log landings this loop (opened): tm2table_01 (022e22a3),
  codeclock_01, richness_01+02, saturation_01 (49fcdd93).
  Finite-table checker machinery landed (FINCHK PASS-TOY with
  everywhere-agreement hypothesis named).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (matrix updates, scoped):
- 2^SIZE/SIZE^2 columns: TOY-ONLY-MAX (saturation gap (16,4)).
  C2/C4 cells upgraded to PASS-TOY transplant via gap point
  (barrier assembly pattern; kernel gap+non-attainable cited,
  full barrier instance not in this file). Matrix C A4 row:
  INDEPENDENT for both 1b clocks.
- TM2full column: all rows KILL-PROVED (tm2slot_01 landed,
  both conventions). FINCHK column: PASS-TOY from landed
  finite-table checker machinery (agreement hypothesis named
  in cells; C2-unbounded FAIL-PAPER, no finite table).
- N2/N3/N4 CANDIDATE-COMPLETE variants recorded in matrix
  cells (C1 V1nat, Toy-SZ SIZE, Toy-CS CONSUMED) and ledger.
- Live region after closure: CONSUMED candidate spectra
  (C1-C6/T3/T4 UNKNOWN cells), C3 numeral cells, 1b s>=5
  spectra, evalB2 projection lemma (now supplied by sister
  tm2slot_01 evalB2_proj_OEvalnQ for class-4 spectra sharing -
  noted, not re-proved here), checker instantiation per row.
  TM2full/FINCHK no longer pending.
- Docs/candidates 1b correction applied (saturation_01).
Synthesis only: no new kernel work this loop; all cited
theorems belong to their loops/files above. Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound.

Closures searched: sister landed loops (saturation, tm2slot,
tm2table/fintable via git log + loop headers). Not searched:
codeclock/richness bodies beyond commit messages (named in
matrix C citations only where their loops state them).
