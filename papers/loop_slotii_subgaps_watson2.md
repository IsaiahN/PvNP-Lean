# WATSON loop 2 — new pass on the SlotIIAtom sub-gaps (after v5, 83a14ab3)

QUESTION: What is actually needed to close GAP_CLAUSE3 (TM grade) and GAP_REAL_PPT
(existence), and does outside assistance exist that changes the instruction?
Effect terms: if a TM-transition oracle model already exists in a pinned dependency,
Gap 1's remaining work is bridging, not building. If no triple-evading technique at
general-circuit grade exists in the literature, Gap 2's outward import is still unnamed
and the inward track is the only live one.

DOMAIN CENSUS: same partition as loop 1 (D1 definitions/port, D2 existence), dependency
D1 before D2 at TM grade. This pass adds one actor to D1: FormalPapers'
`BoolOracleFinTM2` (multi-stack oracle TM with polytime oracle classes), already a
pinned dependency of this project (lakefile `FormalPapers` require).

TETHER (primary, verbatim, canonical text read in loop 1 and re-cited):
- Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget split (full quote in loop 1 record).
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM."
Triangulated: Fig 5 (bind the shape), Fig 6 (import moves the wall), Fig 8 (budget split) govern different quantities.

WORLD (secondary, sources opened and read):
- FormalPapers `PaperLib/Computability/CountingComplexity/Oracle.lean` (local pinned checkout, read this pass):
  `Turing.BoolOracleFinTM2` is a multi-stack TM with decision oracle; `step`, `initList`,
  `haltList`, `BoolOracleTM2OutputsInTime`, and `.mono` are defined there; `OracleClasses.lean`
  defines relativized classes `InPOracle`/`InNPOracle` and PH. Prediction: Gap 1's model
  exists in-tree at zero new-dependency cost; remaining work is a bridge (query-freeness,
  clocked outputs), which §13 now supplies in part. Corroborates.
- cslib-frontier README (fetched this pass): machine-first Lean complexity library on CSLib,
  Coq-to-Lean lineage via CSLib, Cook-Levin, IP = PSPACE listed. Prediction: a second,
  independent TM-grade assistance source exists, but at a different pin/toolchain risk;
  FormalPapers is the cheaper import here because it is already pinned. Corroborates with cost note.
- Williams 2025 (SIAM J. Comput., "The Orthogonal Vectors Conjecture and Nonuniform Circuit
  Lower Bounds"): SEARCHED this pass via bibliographic record, NOT opened (publisher page
  unreachable this pass). Named as unread; no claim rests on it. Its abstract record shows
  win-win lower bounds from both existence and nonexistence of circuit-analysis algorithms,
  which is the current outward shape: algorithms against a class are the import, in both directions.
- Loop 1 sources (Dagstuhl ITP 2021, Knowen/Mathlib survey, Nobel 2013, CompCert) stand as read.

VERDICT (from the figures), per domain:
- D1: bridge, do not build. §13 proves query-free TM2 machines are oracle-independent at
  transition grade (`TM2QueryFree.step_independent`, `clockedIn_transfer`) and clocked
  TM2 output monotonicity. Remaining: an RR-constructive checker *machine* for a filler
  property (needs a filler, so D1's residue is behind D2), and query counting inside a
  TM2 statement (stepAux executes a whole statement per step, so actions at TM2 grade
  are still behavior-level in `algCost`).
- D2: outward import still unnamed at general-circuit grade. Inward next increment taken
  this pass: two more necessity theorems (`SlotData.isNatural_iff_large`,
  `BarrierFree.requires_oracle_dependent_cost`), narrowing any filler from both barrier
  sides. Existence itself unchanged: exhibit a `TMBarrierSlot` (now statable with TM2
  costs in place of `tmCost`) or prove impossibility over codes.

Closures searched this pass: FormalPapers pinned checkout (CountingComplexity/Oracle.lean,
OracleClasses.lean record), cslib-frontier README, 2024-2026 circuit lower bound
bibliography (Williams SIAM 2025 searched-not-opened, Murray-Williams and Chen et al.
via journal records). No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
