# WATSON loop 8 — TM2 checker exhibit (after v12, 9680b1e1)

QUESTION: What whittles constructivity at TM grade this pass?
Effect terms: an OCode checker (§19) proves the property decidable at code grade;
a TM2 checker proves the same property decidable by a machine in the §13 model,
which is the grade a filler must eventually meet.

DOMAIN CENSUS: D2 checker at TM2 grade (actors: BoolOracleFinTM2 machines, finite
flags in state, unary input with separator; currency: simulation proof effort;
anchor: FormalPapers step semantics, §18 copy-loop pattern). D1 simulation and D3
existence unchanged from loop 7.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- FormalPapers BoolOracleFinTM2 (in-tree pinned dependency, step semantics read loops 2-3):
  finite alphabets/states required, haltList clears non-output stacks. Prediction:
  a TM2 checker must encode Nat inputs (unary here) and reset its state before halt
  for haltList equality. Corroborates the §20 design (state reset via load before halt).
- MFCS 2025 ACC0-3PTF record (searched loop 7): algorithmic-method advances continue
  at weaker classes; no frontier checker/filler. D3 unchanged.

VERDICT (from the figures), increment taken (§20, v13):
- `checkerTM2`: finite-flag TM2 machine deciding the zero-pair property on unary
  input with separator. Phase lemmas (a-scan, separator, b-scan, final peek) proved
  by induction sharing §18's step pattern; `tm2_checker_zeroPair`: a+b+2 steps from
  initList (replicate a 1 ++ [0] ++ replicate b 1) to haltList [0 iff a=0 and b=0].
- Remaining: pair/comp/prec/rfind' TM2 compilation; checker for a filler property
  (behind existence); TMBarrierSlot existence itself.

Closures searched: canonical figures; FormalPapers pinned TM2 semantics. No claim.
