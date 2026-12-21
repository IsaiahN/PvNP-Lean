# WATSON loop 12 — TM2 equality and ≤-checkers (after v15, 967e21b6)

QUESTION: What whittles checker-at-TM-grade and simulation this pass?
Effect terms: a second and third concrete TM2 checker (equality, ≤) show the
§20 finite-flag pattern and the §23 counting pattern both generalize; the
remaining checker obligation is only for a filler property.

DOMAIN CENSUS: D2 checker at TM2 grade (actors: BoolOracleFinTM2 machines with
counter stacks and overflow flags; currency: simulation proof effort; anchor:
FormalPapers step semantics). D1 simulation and D3 existence unchanged from loop 11.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- FormalPapers TM2 (read loops 2-3): finite alphabets/states, haltList clears
  non-output stacks. Prediction: counting checkers must carry residues explicitly
  (eqHaltCfg/leHaltCfg do; haltList equality would be false). Corroborates §23-§24 design.
- Mathlib ToPartrec `tr` compiler (read loop 10): full simulation for the List basis
  exists; remaining translation content is arithmetic primitives. Corroborates scope.

VERDICT (from the figures), increments taken (§23-§24, v16):
- `eqChkTM2` equality checker: count A onto counter stack, decrement per B with
  overflow flag, decide pushes 0 iff a = b (`tm2_eqChecker_sim`, a+b+3 steps).
- `leChkTM2` ≤-checker: same phases, decide on counter emptiness
  (`tm2_leChecker_sim`).
- `BarrierFree.not_of_isNaturalTM`: TM-constructive naturality excludes barrier
  freeness (a filler must fail largeness or TM constructivity).
- Remaining: pair/comp/prec/rfind' TM2 compilation; checker for a filler
  property (behind existence); TMBarrierSlot existence itself.

Closures searched: canonical figures; FormalPapers pinned TM2 semantics.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
