# WATSON loop 13c-07 — Merge CheckerBridges into SlotIIAtom (SS29-34)

QUESTION: Can the standalone checker module (loops 13c-01..06) be merged
into lean/SlotIIAtom.lean as final sections with one source of truth,
now that the simulation room has finished at v20 (884b13d4)?
Effect terms: two sources for the same theorems drift; one file with one
audit block either keeps the checker track visible next to the atom it
bridges, or loses it in a side module nobody builds by default.

DOMAIN CENSUS: merge sub-gap (actors: lean/CheckerBridges.lean sections,
SlotIIAtom.lean SS26-28 translation sections and audit block,
docs/slot_ii_atom.html gaps paragraph; currency: single source of truth
vs merge risk; anchor: 13c-06 closing state at a7c20986). Item 1 phase
room files (lean/CandidatePhaseShadow.lean and papers/candidates_item1/)
untouched by this pass.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- SlotIIAtom.lean at HEAD 884b13d4 (inspected this pass: section headers
  SS26-28, audit block, name inventory): no declaration-name collisions
  with the CheckerBridges inventory (checked by name search over
  SlotIIAtom.lean before merging). Prediction: the merge is mechanical
  (strip import, renumber increment headers to SS29-34, fold audit
  prints). Corroborated by the green build below.
- FormalPapers pinned sources: not needed this pass; no new external
  dependence introduced. Stated plainly: nothing opened this pass beyond
  the two project files above and docs/slot_ii_atom.html.

VERDICT (from the figures), increment taken this pass:
- lean/CheckerBridges.lean merged into lean/SlotIIAtom.lean as SS29-34
  (29 poly of_code/erase bridges; 30 prec/rfind' fuel invariants; 31
  INVENTED TM2ConstructivePoly + exhibits; 32 CONDITIONAL TM2-to-OCode
  bridge; 33 eq/le OCode-grade codes; 34 eq/le instances + concrete
  bridge + translations). Import line stripped; INVENTED/CONDITIONAL
  labels preserved; theorem statements unchanged in meaning.
- Audit: the 44 CheckerBridges #print axioms lines folded into the main
  audit block (one block, before end SlotIIAtom); header and audit range
  comments updated to SS11-34.
- lean/CheckerBridges.lean DELETED (single source of truth is now
  SlotIIAtom.lean SS29-34); deletion noted here per instructions.
- docs/slot_ii_atom.html gaps paragraph updated: checker track named
  in-main-file at SS29-34, universal TM2SimByOCode still owed and named
  not claimed.
- Verification: lake build SlotIIAtom from PvNP-Lean/lean EXIT=0 after
  the merge and again after the deletion; build output grepped: no
  sorryAx, no errors; new-theorem axiom lines all standard trio
  [propext, Classical.choice, Quot.sound] (98 axiom lines total).
  CandidateShadow files are not part of this build and were not touched.
- Fig 6 :32: the checker instruments built standalone are improved into
  the main instrument rather than left as a side description.
- Remaining: exactly the universal TM2SimByOCode hypothesis (general
  TM2-to-OCode simulation for arbitrary machines), owed opposite the
  SS28 route (b). Everything else on the 13b checker list is in-main-file
  and proved. No filler claimed.

Closures searched: SlotIIAtom.lean section/audit inventory and name
collisions (this pass); git log for v20 landing. No P=NP or P not equal
NP claim; no circuit lower bound attempted.
