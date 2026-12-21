# WATSON loop 11 — TM2 equality checker (after v15, 967e21b6)

QUESTION: What whittles checker-at-TM-grade and simulation this pass?
Effect terms: a second concrete TM2 checker (equality, with a counter stack and
overflow flag) shows the §20 pattern generalizes from flags-only machines to
counting machines, at the cost of one more phase induction.

DOMAIN CENSUS: D2 checker at TM2 grade (actors: BoolOracleFinTM2 machines with a
counter stack, overflow flag in finite state; currency: simulation proof effort;
anchor: FormalPapers step semantics, §18/§20 patterns). D1/D3 unchanged.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- FormalPapers TM2 (read loops 2-3): finite alphabets/states, haltList clears
  non-output stacks. Prediction: a counting checker must carry its counter on a
  stack and leave residue documented (eqHaltCfg carries the drop remainder),
  since haltList equality would be false. Corroborates §23 design.
- MFCS 2025 ACC0-3PTF record (loop 7): algorithmic-method advances stay at weaker
  classes. D3 unchanged.

VERDICT (from the figures), increment taken (§23, v16):
- `eqChkTM2`: three-label machine (count A, decrement B with overflow flag,
  decide). Phase lemmas by induction (A: counter accumulates replicate a;
  B: counter drops b with overflow flag iff b exceeds length).
  `tm2_eqChecker_sim`: a+b+3 steps from initList (replicate a 1 ++ [0] ++
  replicate b 1) to halt cfg pushing 0 iff a = b.
- Remaining: pair/comp/prec/rfind' TM2 compilation; checker for a filler
  property (behind existence); TMBarrierSlot existence itself.

Closures searched: canonical figures; FormalPapers pinned TM2 semantics.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
