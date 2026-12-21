# WATSON loop 7 — checker exhibit and compiler base cases (after v11, 16f95e46)

QUESTION: What whittles constructivity and simulation this pass, with assistance?
Effect terms: constructivity left definitional leaves RR's first clause unpaid;
simulation left at statement level leaves the two TM models unconnected.

DOMAIN CENSUS: D1 simulation (actors: OCode constructors, TM2 statements; currency:
compiler-correctness effort; anchor: FormalPapers BoolOracleFinTM2 step semantics).
D2 checker (actors: Partrec codes, fuel bounds; currency: code construction;
anchor: TMConstructive predicate, evaln_complete). D3 existence unchanged.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM."
Triangulated across Fig 5, Fig 6, Fig 8.

WORLD (secondary):
- MFCS 2025, #SAT algorithms for ACC0 composed with 3-PTF (Dagstuhl LIPIcs record
  searched this pass; abstract record read): new fast satisfiability algorithms at
  ACC-adjacent classes via probabilistic rank, deriving the first lower bound for
  ACC0 composed with 3-PTF by the algorithmic method. Prediction: the outward import
  for D3 keeps arriving at weaker classes; frontier grade stays unnamed. Corroborates.
- FormalPapers TM2 (read loops 2-3): finite alphabets required, so compilation fixes
  an encoding (unary here) before constructors. Corroborates §18 approach.

VERDICT (from the figures), increments taken this pass (§19, v12):
- Checker exhibit done for a concrete property: `addCode` (identity base, succ of
  right-right step) with `evaln_addCode` proved by fuel induction discharging every
  guard from pair monotonicity (strict via pair_lt_pair_left/right, fuel-failure
  propagation via evaln_mono contrapositive `evaln_none_of_succ_none` in §16).
  `tmConstructive_zeroPair`: any slot with the zero-pair Qb is TM-constructive.
  This is a property exhibit, not a filler: no SlotData instance is claimed.
- Simulation: §18 base cases (zero, succ) stand from loop 6. Remaining constructors
  pair/comp/prec/rfind' compilation named.
- D3 existence unchanged.

Closures searched: canonical figures; MFCS 2025 record; FormalPapers pinned TM2.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
