# WATSON loop 6 — TM2 compilation base cases (after v10, 02c72d5e)

QUESTION: What whittles the simulation gap next, and does assistance change it?
Effect terms: simulation proved only at evaluator level leaves two TM models
unconnected; proved at compiler base cases, each constructor becomes a named
continuation with a proof pattern to copy.

DOMAIN CENSUS: D1 simulation (actors: OCode constructors, TM2 statements over finite
alphabets, goto labels; currency: compiler-correctness proof effort; anchor:
FormalPapers BoolOracleFinTM2 step semantics). D2 checker and D3 existence unchanged
from loop 5; this pass works D1 only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget split (loop 1 record).
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM."
Triangulated: Fig 5 (bind the shape as a term), Fig 6 (improve the instrument), Fig 8 (budget logic).

WORLD (secondary):
- FormalPapers `BoolOracleFinTM2` (local pinned checkout, step semantics read loops 2-3):
  finite alphabets and states are required by the model (Fintype fields), so Nat inputs
  compile only under an encoding. Prediction: base-case compilation must fix an encoding
  first (unary here); pair/prec/rfind' compilation inherits encoding costs. Corroborates.
- lean-complexity-theory Williams module (read loop 5): its FinTM2-based route confirms
  TM2-grade formalization is the working instrument class in Lean. Corroborates.

VERDICT (from the figures), increment taken this pass (§18, v11):
- Compiler base cases done: generic `baseTM2` builder over Fin 2 stacks/states,
  `zero` compiled to push-and-halt with simulation `tm2_zero_sim` (empty input; haltList
  clears other stacks, so the statement is restricted accordingly and proved).
- `succ` compiled to a copy loop over unary input; one-step lemmas
  `succTM2_step_copy`/`succTM2_step_halt` and induction on input length give
  `tm2_succ_sim`: n+1 steps from initList (replicate n 1) to haltList (replicate (n+1) 1).
- Remaining simulation: pair/comp/prec/rfind' compilation with labelled submachines,
  and whole-machine query-count equivalence beyond statement level (§14).
- D2/D3 unchanged this pass.

Closures searched: canonical figures; FormalPapers pinned TM2 semantics; loop 5 records.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
