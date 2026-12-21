# WATSON loop 9 — TM2 composition case (after v13, 2a73f2bf)

QUESTION: What whittles the simulation gap next, with assistance?
Effect terms: composition proved only at evaluator level leaves TM2 compilation
unstarted past base codes; proved for succ composed with succ, the labelled
submachine pattern exists to copy for pair/comp/prec/rfind'.

DOMAIN CENSUS: D1 simulation composition (actors: succ copy loops, move loop,
labels; currency: compiler-correctness effort; anchor: FormalPapers TM2 step).
D2 checker and D3 existence unchanged from loops 7-8.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
- Fig 5 :65-66 ordinary term (loop 7 record).
Triangulated across Fig 5, Fig 6, Fig 8.

WORLD (secondary):
- Mathlib `Turing.PartrecToTM2.tr` (Mathlib docs page read this pass): a TM2 machine
  evaluating ToPartrec codes, with per-constructor lemmas tr_move/tr_push/tr_read/
  tr_clear/tr_copy/tr_succ/tr_pred and continuation return lemmas tr_ret_comp,
  tr_ret_fix, tr_ret_halt. Prediction: full compilation exists in Mathlib for the
  List basis; our OCode-to-TM2 compiler duplicates that work at unary encoding for
  two constructors so far, and the general simulation should import or adapt tr
  rather than reinvent it. Corroborates the named continuation.
- FormalPapers TM2 (read loops 2-3): finite alphabets required, unary encoding used.

VERDICT (from the figures), increment taken (§21, v14):
- `compSuccSuccTM2`: three labels (succ loop, move loop, succ loop). Phase lemmas
  by induction on unary length; `tm2_comp_succ_succ_sim`: 3n+5 steps from unary n
  to unary n+2. This is the composition constructor at base-code instance only;
  general labelled compilation (pair/comp/prec/rfind') remains named.
- `BarrierFree.not_of_costO_oracle_independent`: Boolean-side impossibility dual.

Closures searched: canonical figures; Mathlib ToPartrec docs; FormalPapers pinned TM2.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
