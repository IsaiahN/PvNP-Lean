# WATSON loop 10 — translation to Mathlib's ToPartrec basis (after v14, 0493800e)

QUESTION: What whittles simulation this pass, with assistance?
Effect terms: a partial translation with proved agreement turns the simulation
gap from "build a compiler" into "two named constructors plus arithmetic
primitives", and identifies exactly where the remaining work concentrates.

DOMAIN CENSUS: D1 simulation (actors: Nat.Partrec.Code constructors, ToPartrec.Code
list operations, TM2 tr compiler; currency: translation correctness effort;
anchor: Mathlib `Turing.PartrecToTM2.tr` and `tr_eval`). D2/D3 unchanged.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 (loop 7 record).

WORLD (secondary):
- Mathlib `Turing.PartrecToTM2.tr` (docs page read loop 9; Config.lean Code basis
  read this pass): primitives zero'/succ/tail/cons/comp/case/fix over lists, with
  per-constructor tr lemmas and continuation returns. Prediction: translating
  Nat.Partrec.Code into this basis imports a complete TM2 compiler; the open
  translation content is exactly the arithmetic primitives (left/right unpairing,
  pair, prec/rfind' iteration) whose list forms need triangular/pair arithmetic.
  Corroborates §22 scope.

VERDICT (from the figures), increment taken (§22, v15):
- `translateCode`: partial translation (zero/succ/comp fragment; other constructors
  map to none, named). `eval_translateCode`: on singleton inputs evaluation commutes
  with translation for the fragment, proved by code induction (comp case by
  Part.induction_on with term-mode bind/map rewrites).
- Remaining simulation: left/right/pair arithmetic primitives and prec/rfind'
  iteration in the list basis; then tr_eval gives TM2 execution for the fragment.
- D2/D3 unchanged this pass.

Closures searched: canonical figures; Mathlib ToPartrec/Config sources (local checkout).
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
