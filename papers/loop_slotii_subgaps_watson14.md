# WATSON loop 14 — Translation extension: left/right/pair (after v17, 97a9d5c7)

QUESTION: Which translation increment is least risk this pass?
Effect terms: the §22 translation covered zero/succ/comp and returned
`none` for the arithmetic primitives, so no code using `left`, `right`,
or `pair` could reach Mathlib's `PartrecToTM2.tr`. Extending the
fragment with those three constructors, with proved evaluation
agreement on singleton inputs, removes the arithmetic-primitive
residue; `prec` and `rfind'` remain named.

DOMAIN CENSUS: D1 simulation at translation grade, arithmetic-primitive
sub-gap (actors: `Nat.Partrec.Code` constructors, `Turing.ToPartrec.Code`
List basis; currency: translation coverage vs proof effort; anchor:
Mathlib `Turing.ToPartrec.Code.exists_code` over primitive-recursive
unpair/pair functions). D2 checker predicate and D3 existence unchanged
from loop 13.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- Mathlib `Computability/TuringMachine/Config.lean` (opened this loop):
  `Turing.ToPartrec.Code.exists_code` compiles any `Nat.Partrec'`
  vector function to a List-basis code; the same file defines the
  `Code.prec` and `Code.rfind` composites that the remaining
  constructors will import. Prediction: `left`/`right`/`pair` obtain
  as fixed codes from `Primrec.unpair` and `Primrec₂.natPair` via
  `Nat.Partrec'.of_prim`, and `pair` compiles as
  `pairNatCode` composed with `cons`. Corroborates the §26 increment.
- Mathlib `Computability/PartrecCode.lean` (opened this loop):
  `Nat.Partrec.Code.eval` clauses for `left`/`right`/`pair` fix the
  singleton semantics the translation must match.
- Mathlib `Computability/Primrec/Basic.lean` and
  `Computability/PartrecBasis.lean` (opened this loop): `Primrec.unpair`,
  `Primrec₂.natPair`, `Nat.Partrec'.of_prim` confirm the primitive
  codes exist at primrec grade, not merely partrec grade.

VERDICT (from the figures), increment taken (§26, v18):
- `unpairFstCode`, `unpairSndCode`, `pairNatCode`: fixed List-basis
  codes for left unpairing, right unpairing, and `Nat.pair`, with
  proved singleton/two-element evaluations (`Classical.choose` over
  `exists_code`; standard axiom trio).
- `translateCodeExt`: superset translation (§22 retained unchanged)
  now covering zero/succ/left/right/pair/comp;
  `eval_translateCodeExt`: evaluation agreement on singleton inputs.
- Remaining: `prec` and `rfind'` translations (next increments, via
  Mathlib's `Code.prec`/`Code.rfind` composites plus rearrangement
  codes); TM2 execution simulation via `tr_eval` once the translation
  is total on a code; checker for a filler property (behind
  existence); TMBarrierSlot existence itself.

Closures searched: canonical figures; Mathlib pinned sources above.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
