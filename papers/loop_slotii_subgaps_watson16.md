# WATSON loop 16 — Translation extension: rfind' and totality (after v19, 7540ff2b)

QUESTION: What closes the translation route this pass?
Effect terms: after loop 15 the superset translation returned `none`
only for `rfind'` (unbounded search). Adding it makes the translation
total, and composing with Mathlib's `tr_eval` gives a TM2 execution
simulation for every Nat code: route (b) of the simulation item.

DOMAIN CENSUS: D1 simulation at translation grade, search-operator
sub-gap (actors: Nat-basis `rfind'`, List-basis `fix` loops,
`Nat.rfind` characterization; currency: fix-loop proof effort vs
closing the route; anchor: Mathlib `Code.rfind` construction and
`PartrecToTM2.tr_eval`). D2 checker predicate and D3 existence
unchanged from loop 15.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- Mathlib `Computability/TuringMachine/Config.lean` (opened loops
  14-16): `Code.rfind` is a `fix` search from counter 0 with `pred`
  exit; the `exists_code` rfind case proves its characterization via
  `Nat.mem_rfind` and fix induction. Prediction: the same proof with
  initial counter `m` gives the `rfind'` translation from any starting
  value. Corroborates the §27 increment taken below.
- Mathlib `Nat.mem_rfind` (checked this loop by `#check`):
  `n ∈ Nat.rfind p ↔ true ∈ p n ∧ ∀ {m}, m < n → false ∈ p m`, the
  exact interface the translation proof consumes.
- Mathlib `Turing.PartrecToTM2.tr_eval` (read this loop):
  `StateTransition.eval (TM2.step tr) (init c v) = halt <$> Code.eval c v`,
  so a total evaluation-agreeing translation composes to TM2 execution
  simulation for every Nat code.

VERDICT (from the figures), increment taken (§27, v20):
- `rfindTestCode`/`rfindStepCode`/`rfindFixStepF`/`rfindCode`: the
  search loop from `[m, a]`, with proved step evaluation
  (`rfindStepCode_eval`).
- `rfindTrans_eval`: agreement with Nat `rfind'` given singleton
  agreement of the test code (completeness by induction on the found
  index, soundness by `PFun.fixInduction` with the nonzero-test
  invariant).
- `translateCodeExt` (§28) `rfind'` case wired; `translateCodeExt_total`:
  every Nat code translates; `tm2_execute_translateCodeExt`: for every
  code and input, the translated code's `tr` machine evaluates from
  `init tc [n]` to the halted output configuration. Route (b)
  simulation completeness is closed. Sections renumbered: prec is
  §26, rfind' is §27, translation extension is §28.
- Remaining: route (a) direct labelled TM2 compilation (not needed for
  execution simulation now that `tr_eval` provides it, and not
  claimed); checker for a filler property (behind existence);
  TMBarrierSlot existence itself.

Closures searched: canonical figures; Mathlib pinned sources above.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
