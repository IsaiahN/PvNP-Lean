# WATSON loop 15 — Translation extension: prec (after v18, bba3ad48)

QUESTION: What is the next constructor on the translation route?
Effect terms: after loop 14 the superset translation covered
zero/succ/left/right/pair/comp and returned `none` only for `prec`
and `rfind'`. Adding `prec` removes primitive recursion from the
unnamed residue; `rfind'` (unbounded search) remains.

DOMAIN CENSUS: D1 simulation at translation grade, primitive-recursion
sub-gap (actors: Nat-basis `prec`, Mathlib List-basis `Code.prec`
composite via `fix`; currency: fix-loop proof effort vs coverage;
anchor: Mathlib `exists_code` prec case, `PFun.fixInduction`).
D2 checker predicate and D3 existence unchanged from loop 14.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- Mathlib `Computability/TuringMachine/Config.lean` (opened loops
  14-15): `Code.prec` is defined in the List basis via `case`/`fix`
  with a countup/countdown state, and the `exists_code` prec case
  proves its characterization by fix-membership induction. Prediction:
  that proof specializes to translated step codes, giving
  `precTrans_eval` for `Code.prec F G` against Nat `prec`. Corroborates
  the §26 increment taken below.
- Mathlib `Computability/PartrecCode.lean` (opened loop 14):
  `Nat.Partrec.Code.eval` for `prec` is `Nat.rec` on the second
  unpair component, the semantics `precTrans_eval` matches.

VERDICT (from the figures), increment taken (§26, v19):
- `precStepCode`/`precFixStepF`: the fix-loop step of Mathlib's
  `Code.prec`, with proved evaluation (`precStepCode_eval`).
- `precTrans_eval`: `Code.prec F G` on `[m, a]` agrees with Nat
  `prec cf cg` given singleton agreement of `F`/`G` (completeness by
  countdown induction, soundness by `PFun.fixInduction`).
- `precRearrCode` (`[k, ih, a]` to `[pair a (pair k ih)]`) and
  `precInputSwapCode` (`[pair a m]` to `[m, a]`), with proved evals.
- `translateCodeExt` (§27) `prec` case wired to the above;
  `eval_translateCodeExt` extended accordingly. Sections renumbered:
  prec lemmas are §26, translation extension §27.
- Remaining: `rfind'` translation (next increment); TM2 execution
  simulation via `tr_eval` once the translation is total on a code;
  checker for a filler property (behind existence); TMBarrierSlot
  existence itself.

Closures searched: canonical figures; Mathlib pinned sources above.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
