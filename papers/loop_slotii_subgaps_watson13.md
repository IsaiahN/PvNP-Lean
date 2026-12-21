# WATSON loop 13 — Polytime constructivity tightening (after v16, db4fedbc)

QUESTION: What whittles the checker predicate this pass?
Effect terms: the §19 constructivity predicate allowed any fuel bound
`Cost -> Nat`; RR constructivity is polynomial-time decidability. Tightening
the predicate to a polynomial bound and exhibiting a concrete property at
that grade removes the last predicate-level residue; the filler instance
remains behind existence.

DOMAIN CENSUS: D2 checker at TM grade, predicate-tightening sub-gap
(actors: OCode checkers, Polynomial Nat fuel bounds; currency: predicate
strength vs exhibit effort; anchor: FormalPapers `TM2ComputableInPolyTime`
shape, Mathlib `Nat.pair_lt_max_add_one_sq`). D1 simulation and D3 existence
unchanged from loop 12.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- FormalPapers `TM2ComputableInPolyTime` (read loops 2-3): polynomial bound
  shape corroborates the §25 predicate form. Prediction: a quartic bound
  suffices for the addition checker via the pair upper bound
  `pair a b < (max a b + 1)^2` applied twice. Corroborates the exhibit.
- Mathlib `Nat.pair_lt_max_add_one_sq` (checked this pass): confirms the
  bound chain; the explicit polynomial is `(2(s+1)^2+1)^2+1`, `s = c.1+c.2`.

VERDICT (from the figures), increment taken (§25, v17):
- `TMConstructivePoly`: OCode checker within a `Polynomial Nat` fuel bound
  in input size `c.1 + c.2`; implies `TMConstructive` (proved).
- `tmConstructivePoly_zeroPair`: zero-pair property exhibited at poly grade
  via `addCode.embed` and `evaln_addCode` with the explicit quartic bound.
- Remaining: pair/comp/prec/rfind' TM2 compilation; checker for a filler
  property (behind existence); TMBarrierSlot existence itself.

Closures searched: canonical figures; FormalPapers pinned TM2 semantics;
Mathlib pairing bounds. No P=NP or P≠NP claim; no circuit lower bound
attempted or banked.
