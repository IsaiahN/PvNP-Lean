# WATSON loop 13c-02 — Prec/rfind' fuel invariants at code grade (checker room, item c)

QUESTION: What fuel-bound lemmas does a poly checker through prec/rfind'
codes actually need, stated at evaln grade so they compose with the
13c-01 bridges?
Effect terms: without recurrence fuel lemmas, a prec/rfind' checker must
re-derive its own fuel invariant inside its simulation proof (the
addCode pattern, SlotIIAtom.lean:1817, does this ad hoc); with them, the
invariant is reusable and the poly corollary is mechanical.

DOMAIN CENSUS: D2 checker at TM grade, fuel sub-gap (actors:
Nat.Partrec.Code.prec/rfind' clauses, fuel guards, value iterates;
currency: fuel monotonicity/recurrence bounds; anchor: Mathlib evaln
clauses and SlotIIAtom.lean evaln_none_of_succ_none /
evaln_prec_none_of_cf_none at lines 1170-1196 in the pre-v18 numbering).
D1/D3 unchanged. Work in lean/CheckerBridges.lean only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- SlotIIAtom.lean searched this pass: failure-side fuel lemmas exist
  (evaln_none_of_succ_none, evaln_prec_none_of_cf_none), but no
  success-side prec/rfind' recurrence or iteration bounds. Prediction:
  the missing items are exactly the success-side recurrences. Confirmed
  by search; composed below.
- Mathlib evaln_mono (signature checked this pass via scratch file):
  membership monotonicity lifts to some-valued monotonicity. Corroborates
  evaln_some_mono.
- Mathlib evaln clauses for prec/rfind' (unfolded this pass via scratch
  proofs simp [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]):
  successor case recurses at fuel k, step at k+1. Prediction: iteration
  fuel must drop by one per level, hence hypothesis shape B + m <= k.
  Corroborated by the working step lemmas.

VERDICT (from the figures), increment taken this pass (CheckerBridges.lean):
- evaln_some_mono: success persists to larger fuel (via evaln_mono).
- evaln_input_le_of_succ: guard measure n <= k at fuel k+1.
- evaln_prec_succ_of / evaln_prec_zero_of and evaln_rfind'_succ_of /
  evaln_rfind'_zero_of: one-step success recurrences for both clauses.
- evaln_prec_iterate: base+step success at all fuels >= B along a value
  sequence F yields prec success at fuel k+1 under B + m <= k and level
  guards pair a i <= k - (m - i). By induction on m.
- evaln_rfind'_iterate_aux / evaln_rfind'_iterate: m nonzero answers
  then a zero answer yield search result at fuel k+1 under B + m <= k
  and guards pair a (j+i) <= k - i; start-index general form included.
- evaln_prec_poly: corollary at fuel (p+1).eval s; level guards follow
  from pair a m + m <= p.eval s by pair_le_pair' monotonicity. This is
  the form a TMConstructivePoly exhibit through prec consumes via
  of_code_poly (13c-01).
- Fig 6 :32: these lemmas improve the ad hoc addCode fuel proof into a
  reusable instrument; they do not exhibit any filler checker.
- Verification: lake build SlotIIAtom EXIT=0; lake env lean
  CheckerBridges.lean EXIT=0; 0 sorryAx; standard trio per #print axioms.
- Remaining on the checker list: TM2 grade predicate and exhibits;
  TM2-to-OCode bridge (conditional). No filler claimed.

Closures searched: SlotIIAtom.lean fuel lemmas (grep/read); Mathlib
evaln_mono signature and prec/rfind' clauses via scratch proofs. No
P=NP or P not equal NP claim; no circuit lower bound attempted.
