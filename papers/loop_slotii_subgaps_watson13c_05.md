# WATSON loop 13c-05 — OCode-grade eq/le codes at polynomial fuel (checker room, item e support)

QUESTION: Can equality and le on Cost pairs be decided by concrete
Nat.Partrec.Code checkers within a polynomial fuel bound, closing the
OCode side needed for eq/le TM2 simulation instances?
Effect terms: tm2SimByOCode instances for eqChkTM2/leChkTM2 (13c-04 owed
list) need OCode simulations; without eq/le codes the TM2-to-OCode
direction stays conditional-only for those machines.

DOMAIN CENSUS: D2 checker at TM grade, concrete-code sub-gap (actors:
succ/predPair/pred/id/sub/swap/eq codes, nested-pair fuel bounds;
currency: code construction vs fuel discharge; anchor: evaln_addCode
pattern at SlotIIAtom.lean:1817 and the 13c-02 fuel invariants). D1/D3
unchanged. Work in lean/CheckerBridges.lean only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- SlotIIAtom.lean searched this pass: addCode is the only arithmetic
  code exhibit; no subtraction/equality code exists in-tree. Prediction:
  codes must be composed from prec/comp/pair primitives. Confirmed;
  composed below from the 13c-02 step lemmas.
- Mathlib Nat.Partrec.Code.evaln clauses (unfolded via scratch proofs
  this pass): comp/pair evaluate components at the same fuel k+1 with
  guard n <= k. Prediction: generic evaln_comp_of/evaln_pair_of style
  lemmas carry all compositions. Corroborated by compilation.

VERDICT (from the figures), increment taken this pass (CheckerBridges.lean):
- Component lemmas evaln_comp_of, evaln_pair_of, evaln_left_of,
  evaln_right_of, evaln_succ_of, evaln_zero_of (fuel k+1, guard form).
- Codes (COMPOSED): succCode (comp left (pair succ zero)); predPairCode
  (prec zero (comp left right), second-component predecessor); idCode
  (predPair on (succ,succ)); predCode (predPair on (succ,id));
  subCode (prec id (comp pred (comp right right)), truncated subtraction
  by recursion on the second component); swapCode; eqCode
  (comp addCode (pair sub (comp sub swap))).
- Fuel lemmas evaln_succCode, evaln_predPairCode, evaln_idCode,
  evaln_predCode, evaln_subCode (induction on second component via the
  13c-02 prec step lemmas), evaln_swapCode, evaln_eqCode, all with
  explicit nested-pair fuel hypotheses.
- pair_nested_le: domination bound by two applications of
  Nat.pair_lt_max_add_one_sq; eqLePoly (explicit polynomial, fuel
  2*(4(s+2)^2+3)^2 + 2s + 6) dominates the eq/le hypotheses.
- tmConstructivePoly_eqProp and tmConstructivePoly_leProp: equality and
  le properties at TMConstructivePoly grade via of_code_poly (13c-01).
  Fig 6 :32: addCode instrument improved to subtraction/equality.
- Verification: lake build SlotIIAtom EXIT=0; lake env lean
  CheckerBridges.lean EXIT=0; 0 sorryAx; standard trio per #print axioms
  for every new theorem. (Simulation room's SlotIIAtom.lean was
  transiently broken mid-pass; final build green against committed v19.)
- Remaining: TM2SimByOCode instances for eq/le (13c-06 next); general
  simulation hypothesis still owed in full generality. No filler claimed.

Closures searched: SlotIIAtom.lean arithmetic-code inventory (grep);
Mathlib evaln composition clauses via scratch proofs. No P=NP or
P not equal NP claim; no circuit lower bound attempted.
