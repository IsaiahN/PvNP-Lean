# WATSON loop 13c-01 — Poly-grade of_code bridge and query-free erase route (checker room, items a+b)

QUESTION: Can a Mathlib code or a query-free OCode deciding Qb within a
polynomial fuel bound be composed into TMConstructivePoly by a proved
bridge, instead of repeating the S25 exhibit proof inline?
Effect terms: without the bridge, every poly checker exhibit re-derives
the embed/erase agreement and fuel plumbing by hand, and the erase route
has no stated side condition; with it, exhibit work is exactly codes plus
bounds.

DOMAIN CENSUS: D2 checker at TM grade, bridge sub-gap (actors:
Nat.Partrec.Code checkers, OCode.erase, Polynomial Nat bounds; currency:
bridge reuse vs per-exhibit plumbing; anchor: TMConstructive.of_code at
SlotIIAtom.lean:1356 and queryFree_evalnQ_fst_eq_evaln_erase at
SlotIIAtom.lean:1420). D1 simulation and D3 existence unchanged. New
standalone module lean/CheckerBridges.lean (not in lakefile), importing
SlotIIAtom; no SlotIIAtom.lean edits by this room.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
Triangulated with Fig 5 :65-66 ordinary term (loop 7 record).

WORLD (secondary):
- SlotIIAtom.lean searched this pass (grep for TMConstructivePoly,
  of_code, of_eval_code): only the any-fuel bridges at lines 1356, 1600
  and the poly definition/toTMConstructive/exhibit at 3055-3067 exist.
  Prediction: the poly bridge is absent in-tree and must be invented.
  Absence confirmed by the search; the new bridge is labelled below.
- Mathlib Nat.Partrec.Code.evaln and evaln_mono (signatures checked this
  pass via a scratch file): the agreement lemmas in SlotIIAtom.lean carry
  the bridge; no new Mathlib result needed. Corroborates.

VERDICT (from the figures), increment taken this pass (CheckerBridges.lean):
- TMConstructivePoly.of_code_poly (COMPOSED): Nat.Partrec.Code +
  Polynomial Nat bound + evaln correctness yields TMConstructivePoly, via
  embed_evalnQ_fst_eq_evaln. Mirrors TMConstructive.of_code at poly grade.
- TMConstructivePoly.of_erase_code (COMPOSED): query-free OCode +
  evaln correctness of chk.erase at a poly bound yields
  TMConstructivePoly, via queryFree_evalnQ_fst_eq_evaln_erase. The
  query-free side condition is an explicit hypothesis.
- OCode.erase_embed (proved): erasure undoes embedding, so embed codes
  discharge the side condition; of_embed_code_via_erase exhibits the
  identification of the two routes.
- tmConstructivePoly_zeroPair_via_bridge: the S25 zero-pair exhibit
  recomposed through of_code_poly, reusing evaln_addCode (simulation not
  reproved) with the quartic bound factored as
  pair_pair_add_lt_quartic. Fig 6 :32: the existing instrument improved,
  not rebuilt.
- Verification: lake build SlotIIAtom EXIT=0; lake env lean
  CheckerBridges.lean EXIT=0; 0 sorryAx; axioms standard trio
  (propext, Classical.choice, Quot.sound) per #print axioms, erase_embed
  propext only.
- Remaining on the checker list: prec/rfind' fuel invariants; TM2 grade
  predicate and exhibits; TM2-to-OCode bridge (conditional). Existence of
  any filler still blocked on D3; no filler claimed.

Closures searched: SlotIIAtom.lean (TMConstructivePoly/of_code grep);
Mathlib evaln signatures via scratch checks. No P=NP or P not equal NP
claim; no circuit lower bound attempted or banked.
