# WATSON loop 5 — whittling pass on the three remaining gaps (after v8, 1e5bb523)

QUESTION: What concrete increment whittles each remaining gap this pass, and does
outside assistance change the instruction for any of them?
Effect terms: simulation work misread as finished leaves two unconnected TM models;
checker work misread as definitional leaves RR constructivity unpaid; existence work
misread as formalization-only wastes budget that belongs to technique search.

DOMAIN CENSUS: D1 simulation (actors: OCode evaluator, Mathlib evaln, TM2 step;
currency: compiler-correctness effort; anchor: embed codes and query-free machines).
D2 checker (actors: Partrec codes, fuel bounds; currency: code construction;
anchor: evaln_complete). D3 existence (actors: barrier-evading techniques; currency:
class strength; anchor: Williams algorithmic method, now read at source).
Dependency: D2's checker instance needs D3's property; D1 increments are independent.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget (loop 1 record).
- Fig 8 :53 "Residual first, frame second."
Triangulated across Fig 6, Fig 8, Fig 9 (loop 1).

WORLD (secondary):
- lean-complexity-theory `WilliamsCircuitLowerBound.lean` (raw file opened and read this
  pass): headline theorems are conditional on a `WilliamsNExpModel` structure (zak_upper,
  succinct_rep, speedup_closure, ikw fields) and a `CircuitClass` structure (closed under
  fixPrefix, neg, substInputs, composeLocal); the general-class theorem is proved from
  those fields. Prediction: the outward import for D3 is a conditional transfer theorem
  of exactly this shape; porting it to our SlotData grade is a named, bounded task, and
  its frontier instance still requires a fast Circuit-SAT algorithm (the open content).
  Corroborates: D3 is not closed by formalization effort alone.
- Williams 2025 win-win (SIAM abstract record; publisher page unreachable, named unread):
  both existence and nonexistence of circuit-analysis algorithms yield lower bounds.
  Prediction: D3 has a second horn worth formalizing as necessity theorems (done:
  summary package in §16, factorization bound in §17).
- Mathlib `evaln_complete` (read in source this pass): every terminating eval has a fuel
  bound. Prediction: constructivity reduces to exhibiting a computing code. Used in §17.

VERDICT (from the figures), increments taken this pass (§17, v9):
- D1 half-bridge done: `queryFree_evalnQ_fst_eq_evaln_erase` identifies §11 evaluation
  with Mathlib evaln on every query-free OCode (via erasure), extending §16's embed-only
  agreement. Remaining: TM2-side simulation (prec/rfind vs goto loops, finite alphabets).
- D2 bridge done: `TMConstructive.of_eval_code` reduces TM constructivity to a Mathlib
  `eval` checker code. Remaining: exhibit such a code for a filler property (behind D3).
- D3 narrowed: `BarrierFree.not_of_alg_factorization` (no filler with factoring algebraic
  cost) joins the summary package. Existence unchanged.

Closures searched: canonical figures; lean-complexity-theory Williams module (raw);
Mathlib PartrecCode source (evaln_complete, evaln_mono); FormalPapers TM2 (loops 2-3).
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
