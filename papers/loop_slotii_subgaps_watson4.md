# WATSON loop 4 — whittling the three remaining gaps (after v8, 1e5bb523)

QUESTION: What concrete increment whittles each remaining gap, and does outside
assistance change any of the three instructions?
Effect terms: simulation gap misread as finished leaves two unconnected TM models;
checker gap misread as definitional leaves RR constructivity unpaid; existence gap
misread as closeable by formalization effort alone wastes budget on scaffolding.

DOMAIN CENSUS: D1 simulation equivalence (actors: §11 OCode evaluator, Mathlib evaln,
FormalPapers TM2 step; currency: compiler-correctness proof effort; anchor: embed
codes and query-free machines where both models are defined). D2 constructivity
checker (actors: Partrec codes, fuel bounds; currency: code construction; anchor:
TMConstructive predicate). D3 existence (actors: barrier-evading techniques; currency:
class strength; anchor: Williams algorithmic method). Dependency: D1/D2 formalization
increments before any D3 test at TM grade; D3 itself independent of D1/D2 completion.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 underivable vs unreachable-at-budget split (full quote loop 1 record).
- Fig 8 :53 "Residual first, frame second."
- Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
Triangulated: Fig 6 instrument improvement, Fig 8 budget logic, Fig 9 search limits govern different quantities.

WORLD (secondary):
- lean-complexity-theory Williams module (raw file opened and read this pass, header and
  circuit algebra sections): headline theorems are conditional on a `WilliamsNExpModel`
  structure (zak_upper, succinct_rep, speedup_closure, ikw fields), same parametric style
  as this file; `williams_general_class_lower_bound` is proved for any circuit class closed
  under fixPrefix/neg/substInputs/composeLocal given fast class Circuit-SAT. Prediction:
  the outward import shape is a conditional transfer theorem, not a frontier instance;
  auditing/porting it would move D3's import from unnamed to named-but-wrong-grade.
  Toolchain mismatch (their Lean v4.33.1 vs this project's v4.36.0) priced as port cost.
- Williams 2025 win-win (SIAM abstract record searched, publisher page unreachable,
  named unread): nonexistence of circuit-analysis algorithms also yields lower bounds.
  Prediction: D3 whittling has a second horn (impossibility-side transfer) worth one
  necessity theorem per pass, which §16's summary package collects.
- FormalPapers TM2 (read loops 2-3): the simulation target model. Prediction: D1's
  remaining step is a compiler-correctness proof between evaluators, the standard
  expensive kind (cf. CompCert, loop 1).

VERDICT (from the figures), increments taken this pass (§16):
- D1 half done: `embed_evalnQ_fst_eq_evaln` identifies §11 evaluation with Mathlib
  `evaln` on embed codes exactly (values; counts are §11's addition). Remaining:
  TM2-side simulation (prec/rfind recursion vs goto loops).
- D2 bridge done: `TMConstructive.of_code` reduces TM constructivity to exhibiting a
  Mathlib code with a fuel bound. Remaining: exhibit such a code for a filler property
  (behind D3).
- D3 narrowed: `BarrierFree.summary` packages all necessities in one conjunction
  (not relativizing, not algebrizing, not natural, not large, oracle-dependent Boolean
  cost, non-factoring algebraic cost). Existence unchanged.

Closures searched: canonical figures text; lean-complexity-theory Williams module raw;
2024-2026 lower-bound bibliography. No P=NP or P≠NP claim; no circuit lower bound
attempted or banked.
