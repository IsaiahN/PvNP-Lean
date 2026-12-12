# THE TWO-ANCHOR BUILD - THE CORRIDOR'S LANE (Run 1296's named next move, executed)

Mode: grounded (the kernel settles every instance below; both modules are PROTOCOL objects, never complexity claims). One well-formed question: CAN THE TWO LEAN-CARRYABLE ANCHORS BUILD INTO THE CORRIDOR'S LANE AT THE CORRIDOR'S STANDARD.

## THE IDENTIFIER CORRECTION (Run 1312, carried 2026-12-12)

Run 1312 carried the identifier-rename pass the Run 1310 row below priced ("an identifier-rename pass is a separate mechanical order, priced, not ordered here" - since ordered and carried). The rows below spell the OLD identifiers; each now reads: `OracleAns` -> `AnchorAns`, `Oracle (Sigma)` -> `Anchor`, `Oracle2` -> `Anchor2`, `oracleOf2` -> `anchorOf2`, `OracleTM` -> `FrameTM`, `OCfg` -> `FrameCfg`, `oracleRefuse` -> `anchorRefuse`; the theorem-name stems map mechanically (`OracleAns.three_distinct` -> `AnchorAns.three_distinct`, `OracleAns.exhaustive` -> `AnchorAns.exhaustive`, `oracleOf2_true`/`_false` -> `anchorOf2_true`/`_false`). The module NAME was already carried by the Run 1310 row (AnchorGround.lean); the olean stamps below are the historical measurements, never falsified - the CURRENT stamp is AnchorGround.olean 489,480 B (940bcdee7cb71ec3, Run 1312's olean table; the rebuilt olean after Run 1310's 489,168 B / d81132887e38b545). The tcslib chapter title "Oracle computation" and every `Turing.OracleTM` citation are PROVENANCE and stay verbatim. No history row's text altered - the corrections are this dated row. (The doc-side vocabulary sweep, 2026-12-12: watson_docvocab.md + docvocab_out.json.) Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## THE RENAME CORRECTION (the user's ruling, carried 2026-12-12)

ORACLE IS NOT THE RIGHT TITLE FOR ANYTHING THE TETHER DOES. Module A RENAMED: `OracleGround.lean` -> `AnchorGround.lean` (module `LeanReceipts.AnchorGround`); the module's DOCUMENTATION vocabulary corrected to the Tether's own terms: THE ANCHOR (whatever settles the question and does not update on any frame's opinion of it; NON-NEGOTIABLE, Fig 2 :35 + LEGITIMATE, Fig 2 :36), THE GROUND (the plainer name for the same object, Symbols :102-106), THE CHANNEL ("the ground does not decay, the channel does", Fig 10 :24 - the `refuse` answer is THE CHANNEL'S DECAY FACE, not an error), THE SEAT'S OFFICE (keep the anchor reachable, Fig 10 :28-29; route what crosses; rule and record with provenance, Fig 10 :62-66); the ZERO-KNOWLEDGE CONDITION carried at the opacity's site (the maintainer's ignorance IS the verification's soundness, Fig 10 :42-43 + :84). THE TYPE'S CONTENT UNCHANGED (the three-answer face, the opacity, the non-deletion composition all stand); the identifiers keep the formalism's names (the vocabulary map carried in the module's header; an identifier-rename pass is a separate mechanical order, priced, not ordered here). THE OLEAN RE-VERIFIED after the rename: AnchorGround.olean 489168 B (d81132887e38b545), RoleSeparation.olean 575720 B (44310abb4cba9436 - its cross-reference corrected too); the external audit re-run against the renamed oleans: 38 probed = 24 [propext] + 14 axiom-free, 0 dirty, 0 errors - THE AUDIT'S FACE UNCHANGED. The tcslib formalism is now carried as the TYPE'S FORM, never the title.

## THE SEARCHED RESULT FIRST (A3)

- The lane at open: no lean/lake worker running (0 of the 4-lean cap; UP-CB-2b co-resident is not a lean lane).
- The anchor sources re-read and REUSED (Run 1296's GAP 5/6 fishing): tcslib blueprint chapter "Oracle computation" (Defs 13.1, 13.2, 13.5; Thms 13.9, 13.31, 13.38), re-fetched and quoted this loop: "The transition function governs every state except the query state, whose behavior is instead determined by the oracle"; well-formedness "is imposed separately"; at the query state "all tapes, head positions, and the output left unchanged".
- TetherCore's olean was NOT in .lake/build at open (Run 1285 emitted to Temp only); it was built and verified this loop as the lane's prerequisite.

## THE PRE-REGISTRATION (C2, frozen before the build)

Stated verbatim in both module headers before any theorem: Module A's shape (the opaque A, the query state, the partial-oracle amendment as two spellings, the composition with the built core's append-only transition) and Module B's shape (the decidability face FIRST, then the externally stated kernel, then the separation lemma), with falsifiers OA-F1/F2/F3 and RS-F1/F2/F3 armed.

## THE ADJUDICATION: BRANCH (a) FIRES - BOTH ANCHORS BUILD CLEAN

### ANCHOR 1 - AnchorGround.lean (LeanReceipts/LeanReceipts/, namespace Tether; named OracleGround.lean at the landing, renamed per the user's correction - the type's content unchanged, the audit's face unchanged)

- `OracleAns` (yes | no | refuse): the third answer state is an EXPLICIT constructor - `three_distinct`, `exhaustive` (OA-F2: never silently total).
- `Oracle Sigma := List Sigma -> OracleAns`: the opaque face - the yes-set is an arbitrary A subset-of Sigma*, carried never constructed, never decided; NO operation beyond the query application; NO theorem certifies any oracle output (OA-F1; the type IS the face: relativization as a theorem).
- `OracleTM`: q0, qQuery, qYes, qNo, qRefuse, and `delta : (q : Q) -> q != qQuery -> R -> R x Q` - the transition function's TYPE carries the exception: "governs every state EXCEPT the query state" is definitional (the domain refinement), not a convention. `WellFormed` imposed separately (tcslib Def 13.2's shape).
- `step` (total spelling) and `stepP` (partial spelling): the amendment has TWO SPELLINGS, proved to be ONE - `step_refuse_routes` (a refusing answer routes to the third answer state), `stepP_refuse_undefined` (the query transition is undefined on refusal), `stepP_none_iff` (the exact iff).
- THE CONSERVATIVE EXTENSION, NAMED AND PROVED: `stepP_agrees_on_two` - on the two-answer fragment (embedded via `oracleOf2`) the partial step is total and coincides with the total step; `step_two_never_refuse` - under WellFormed the refusal route is unreachable from the oracle on the old fragment.
- The anchor's core faces: `step_eq_of_ne_qQuery` (tcslib Thm 13.9 - away from the query state the step is oracle-independent: the kernel's own computation never touches the ground), `runFrom_eq_of_forall_ne_qQuery` (Thm 13.38's shape), `step_query_unchanged` (13.5's unchanged face - the ground answers, it does not write).
- THE COMPOSITION (OA-F3, record grade only): `groundStep` - yes routes `acceptEntry`, no-or-refuse routes `refuseEntry` (nothing deleted: Formula step 4, Fig 6 :42-46); `groundStep_preserves` (the built core's non-deletion face under BOTH routes), `groundStep_len`, `groundStep_refused_of_ne_yes`.

### ANCHOR 2 - RoleSeparation.lean (LeanReceipts/LeanReceipts/, namespace Tether)

- THE INDEX PROBLEM NAMED AND SOLVED: the built core's `Term` is kind-indexed and `Term.bonded`'s index is `Kd.other` of the first operand's index - `deriving DecidableEq` FAILS on it (the dependent matcher cannot invert `Kd.other`; confirmed by a micro-probe: `cases` fails on fixed AND symbolic indices). THE BUILD-TIME DECISION (reversible, named in the header): an index-faithful NON-indexed code `TermCode`, the encoder `encode`, the kind-split decoder `decode` (sub-indices concrete, no casts), the concrete-index helper lemmas `decode_cbond_st/sr`, the round trip `decode_encode`, injectivity `encode_inj`, the Bool checker `termBeq` + `termBeq_iff`, and `instDecEqTerm` lifted through `decidable_of_iff`. The Entry deriving then lands on top.
- THE DECIDABLE FACE FIRST (RS-F3's precondition): `Provenance r e := e ∈ r`; `provDec` (the decidability instance); `provB` (the exact Bool checker, never a filter - Fig 9 :60); `provenance_iff_provB`; `provenance_persists` (the built core's non-deletion face composed: the lineage survives BOTH record transitions); `provB_witness_true/false` (the checker's exactness on built records - the never-held vs held-and-given-up distinguishability, Fig 6 :46, now decidable).
- THE KERNEL EXTERNALLY STATED: `Kernel (verdict : Entry -> Bool)` - the verdict takes the ENTRY alone and NO record input; `RightFace K r e := K.verdict e = true`. The soundness face stays barred inside (the boundary as the framework's statement; Goedel I+II/Tarski/reflection shape, Run 1296 GAP 6).
- THE SEPARATION LEMMA: `separation` - the SAME record, the SAME entry, the SAME lineage, and the rightness faces DIFFER across the externally supplied kernel models (a constructed per-model witness: the accepting kernel and the refusing kernel over one byte-identical lineage). FACE 2: `provenance_not_right` - a provenanced entry that is not right (Fig 10 :65-66 as a built point: "A perfectly provenanced wrong ruling is an unimpeachable record of nothing"). RS-F2's typed face: `verdict_record_blind` - the verdict cannot see the record it sits in.

## THE LANDING (the corridor's standard, all faces)

- ONE lake invocation: `lake +leanprover/lean4:v4.36.0 build LeanReceipts.TetherCore LeanReceipts.OracleGround LeanReceipts.RoleSeparation` - exit 0, no sorry anywhere. (RE-RUN after the rename as `lake +leanprover/lean4:v4.36.0 build LeanReceipts.AnchorGround LeanReceipts.RoleSeparation` - exit 0, no sorry; the stale OracleGround olean artifacts removed from the build tree.)
- THE OLEANS VERIFIED fresh-on-disk (magic `olea`, sha256 16-hex prefixes): TetherCore.olean 996640 B (7aa875e2b5f71643), OracleGround.olean 485392 B (c0584a633087f888), RoleSeparation.olean 575616 B (0325d1d4891c5f36). (After the rename: AnchorGround.olean 489168 B (d81132887e38b545), RoleSeparation.olean 575720 B (44310abb4cba9436).)
- THE AXIOM AUDIT, external probe importing BOTH modules against the emitted oleans (38 theorems probed): 14 axiom-free + 24 [propext]; 0 sorryAx; 0 Classical.choice; 0 Quot.sound; 0 errors. The corridor standard ([propext, Quot.sound] or cleaner) is MET with margin.
- Discipline held: imports first; NEW modules only (OracleGround.lean, RoleSeparation.lean); no existing .lean edited; TETHER_VPVNP_TRANSFER_RECORD.md untouched; unique logs twoanchors_*.

## THE FALSIFIERS (all armed, all held)

| falsifier | verdict |
|---|---|
| OA-F1 the oracle's internals assumed | HELD by construction: no operation beyond the query; no audited theorem certifies any oracle output |
| OA-F2 the partial extension silently total | HELD: the third answer state explicit + the exact undefinedness iff + the conservativity theorem NAMED |
| OA-F3 the composition overreaching | HELD: the composition is record-grade only; no semantics claimed for the answers or the opaque payload |
| RS-F1 rightness unprovable-in-general claimed | HELD: the separation is a constructed per-model witness; no general unprovability claim anywhere |
| RS-F2 the roles merged | HELD: the verdict type takes no record input; verdict_record_blind types the blindness |
| RS-F3 the separation without the decidable face | HELD: the decidability face precedes the Kernel section; the lemma composes over it |

## THE NO-CLAIM CHECK

Both modules are PROTOCOL objects. Nothing in either module is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## THE GAPS' ANCHORED STATUS

- GAP 5 (the ground's refusal): ANCHORED - the oracle type built as a separate module at the corridor's standard; the partial-oracle amendment a conservative extension, named and proved; WHICH oracle the ground instantiates stays outside by construction (the remainder, carried).
- GAP 6 (the three-role division): ANCHORED - the lineage relation DECIDABLE (the proof relation's decidability, composed over the built core's receipt discipline) + the separation lemma stated with the kernel external; the soundness face barred inside, exactly as the framework's own statement requires.

## THE NEXT MOVE

1. THE COMPOSITION ROW (immediate): the two anchors' meeting face - the oracle-routed record transition's provenance/rightness split: `groundStep`'s refuse-route appends a refusal entry whose PROVENANCE is decidable (provDec) while its RIGHTNESS stays external (RightFace) - the corridor's own kernel-check operating as GAP 6's decidable proof relation on GAP 5's refusal face. Priced LOW-MID: both faces exist; only the composition lemma prices.
2. Re-point to Run 1296's remaining ledger: [2] DECLARE GAP 2's bp-universality and GAP 3's mutation analogue + regime; [3] EXHIBIT GAP 4's GP map, then the fiber-nonemptiness SEARCHED question; [4] GAP 1's actions face (a currency question, its own loop).

## WHAT I DO NOT KNOW (named)

- Which oracle the ground instantiates - outside by construction (GAP 5's remainder).
- The tape face: tcslib's (Defs 13.4-13.5); this lane carries it as the opaque payload R - no tape calculus was built or claimed.
- The composition's SEMANTICS: what the oracle's answers MEAN for the corridor's ground is not certified by either module - the modules compose the types.
- Whether the corridor's kernel-check instantiation (the WDConsumption demand rows) maps onto provDec: a Layer-4 mapping row, priced, not built.
- The decay face has no Goedel face (priced in the other currency; Landau-er, Landauer, banked Run 1296).
