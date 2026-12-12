# LAYER 2'S PROMOTE GATE - THE BUILD PASS (Run 1301's named next move; the corridor's Lean lane)

Mode: grounded (the kernel settles every theorem below; the module is a PROTOCOL object, never a complexity claim). Lane discipline: leanprover/lean4:v4.36.0; lake replay clean; 0 of 4 concurrent leans at open and at close; unique logs promotegate_*.log in Temp\opencode; no existing watson_* or posts file edited; no .lean outside the new module touched (the external probe script scripts/PrintAxPromoteGate.lean is NEW, the lane's standing PrintAx* pattern).

## THE IDENTIFIER CORRECTION (Run 1312, carried 2026-12-12)

Run 1312 renamed the Lean lane's tcslib identifiers (the .lean files carried there; the module name itself by Run 1310: `LeanReceipts.OracleGround` -> `LeanReceipts.AnchorGround`). The rows below spell the OLD identifiers as the lane stood at this run's landing; each now reads: `OracleGround` -> `AnchorGround`, `OracleAns` -> `AnchorAns`, `Oracle` -> `Anchor`, `Oracle2` -> `Anchor2`, `oracleOf2` -> `anchorOf2`, `OracleTM` -> `FrameTM`, `OCfg` -> `FrameCfg`, `oracleRefuse` -> `anchorRefuse`. The olean stamps named `OracleGround ...` below are the PRE-RENAME measurements, never falsified: the current stamp is AnchorGround.olean 489,480 B (940bcdee7cb71ec3, Run 1312's olean table; 489,168 B / d81132887e38b545 at Run 1310). Any tcslib `Turing.OracleTM` citation and any external literature "Oracle" title are PROVENANCE and stay verbatim. No history row's text altered - the corrections are this dated row. (The doc-side vocabulary sweep, 2026-12-12: watson_docvocab.md + docvocab_out.json.) Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## THE ONE QUESTION

CAN THE PROMOTE GATE BUILD AT THE CORRIDOR'S STANDARD - the promote operation WITH the standing conjunct in its domain [the promoted atom carries its originating term's refusal: the promote's acceptance condition includes the originating term's standing check] - SUCH THAT THE BYPASS WITNESS FAILS UNDER THE BUILT GATE [seam_bypass_witness's composition: the promote that would accept a refuse-refused claim WITHOUT the standing conjunct is REFUSED by the built gate WITH it - the falsifier's face: the gate closes the bypass]?

## SEARCHED FIRST (A3)

- Lane state: no lean/lake worker running (0 of the 4-lean cap); the seven banked modules' OLEANs fresh on disk at their stamped bytes (TetherCore 996,640 B sha 7aa875e2...; OracleGround 485,392 B; RoleSeparation 575,616 B; CompositionRow 66,696 B; NegActionsFace 75,184 B; ReachFalls 114,984 B sha a686ddd8...; ReachFallsChain 249,000 B sha 90d21690...). Verified byte-identical again at close (the Compare-Object pass on before/after hashes: empty - all seven unchanged through the build).
- The promote map's source content in the built modules: TetherCore's DB2 block prices the settle-seam (the promote map Term k -> Atom k, a Layer-2 seam decision, parked); ReachFallsChain's FACE 3 prices the seam with the BYPASS WITNESS (seam_bypass_witness: a record refusing one term and a DIFFERENT atom-grade operand on which the deep standing HOLDS and the built Mint ADMITS the composition at the refuse-route output) and states the obligation's price verbatim: "Layer 2's promote gate adds the standing conjunct to its domain - the promoted atom carries its originating term's refusal - priced SMALL, named, built NEVER in this module"; the fold binds any resolution (refused_persists_run). The gate's stock (Refused, Standing, mintOK, mintOKrd, refused_here, standing_removed, mint_refuses_deep, refused_persists_run, seam_bypass_witness, isRefusedB, OccursS) is all banked; the gate's composition over it is this build.
- The corpus's governing faces, verbatim: Seat Map :194 "Settling is necessary for a term to be composed over and it is not sufficient ... a record that grows is not a reach that grows"; Seat Map :188 "The refused claim keeps its place in the record and loses its standing to be composed over ... a refused claim cannot cycle back without new growth"; Fig 12 :104-106 "A settled molecule becomes an atom for whatever composes over it ... Nothing composes over what was never admitted as a part"; Fig 6 :44-46 "a term cannot cycle in and out, because the refusal never leaves the record"; Fig 6 :43 "the closure and the reach are two quantities: one monotone, one not"; Formula step 5 (SETTLE: "A gate is not the ground"); Formula step 6 (PROMOTE: "generators cross up, playback never does").

## THE PRE-REGISTRATION (C2, frozen before the build; carried verbatim into the module header)

- THE GATE'S SHAPE STATED FIRST: the promote step carries an ORIGINATING term and a TARGET (the promoted atom); the gate's acceptance condition = the Mint's predicate COMPOSED WITH the standing conjunct [the originating term's standing check: NOT Refused r origin - if the originating term was refused in the record at the promotion, the promotion's standing falls]. The Mint's predicate is the BUILT mintOK (the three guards AND the bargain, untouched) on the TARGET. The record-blind counterfactual promoteOKblind (the Mint's predicate on the target ALONE, the record never read) defined BESIDE the gate, so the conjunct's load-bearing face is checkable, never silent.
- THE BUILD'S TEST: the bypass witness's composition MUST FAIL under the built gate - PROVED, not asserted (PG-F2).
- THE CONJUNCT'S DERIVATION FACE (PG-F1): the conjunct DERIVED as the record's voice at the seam - [i] gate_refusal_located (the conjunct is the gate's ONLY record-side input, located); [ii] gate_refusal_run_invariant (the banked fold binds the conjunct; the no-cycling law at the gate grade); [iii] conjunct_bites_at_witness (the conjunct LOAD-BEARING: the record-blind acceptance HOLDS and the built gate REFUSES at the witness's own record).
- THE SCOPE FACE (PG-F3): the gate adds the standing conjunct to the PROMOTE's domain ONLY - gate_agrees_with_mint_when_standing (the gate is EXACTLY the Mint's predicate when the origin carries standing); the gate's non-vacuous acceptance EXHIBITED (gate_accepts_somewhere); the atom-grade face and the admission face carried as NAMED NON-MERGES.
- THE BRANCH TABLE (frozen): (a) the gate builds AND the bypass fails under it -> LAYER 2'S PROMOTE GATE BANKS; (b) the gate builds but the bypass still composes -> amend or price the residual; (c) the build blocks -> the face named.

## THE GATE'S FORM (the deliverable's face 1)

- `PromoteStep` (origin : TSig, target : TSig) - the gate's DOMAIN; `PromoteStep.AtomGrade` - the target's atom-grade well-formedness face, carried BESIDE the gate (the promote map's grammar face stays the named Layer-2 unknown, never merged).
- `promoteOK r M cur p := mintOK M cur p.target AND (NOT Refused r p.origin)` - THE PROMOTE GATE: the Mint's predicate on the promoted atom composed with the standing conjunct; the promoted atom carries its originating term's refusal. PG-D1: the conjunct is added to the PROMOTE's domain, never to the Mint's predicate or the record's transitions.
- `promoteOKblind M cur target := mintOK M cur target` - the record-blind counterfactual, first-class (PG-D3) so the conjunct's load-bearing face is a theorem shape, not prose.
- PG-D2 (the named non-merges): the gate's conjunct is the record-grade DIRECT standing face on the ORIGIN; the TARGET's own record-face stays the Mint's deep standing guard's office (gate_target_face_separate: a refused target - including the named unknown's collapsing case where a promote map DEFINES the target's signature equal to the origin's - is refused by mintOKrd whatever the gate does); the deep face divides from the gate by construction (gate_and_deep_divide).

## THE BYPASS-FAILURE THEOREM'S STATUS (the deliverable's face 2: THE BUILD'S TEST, PROVED)

- `bypass_fails_under_gate` - A THEOREM, composed ON the banked seam_bypass_witness: its conjunct [1] is a refusal IN the record, and the gate's standing conjunct reads exactly that refusal, so the gate REFUSES the promotion of the witness's refused claim to ANY target, at ANY model, at ANY budget. The record-blind promote's acceptance (the witness's conjuncts [2]-[4]'s shape) is CLOSED at the gate: the gate closes what the witness opens. [propext]
- `conjunct_bites_at_witness` - the load-bearing face: at the witness's own record, promoteOKblind HOLDS (conjunct [3]) and the built gate REFUSES (conjunct [1] read through the standing conjunct). The two predicates differ at a built point: without the conjunct the gate would accept exactly the composition the witness exhibits. [propext]

## THE AUDIT'S OUTCOME (the corridor standard: [propext, Quot.sound] or cleaner; no sorryAx; no new Classical.choice)

- BUILD: exit 0, "Build completed" clean, 0 errors, 0 sorry warnings (the build-log trail promotegate_build1-4.log: two named first-pass corrections - the located face's case split routed through the DECIDABLE face instead of a classical contrapositive [the goal was the POSITIVE Refused]; the acceptance exhibit's target made a literal instead of the witness's opaque `d`; and one iff-orientation fix in refused_iff_isRefusedB).
- AXIOM PROFILE (13 probed names, in-file AND re-imported from the compiled OLEAN, identical): 1 AXIOM-FREE (PromoteStep.AtomGrade); 10 [propext]; 2 [propext, Quot.sound] (refused_iff_isRefusedB, gate_refusal_located - the Quot.sound INHERITED from the banked isRefusedB_iff, never minted here). 0 sorryAx, 0 Classical.choice - the corridor's standard MET.
- OLEAN VERIFIED: fresh 133,696 B, magic "olea", sha256 931f2661ba9c29cf9758a95d3be0afbf5e9e1cd79449968b2f7ff297903361b8; the external probe (scripts/PrintAxPromoteGate.lean) re-imported FROM THE COMPILED OLEAN re-probed 13 names - identical results, 0 dirty, 0 errors.
- BYTE-GATE: all seven banked modules' OLEANs byte-identical and timestamp-unchanged through the build (hashes logged before and after; the diff pass empty).
- Source: PromoteGate.lean 23,594 B, BOM-free, sha256 1c934e276b5bbfea7a9059e43ee788c55e3c5d6280c22acce4f4ee8aa7562539.

## THE FALSIFIERS' VERDICT

- PG-F1 (the standing conjunct stipulated): REFUSED BY CONSTRUCTION - the conjunct is DERIVED three ways, each a built point: located (the gate's only record-side input, gate_refusal_located [propext, Quot.sound]); bound by the fold (gate_refusal_run_invariant: the refusal persists across ANY run at ANY oracle and the gate reads the record at the run's output - the no-cycling law, Fig 6 :44-46, at the gate grade [propext]); load-bearing (conjunct_bites_at_witness [propext]). No axiom, no assumption about rightness enters any theorem.
- PG-F2 (the bypass failure asserted): REFUSED - the failure is a THEOREM composed on the banked witness (bypass_fails_under_gate [propext]), the witness's own conjuncts consumed verbatim.
- PG-F3 (the scope overreaching): REFUSED - gate_agrees_with_mint_when_standing proves the gate is EXACTLY the Mint's predicate when the origin carries standing ([propext]); the gate accepts non-trivially (gate_accepts_somewhere: a constructed instance with a COMPOSED target - also the no-atom-grade-overreach exhibit [propext]); no atom universe extended, no promote map's target grammar fixed, no admission face merged.

## THE ADJUDICATION

- BRANCH (a) FIRED: the gate builds AND the bypass fails under it - LAYER 2'S PROMOTE GATE BANKS. The seam DB2 priced (ReachFallsChain FACE 3) is now CLOSED at the gate grade: the bypass witness is the gate's test case, banked; the promote gate reads the record, the fold binds the reading across any run, and the no-cycling law (Fig 6 :44-46; Seat Map :188) holds at the gate grade as a theorem.
- The consolidated row banks (promote_gate_row [propext]): the gate's five faces as one theorem - refusal, test, bite, scope, run-invariance - mirroring reach_falls's and settle_seam_priced's consolidated forms.
- The reach-falls chain now stands at FOUR grades: the depth grade (FACE 1, every composition through the refused term), the run grade (FACE 2, any ground-step sequence), the seam grade (FACE 3, the bypass priced), and the GATE grade (this build: the seam closed by the standing conjunct in the promote's domain). The SAME standing guard extends through all four; the closure stays record-blind at every grade (Fig 6 :43's "one monotone, one not" holds at four grades).
- Cost if wrong: a wrong gate shape would mis-close the seam and mis-price Layer 2's remaining obligations; the built faces make every step kernel-checkable, so a wrong branch is a one-loop re-read. Undoable: yes, entirely (documentation + one module). Reversed by: (i) a corpus amendment to Fig 12 :104 or Seat Map :188/:194 changing what promotion owes; (ii) a promote-map grammar decision that defines the target's signature EQUAL to the origin's - the bypass then collapses at the Mint's own deep standing guard and the gate's conjunct becomes redundant AT THAT MAP (the gate remains correct for every other map; gate_target_face_separate carries the record face); (iii) a counter-example to the standing guard's sufficiency at the Mint's face.

## THE NO-CLAIM CHECK

This module formalizes a PROTOCOL. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## THE SCOPE LINES (every row carries one)

- The gate is built at the PROMOTE-STEP grade over ANY target; the promote map's own grammar (which target a settled molecule's promotion carries) stays the named Layer-2 unknown from watson_reachfalls_chain.md, not silently fixed here.
- The target's atom-grade face is a well-formedness face carried BESIDE the gate, never merged into the acceptance condition (the built exhibit proves the gate composes over a non-atom-grade target exactly as over an atom-grade one - no conjunct smuggled).
- The gate's conjunct is the DIRECT standing face on the ORIGIN; the deep face (refusals THROUGH sub-terms) stays the Mint's mintOKrd's office at the next composition step (gate_and_deep_divide: the division is a built point, never a silent assumption).
- The record enters the Mint ONLY through the standing conjunct (the three guards and the bargain reuse TetherCore's model untouched; the closure stays record-blind by construction).
- The kernel's rightness is NOT certified for ANY kernel model (RoleSeparation's scope line, carried); which oracle the ground instantiates stays outside by construction (Run 1296 GAP 5's remainder); SETTLE's boundary holds throughout - the gate ranks and refuses, the ground alone settles what it gates (a gate is not the ground, Formula step 5); Fig 6 :47's contradiction-open-item untouched by construction.

## THE UNKNOWNS (named)

- The promote map's target grammar (the named unknown from watson_reachfalls_chain.md): whether the promoted atom's signature is DEFINED equal to the originating term's (which collapses the bypass at the Mint's deep standing guard and makes the gate's conjunct redundant AT THAT MAP), fresh, or derived - a Layer-2 grammar decision, not settled here. The gate built is correct over EVERY map: whichever is chosen, the promoted atom carries its origin's refusal.
- The admission face ("nothing composes over what was never admitted as a part", Fig 12 :106) is DB2's remaining content alongside the gate's standing conjunct - untouched here.
- Fig 6 :47's open item (a term and its refusal both settled) is untouched, by construction.

## NEXT MOVE (for the orchestrator)

1. The promote map's grammar decision: the gate is built over ANY target, so the remaining Layer-2 seam content is the MAP itself (origin -> target) plus the admission face (Fig 12 :106) - the two priced remainders of DB2, now the only unbuilt faces at the seam.
2. GAP 2/3's declarations and GAP 4's GP-map exhibition remain the user's named moves (Run 1299's list, untouched).
3. The unknowns above named; the lane released (0 of 4 workers).
