# THE READINGS MODULE BUILD (L3-O4, Run 1315) - THE LANDING

MODE: grounded (the kernel settles every named theorem below; the module is a PROTOCOL object, never a complexity claim). The framework is a PROTOCOL; nothing here is, or supports, a complexity claim. NO P=NP OR P!=NP CLAIM ANYWHERE; P VS NP: OPEN.

SCOPE LINE: this pass owns the L3-O4 build face only (the re-grounded build order's first obligation, watson_layer3reground.md section 7 step 1). It wrote exactly two new files - `LeanReceipts\LeanReceipts\Readings.lean` and `LeanReceipts\scripts\PrintAxReadings.lean` - plus this bank row and `readings_out.json`. It did NOT write TETHER_VPVNP_TRANSFER_RECORD.md and did NOT edit any existing watson_* file, posts file, or any .lean outside the new module + probe. Every claim below is scoped to this build.

## 1. SEARCHED (first)

- The lane's state: no lean/lake worker running (0 of the 4-lean cap; one Lean build at a time throughout). The nine banked modules' OLEANs fresh on disk before the build (TetherCore 996640 B, AnchorGround 489480 B, RoleSeparation 575720 B, CompositionRow 66696 B, NegActionsFace 75184 B, ReachFalls 114984 B, ReachFallsChain 249000 B, PromoteGate 133696 B, DB2Remainders 220904 B, stamped 2026-12-12), and byte-identical after (hashes re-measured below).
- Fig 14's verbatim text read IN FULL: watson_figure14_provision.md (Panels 1-6, the cross-validation ledger, the self-consistency notes, Addenda A-G, Provision Notes v1.1-v2.2). The six readings' names VERIFIED against Panel 1's own order and wording: time / space / energy / spectrum / gradient / network ("time reads the sequence ... space reads the adjacency ... energy reads the budget ... spectrum reads the ranking ... gradient reads the spendable ... network reads the relation"). R14-3 and R14-4 quoted at their panels; v1.8's four cases and v2.1's measurement/construction line quoted where they bite.
- The governing bank line, verbatim (watson_tether_lean.md line 113 via watson_layer3reground.md D3-G): "six readings as functions `read : Web -> Projection`, each lossy, each banked with its instrument named; the no-seventh theorem (no reading is a Term - a type distinction, uses vs terms, cheap and clean); R14-3's rule: a reading-composition enters through the same Mint and the same bargain (typed reuse of Layer 1's predicate - no separate acceptance channel). The singularity's four cases ... price as four values of an outcome type, banked as a report, never a verdict. MID; PROVISION status carried into the module header." D3-G was NOT BUILT; this build is that build.
- The reuse faces read at their landings: TetherCore.lean in full (TSig, Term, Bond, substrate, mintOK = Support AND Reachable AND Novel AND bargainAt, mint_inert_*, MintModel/Currencies, negPrice_carried_open's carried-parameter shape); AnchorGround.lean (Anchor Sigma := List Sigma -> AnchorAns, AnchorAns = yes | no | refuse, three_distinct); CompositionRow.lean (the refuse-route composition row, the mintOK-reuse precedent named there).

## 2. THE PRE-REGISTRATION (C2, frozen before the build)

The six obligations, each with its planned theorem name ([R1]..[R6] as the orchestrator's order carries them), and the falsifiers armed:
- RD-F1: a seventh reading smuggled in - REFUSED: the six enumerated (`Reading`, six constructors in Fig 14 Panel 1's order, `Reading.all_len = 6`), the no-seventh theorem PROVED (`no_seventh`).
- RD-F2: a projection typed as a verdict - REFUSED: R14-3/R14-4/R5's type faces carried; `Projection` and `SingReport` carry NO AnchorAns field; the module declares no function `Projection -> AnchorAns` and none from the outcome/report types; `readings_never_settle` and `report_invariant_under_ground` prove the faces.
- RD-F3: the Mint bypassed - REFUSED: R14-3's typed reuse; `composeOK` IS mintOK composed with the readings' own type; `no_separate_channel` is rfl.

Branch table: (a) the module builds clean ([propext] or cleaner, 0 sorryAx, 0 Classical.choice) -> L3-O4 CLOSES; (b) a face blocks -> the face named, the obligation priced; (c) Fig 14's text underdetermines a type -> the honest face named, the PROVISION status carries it.

## 3. THE MODULE'S FORM

`LeanReceipts\LeanReceipts\Readings.lean` - imports FIRST (`LeanReceipts.TetherCore`, `LeanReceipts.AnchorGround`), no BOM, one new module, nothing outside it touched.

- **[R6] the PROVISION status** is in the module header VERBATIM from Fig 14's STATUS line: "STATUS: provision. This figure answers to Figures 1-13 everywhere; any strain between this text and a figure line is a misidentified domain, and the re-census decides. It introduces no seventh member: the readings are the six terms THEMSELVES, turned toward the web as instruments. A reading is a USE, not a term." Panel 1's six-row table quoted verbatim above the constructors; the no-claim discipline in the header.
- **The web**: `Web` (structure with an opaque `payload : List Int`), the same opaque-payload discipline as AnchorGround's tape face - the readings' formal content is the TYPE face, never a model of the web.
- **[R1] the readings' type**: `Reading` (six constructors `rtime . rspace . renergy . rspectrum . rgradient . rnetwork`, named in Panel 1's order, DecidableEq); `Reading.all` with `all_len : length = 6` and `all_covers`; the instrument law named per reading (`instrumentOf : Reading -> Atom6`, each reading's instrument IS one of the six substrate terms); `Projection` (structure: `instrument : Atom6`, `shadow : List Int`) - the type carries NO injectivity, NO TSig field, NO AnchorAns field (all three faces structural); `ReadingsModel` (per-instance shadows, DB3's shape - TetherCore's `left` precedent); `read m r w : Projection` so that `read m r : Web -> Projection` is the bank's exact signature for each of the six; `read_instrument` and `read_instrument_covers` (the instrument law on the output). LOSSY as a built point: `projection_lossy` - for EVERY reading there exist two different webs it reads identically (the metamerism face, Addendum C; the discarded difference re-enters as noise, Fig 13 :32).
- **[R2] the no-seventh theorem**: `no_seventh` - the conjunction of four faces: `Reading.all.length = 6`; every reading's instrument is in TetherCore's `substrate` (a USE of one of the six terms, never a new term); `instrumentOf` injective (two readings are two uses, never one use wearing two names, Fig 13 :35-38); and the output-type face carried structurally in `Projection`. Plus `instrumentOf_surj_on_substrate`: the readings' uses EXHAUST the substrate - no seventh reading and no seventh term on either side.
- **[R3] R14-3 typed**: `bondTSig`/`composeTSig` (the composition of two readings IS the composition of their instrument terms; the lockstep definitional: a within-kind pair has NO term, Fig 13 :74-76; the bond a per-instance parameter); `composeOK M cur r1 r2 b := ∃ t, composeTSig r1 r2 b = some t ∧ TetherCore.mintOK M cur t` - the admission predicate IS mintOK composed with the readings' own type; `no_separate_channel` (rfl); `composeOK_same_mint` (at a given composition term, admission through composeOK is admission through mintOK); `composeTSig_none_within_kind` + `composeOK_inert_within_kind` (a within-kind composition has no term and no admission - the Mint is never reached through it); `composeOK_all_faces` (admission implies the composed term passes support, reachability, novelty AND the bargain - the same guards, the same bargain, Fig 5 :33/:41); a Decidable instance (the admission decidable end-to-end, reusing TetherCore's mintOK decidability).
- **[R4] R14-4 typed**: `readings_never_settle` - a constructed point: two DIFFERENT webs that all six readings hold identical, two grounds disagreeing on the same word, and every `f : Projection -> AnchorAns` returning equal values on the readings' equal outputs. No function of type `Projection -> AnchorAns` can settle the difference the webs carry: the readings' output type carries no anchor answer; the ground is the only settler (Fig 2 :40-41; Fig 2 :33-34). The module declares no `Projection -> AnchorAns` function anywhere.
- **[R5] the four cases, banked as a report**: `SingOutcome` (`belowHorizon | absent | superposition | fixedPoint` - v1.8's four names verbatim); `SingOutcome.all_len = 4`, `all_covers`, `exhaustive`, `four_distinct`; `SingReport` (outcome + instrument named, Panel 6); `bankSing` (the ground carried in the signature and NEVER consumed); `report_invariant_under_ground` (rfl: the report banked is the SAME object under two grounds that disagree - the report cannot be the verdict; the verdict stays the ground's receipt, Fig 9 :60, Fig 10 :65-66). The outcome type carries no AnchorAns and no verdict face.
- **The measurement/construction line** (v2.1 Part 2, carried in the header, typed): the readings are MEASUREMENTS - `read` consumes a web and yields a projection; `bondTSig` is built from the instruments (the atoms), never from the shadows' values; no function in the module constructs a Term from a projection or a list of readings. "TIME CANNOT BE CREATED FROM ORDERED DIFFERENCES ... the yield test forbids it" - the construction it forbids has no route here.
- **Branch (c)'s designed face, named in advance**: Fig 14 does not model the six instruments' semantics (what each shadow's value IS over the web), and the module refuses to invent one: the shadows are supplied per instance by `ReadingsModel`. The shadows' semantics stays the corpus's open face, carried by the PROVISION status.

## 4. THE THEOREM INVENTORY (names and statements, as built)

1. `Reading.all_len : Reading.all.length = 6` (rfl)
2. `Reading.all_covers (r) : r ∈ Reading.all`
3. `instrumentOf_covers (r) : instrumentOf r ∈ substrate`
4. `instrumentOf_inj : Function.Injective instrumentOf`
5. `instrumentOf_surj_on_substrate (a) (ha : a ∈ substrate) : ∃ r, instrumentOf r = a`
6. `read_instrument (m r w) : (read m r w).instrument = instrumentOf r` (rfl)
7. `read_instrument_covers (m r w) : (read m r w).instrument ∈ substrate`
8. `projection_lossy (r) : ∃ m w w', w ≠ w' ∧ read m r w = read m r w'`
9. `no_seventh : Reading.all.length = 6 ∧ (∀ r, r ∈ Reading.all) ∧ (∀ r, instrumentOf r ∈ substrate) ∧ Function.Injective instrumentOf`
10. `bondTSig_same_kind_none (i1 i2 b) (h : Atom6.kd i1 = Atom6.kd i2) : bondTSig i1 i2 b = none`
11. `bondTSig_cross_some (i1 i2 b) (h : Atom6.kd i1 ≠ Atom6.kd i2) : ∃ t, bondTSig i1 i2 b = some t`
12. `composeTSig_none_within_kind (r1 r2 b) (h) : composeTSig r1 r2 b = none`
13. `no_separate_channel (M cur r1 r2 b) : composeOK M cur r1 r2 b ↔ ∃ t, composeTSig r1 r2 b = some t ∧ mintOK M cur t` (rfl)
14. `composeOK_same_mint (M cur r1 r2 b t) (h : composeTSig r1 r2 b = some t) : (composeOK M cur r1 r2 b ↔ mintOK M cur t)`
15. `composeOK_inert_within_kind (M cur r1 r2 b) (h) : ¬ composeOK M cur r1 r2 b`
16. `composeOK_all_faces (M cur r1 r2 b) (hc) : Support M.R ∧ ∃ t, composeTSig r1 r2 b = some t ∧ Reachable M.G t ∧ Novel M.G t ∧ bargainAt M cur.bits t`
17. `composeOK_banked_projection (M cur r1 r2 b m w) (hc) : ∃ p : Projection, p.instrument = instrumentOf r2 ∧ p.instrument ∈ substrate`
18. `readings_never_settle : ∃ m w w' O1 O2 wd, w ≠ w' ∧ (∀ r, read m r w = read m r w') ∧ O1 wd ≠ O2 wd ∧ ∀ f r, f (read m r w) = f (read m r w')`
19. `SingOutcome.all_len : SingOutcome.all.length = 4` (rfl)
20. `SingOutcome.all_covers (o) : o ∈ SingOutcome.all`
21. `SingOutcome.exhaustive (o) : o = .belowHorizon ∨ o = .absent ∨ o = .superposition ∨ o = .fixedPoint`
22. `SingOutcome.four_distinct : (six pairwise distinctnesses)` (decide)
23. `report_invariant_under_ground (o i) (O1 O2) (_wd) : bankSing O1 o i = bankSing O2 o i` (rfl)

## 5. THE AUDIT'S FACE

- Build 1 (`readings_build_1.log`): exit 1 - two errors, both one shape (`Option.noConfusion ht` mis-elaborating on `ht : none = some t`), fixed on the log alone (diagnostics-first; no second-compile guessing), plus one linter note (`wd` unused - renamed `_wd`, which is the theorem's own content: the ground's word is not consumed). No other errors.
- Build 2 (`readings_build_2.log`): exit 0, "Build completed successfully (6375 jobs)". All 23 probed theorems: `[propext]` or cleaner - 6 axiom-free, 17 at `[propext]` exactly. **0 sorryAx; 0 Classical.choice; 0 Quot.sound.** No warnings from Readings.lean itself (the log's warnings are TetherCore's/AnchorGround's pre-existing deprecation and module-system notes, plus the FormalPapers git local-changes note - all pre-existing, untouched).
- The independent probe (`scripts/PrintAxReadings.lean` via `lake +leanprover/lean4:v4.36.0 env lean`, log `readings_probe_1.log`): exit 0, all 23 theorems re-probed outside the module, same face.
- The OLEAN verified: `Readings.olean` size 519,968 B, magic `olean4.3`, sha256 `e41b6bc7e4695288bede6f7d1840f81aa11f91b635c8025a2e5c815fbe06bd84`.
- The extension's boundary verified: the nine banked modules' OLEANs byte-identical after the build to the lane's stamped hashes (TetherCore 7aa875e2b5f71643..., AnchorGround 940bcdee7cb71ec3..., RoleSeparation 44310abb4cba9436..., CompositionRow 415caf8c608bb1f5..., NegActionsFace 2f9f7243ec60b228..., ReachFalls 830d536ba624489f..., ReachFallsChain c9855a5cc6056319..., PromoteGate a46f29383f58c5ef..., DB2Remainders 9e89a8102d283b34...) - nothing outside the new module + probe was touched.

## 6. THE ADJUDICATION

**Branch (a) fires: the module builds clean at the corridor's standard.** Every falsifier checked and refused: RD-F1 (the six enumerated, `no_seventh` proved), RD-F2 (the type faces carried and proved: no AnchorAns in `Projection` or `SingReport`, `readings_never_settle`, `report_invariant_under_ground`), RD-F3 (`composeOK` IS the mintOK existential, `no_separate_channel` is rfl). Branch (c)'s designed face (the shadows' semantics underdetermined by Fig 14) is named in the header and carried per-instance by `ReadingsModel` - the PROVISION status carries it, exactly as the bank prices.

**L3-O4: BUILT - CLOSED** (the re-grounded ledger's D3-G moves from NOT BUILT to BUILT; the obligation L3-O4 discharges).

D3-G's mark, re-priced against the build: the six readings as functions `read : Web -> Projection` (R1); the no-seventh theorem (R2); R14-3's typed mintOK reuse, no separate channel (R3); R14-4's type face (R4); the four-case outcome type banked as a report, never a verdict (R5); PROVISION in the header verbatim (R6). The bank's own MID price is paid in full at the type grade; what stays OPEN is the corpus's own open face: the shadows' semantics (per-instance, never modeled), R14-2's reading-transform cost (the class stays cost-open with negation its one banked member), and Panel 6's recursion driver. Fig 14 stays PROVISION per its own line.

## 7. THE ROWS

**The landing row (L3-O4)**: `LeanReceipts.Readings` builds clean (exit 0, 6375 jobs; audit [propext]-clean end to end; OLEAN verified; the nine banked OLEANs byte-identical). D3-G: NOT BUILT -> BUILT. The falsifiers RD-F1/F2/F3 all refused by construction and by theorem. The build order's step 1 closes.

**The next move**: per the re-grounded build order (watson_layer3reground.md section 7), step 2 is **L3-O1 (D3-C completion): the four-seat arrangement as one module** - composing the three banked role-fragments (RoleSeparation's Kernel/RightFace, AnchorGround's groundStep routing, the per-record checks provB/isRefusedB/admittedB) with the OUTSIDE-FRAME role built (a function from terms to shape-projections with no term-consuming face - which this module's `Projection`/`instrumentOf` faces now feed) and the access-asymmetry law as a typed pair of projections. The main session's gate decides.

Unknowns named: the shadows' semantics (Fig 14 does not supply it; per-instance by design; the PROVISION status carries it); R14-2's cost-open class untouched (the reading-transform's price stays the corpus's open item, negation its one banked member); Panel 6's recursion driver not built (priced, not owed by L3-O4's line); `composeTSig`'s bond parameter is per-instance (DB3) - which bond a given reading-composition uses is a supplied, not derived, quantity.

Searched closure: watson\instructions.txt; THE_FORMULA.md; FIGURES_TEXT.md (all 15, in full); TRAPPINGS.md; LOCAL_PRACTICE.md; watson_layer3reground.md (in full); watson_figure14_provision.md (in full); TetherCore.lean, CompositionRow.lean (in full), AnchorGround.lean (header + type faces), RoleSeparation.lean (symbol inventory); the lakefile/lean-toolchain pins; the lane's OLEAN stamps. Logs: readings_build_1.log, readings_build_2.log, readings_probe_1.log (C:\Users\Admin\AppData\Local\Temp\opencode). No other loop was owed.

The no-claim check: this module and this row formalize a PROTOCOL. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.
