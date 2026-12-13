# THE HABITAT BUILD - L3-O2 (2026-12-12, Run 1315's third obligation)

THE ONE QUESTION: can the habitat build at the corridor's standard - the habitat as an inductive enumeration (H1), the cascade predicate with the stop condition explicit (H2), valence as a function OF the residual (H3), the introduction/exclusion asymmetry as a monotonicity theorem over the banked seat operations (H4), and the non-vacuity capstone (H5).

Mode: grounded. Every row below carries the scope line: scoped to the L3-O2 habitat build [build-grade, 2026-12-12] against Fig 11 read in full (the verbatim rows quoted in the module header), watson_layer3reground.md's D3-E verbatim anchor, the banked modules TetherCore/Seats (oleans fresh at their stamped bytes, Seats.lean the L3-O1 landing this build composes), and the canonical corpus (instructions.txt, THE_FORMULA.md, FIGURES_TEXT.md all fifteen, TRAPPINGS.md, LOCAL_PRACTICE.md). The framework is a PROTOCOL; nothing here is, or supports, a complexity claim. NO P=NP OR P!=NP CLAIM ANYWHERE; P VS NP: OPEN.

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## 0. SEARCHED (first)

- The lane state: no lean/lake worker running at fire time (0 of the 4-lean cap; tasklist swept). One lean at a time through five builds (habitat_build_1..5.log, unique logs in Temp\opencode).
- Fig 11 in full, verbatim: :43 "The habitat is enumerated, never composed."; :44 "List everything in contact with the residual, then what is in contact with those, and outward until the cascade stops mattering."; :45 actors / :46 conditions / :47 relations / :48 "You do not invent the list. You read it off the world"; :49-51 the valence rows; :52-54 the DDT face ("the residual that mattered was three steps out"); :61-64 the asymmetry ("Introduction is available; exclusion is not"; "the seat adds to a habitat it still did not author"); :66 isolation as substitution.
- The banked faces reused (never restated): TetherCore's Residual (the valence's second argument and the enumeration's anchor), Record/Entry/Origin; Seats.lean's Ruling + maintainRoute (the maintainer's banked record-grade operation - the vehicle for the never-composed face and H4's second operation).
- D3-E's priced gap (watson_layer3reground.md, verbatim): "no habitat inductive; no cascade enumeration; no valence function; no introduction/exclusion monotonicity theorem." Closest banked fragment insertAtom + import_reaches_new is the addition-only face at the LIBRARY grade - related, a different quantity, never silently substituted.

## 1. THE PRE-REGISTRATION (C2, frozen before the build)

Obligations with planned theorem names: [H1] Actor/Condition/RelKind/World/edge/Cascade/Hab + seat_route_world_invariant, habitat_record_blind. [H2] Cascade.up, Cascade.up_le, CascadeStop + cascade_stop_complete, stopWorldStop. [H3] Valence/valence + valence_ext, valence_ext_witness, valence_flips. [H4] Cascade.mono_world, hab_mono_world, HabState/introWorld/seatIntroduce/seatRoute + seat_never_shrinks. [H5] habitat_inhabited, introduce_strict_grows, exclusion_real, ddt_three_steps, HabitatViable + habitat_viable, habitat_row.

Falsifiers: HB-F1 (the habitat composed - REFUSED: Cascade's constructors carry actors, contact edges and depths ONLY, no Term/Bond/Record/Entry; the banked record operation provably leaves the enumeration's source untouched); HB-F2 (valence a property of the actor - REFUSED: the function-of-residual type carried and the sameness theorem PROVED, plus the never-carried flip PROVED); HB-F3 (the monotonicity asserted - REFUSED: PROVED over seatIntroduce and seatRoute, the latter composing Seats.lean's maintainRoute); HB-F4 (non-vacuity skipped - REFUSED: the four witnesses built).

Branch table: (a) clean build + capstone inhabited -> L3-O2 CLOSES; (b) a face blocks -> named, priced; (c) Fig 11's wording underdetermines a type -> the honest face named.

## 2. THE BUILD - LeanReceipts/Habitat.lean (NEW; no banked module touched)

- THE ENUMERATION'S TYPES (H1, Fig 11 :45-48 typed): `Actor` (uninterpreted one-field structure, DecidableEq - the pool is READ data in `World`, never invented); `Condition` (:46's five, exactly); `RelKind` (:47's four, exactly); `World` (pool, conditions, direct members, relations, the impact read, the residual); `edge W a b := exists k, (a, b, k) in W.relations`; `Cascade W : Nat -> Actor -> Prop` (base at EVERY depth from direct contact; outward step through one contact edge); `Hab W a := exists n, Cascade W n a`. THE NEVER-COMPOSED FACE: no Term, no Bond, no Record, no Entry constructor anywhere in the enumeration (the inductive's own signature, probe-checked).
- THE CASCADE PREDICATE (H2, the DDT face :52-54): `Cascade.up` (the monotone face in depth), `Cascade.up_le`, `CascadeStop W n := forall a, Cascade W (n+1) a -> Cascade W n a` (the stop condition EXPLICIT: the stage where enumerating further adds nothing), `cascade_stop_complete` (stabilization collapses the enumeration: Hab W a iff Cascade W n a).
- THE VALENCE (H3, Fig 11 :49-51): `Valence` two-valued (benefactor | malfactor, exactly the figure's names); `valence (W : World) : Actor -> Residual -> Valence` - the residual an ARGUMENT, never dropped, defined from the impact read, never asserted.
- THE SEAT'S OPERATIONS (H4, Fig 11 :61-64): `HabState := { world, record }`; `introWorld`/`seatIntroduce` (the habitat grade: the actor joins the pool, its relations join the contact data, NOTHING removed); `seatRoute` (the record grade: the banked maintainRoute routed, the world untouched).
- THE CAPSTONE (H5): `HabitatViable` - the five faces as one conjunction; the three witness worlds habWorld0/stopWorld/ddtWorld (documentation carries the DDT reading - spray, insect, fish, eagle - never the type).

Build-time decisions named (each reversible): HB-D1 (Actor uninterpreted; semantics in the witnesses' documentation, never the type); HB-D2 (the depth-agnostic base - the monotone face is definitional-friendly and the stop condition prices exactly); HB-D3 (impact a World field; valence DEFINED from it); HB-D4 (HabState carries the banked Record - the never-composed face's vehicle); HB-D5 (HabitatViable + habitat_row, the Seats precedent SE-D6); HB-D6 (the three witness worlds as named defs); HB-N1 (a computable bounded-enumeration function with a Bool membership face prices LOW and stays unbuilt - NOT owed by D3-E's line).

## 3. THE THEOREMS (names and statements, all kernel-checked)

H1:
- `seat_route_world_invariant (S R) : (seatRoute S R).world = S.world` - the banked record operation leaves the enumeration's source definitionally untouched (rfl; the habitat is not composed from the record).
- `habitat_record_blind (S R a) : Hab S.world a <-> Hab (seatRoute S R).world a` - the enumeration is unchanged across the record's whole content.

H2:
- `Cascade.up (W) (h) : Cascade W n a -> Cascade W (n+1) a` and `Cascade.up_le (W) : m <= n -> Cascade W m a -> Cascade W n a` - the cascade's monotone face, typed.
- `cascade_stop_complete (W n h a) : CascadeStop W n -> (Hab W a <-> Cascade W n a)` - the stop condition is EXACTLY the enumeration's completion: what "until the cascade stops mattering" buys, stated.
- `stopWorldStop : CascadeStop stopWorld 1` - the stop condition is inhabited (not an empty specification).

H3:
- `valence_ext (W a a' R) (h) : W.impact a R = W.impact a' R -> valence W a R = valence W a' R` - valence depends on the actor only THROUGH its effect: the sameness face (two actors with the same reading against the residual get the same valence).
- `valence_ext_witness : exists W a a' R, a != a' and valence W a R = valence W a' R` - the sameness face is not vacuous (two DIFFERENT actors).
- `valence_flips : exists W a R1 R2, valence W a R1 = benefactor and valence W a R2 = malfactor` - the SAME actor, benefactor to one residual and malfactor to another: no standing list of good actors survives a change of residual; the valence is NOT carried.

H4:
- `Cascade.mono_world (W W') (hd) (he) : Cascade W n a -> Cascade W' n a` and `hab_mono_world` - the enumeration is monotone in the world's contact data (H4's core lemma).
- `seat_never_shrinks (S a rels) : (forall x, Hab S.world x -> Hab (seatIntroduce S a rels).world x) and (forall R x, Hab S.world x -> Hab (seatRoute S R).world x)` - THE INTRODUCTION/EXCLUSION ASYMMETRY AS A MONOTONICITY THEOREM: both seat operations never shrink the enumerated set; no exclusion operation exists to test (HC-3).

H5:
- `habitat_inhabited : exists W a, Hab W a` - the habitat is not an empty specification.
- `introduce_strict_grows : exists S a rels x, not Hab S.world x and Hab (seatIntroduce S a rels).world x` - the strict face: an operation that strictly grows the enumeration (the asymmetry is not the trivial identity).
- `exclusion_real : exists S x, Hab S.world x and forall a rels, Hab (seatIntroduce S a rels).world x` - an exclusion that is REAL: an actually-enumerated actor that survives EVERY introduction ("contact is a fact about the world and does not consult you").
- `ddt_not_two : not Cascade ddtWorld 2 (actor 3)` and `ddt_at_three : Cascade ddtWorld 3 (actor 3)` and `ddt_three_steps : exists W x, not Cascade W 2 x and Cascade W 3 x` - the DDT face as a built point: the first-order enumeration misses the eagle; the three-step enumeration catches it ("the residual that mattered was three steps out").
- `habitat_viable : HabitatViable` - the five faces SIMULTANEOUSLY inhabited (one proof, five witnesses, no hypothesis).
- `habitat_row` - the consolidated row: all thirteen faces as one banked theorem.

## 4. THE AUDIT'S FACE

Build: `lake +leanprover/lean4:v4.36.0 build LeanReceipts.Habitat` - Build completed successfully (6389 jobs), build 5 of 5 (four fix cycles, each named in the logs habitat_build_1..5.log: a wrong constructor shorthand (RelKind.pred vs predation) cascading sorries; the stop lemmas' subst direction and one wrong branch (at n = m the stop itself must fire, not the hypothesis); the characterization's Or-nesting under right-associative disjunction plus the unnamed IH; the strict-growth membership simp blocked by the structure-update wrapper, fixed by an explicit show).

`#print axioms` on all nineteen objects, re-probed independently outside the module (habitat_probe_final.log): [propext, Quot.sound] or cleaner everywhere. 0 sorryAx. 0 Classical.choice (NEW or inherited into the new code). Five theorems fully axiom-free: Cascade.up, Cascade.up_le, Cascade.mono_world, seat_never_shrinks, seat_route_world_invariant, valence_ext, valence_ext_witness, valence_flips, habitat_record_blind, ddt_at_three, introduce_strict_grows, exclusion_real.

OLEAN verified: C:\Users\Admin\Desktop\decode\LeanReceipts\.lake\build\lib\lean\LeanReceipts\Habitat.olean - magic bytes `olean`, 547,880 B, sha256 74e9d0f26ac719dd43349095e7a03781b5f799210ebb39bccd7f59c2401a0734. Source BOM-free (first bytes "imp"), Habitat.lean 35,914 B; HabitatProbe.lean 1,738 B, BOM-free.

## 5. THE ADJUDICATION

Branch (a) fires: the module builds clean, the audit's face is at the corridor standard, and H5's capstone `habitat_viable` is INHABITED - the five faces simultaneously. L3-O2 CLOSES: D3-E's four named missing faces are now built - the habitat inductive (an enumeration, never composed); the cascade enumeration with the monotone face typed and the stop condition explicit; the valence function with the residual as an argument and the never-a-property face proved; the introduction/exclusion asymmetry as a monotonicity theorem over the banked seat operations.

The branch-(c) honest faces, pre-named and fired as planned:
- HC-1: "outward until the cascade stops mattering" prices as the STABILIZATION condition CascadeStop + the collapse theorem (cascade_stop_complete): the seat judges per world when the cascade stops mattering; the module types the condition and proves what it buys, and never asserts a universal depth - the DDT face (ddt_three_steps) is the proof the bound matters.
- HC-2: the valence read is TWO-VALUED (benefactor | malfactor, exactly the figure's :50 names); zero-or-negative impact reads malfactor at this grade; a third value would be invented.
- HC-3: the exclusion face is typed at the module boundary: the operations the module defines are seatIntroduce and seatRoute, and the monotonicity theorem covers BOTH; a universal "no removing function exists anywhere" is a meta-face the lane does not price (the same face as the criterion's field absence, Seats' ST-F1).
- HC-4: the conditions row (:46) and the relations row (:47) are typed as data (Condition's five named; RelKind's four named) carried in World; they do not enter the cascade (contact cascades between ACTORS, :45); the enumeration's active face is the actor grade.
- HC-5: the bank's `valence : Actor -> Residual -> Valence` is carried with the world's read prepended (valence W : Actor -> Residual -> Valence; the MintModel per-instance precedent, DB3): the residual remains an ARGUMENT - the never-a-property face is the type's shape plus the theorems, not the arity alone. Probe-verified: `example (W : World) : Actor -> Residual -> Valence := valence W` typechecks at the bank's exact two-argument face.

Falsifier report: HB-F1 through HB-F4 all held - no refusal fired against the module; each is a built face (the constructor-grade never-composed face, the function-of-residual type with the sameness and flip theorems, the proved monotonicity, the four non-vacuity witnesses).

## 6. THE ROWS

**The landing row (L3-O2, the habitat)**: LeanReceipts/Habitat.lean banked clean - the habitat as an inductive enumeration (Cascade/Hab: actors read off the world, never composed from terms; the record-grade operation provably blind), the cascade predicate with the monotone face typed and the stop condition explicit plus its collapse theorem, valence as a function OF the residual (the residual an argument; the sameness face proved; the never-carried flip proved), the introduction/exclusion asymmetry as a monotonicity theorem over both seat operations (the habitat-grade introduction; the banked record-grade route), and the non-vacuity capstone (inhabited; strictly grown; a real exclusion; the DDT three-steps; the stop condition inhabited - all simultaneously). Audit: [propext, Quot.sound] or cleaner, 0 sorryAx, 0 Classical.choice; OLEAN magic+size+sha256 stamped. D3-E moves NOT BUILT -> BUILT at this module's grade.

**The next move**: L3-O6 (the D5-C residue: the semantics-layer interpretation module for the two equivalence senses, plus the typed grammar-vs-economy separation) per the re-grounded build order's next unpaid item - LOW-MID as banked.

Scope line: every claim above is scoped to the L3-O2 habitat build [build-grade, 2026-12-12] against Fig 11 (read in full, rows quoted verbatim in the module header), watson_layer3reground.md's D3-E anchor, the banked modules TetherCore.lean and Seats.lean (oleans fresh at their stamped bytes) with the transitive imports RoleSeparation/CompositionRow/ReachFalls/ReachFallsChain/DB2Remainders, and the canonical corpus (instructions.txt, THE_FORMULA.md, FIGURES_TEXT.md all fifteen, TRAPPINGS.md, LOCAL_PRACTICE.md). The named theorems are the module's own, kernel-checked at this landing. No byte-edit landed on any banked module; TETHER_VPVNP_TRANSFER_RECORD.md untouched (the main session stamps).

Unknowns named: the exclusion face is typed at the module boundary (HC-3) - a universal no-removal statement is a meta-face the lane does not price, and a deeper typing (an operation-SET type that future seat operations must join) would be a new decision for Isaiah; the computable bounded enumeration with a Bool membership face is HB-N1, priced LOW and unbuilt (not owed by D3-E's line); the isolation face (Fig 11 :66, substitution not removal) is carried in documentation only - a substitution operation and its not-a-removal theorem would price LOW if asked; the impact read's per-actor structure is witness-world data, never a universal model.

Searched closure: Fig 11 in full; THE_FORMULA.md (the Habitat paragraph, verbatim); TRAPPINGS.md in full (C7's cascade-scoping names the DDT face); LOCAL_PRACTICE.md in full; watson_layer3reground.md in full; TetherCore.lean and Seats.lean in full; SeatsProbe.lean (the probe precedent); the lane state (tasklist, olean inventory) and the five build logs plus the probe log. No other loop was owed.
