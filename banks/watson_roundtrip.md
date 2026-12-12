# L3-O9 + L3-O8'S MEMBRANE FACE: THE T2.5 GALOIS ROUND-TRIP THEOREM + THE MEMBRANE DEBIT FACE (2026-12-12)

THE ONE QUESTION (verbatim): CAN T2.5'S GALOIS ROUND-TRIP GAP AND THE
MEMBRANE'S DEBIT FACE BUILD AT THE CORRIDOR'S STANDARD - [G1] T2.5: the
round-trip gap PROVED NON-NEGATIVE BY THE GALOIS CONNECTION [the standard
adjunction-unit proof, R_T >= 0, THE VERBATIM SEAT-MAP CLAUSE CARRIED IN
THE HEADER]; [G2] THE MEMBRANE FACE [the crossing's direction typed:
GENERATORS cross up, INSTANCES die at the membrane]; [G3] L3-O8's DEBIT
FIELD [the import carries its independence debit - the field typed, the
debit's arithmetic named, never guessed]; [G4] the non-vacuity capstone.

MODE: grounded (the kernel settles every named theorem below; the module is
a PROTOCOL object, never a complexity claim). NO P=NP OR P!=NP CLAIM
ANYWHERE; P VS NP: OPEN.

SCOPE: this pass owns L3-O9 + L3-O8's membrane/debit faces only. It does
not write TETHER_VPVNP_TRANSFER_RECORD.md and does not edit any existing
watson_* or posts file. The only .lean files touched are the new module
(LeanReceipts/LeanReceipts/RoundTrip.lean) and its new probe
(LeanReceipts/LeanReceipts/RoundTripProbe.lean). Every row below carries
this scope.

## 0. SEARCHED (first)

- The lane: no lean/lake worker running (0 of the 4-lean cap; one Lean
  build at a time); the 14 banked .lean files (12 modules + the
  Interpretation landing and probe) SHA256-recorded BEFORE the build
  (roundtrip_hashes_before.txt) and re-checked AFTER (ALL 14
  BYTE-IDENTICAL).
- The verbatim clause, read at its seat
  (THE_SEAT_MAP_Field_Guide_amended.md, the R_T Galois clause, word for
  word): "Step 6 is the membrane. **Generators cross, instances do not**,
  in both directions, and an unbracketed transform is dead reckoning,
  which is why `R_T` closes the loop rather than decorating it. `R_T` is
  directional: `T_A` and `T_E` form a Galois connection, so the gap is
  non-negative by construction rather than by hope."
- The bank's pricing, verbatim (watson_tether_lean.md T2.5): "R_T =
  gap(x, (T_E o T_A)(x)) non-negative. The amended Seat Map's own line
  makes this clean ... Decision: T_A/T_E modeled as a Galois connection
  ...; non-negativity is then a standard adjunction-unit theorem. The
  STRICT non-zeroity (the gap > 0 for some x) needs the added hypothesis
  that the abstraction is non-identity - priced as a hypothesis, never
  asserted bare."
- L3-O8's anchor, verbatim (watson_layer3reground.md): "IMPORT PARTIAL:
  import_reaches_new banked but no source gate, no shadow test, no
  independence debit, NO MEMBRANE per Fig 10 :67-69 [a generator crosses,
  an instance does not]".
- Fig 4 :6-24 IN FULL, verbatim rows: ":21 Not a wall: a filter with a
  direction. / :22 Only methods cross up. Only head starts come down. /
  :23 upward: a method that can be reapplied. Never the recording of a
  particular success. / :24 downward: something that makes the next search
  cheaper. Never a replay of what worked once."; Fig 10 :67-69 verbatim;
  Fig 10 :80-81 verbatim ("frames whose correlation is fixed at origin can
  only be rotated, because no amount of use makes them less alike and
  replacement is the only refresh"); Fig 6 :24 verbatim ("Import from a
  live peer is debited against that frame's independence"); THE_FORMULA
  step 6 verbatim ("R_T = gap( x , (T_E o T_A)(x) )").
- The banked modules' reusable faces REUSED verbatim: TetherCore's
  insertAtom/import_reaches_new, mintOK/mint_bits_only, MintModel/
  Currencies; AnchorGround's groundStep/groundStep_preserves (the SETTLE
  tie-in).

## 1. THE PRE-REGISTRATION (C2, frozen before the build)

Obligations with planned theorem names: [G1] galois_unit, galois_counit
(BOTH adjunction units CONSTRUCTED from the hom-set adjunction, GF-F1),
roundTrip_lands_below, rt_nonneg, rt_strict_of_collapse (strict UNDER THE
PRICED HYPOTHESIS, never asserted bare); [G2] instance_dies_at_membrane,
crossUp_iff_generator, crossDown_iff_headStart, membrane_direction_row;
[G3] use_never_refreshes, import_never_manufactures,
indep_ledger_never_manufactures, replacement_refreshes, debit_not_summed,
debit_buys_no_passage, debited_generator_carries; [G4] capstone_row.

Falsifiers: GF-F1 the Galois clause asserted without the adjunction units -
REFUSED BY CONSTRUCTION: `adj` (the hom-set adjunction) is a FIELD of the
structure; both unit faces are THEOREMS derived from it; rt_nonneg's proof
consumes the derived unit + the valuation's anti-monotonicity - the
standard adjunction-unit form, not an assertion. GF-F2 an instance
crossing - REFUSED: the direction typed (crossUp/crossDown + the two iff
faces), the instance's membrane death BUILT in both directions, and the
debit cannot buy passage. GF-F3 the debit guessed - REFUSED: the debit IS
the origin's correlation (Fig 6 :24), fixed at origin (Fig 10 :80-81), the
ledger's law proved, replacement the only refresh - proved, not
stipulated.

Modeling decisions named and reversible: DB-RT1 (the built connection's
concrete side is the precision mass Nat, T_A halves, T_E doubles, the
order is the mass order, the valuation the identity - the corpus fixes the
CONNECTION'S SHAPE, never a universal order; the instance is this module's
built witness, the SubstrateInterp precedent); DB-RT2 (the debit's
currency is INDEPENDENCE, a quantity of not-knowing, carried as a typed
field, NEVER summed into the bits bargain, never silently zero).

Branch table: (a) both faces build clean -> L3-O9 CLOSES (LAYER 2
COMPLETE) and L3-O8's membrane + debit faces close; (b) a face blocks ->
named, priced; (c) the clause's wording underdetermines the units -> the
honest face named (DB-RT1).

## 2. THE BUILD

Two builds (roundtrip_build_1.log, roundtrip_build_2.log), one fix cycle
(roundtrip_patch_1.py before the first build; roundtrip_patch_2.py between
the builds; byte-level Python patches, BOM-free verified by the first-3-
byte read). The five fixes in cycle 2, each named: [1] galois_counit's
statement direction (the adjunction yields `ale a (down (up a))`, not the
flipped form - the first build's proof had auto-sorry'd); [2]
roundTrip_lands_below re-derived AT THE PRICED GRADE (galois_unit takes a
Galois, not a PricedGalois - the structure is flat by design, the
Interpretation module's named-field precedent); [3] rt_strict_of_collapse's
composition unfolded by defeq `show` before the rewrite; [4] down_mono's
hypothesis coerced out of tripCle (omega cannot see through the def); [5]
replacement_refreshes' projection arithmetic unfolded by defeq `show`.

## 3. THE MODULE'S FORM (RoundTrip.lean, 25,124 B, BOM-free, imports
LeanReceipts.TetherCore + LeanReceipts.AnchorGround first, namespace Tether)

- `Galois` - THE STANDARD ADJUNCTION FORM: down (T_A, the abstractor's
  move: carry up, Fig 4 :7-9), up (T_E, the explorer's move: send down,
  Fig 4 :10-12), the two orders, reflexivity, both monotonicities, and
  `adj : cle x (up a) <-> ale a (down x)` - THE HOM-SET ADJUNCTION AS A
  FIELD, the connection's content, never an assertion.
- `galois_unit` - the round trip lands at or below where it started, BY
  CONSTRUCTION (adjunction instantiated at a := T_A(x) + reflectivity);
  `galois_counit` - the abstraction of a concretization recovers it from
  below. BOTH units constructed, GF-F1.
- `PricedGalois` - the flat structure with the frame's precision mass
  `val` monotone AGAINST the order.
- `roundTrip` - THE FORMULA'S VERBATIM OBJECT: (T_E o T_A)(x).
- `RT` - THE ROUND-TRIP GAP: the start's mass minus the landing's, in ONE
  currency, signed so the loss is positive.
- `rt_nonneg` - THE THEOREM (T2.5, L3-O9): R_T >= 0. The STANDARD
  ADJUNCTION-UNIT PROOF: the unit + the valuation's anti-monotonicity. The
  verbatim Seat-Map clause carried in the theorem's own docstring.
- `rt_strict_of_collapse` - the strict face UNDER THE PRICED HYPOTHESIS:
  the abstraction collapses two objects (down x = down x') while the more
  massive one is strictly more massive -> 0 < RT at the massive one. Never
  asserted bare (the bank's T2.5 pricing, honored).
- `PrecisionTrip` (DB-RT1) - THE BUILT INSTANCE: T_A halves, T_E doubles,
  the order the mass order, the valuation the identity;
  `half_double_adj` - (2*a <= x) <-> (a <= x/2), the hom-set adjunction
  PROVED on the instance (GF-F1's face on the built data);
  `trip_unit` (2*(x/2) <= x, Fig 4 :27-29's loss as a built point);
  `trip_rt`; `trip_rt_low_bit` (the gap IS the low bit - "the measurement
  of what the coarser description cannot hold", Fig 4 :31-32 verbatim);
  `trip_rt_strict_witness` (0 < RT at x = 1).
- `Cargo` - THE MEMBRANE'S CARGO, TYPED (generator / instance / headStart
  / replay, Fig 4 :6-24's rows verbatim); `crossUp`/`crossDown` - the
  crossing's direction typed ("Not a wall: a filter with a direction");
  `instance_dies_at_membrane` (BOTH directions, GF-F2); `replay_never_crosses`;
  `crossUp_iff_generator` / `crossDown_iff_headStart` (the iff faces);
  `membrane_direction_row` (Fig 4 :22-24 as one typed row).
- `CrossingEntry` (cargo + originCorr) - the debit field TYPED;
  `debitOf` = the origin's correlation (Fig 6 :24, named never guessed);
  `corrAfterUse`/`use_never_refreshes` (Fig 10 :80-81's FIXED-AT-ORIGIN
  law, built); `indepAfter`/`import_never_manufactures` (the Seat Map's
  ignorance law's import face); `indepLedger`/
  `indep_ledger_never_manufactures`; `replacement_refreshes` (the only
  refresh is replacement, proved); `debit_not_summed` (the no-summing
  face, mint_bits_only's exact pattern); `debitedCrossUp`/
  `debited_generator_carries` (the debit RIDES the crossing);
  `debit_buys_no_passage` (the filter is the DIRECTION, never the price);
  `debit_does_not_block_reach` (the honest scope row: the debit is NOT the
  source gate - the source gate and the shadow test stay L3-O8's open
  sub-faces).
- `rt_entry_persists` - THE SETTLE TIE-IN (AnchorGround's groundStep
  reused): the gap enters the record and survives the seat's routing under
  BOTH answers - the gap is RECORDED, never deleted.
- `capstone_row` (G4) - SIMULTANEOUSLY inhabited on the built data: 0 <
  RT PrecisionTrip 1, a generator crossing up, an instance refused.

## 4. THE AUDIT

- Source audit (roundtrip_build_2.log): 27 module theorems probed by
  #print axioms; every one "does not depend on any axioms" or
  [propext, Quot.sound] - 0 sorryAx, 0 NEW Classical.choice.
- OLEAN-verified (roundtrip_probe.log, RoundTripProbe.lean against the
  built olean): identical profiles, 27/27 within the corridor standard.
- The olean: magic 6f 6c 65 61 6e ("olean", version 02 01 34), 539,008 B,
  stamped 15:08:31 2026-12-12, SHA256
  F447F216D5B63655B79973EE33C4B13F2FFD68B8FD34A0A17D4B838D852F5FFE.
- Byte-invariance: ALL 14 banked .lean files byte-identical after the
  build. NO banked module touched.
- The probe: RoundTripProbe.lean (1,454 B, BOM-free), sha256
  7BEC8ECA66092391B01BB6B13298DC385E5973E801A991CA651617CA30618EAA; the
  module sha256
  BE84C3596C7DE4E7A2C728468A014144F741926C012A408B6DE32272547191CA.
- The one benign warning (the same class as TetherCore's banked ones): an
  unused-binder note in debit_buys_no_passage.

## 5. THE ADJUDICATION

BRANCH (a) FIRES: both faces build clean at the audit's face.

- **L3-O9 CLOSES. LAYER 2 IS COMPLETE**: T2.5 was the one remaining
  Layer-2 theorem on the re-grounded ledger; the round-trip gap is now a
  kernel-checked theorem at the standard adjunction-unit proof's form -
  the unit CONSTRUCTED from the hom-set adjunction, the gap's
  non-negativity derived from it + the valuation's law, the strict face
  under the priced non-identity hypothesis exactly as the bank priced it,
  and the built instance exhibiting the gap as the low bit.
- **L3-O8's membrane face closes**: the crossing's direction is typed
  (generators cross up, head starts come down, instances and replays cross
  NOTHING, both deaths BUILT, the iff faces proved) and the debit field
  closes: typed, its arithmetic NAMED from the corpus's correlation law
  (the debit IS the origin's correlation; fixed at origin; the only
  refresh is replacement - proved), never summed into the bits bargain,
  and it cannot buy membrane passage.
- L3-O8's REMAINING sub-faces, honestly named: the SOURCE GATE (the
  provenance of where the atom came from) and the SHADOW TEST (explains a
  gap) stay open - `debit_does_not_block_reach` is the scope row stating
  the debit is NOT the source gate.
- Falsifiers: all three held (GF-F1: the units CONSTRUCTED - galois_unit
  derives from adj + ale_refl, galois_counit from adj + cle_refl;
  GF-F2: instance_dies_at_membrane BUILT both directions;
  GF-F3: the debit's arithmetic named from Fig 6 :24 + Fig 10 :80-81,
  never guessed). The no-claim check clean: the module is a PROTOCOL
  object; nothing in it is, or supports, a complexity claim; P VS NP:
  OPEN.

Cost if wrong: a wrong typed face would send a later build against a
mis-modeled crossing or a mis-named debit - the mitigation is that every
face is a named theorem whose statement is checkable by reading the
module. Undoable: yes, the module is additive; the fourteen banked files
are byte-identical (proved by the hash re-check, not asserted). Reversed
by: a corpus reading that types the crossing differently (the membrane's
filter as something other than the direction), or that names the debit's
arithmetic differently (something other than the origin's correlation
applied against independence), or a banked module this build did not read.

## 6. THE ROWS

**The landing row (L3-O9 + L3-O8's membrane face)**: BRANCH (a).
RoundTrip.lean banks: the standard adjunction form with BOTH unit faces
constructed (galois_unit, galois_counit), the round-trip gap R_T as the
priced object (roundTrip = (T_E o T_A)(x), RT in one currency), THE
THEOREM rt_nonneg at the standard adjunction-unit proof, the strict face
under the priced hypothesis (rt_strict_of_collapse), the built instance
with the hom-set adjunction PROVED (PrecisionTrip, half_double_adj,
trip_unit, trip_rt, trip_rt_low_bit, trip_rt_strict_witness), the
membrane's direction typed (Cargo, crossUp/crossDown,
instance_dies_at_membrane, replay_never_crosses, the two iff faces,
membrane_direction_row), the debit field closed (CrossingEntry, debitOf,
use_never_refreshes, import_never_manufactures,
indep_ledger_never_manufactures, replacement_refreshes, debit_not_summed,
debitedCrossUp, debited_generator_carries, debit_buys_no_passage,
debit_does_not_block_reach), the SETTLE tie-in (rt_entry_persists), and
the non-vacuity capstone (capstone_row). Audit: 27/27 within [propext,
Quot.sound] or cleaner, 0 sorryAx, 0 Classical.choice, olean verified by
magic + size + sha256; the fourteen banked files byte-identical.

**L3-O9 status**: CLOSED (Layer 2 COMPLETE: T2.5 was the one remaining
Layer-2 theorem). **L3-O8 status**: membrane face + debit face CLOSED;
the source gate and the shadow test remain open sub-faces.

**The next move**: L3-O7 + L3-O10 (ROUTE + PERCEIVE, paired: the ROUTE
diff consumes the prediction function) per the re-grounded build order's
step 6 - the largest remaining residual; the main session's gate decides.
L3-O3, L3-O5, L3-O8's LOW faces fold in beside whichever build they pair
with.

Scope line: every claim above is scoped to the L3-O9 + L3-O8 build pass
[2026-12-12] against the verbatim Seat-Map clause (read at its seat), the
bank's T2.5/L3-O8 lines, Fig 4 :6-24 / Fig 10 :67-69 :80-81 / Fig 6 :24 /
THE_FORMULA step 6 read verbatim, TetherCore.lean + AnchorGround.lean (the
reused faces), the two build logs, the two patch scripts, and the probe
log. The theorems are the module's own, kernel-checked at this landing; no
theorem is claimed by this report.

Unknowns named: the built connection is THIS module's instance over Nat
(DB-RT1) - the corpus supplies the connection's shape, never a universal
order; the debit's independence VALUES are per-instance measurements (the
corpus's named gap: the corridor cannot manufacture independence) - the
FIELD and its arithmetic are built, no value certified; the strict face is
under the priced collapse hypothesis, never bare; the source gate and the
shadow test stay L3-O8's open sub-faces.

Searched closure: watson\instructions.txt; watson\THE_FORMULA.md;
watson\FIGURES_TEXT.md (Fig 4 :6-24, Fig 10, Fig 12 read in full);
watson\TRAPPINGS.md; watson\LOCAL_PRACTICE.md;
C:\Users\Admin\Desktop\figures\THE_SEAT_MAP_Field_Guide_amended.md (the
Galois clause read verbatim at line 401); watson_tether_lean.md (in full);
watson_layer3reground.md (in full); TetherCore.lean, AnchorGround.lean,
CompositionRow.lean, NegActionsFace.lean (in full; Readings/Seats/Habitat/
Interpretation + probe hashed and their landing reports read); the
lane's build/probe logs and patch scripts; lakefile.toml/lean-toolchain
(the v4.36.0 lockstep pins). No other loop was owed.
