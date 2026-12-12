# L3-O6: THE INTERPRETATION MODULE BUILD (2026-12-12)

THE ONE QUESTION (L3-O6, verbatim): CAN THE INTERPRETATION MODULE BUILD AT
THE CORRIDOR'S STANDARD - [I1] THE INTERPRETATION OBJECT: an interpretation
structure mapping each bond to its semantics-layer reading [Bond.ident's
sense: the identity/isomer face - two spellings, one term, NOTHING LOST
under substitution; Bond.pequiv's sense: the propositional-equivalence
face - two terms, possibly different, agreeing on every evaluation] - the
interpretation's type built; the two senses' FORMAL DISTINCTION typed; [I2]
THE INTERPRETATION'S LAW: the core stays invariant under the
interpretation; [I3] THE GRAMMAR-VS-ECONOMY SEPARATION TYPED [LOW]; [I4]
the non-vacuity capstone.

MODE: grounded (the kernel settles every named theorem below; the module is
a PROTOCOL object, never a complexity claim). NO P=NP OR P!=NP CLAIM
ANYWHERE; P VS NP: OPEN.

SCOPE: this pass owns L3-O6 only. It does not write
TETHER_VPVNP_TRANSFER_RECORD.md and does not edit any existing watson_* or
posts file. The only .lean files touched are the new module
(LeanReceipts/LeanReceipts/Interpretation.lean) and its new probe
(LeanReceipts/LeanReceipts/InterpretationProbe.lean). Every row below
carries this scope.

## 0. SEARCHED (first)

- The lane: no lean/lake worker running (0 of the 4-lean cap; one Lean
  build at a time); the banked OLEANs fresh on disk (TetherCore 996640 B
  stamped 09:42; Readings 519968 B 13:53; Seats 610816 B 14:11; Habitat
  547880 B 14:34; 2026-12-12).
- The banked .lean files SHA256-recorded BEFORE the build
  (interp_hashes_before.txt, 12 files: TetherCore, AnchorGround,
  RoleSeparation, CompositionRow, NegActionsFace, ReachFalls,
  ReachFallsChain, PromoteGate, DB2Remainders, Readings, Seats, Habitat)
  and re-checked AFTER (all 12 byte-identical; the only new hash is the
  probe's).
- TetherCore.lean read in full at the D5-D split's site: the Bond inductive
  (eight constructors incl Bond.ident and Bond.pequiv, UNINTERPRETED),
  Bond.all_len = 8, Bond.isSymm_pequiv, myLog2_eight_pow (the count face
  discharged), the cost face (BitPrice/priceOf), mintOK and
  mint_bits_only, the directive block (grammar maximizes expression, Mint
  minimizes accepted cost, NEVER CONFUSED).
- The D5 gate's three stamps read at their record rows (PvNP-Lean record,
  lines 23870/23872/23874): Run 1284 (D5-C: the senses live in the
  semantics layer, never baked into the core's syntax or cost face), Run
  1285 (D5-D: the split, senses NAMED), Run 1286 (the swap clean,
  |bonds| = 8, myLog2_eight_pow).
- watson_layer3reground.md in full: L3-O6's anchor (the surviving
  semantics-layer obligation, priced LOW-MID, "a typed map Bond ->
  semantics over a per-instance model, mirroring the MintModel's
  parameterized shape"; the grammar-vs-economy face priced LOW, "candidate
  for folding into L3-O6's module").
- Fig 12's bond table verbatim at the identity's row (:65-69: "identity /
  two names, one referent / yes / substitute one for the other. Is
  anything lost? No.") and the Operators table (:23-28, :75-78: the two
  jobs, the symmetric column, negation's open price).

## 1. THE PRE-REGISTRATION (C2, frozen before the build)

Obligations with planned theorem names: [I1] Interp (op = THE TYPED MAP
Bond -> semantics; eval = the evaluation face; negOp carried per
instance), semI/semT, the senses identAt/pequivAt, the substitutability
test at the context grade (Ctx/plug, subst_ctx, subst_nothing_lost/_r/
_neg), pequiv_of_ident, pequiv_symm, senses_apart,
subst_fails_under_pequiv; [I2] bond_count_invariant, price_invariant,
mint_predicate_untouched, core_invariant_row, the signature-grade
never-alter face; [I3] grammarFace/economyFace, econ_not_from_gram,
gram_not_from_econ, economy_bits_only, faces_untied_row; [I4]
SubstrateInterp, capstone_in_closure, capstone_row, ctx_nonvacuous.

Falsifiers: IN-F1 the interpretation alters the core - REFUSED:
core_invariant_row PROVED + the signature face; IN-F2 the two senses
merged - REFUSED: senses_apart AND subst_fails_under_pequiv PROVED (the
implication runs one way, the witness the other); IN-F3 grammar and
economy merged - REFUSED: the two projections typed + both
non-determination witnesses PROVED; IN-F4 a vacuous witness - REFUSED: the
capstone's model IS SubstrateInterp and every witness term is IN the
closure over the six.

Branch table: (a) builds clean -> L3-O6 CLOSES; (b) a face blocks ->
named, priced; (c) a corpus face underdetermines a type -> the honest face
named (the k!-spellings one-term identity prices at the Quotient layer,
DB6, and is NOT restated: this module's identity face is the
substitutability test; the count face is NOT re-opened, discharged at Run
1286).

## 2. THE BUILD

Five builds (interp_build_1..5.log), four named fix cycles
(interp_patch_1..5.py, byte-level Python patches; two debug probes
interp_debug1..4.lean in temp, never in the repo):

- Fix 1 (patch 1): the `where`-structure instance elaborated `%` against
  Bool (the type-level first field not yet unified) and poisoned
  downstream reduction; replaced by named field functions
  (subVal/subEval) and an anonymous constructor.
- Fix 2 (patches 2-4): the rfl witness lemmas put numerals at type
  SubstrateInterp.Dom (OfNat failure); replaced by POINTWISE projection
  lemmas (atomVal_sub/op_sub/eval_sub), keeping every numeral inside
  subVal's Nat-typed body.
- Fix 3 (patch 5): omega could not read the residual `h : 2 = 4` because
  the equality's TYPE is the projected SubstrateInterp.Dom (the debug
  probe's trace_state showed exactly that); replaced by
  `exact absurd h (by decide : (2:NN) <> 4)` - the elaborator's defeq
  unification reads through the projection, omega's preprocessor does not.

THE MODULE'S FORM (Interpretation.lean, 29,768 B, BOM-free, imports
LeanReceipts.TetherCore first, namespace Tether continues):

- `Interp` - THE INTERPRETATION OBJECT: Dom, atomVal : Atom6 -> Dom,
  op : Bond -> Dom -> Dom -> Dom (the bank's exact pricing: the typed map
  Bond -> semantics over a per-instance model, the MintModel's shape),
  negOp : Dom -> Dom (negation's semantics carried per instance, never
  defaulted - the Operators :77-78 open item's semantic side), eval :
  Dom -> Bool (the evaluation face). Signature grade: no Library, no
  Record, no Entry, no BitPrice, no MintModel field; the module declares
  NO function Interp -> Bond/Library/Record/TSig anywhere.
- `semI`/`semT` - the semantics map, structural: `semI_bonded`,
  `semI_neg`, `semI_atom_state`, `semI_atom_struct` all rfl (the
  interpretation CONSUMES the constructors, never alters them).
- `identAt` (Bond.ident's sense: one referent, the isomer face),
  `pequivAt` (Bond.pequiv's sense: agreement on the evaluation face), both
  Decidable end to end.
- `Ctx`/`plug` - the one-hole contexts (hole, left bonded slot, right
  bonded slot, negation wrap); `subst_ctx` - THE SUBSTITUTABILITY TEST
  PROVED at the context grade: one referent implies interchangeability
  under EVERY context (nothing lost); `subst_nothing_lost`,
  `subst_nothing_lost_r`, `subst_nothing_lost_neg`; `ctx_nonvacuous`.
- `pequiv_of_ident` (one referent agrees on every evaluation: the sense
  ordering's law, one direction), `pequiv_symm`, `ident_symm`,
  `pequiv_sense_symmetric` (the symmetry column carried by the reading).
- `senses_apart` - THE WITNESS PAIR: agreement WITHOUT one referent.
  `subst_fails_under_pequiv` - THE COME-APART FACE: under the agreement
  face alone, substitution into a bonded context CHANGES the referent.
  Together with pequiv_of_ident: the two senses are NOT the same relation,
  formally, both directions.
- [I2]: `bond_count_invariant` (|bonds| = 8 under every interpretation),
  `price_invariant` (the price's bond-count field is the D5-D exact 8 and
  the price positive under every interpretation), `mint_predicate_untouched`
  (rfl; the Readings' no_separate_channel precedent), `core_invariant_row`.
- [I3]: `grammarFace G t := InClosure G t.1 t.2` and `economyFace G t :=
  (priceOf G t).X` - two projections over the same TSig;
  `econ_not_from_gram` (same sayability, different bills: over substrate,
  49 vs 2744); `gram_not_from_econ` (same bill, one sayable one not: over
  [space], both X = 4); `economy_bits_only` (the banked mint_bits_only
  reused); `faces_untied_row`.
- [I4]: `SubstrateInterp` (Dom = Nat, the six named 2/4/2/6/8/10 - two
  names, one referent: space and energy share 2; every bond reads its LEFT
  operand; negation = successor; the evaluation face = parity),
  `capstone_in_closure` (every witness term IN the closure over the six),
  `capstone_row` (the two senses' witness pair SIMULTANEOUSLY interpreted
  in the ONE model: identity face inhabited, agreement face inhabited
  WITHOUT the identity face, the come-apart face exhibited, all witness
  terms in the closure).

## 3. THE AUDIT

- Source audit (interp_build_5.log): 21 module theorems probed by
  #print axioms; every one "does not depend on any axioms" or
  "[propext]" - 0 sorryAx, 0 NEW Classical.choice, 0 kernel decides beyond
  the witness computes.
- OLEAN-verified (interp_probe.log, InterpretationProbe.lean against the
  built olean): identical profiles, 21/21 within the corridor standard
  ([propext, Quot.sound] or cleaner).
- The olean: magic 6f 6c 65 61 6e ("olean", version 02 01 34), 457,376 B,
  stamped 14:55 2026-12-12,
  SHA256 171CC1241BB9309F08736FFCC50FD455503F56579DECC0EF36D7F1CDF3C2BF7E.
- Byte-invariance: all 12 banked .lean files byte-identical after the
  build (Compare-Object: the only difference is the probe's added hash
  line). NO banked module touched.
- The probe: InterpretationProbe.lean (1,173 B, BOM-free), sha256
  2B67A7A655E58585CE7DB0761E7E500E0A2EC808F8E5AF2B467B84A3385EFDFB.

## 4. THE ADJUDICATION

BRANCH (a) FIRES: the module builds clean; the audit is within the
corridor standard; L3-O6 CLOSES at this module's grade. D3's ledger
movement: the D5-C residue (watson_layer3reground.md section 4, faces 1-2)
is now BUILT: the interpretation object exists (face 1), and the
grammar-vs-economy line is TYPED (face 2, both non-determination
directions at built points, the no-summing rule reused). P5.1-P5.3's
interpretation face: DISCHARGED at this module's grade. Falsifiers: all
four held (IN-F1..IN-F4 above). The no-claim check clean: the module is a
PROTOCOL object; nothing in it is, or supports, a complexity claim; P VS
NP: OPEN.

Cost if wrong: a wrong typed face would send a later build against a
mis-modeled sense - the mitigation is that every face is a named theorem
whose statement is checkable by reading the module. Undoable: yes, the
module is additive; the core is untouched (proved, not asserted).
Reversed by: a corpus reading that types the two senses differently (the
identity face as something other than substitutability, or the agreement
face as something other than evaluation-agreement), or a banked module
this build did not read.

## 5. THE ROWS

**The landing row (L3-O6)**: BRANCH (a). Interpretation.lean banks: the
interpretation object (Interp: Dom/atomVal/op/negOp/eval; op = the typed
map Bond -> semantics, the bank's exact pricing), the semantics map
consuming the constructors (rfl), the two senses typed and FORMALIZED
APART (subst_ctx at the context grade + pequiv_of_ident one way;
senses_apart + subst_fails_under_pequiv the other), the core invariant
under every interpretation (bond_count_invariant, price_invariant,
mint_predicate_untouched, core_invariant_row), the grammar-vs-economy
separation typed (grammarFace/economyFace, both non-determination
witnesses, economy_bits_only, faces_untied_row), and the non-vacuity
capstone on the built substrate (SubstrateInterp, capstone_in_closure,
capstone_row). Audit: 21/21 within [propext, Quot.sound] or cleaner, 0
sorryAx, 0 Classical.choice, olean verified by magic + size + sha256;
the twelve banked modules byte-identical.

**The next move**: L3-O9 (SETTLE's remainder, Layer 2: the T2.5 Galois
round-trip gap, R_T >= 0) per the re-grounded build order's step 5 -
paired with L3-O8's membrane face (the same T_A/T_E objects); the main
session's gate decides.

Scope line: every claim above is scoped to the L3-O6 build pass
[2026-12-12] against TetherCore.lean (read in full), the record's Runs
1284-1286 rows, watson_layer3reground.md, Fig 12 + the Operators table's
relevant rows read verbatim, the lane's five build logs and four patch
scripts, and the two debug probes. The theorems are the module's own,
kernel-checked at this landing; no theorem is claimed by this report.

Unknowns named: the interpretation's content is PER INSTANCE (the
MintModel shape) - the corpus supplies no universal semantics, and none
was invented; SubstrateInterp's specific value assignments (2/4/2/6/8/10,
left-projection bonds, parity evaluation) are THIS module's built witness,
chosen to exhibit the senses' distinction, not a corpus claim. The
k!-spellings one-term identity stays at the Quotient layer (DB6, the
banked Layer-2 remainder) - the honest face named in the branch table
before the build. Negation's semantic side is carried per instance
(negOp); its COST side stays the open item (Operators :77-78), untouched.

Searched closure: watson\instructions.txt; watson\THE_FORMULA.md;
watson\FIGURES_TEXT.md (in full, all 15); watson\TRAPPINGS.md;
watson\LOCAL_PRACTICE.md; watson_layer3reground.md (in full);
TetherCore.lean (in full); the record's Runs 1284-1286 (read at
PvNP-Lean/record lines 23868-23874); Readings.lean/Seats.lean/Habitat.lean
(landed immediately before, read for the module style and the
signature-grade precedents); the lakefile.toml/lean-toolchain pins. No
other loop was owed.
