# Loop bridgecoding_04: lazy iteC leak characterization and B0 reverse (encode_decode) verdicts

DECIDES: (1) for the prec-based lazy coding `progL` (loop_03), the
exact query-count gap to lazy evalC as a kernel formula, and the
exact fragment on which lazy exactness holds; (2) the BridgeData B0
reverse field status for the OCode prog coding vs the Nat coding.
HOURS: one characterization pass.
PRIOR CASE: loop_bridgecoding_03 (salvaged green at 45de792f:
progL_correct with lazyQ leak formula, lazyQ_eq_of_iteElseFree,
progL_tmCost_exact on iteElseFree, progL_leak_at_leakCirc; section 10
prog_ne_rfind / encodeProg_not_surjective /
encodeProg_no_retraction / encode_decode_on_image for Nat coding),
loop_bridgecoding_02 (sufficient-fuel grounding ite-free, frozen-beta
obstruction), loop_bridgecoding_01 (B0 Nat coding, embed route).
ANALOGUE: prec semantics of OEvalnQ (SlotIIAtom :533-540: base cf
evaluated in both arms, recursion at fuel-1 in succ arm).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.

QUESTION (effect terms): loop_03 grounded lazy `iteC` exactly on
the else-oracle-free fragment via a prec conditional whose leak
(else-branch evaluated twice on the then path) was explicit in the
`lazyQ` count. Is that leak the whole story for this coding, on
which fragment is exactness true/false pointwise, and what is the
status of the reverse B0 equation for the OCode-valued coding?

DOMAIN CENSUS (actors: progL programs on input 0, lazyQ count
function, evalC lazy accounting, leakQ recursive gap term,
leakZeroAt pointwise condition, prog OCode image vs OCode x Nat;
currencies: queries only here, bits unchanged):

- progL/lazyQ (loop_03 sections 9): iteC arm
  `.comp (.prec (progL y) (.comp (progL x) .zero)) (.pair .zero
  (progL cond))`; lazyQ iteC = qcond + (cv ? 2*qy + qx : qy).
- evalC iteC (BridgeInstShadow :136-139): lazy, queries =
  qcond + (cv ? qx_eval : qy_eval).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: `leakQ` is the leak made an ordinary
term (recursive definition), so exactness becomes a refusable
kernel test (`leakZeroAt`) rather than a branch choice. Fig 8 :40-42:
on `iteElseFree` the leak term is already in the closure and equals
0 (proved); off that fragment with a queried else-branch on the
then path, no prec-based coding of this shape can avoid the base
evaluation (underivable for this combinator shape; a general
all-codings impossibility would need the traced prefix invariant
sketched in loop_03 section 9, not formalized here or in loop_03).
Fig 6 :32: progL is the improved instrument over loop_02's eager
prog (same values, lazy-exact on a named fragment).

## TASK 1 RESULT: leak characterization (route (a), kernel)

New in BridgeCodingShadow section 11 (all kernel-checked):

- `leakQ O a c` (definition): recursive gap term; at iteC:
  `leakQ cond + (cv ? leakQ x + 2*lazyQ y : leakQ y)`.
- `lazyQ_eq_evalC_add_leak`: `lazyQ O a c = (evalC O a c).2.1 +
  leakQ O a c` for all c, O, a. Combined with loop_03
  `progL_correct`, the progL query count is exactly
  (lazy evalC count) + leakQ at sufficient fuel.
- `leakZeroAt O a c` (pointwise recursive condition) and
  `leakQ_eq_zero_iff`: `leakQ O a c = 0` iff `leakZeroAt O a c`.
  At an iteC node on the then path this requires sub-leaks zero
  AND `lazyQ y = 0`; on the else path sub-leaks zero.
- `progL_exact_iff_leakZeroAt`: progL has a sufficient-fuel
  evaluation with value and evalC query count iff
  `leakZeroAt O (assign acode) c`. This is the exact fragment
  characterization for this coding, pointwise in the oracle.
- `leakQ_eq_zero_of_iteElseFree`: on the structural fragment
  `iteElseFree` (every iteC else-branch oracle-free, recursively),
  leak vanishes for all O, a (recovers loop_03
  `progL_tmCost_exact`).
- `leakQ_zero_not_imp_iteElseFree`: the structural condition is
  not necessary universally: `iteC constF (oracleLeaf 0)
  (oracleLeaf 1)` has leakQ = 0 for all O, a (cond constant-false,
  then-leak never paid) but `iteElseFree = false`. Exactness is
  genuinely pointwise (cond-dependent), not purely structural.
- Leak witness (loop_03, unchanged): `leakCirc` under the true
  oracle: progL queries via lazyQ = 4 vs evalC 2
  (`progL_leak_at_leakCirc`, `leakCirc_lazyQ`,
  `leakCirc_evalC_queries`).

Not claimed: a general impossibility theorem for arbitrary
oracle-independent codings Circ -> OCode on the full lazy fragment.
The prec-leak invariant argument (base code evaluated on both
paths at the branching combinator) is recorded in loop_03 section 9
as the obstruction shape for this combinator family; formalizing
it for all OCode programs needs a traced evaluator with a prefix
agreement lemma, which is not in this file. The symmetric prec
coding (base = then-branch, flag negated) grounding the
then-oracle-free fragment is likewise not formalized.

Both-branches note: exactness on the then path additionally needs
`lazyQ y = 0` at that (O, a), which for else-branches containing
oracle gates evaluated on that path fails (e.g. leakCirc). Exactness
on the else path needs only sub-leaks zero. Cond structure enters
only through its value and its own leak (cond is evaluated once by
the pairing code in progL).

## TASK 2 RESULT: B0 reverse encode_decode for prog coding (kernel)

Section 10 (loop_03) plus section 12 (this loop), all kernel:

- Refuted global reverse for `encodeProg p := (prog p.2 p.1, 0)`:
  `encodeProg_not_surjective` (no decode whatsoever satisfies
  `forall q, encodeProg (decode q) = q`), witness any `.rfind' cf`
  code outside the `.1` image by `prog_ne_rfind`.
- Refuted forward retraction for `encodeProg`:
  `encodeProg_no_retraction` (assignment-bit collisions:
  `prog 0 (input 0) = prog 0 (input 1)`, so no decode inverts
  encodeProg on Alg).
- Head characterization (`prog_head`, `constNat_head`): every prog
  code has head `.zero` or `.comp`; bare `.query`, `.prec`,
  `.rfind'`, `.left`, `.right`, `.succ` codes are outside the image.
- On-image reverse (`encodeProg_decode_on_image`): some decode
  (Classical.choice section on the range, noncomputable) satisfies
  `encodeProg (decode q) = q` for q in the range of encodeProg.
  This is the maximal positive statement for this coding: the
  range is a proper sublanguage (head characterization), a section
  exists on it only by choice, and no computable/kernel decode
  with either retraction direction exists for encodeProg.
- Nat coding contrast (loop_01/03): `decode_encode` (computable
  retraction on Circ) and `encode_decode_on_image` on range of
  Nat encode (section 10) hold, but codomain is Nat, not
  OCode x Nat, so it does not supply BridgeData B0 as stated.

BridgeData B0 status update: B0 fields (encode, decode,
encode_decode over OCode x Nat) remain UNFILLED for the prog
coding, now with kernel refutations of both global directions and
an exact head-level image characterization; the on-image choice
section is the only positive reverse statement, and it is
noncomputable. A future filler would need a different
OCode-valued coding (injective on Alg, with computable decode on
its range and surjectivity onto its named sublanguage only).

## VERDICT

- Task 1: route (a) completed.
  progL = lazy evalC + leakQ (kernel formula); exact iff
  pointwise `leakZeroAt`; structural sufficient fragment
  `iteElseFree` (else-oracle-free); structural necessity refuted
  (constant-false cond witness); general all-codings obstruction
  not claimed (prec-family leak proved, traced invariant open).
- Task 2: BridgeData B0 reverse refuted globally for prog coding
  (both directions, kernel), image characterized by head form,
  on-image choice section proved; Nat coding reverse holds only
  on its Nat range.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/:
EXIT=0; #print axioms appended at loop_04
(lazyQ_eq_evalC_add_leak, leakQ_eq_zero_iff,
leakQ_eq_zero_of_iteElseFree, progL_exact_iff_leakZeroAt,
leakQ_zero_not_imp_iteElseFree, prog_head,
encodeProg_decode_on_image) plus all previous: standard trio or
subsets; 0 sorryAx. Sister files read only, not edited by this
loop (parallel-room changes to SlotIIAtom/BridgeTransferShadow in
the tree are not this loop's and were not touched).

Closures searched: leak term recursion and characterization;
pointwise iff for progL exactness; structural fragment sufficiency
and non-necessity witness; prog head image; choice section on
range; both-direction refutations for encodeProg (loop_03).
Not closed: general traced-prefix obstruction for arbitrary
codings on full lazy fragment; symmetric then-oracle-free prec
coding (sketched, not formalized); computable OCode-valued B0
coding with two-sided retraction on a named sublanguage.
