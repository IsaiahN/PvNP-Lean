# WATSON loop tm2toocode-01 - universal TM2SimByOCode over arbitrary enc is FALSE (shadow room, checker-track remainder)

QUESTION: Is the S32 hypothesis of `TMConstructivePoly.of_tm2_of_sim`
readable as a theorem: for EVERY `BoolOracleFinTM2` machine `tm`, every
encoding `enc : Cost -> List (tm.Γ tm.k0)`, and every verdict symbol `z`,
does `TM2SimByOCode tm enc z` hold (SlotIIAtom S32, lines 4252-4261)?
Effect terms: if yes, the conditional bridge becomes unconditional; if
no, the hypothesis must be restricted (on `enc`, and probably on halting
time) before any general simulation theorem can be stated, and the three
proved instances in S34 are the only currently valid route.

DOMAIN CENSUS: D2 checker, grade-transfer direction TM2-to-OCode
(actors: arbitrary `tm`, arbitrary `enc`, `OCode` checker `chk`,
polynomial fuel `q`; currency: existence of a simulation vs a named
hypothesis; anchor: `TM2SimByOCode` S32 and instances S34). D1/D3
unchanged. Work in lean/TM2ToOCodeShadow.lean only (imports SlotIIAtom;
SlotIIAtom.lean not edited by this room).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM."
Triangulated across Fig 5, Fig 6, Fig 8 (loop 1 and loop 7 records).

WORLD (secondary, only opened sources, each with prediction):
- SlotIIAtom.lean S32/S34 (read in full this pass): prediction that the
  hypothesis quantifies over arbitrary `enc` with fuel in `c.1 + c.2`
  only. Corroborated verbatim (lines 4252-4261, 4267-4270).
- FormalPapers PaperLib/Computability/CountingComplexity/Oracle.lean
  (opened lines 53-352, 375-424): prediction that `BoolOracleFinTM2`
  guarantees finiteness only for `Γ k0` (line 257) and that
  `BoolOracleTM2ComputableInPolyTime` (line 382) bounds time by
  `(ea a).length`, with no TM2-to-Nat.Code `evaln` simulation. Corroborated:
  structure at lines 249-266; no reverse simulation stated in the opened
  ranges. NOT FOUND in opened ranges, never claimed ABSENT in the library.
- Mathlib Computability/TuringMachine/ToPartrec.lean (opened lines
  1-180): prediction that `PartrecToTM2.tr_eval` is the code-to-TM2
  direction only (route b, already in SlotIIAtom S28 as
  `tm2_execute_translateCodeExt`). Corroborated by the file header
  (lines 13-145); no reverse enumeration opened.
- PaperLib TMComputable/ComputableEval.lean (opened lines 1-500):
  prediction of a primitive-recursive Nat step simulation for single-tape
  `FinitaryTM` on blank input only, an analogue for config encoding but
  the wrong machine model. Corroborated (header lines 12-38).
- Mathlib Computability/Halting.lean (opened in full): prediction that
  `ComputablePred.halting_problem` (line 64) supplies a diagonal
  predicate usable through an arbitrary `enc`. Corroborated and used.

VERDICT (from the figures), increment taken this pass
(lean/TM2ToOCodeShadow.lean):
- `oevalnQ_false_fst_eq_evaln_erase`: unconditional false-oracle erase
  agreement for every `OCode` (the S17 lemma required `queryFree`; under
  the empty oracle `query` agrees with erased `zero` on first component).
- `copyHeadTM2` (via `baseTM2`): a query-free Fin 2 machine that in one
  step copies its singleton input head to the output stack
  (`copyHeadTM2_run_one`).
- `haltEnc`, `haltSym`, `haltPred`: the encoding whose single symbol is
  `0` iff the code decoded from `c.1` halts on `c.2`.
- `not_forall_tm2SimByOCode`: the universal statement over arbitrary
  `enc` is FALSE. A simulation for `(copyHeadTM2, haltEnc, 0)` would give
  a Mathlib code deciding the halting predicate at fixed input 0
  (transfer along `Nat.pair (encode c) 0`), contradicting
  `ComputablePred.halting_problem`. The polynomial fuel clause is not
  needed for the refutation.
- Fig 8 :40-42 verdict: this is underivable-in-principle for arbitrary
  `enc`, not merely unreachable-at-budget; more search inside the same
  statement will not close it. The remedy is a new statement (restricted
  `enc`), per Fig 6 :32 improving the instrument already returning
  something (the three S34 instances) rather than rebuilding from a
  description of the general case.
- Verification: `lake env lean TM2ToOCodeShadow.lean` EXIT=0, 0 sorryAx,
  standard trio [propext, Classical.choice, Quot.sound] per
  `#print axioms` for every new theorem. No P=NP or P not equal NP claim;
  no circuit lower bound attempted; no filler existence claimed.

REMAINING (exact missing lemmas, in order):
1. Restated target: `TM2SimByOCode` for arbitrary `tm` only under
   hypotheses on `enc` (computable, and length polynomially bounded in
   `c.1 + c.2`) AND a polynomial halting-time bound for `tm` on `enc c`
   (the `TM2ConstructivePoly` exhibit shape). Without the time bound the
   statement would decide brute-force-decidable predicates at polynomial
   `evaln` fuel, a P versus NP strength claim this room does not make.
2. Missing compiler lemma (the real obstruction): a compositional
   TM2-step-to-Nat.Partrec.Code compiler for arbitrary finite alphabets
   and states, with a POLYNOMIAL `evaln` fuel bound in `c.1 + c.2`.
   Two sub-obstructions named: (a) `BoolOracleFinTM2` gives finiteness
   only for `Γ k0`, `Λ`, `σ`, `K` (Oracle.lean line 257 and fields), so
   other stack alphabets need an added finiteness/decidability package;
   (b) `evaln` guards inputs by remaining fuel (`OEvalnQ`/`evaln` guard
   `n <= k`), while a Nat encoding of a whole TM2 configuration is
   exponential in stack length, so a step-by-step simulation does not
   obviously fit polynomial fuel; a shortcutting compiler or a fuel
   counting argument is owed either way.
3. Loop 02 candidate: test the restricted statement on the smallest
   class not already in S34 (all query-free Fin 2 machines under the
   unary encoding with a polynomial halting-time bound), where the
   missing lemma in (2) is the only blocker expected.
