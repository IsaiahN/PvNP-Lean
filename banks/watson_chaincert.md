# WATSON chaincert - Run 1266, the Cryptomania-As-Law Loop, the certification pass

THE ONE QUESTION: CAN THE CONDITIONAL CHAIN'S CERTIFIABLE CORE BE BUILT IN LEAN AT THE CORRIDOR'S
STANDARD - the theorem F**P = F**NP -> NO ONE-WAY FUNCTIONS EXIST (the bit-by-bit inverter's
contrapositive form) - with the statement-correspondence face GREEN, the axiom audit clean, and the
OLEAN verified - and what prices beyond this pass?

MODE: grounded (the kernel settles the built theorems at the imported grade; the correspondence
face is record-side). SUBAGENT PASS under the corridor's Lean-lane discipline. No P = NP or
P != NP claim anywhere. P VS NP: OPEN. Circle.

## 1. SEARCHED FIRST (A3, the closure searched before any build)

- The corridor's own module set (LeanReceipts/*): no P/NP/OWF formalization exists. Its SAT_n
  corridor (Statement/Solution/WDConsumption) is per-width, not asymptotic. Searched, absent.
- mathlib v4.36.0 (pinned locally at fc4f59e5): `Mathlib.Computability.TuringMachine.Computable`
  supplies `Turing.TM2ComputableInPolyTime` (multi-stack TM2 + Polynomial time + output proof) -
  the machine substrate. No complexity classes, no NP, no one-way functions.
- THE FIND (the world leg, then confirmed in-repo): google-deepmind/formal-papers, branch/tag
  `v4.36.0`, library `PaperLib`, module
  `PaperLib.Computability.Complexity.OneWayFunctions.Selman` (+ `OneWayFunctions.Basic`,
  `PvsNP`, `KarpReduction.Basic`, `PolynomialTime.*`). Its pins are IDENTICAL to the corridor's
  (leanprover/lean4:v4.36.0; mathlib rev v4.36.0), so lake reused the existing mathlib checkout.
  The upstream closure (TauCeti, cslib, cslib-frontier, PaperLib, CookLevin, ThreeSAT) built to
  9613 kernel-checked modules.
- Consequence: the pre-registered branch (a) "the core BUILDS" transformed by SEARCHED into its
  consumed form - the core was not re-built from primitives; it was FOUND kernel-checked upstream
  and CONSUMED at the corridor's standard ("REUSE, never reimplement" at maximum strength).

## 2. THE PRE-REGISTRATION (C2, stated before the build)

The formalized theorem's EXACT form, with falsifiers attached:
- CC-F1 (nonstandard definitions kill): the definitions must be the standard ones. VERDICT: GREEN.
  P/NP are the standard classes (`InP`/`InNP` over `Turing.FinTM2`, `ComputableInPolyTime`);
  the one-way functions are the standard predicates at three grades - cryptographic average-case
  (`IsAverageCaseOneWay`: poly-time computable + every probabilistic poly-time inverter succeeds
  with probability < n^(-c) for all large n, uniform coins, negligible face),
  worst-case (`IsWorstCaseOneWay`), length-aware worst-case (`IsLengthWorstCaseOneWay`) - with
  the implication hierarchy proved upstream. NO nonstandard redefinition was introduced.
- CC-F2 (an axiom carrying the conclusion is refused): VERDICT: GREEN. The audit set is
  [propext, Classical.choice, Quot.sound] - the substrate's standard axiom set (formal-papers'
  own allowlist audit permits exactly this set, no sorry). Classical.choice enters through the
  substrate's general mathematics (Real probability, Fintype/decidable infrastructure), not as a
  conclusion-carrier; the conclusion is a conditional over a hypothesis, never an axiom.
- CC-F3 (the build overstates): VERDICT: GREEN. Every theorem is CONDITIONAL; the premise's truth
  is never claimed; the built statement is what banks.

## 3. THE BUILT CORE (new module LeanReceipts/LeanReceipts/CryptomaniaChain.lean, 15,771 bytes
after the Run 1272 documentation addition; 13,177 bytes at first landing)

Consumed, kernel-checked, corridor-facing:

1. `chain_owf_not_pEqNP_avg` : (exists f, IsAverageCaseOneWay f) -> not PEqNP
   [the chain's direct form at the cryptographic grade]
2. `chain_pEqNP_no_owf_avg` : PEqNP -> forall f, not IsAverageCaseOneWay f
   [THE CONTRAPOSITIVE - the Run 1264 form: P = NP -> no one-way functions exist]
3. `chain_pEqNP_no_owf_worst` : PEqNP -> forall f, not IsWorstCaseOneWay f
4. `chain_pEqNP_no_owf_lengthWorst` : PEqNP -> forall f, not IsLengthWorstCaseOneWay f
5. `chain_selman_iff` : (exists f, IsWorstCaseOneWay f) <-> not PEqNP [Selman's equivalence,
   Math. Systems Theory 25 (1992), 203-221]
6. `chain_avg_to_worst` : average-case OWF -> worst-case OWF [the pairBit length-padding transfer]
7. `chain_bitByBitInverter` : PEqNP -> for every poly-time f/bound/target there is a poly-time g
   with f (g c) = target c whenever a preimage within the bound exists
   [THE BIT-BY-BIT INVERTER - the F**P = F**NP face DELIVERED from the decision collapse;
   the upstream proof extends the prefix one bit at a time, querying
   d (c, u ++ [false]) / d (c, u ++ [true]) - the standard argument, exactly]
8. `chain_inversionLanguage_inNP` : the bounded prefix-preimage language is InNP
   [the inversion-decision language the inverter queries]
9. `chain_premise_tfae` : PEqNP <-> 3-SAT in P <-> the binary-language classes equal <-> a
   3-SAT-reducible NP language in P [the premise's standard characterizations]

All nine delegate to upstream kernel-checked lemmas; nothing re-proved, redefined, generalized.

## 4. THE STATEMENT-CORRESPONDENCE FACE: VERDICT GREEN, WITH THE NAMED DELTA

- The built statement IS the standard claim. The chain
  P = NP -> inversion tasks in P -> bit-by-bit inverter -> no one-way functions
  is the banked Run 1264 reading's formal face.
- THE NAMED DELTA (a mapping, not a strain): Run 1264 phrases the premise as F**P = F**NP (the
  function/search classes); the consumed premise is `PEqNP` (the decision classes). The search
  face is DELIVERED, not assumed: `exists_polyTime_preimage_solver` derives the poly-time
  preimage solvers from `PEqNP` inside the upstream proof - that derivation IS the inverter. The
  conditional's content is unchanged; the route through the decision collapse is recorded.
- RUN 1271 FRAMING AMENDMENT, CARRIED INTO THE RECORD:
  [1] The formal grade is what this pass certifies: the conditional over a FIXED mathematical
  function family with PROVEN average-case inversion hardness. Untouched by the correction.
  [2] The premise's existence stays the formal grade's open face: a fixed-family formal one-way
  function is exactly what nobody has ever exhibited. The protocol-shape witness banked at
  Run 1271 - natural selection, running for four billion years (the environment the lock, the
  genome the brute-force-forged key, the lineage the receipt, the one-wayness with NO TRAPDOOR
  anywhere) - is a PROTOCOL-GRADE exhibit and is NOT evidence for the formal premise. The two
  grades never merge (Run 1232's fit check).
  [3] The correspondence face carries the amendment: no absorption of the protocol witness as
  evidence for the formal premise.
  [4] World-profile sharpening travels: at the protocol grade the demand face is
  Minicrypt-leaning - the keys exist, THE TRAPDOOR IS WHAT'S ABSENT.

- RUN 1272 ADDITION (the user's directive, applied post-landing, documentation only): the
  NATURAL-SELECTION/DNA OWF EXAMPLE is carried in CryptomaniaChain.lean's module documentation
  (lines 117-160) - the protocol-shape witness's eight-face mapping at the grade line:
  [1] the forward map cheap and available (genotype -> phenotype -> fitness; breeding or
  simulating gives the child from the parents); [2] the inverse expensive (a SEARCH, not a
  lookup, from descendant or fossil); [3] the map many-to-one and lossy (recombination has no
  inverse; the phenotype stochastic - even a perfect inverter returns A PREIMAGE, NOT THE
  ANCESTOR); [4] the distribution exists (the population IS the average-case ensemble); [5] the
  witness inherited (DNA the accumulated record; the lineage the only provenance surviving the
  crossings); [6] the verifier cheap and separate (the environment checks the phenotype WITHOUT
  reconstructing the genotype); [7] the adversary real and split (readaptation SUCCEEDS ON
  FITNESS, FAILS ON PROVENANCE - two inversions, two verdicts); [8] the caveats the same as for
  any crypto primitive (development's poly-time computability UNESTABLISHED; average-case
  hardness UNPROVEN, as for RSA accumulators; the model PHYSICAL, not a Turing machine).
  GRADE LINE: the example banks at the PROTOCOL-SHAPE GRADE and is NEVER evidence for the formal
  premise; the caveats [face 8] ARE the formal grade's open faces; the two grades never merge
  (Run 1232's fit check). MEANING FOR THE BUILT THEOREM: the example shows WHAT the formal
  premise would be claiming if exhibited - a fixed, poly-time, average-case-hard instance of
  what evolution runs concretely. No theorem statements changed; the audit unchanged
  (re-verified: build4 GREEN, 17 audit lines, [propext, Classical.choice, Quot.sound],
  no sorryAx; OLEAN newer than source).

## 5. THE AUDIT (the acceptance test) - OUTCOME

Build: `lake build LeanReceipts.CryptomaniaChain` -> Build completed successfully (9613 jobs).
LEAN mtime 12/12/2026 08:59:54Z; OLEAN mtime 12/12/2026 09:00:19Z (OLEAN NEWER than source:
verified); re-run confirmed up-to-date, EXIT:0. POST-LANDING RUN 1272 REBUILD: source 15,771
bytes, OLEAN 12:47:42Z newer than source 12:45:45Z, build4 GREEN, audit unchanged. Logs:
chaincert_build1.log (the substrate's 9613-module build + the first pass's two bug classes),
chaincert_build2.log (all imports resolved; one proof-form error left), chaincert_build3.log
(GREEN, full audit), chaincert_uptodate.log (idempotence), chaincert_build4.log (the Run 1272
documentation rebuild, audit unchanged).

All SEVENTEEN audited theorems - the nine chain_* theorems and the eight consumed upstream
lemmas they delegate to (exists_polyTime_preimage_solver, inNP_prefixPreimageLang,
IsAverageCaseOneWay.not_pEqNP, IsWorstCaseOneWay.not_pEqNP, IsLengthWorstCaseOneWay.not_pEqNP,
IsAverageCaseOneWay.exists_worstCaseOneWay, selman_exists_worstCaseOneWay_iff_not_pEqNP,
pEqNP_tfae) - print:

    depends on axioms: [propext, Classical.choice, Quot.sound]

NO sorryAx ANYWHERE. The audit line-to-source correspondence verified: .lean line 234 is
`#print axioms chain_owf_not_pEqNP_avg`, and the log line :234 reports it clean.

THE NAMED AUDIT DELTA (the lane's honest difference from the WDConsumption precedent): the
WDConsumption receipts were propext-clean; the consumed chain carries Classical.choice. The
delta is named, not absorbed: choice enters at substrate level (mathlib/PaperLib Real
probability and Fintype machinery), is permit-listed by the substrate's own CI audit
("propext, Classical.choice, Quot.sound only"), and carries no conclusion. Propext-only
consumption of this chain would require a choice-free rewrite of the substrate's probability
layer: priced, not attempted.

## 6. THE BUILD'S EARNED DISCIPLINES (recorded, the lane's next-pass inheritance)

- The Lean module system re-exports only `public import` chains: a consuming classic file must
  import the DEFINING modules directly (PolynomialTime.Defs/Basic/ArrayMachine,
  KarpReduction.Basic, ThreeSAT) and open the root `Computability` namespace where
  InP/InNP/ComputableInPolyTime/unaryUnit/encodeProdList/encodeBool live.
- `autoImplicit false` is mandatory for consumption honesty: with it on, unresolved identifiers
  silently become unknown-type variables and the audit lies. Set in CryptomaniaChain.lean.
- One lakefile.toml require added (FormalPapers, rev v4.36.0, toolchain- and mathlib-identical);
  lake reused the existing mathlib checkout; no corridor .lean outside the new module touched.

## 7. THE ROWS

- LANDING ROW (chaincert, Run 1266): the certifiable core of the Cryptomania conditional chain
  is CORRIDOR-CERTIFIED at the imported grade - the theorem PEqNP -> no one-way functions exists
  in all three standard grades, contrapositive of OWF -> P != NP, with the bit-by-bit inverter
  kernel-checked as the derivation of the search face from the decision face. The chain is now
  KERNEL-CHECKED at the built grade: Cryptomania-as-law's formal conditional banks.
- THE NO-CLAIM LINE (restated): OWF existence (the formal premise) stays OPEN; P vs NP stays
  OPEN; the protocol-grade exhibit (evolution) banks at Run 1271 and never merges with the
  formal grade.

## 8. THE NEXT MOVE (priced, not attempted)

1. THE ONE-WAY DIRECTION (Run 1264's priced face): P != NP does NOT buy OWFs - the
   oracle-separation face. Priced for a future pass; likely requires oracle machinery beyond
   the substrate's current offering (a first read: does PaperLib carry oracles? 
   `OracleFunctionClasses.lean`, `OracleSimulation.lean`, `OracleReduction.lean` exist - the
   foundation for the relativized face may already be in the closure; the read is the next
   SEARCHED).
2. THE FIVE POINTS' READINGS (Run 1265's plan): map to the Tether-in-Lean layers; priced.
3. THE PROTOCOL-GRADE DEMAND FACE (Run 1271): Minicrypt-leaning at the protocol grade - keys
   exist, the trapdoor is what's absent; a reading loop, not a Lean loop. Priced.

THE SEARCHED CLOSURE, NAMED: the corridor's module set; mathlib v4.36.0's Computability tree;
formal-papers' PaperLib Complexity tree (PvsNP, OneWayFunctions, KarpReduction, PolynomialTime,
CookLevin, ThreeSAT verified in-repo; OneWayDiagonalization, PseudorandomFunction,
ComputationalIndistinguishability, OracleFunctionClasses located but NOT read - candidates for
the next pass's SEARCHED). THE UNKNOWN, NAMED: whether a fixed-family formal OWF exists is
exactly the open face; nothing here settles it.
