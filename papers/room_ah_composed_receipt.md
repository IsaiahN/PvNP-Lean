# ROOM AH — kernel receipt: the composed toy instrument (LANDED)

Status: LANDED. The ROOM AG mint-leg blueprint builds at toy scale in Lean and
passes a clean-grade axiom audit. The kernel is the arbiter.

## Artifact

- `lean/ComposedInstrumentToy.lean` (source)
- `lean/ComposedInstrumentToy.olean` (built with `lake env lean -o ComposedInstrumentToy.olean ComposedInstrumentToy.lean`, EXIT 0)
- **OLEAN SHA256:** `88186962402F64217AE23DFED0DA4ED0401E967C465F7F536CF4B61677CACA8A`
  (first 16 hex, SPECS convention: `88186962402F6421`)

## What is composed (lineage carried forward, never averaged — Fig 13 :36-39)

| seat | banked source | carried term |
|---|---|---|
| universal property over a finite class | UniversalToy (Run 1503, OLEAN `C699F956E70B25DD`) | `bankedUniversalCarried : ∀ O : Q3 → Bool, Fall O`; its 8 oracles index the 8-element class via `oracleVec` |
| non-producing verifier | UniversalToy verifier seat | `verifierCheckUniversal` (only applies a supplied object, `@[reducible]`); `verifierCheckViolation` checks by `decide`, never authoring the universal object |
| concrete violating witness | ExtrapolationToy (Run 1541, OLEAN `571F90F934D1C85F`) | `violatingObject = witnessS` (x = 6-only subsample); `qViolated` matches `ExtrapolationToy.partial_slack_real` (error 4 > 2) |

## The four deliverables, kernel-checked

- **Property Q** over objects (subsample masks): `Q S := trueErr toyTarget (uniLearner toyTarget S) ≤ 2` — "the universal learner achieves the class optimum." Stated without naming the finite class.
- **Universal proof:** `qUniversal : ∀ i : Fin 8, Q (honestMask i)` — one `decide` on the forall statement over the 8 class members, whose masks reveal points 0 and 6 and so force an optimal machine.
- **Fixed violating object:** `violatingObject = witnessS`, with `qViolated : ¬ Q violatingObject` (error 4 > 2); `witnessOutsideClass : ∀ i, violatingObject ≠ honestMask i` — the violator is outside the universally-certified class, so no contradiction (the natural-proofs / SHAPE(Q,f) shape at toy scale).
- **Non-producing verifier:** checks a supplied universal object by application and checks the violation by concrete `decide`; it has no construction operation for the universal object.

Capstone: `composedInstrument` packages the universal, the violation, the
witness's non-membership, and the banked universal object into one theorem.
`toyGradeReceipt` is the minimal (ii)+(iii) pair.

## Axiom audit (at the file's bottom, `#print axioms`)

- `bankedUniversalCarried`, `qViolated`, `composedInstrument`, `toyGradeReceipt`: `[propext, Quot.sound]`
- all remaining declarations: `[propext]` or axiom-free (`violatingObject`: none)
- **0 `sorryAx`, 0 `Classical.choice`.** Target `[propext, Quot.sound]` met.

## Grade and limit

TOY / finite-model receipt only. This certifies the SHAPE of the mint-leg:
slot (ii)'s universal proof over a finite class, slot (iii)'s violating f, and
slot (viii)'s non-producing verifier, composed in one kernel-checked term.
The general-grade slot (ii) universal proof remains the premise **R3 (OWED)**;
the lift is NOT banked. NO P = NP / P != NP claim. NO circuit lower bound.
P vs NP: OPEN. The kernel is the arbiter.
