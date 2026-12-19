# ROOM GM-1 — Generable=>Aux at upstream grade (GL-1 row 25)

**Generable is not Aux, and neither is the full ZK bridge — and proving that the first does not imply the second at upstream grade is exactly what this pass either builds or prices.** The whole room turns on that sentence: over the ACTUAL upstream definitions, `GenerableZeroKnowledge` quantifies only over deterministic-polytime-generable families, while `AuxiliaryInputZeroKnowledge` quantifies over arbitrary polynomially-bounded families against a distinguisher with independent advice. This pass proves the implication on generable families, refutes the naive leaky counterexample candidate at the Generable stage itself, and stamps the full implication NOT BUILT with its two break points logged. This document never merges generable, aux, and full ZK.

```
## ROOM GM-1 - Generable=>Aux at upstream grade (GL-1 row 25)

- DECIDES: ONE Lean build over ACTUAL upstream definitions (`Cslib.Crypto.GenerableZeroKnowledge`, ZeroKnowledge.lean:171; `AuxiliaryInputZeroKnowledge`, :229; known direction Aux=>Generable :252 banked, not re-run). Outcomes named BEFORE search: (a) GENERABLE-IMPLIES-AUX-PROVED-UPSTREAM - checked implication statement over actual defs (axiom profile named); (b) GENERABLE-NOT-AUX-REFUTED-UPSTREAM - checked counterexample (named system/family satisfying Generable, failing Aux); (c) GENERABLE-AUX-NOT-BUILT - priced obstruction receipts. Gates: G1 distinct (upstream definitions vs GJ-2 facsimile lists); G2 outcomes differ; G3 distinct (facsimile refutation 1756 banked, not re-run, never upgraded); G4 shadow stated (upgrading facsimile `gen_not_aux` to upstream grade, or merging generable with aux/full in any stamp). FENCES: generable != full ZK mandatory grade strain; premise split named every stamp; 0 sorryAx target (sorry = (c) honesty); no P/NP claim; route ceiling; main session independently recompiles + hash-verifies before PAID. HONEST CEILING before search: one of three stamps at upstream-generable scope.
- HOURS: medium-high (upstream oleans already built in PvNP-Lean lean/.lake from GK-2 lane; reuse).
- PRIOR CASE: GL-1 1763 row 25, GK-2 1759 S5.3 case 3, GJ-2 1756 facsimile grade, CF 1609/1610 premise split.
- ANALOGUE: testing whether the narrower lock fits the wider door [actors / currency / anchor = Generable system / implication validity / actual upstream defs].
- LIMIT: lean/ build discipline; scratch under C:/Users/Admin/Documents/PvNP-thread/ only; upstream read in place, no vendoring; no claim.
- Closure searched: Generable=>Aux over actual upstream definitions alone.
- Atom hoped for: one of three stamps, never the full bridge.
- Artifact: `papers/room_gm1_generable_aux.md` (+ lean/GenerableAuxToy.lean).
- Status: REGISTERED / OPEN / UNBANKED.
```

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class attempted or banked (ROUTE CEILING); the three grades (generable / auxiliary-input / full ZK bridge) are NEVER merged, and the GJ-2 facsimile grade is never merged with any of them; every conditional premise stays formally open; the kernel is the arbiter. This file writes ONLY its own artifact and `lean/GenerableAuxToy.lean` (+ its olean); it appends to no record, commits nothing, and touches no other Lean file. Upstream bodies were read in place under `PvNP-Lean/lean/.lake/packages/cslib-frontier/`; nothing was vendored. Scratch probes live under `C:/Users/Admin/Documents/PvNP-thread/gm1/` only.

**Honest ceiling, declared BEFORE the results** (the three stamps, named in the registration before any search): exactly one of

- **(a) `GENERABLE-IMPLIES-AUX-PROVED-UPSTREAM`** — a Lean-checked implication `GenerableZeroKnowledge enc prover isWitness → AuxiliaryInputZeroKnowledge enc prover isWitness` over the actual upstream definitions (forall `enc`/`prover`/`isWitness` as the defs quantify), axiom profile named;
- **(b) `GENERABLE-NOT-AUX-REFUTED-UPSTREAM`** — a checked counterexample: named `enc`/`prover`/`isWitness` proved `GenerableZeroKnowledge` and proved `¬ AuxiliaryInputZeroKnowledge`, witness data explicit;
- **(c) `GENERABLE-AUX-NOT-BUILT`** — priced obstruction receipts: what construction/proof broke, with logs; a `sorry` in the target file would stamp (c) by honesty regardless of compilation;

at upstream-generable scope only, the full bridge excluded by construction, the premise split (uniform `OneWay` buys generable only in the GK-2 direction — not this room's claim; nonuniform/`GMW.AdvicePRG` buys aux upstream) named in every stamp. **Result of this pass: (c), with the restricted generable-families subcase closed and stamped separately (§5.3 case 2). The full implication is neither proved nor refuted here; NOT BUILT is never ABSENT (Fig 8 :39).**

**A ≠ B check (run gate).** The precedents are not the target:

- `GenerableBridgeToy` (GJ-2, Run 1756) is a finite facsimile over declared lists with exact Bool equality; its `gen_not_aux` refutes the facsimile implication only. This room imports the actual upstream atoms and proves/refutes over `GenerableZeroKnowledge`/`AuxiliaryInputZeroKnowledge` themselves (G1/G3 distinct; the facsimile is cited, never upgraded, G4 shadow).
- `UpstreamGenerableToy` (GK-2, Run 1759) applied Aux⇒Generable and the uniform builder; its §5.3 case 3 explicitly left `Generable ⇒ Aux (upstream): NOT CLAIMED, NOT REFUTED`. This room's target is that named cell, over the actual defs, with the restricted subcase and two degenerate systems decided in-file.
- Upstream `GenerableZeroKnowledge.advantage_negligible` (ZeroKnowledge.lean:267) is a theorem of the upstream file; this room applies it and extends its distinguisher advice from `z` to an independent generable `z'` (the restricted subcase), and logs exactly where the same skeleton fails for arbitrary polynomially-bounded families. Neither precedent renamed is the target; A ≠ B confirmed, so the room is run. (Rule 11, verbatim in §3.)

---

## 1. QUESTION — the residual in effect terms

Over the actual upstream definitions, for arbitrary `enc prover isWitness`:

- **(forward)** does `GenerableZeroKnowledge enc prover isWitness` — for every PPT malicious verifier `Vstar` a PPT witness-free simulator `S` with computational indistinguishability over deterministic-polytime-generable `(a, w, z)` families — imply `AuxiliaryInputZeroKnowledge enc prover isWitness` — the same simulator shape over arbitrary polynomially-bounded `(a, w, z, z')` families against full-input PPT distinguishers with independent advice `z'`?

Failed condition ⇒ (b) only with a checked `Generable ∧ ¬Aux` system over the actual defs, (c) if only priced obstruction receipts land. A pass ⇒ (a) with kernel receipt and GENERABLE stamp, scoped exactly to the two predicates; no protocol is constructed and no full bridge is claimed. Posed per object (actor / currency / anchor = Generable system / implication validity / actual upstream defs), never averaged.

## 2. TARGET CENSUS (per object, actor / currency / anchor)

| object | actor | currency | anchor | status in this pass |
|---|---|---|---|---|
| upstream `GenerableZeroKnowledge` (`ZeroKnowledge.lean:171`) | malicious verifier / witness-free simulator / distinguisher (n, view only) | PPT time + negligible advantage | `ComputationallyIndistinguishable` over generable families | **quoted verbatim (§4); IMPORTED and applied (§5)** |
| upstream `AuxiliaryInputZeroKnowledge` (`ZeroKnowledge.lean:229`) | same actors, distinguisher with independent advice `z'` | PPT time + negligible advantage on full encoded input `((1^n,(a,z')),view)` | arbitrary polynomially-bounded families | **quoted verbatim (§4); the target predicate — full implication NOT BUILT** |
| upstream `AuxiliaryInputZeroKnowledge.generableZeroKnowledge` (`:252`) | the banked direction Aux⇒Generable | validity (kernel) | actual upstream defs | **applied in-file (control, `aux_imp_gen_upstream`)** |
| upstream `GenerableZeroKnowledge.advantage_negligible` (`:267`) | Generable simulator, full-input distinguisher at advice `z` | negligible advantage on generable families | recomputation of `(a,z)` from `1^n` | **applied + extended to independent generable `z'` (`gen_aux_on_generable`, restricted)** |
| full implication Generable⇒Aux (arbitrary poly-bounded families) | — | — | — | **NOT BUILT (primary stamp (c)); proof break logged (§5.3 case 3, probe15)** |
| leaky system `encU`/`proverU`/`isWitnessU` + `VstarU` | one-query verifier outputting `take 1` of the leaked witness | pure-word views `[true]`/`[false]` | constant generable families | **proved `¬Generable` (`leak_not_generable`)** |
| vacuous system `encU`/`proverU`/`falseWitnessU` | any verifier (validity never holds) | — | empty valid-family class | **proved both predicates (`falseWitness_gen_aux`)** |
| diagonal-leak candidate (`w = [diagonal a]`) | PPT simulator vs deterministic diagonal | exp-clock diagonal vs poly clock | upstream `Hierarchy.lean:152` | **NOT BUILT (priced obstruction §5.3 case 7; not imported)** |
| GJ-2 facsimile `gen_not_aux` (1756) | toy protocol `pGood` over declared lists | exact Bool equality | finite lists `genTriples`/`allTriples` | cited at facsimile grade only, **never upgraded** |
| axiom audit / grade | kernel | axiom profiles | grade stamp | all ten audited declarations `[propext, Classical.choice, Quot.sound]`; 0 `sorryAx` (§5.4) |

Partition: the banked direction, the restricted subcase, the leaky-system refutation, and the vacuous system land over actual defs; the full implication does not. No averaging into "generable essentially is aux."

## 3. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → the GJ-2 facsimile was a mint inside the corridor closure (declared lists); it could not manufacture the upstream atoms. This pass is the import Fig 6 prices: the actual `GenerableZeroKnowledge`/`AuxiliaryInputZeroKnowledge` definitions are imported and applied, which is contact, not composition. A reproduced skeleton would stamp NOT BUILT at facsimile grade (GJ-2's outcome), never (b) at upstream grade.
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → the generable quantifier (polytime-generable sequences) and the aux quantifier (arbitrary poly-bounded sequences) differ in closure; whether the narrower lock fits the wider door is decided only by contact with both actual quantifiers, which is what §5 does per case.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → the compiling import and the `fun_prop` successes are filters; the witnesses are the kernel-checked proof terms in the target file and their `#print axioms` profiles. A compiling file never hands down the implication verdict by itself — per-case dispositions (§5.3) do, with the full implication left NOT BUILT.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → the full implication's status after this pass is NOT PROVED and NOT REFUTED (cell named in §7), never ABSENT and never an impossibility theorem; the diagonal route's missing probabilistic diagonal is likewise NOT FOUND in the sources read here, never ABSENT in general.
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" → see the one-pool paragraph below.

**Rule 11 (verbatim, `papers/room_registrations.md` common rule 11):**

> 11. Room gates are Tether criteria, not user whim (Run 1757 correction): a room opens when closure is distinct, DECIDES outcomes differ (A!=B checkable), fifth-failure distinctness stated, shadow stated before search. Keep opening rooms that pass those gates until the queue is exhausted (every route stamped decided/negative/gated-with-reverser). User decision gates only commitments outside corridor discipline (external claims, new habitat census scope beyond opened bodies).

**Rule 10 — scoped (verbatim, `papers/room_registrations.md` common rule 10):**

> 10. Dependency forcing ≠ supplying; structural exhibition = supplying at its grade (Run 1734 scoped replacement of the blanket Run 1733 form, beside named ≠ paid and spec ≠ receipt). Dependency-forced consequences exhibit necessity, never possession: no audit or synthesis may upgrade a dependency-FORCED edge (limit⇒descent, import⇒fields, crossing⇒atom) to SUPPLIED. But a genuine exhibition (type-instance whose invariants force the outcome, kernel-checked at stated grade with definitions matched) IS supplied at that grade/model and must not be denied supplied status for being "forced". Every room DECIDES declares each outcome stamp DEP-FORCED / SUPPLIED-AT-GRADE / NOT FOUND accordingly.

Reading note (searched this pass, evidence kept side by side): the string `GM-1` does NOT occur in `OWF_WORKING_METHOD.md` (searched in place; the room registration and Rules 10/11 verbatim live in `papers/room_registrations.md`, quoted above). The OWF file's Run 1734 row carries the scoped principle in short form — "dependency forcing != supplying; structural exhibition = supplying at its grade when exhibition checks with definitions matched" — which is the same Rule 10 scoped content at record grade. No stamp below rests on the absent string.

**Strain tests.** Fig 6 :21/:23 govern where the missing atoms/quantifiers could come from (import vs mint), not whether a given file compiles. Fig 9 :60 governs the filter/witness status of build logs vs kernel receipts, not the soundness of computational indistinguishability as a model of anything. Fig 8 :39 governs the epistemic status of the NOT-BUILT/NOT-FOUND cells only. Fig 2 :40 governs evidential weight only. No line is read against a quantity it does not govern.

### 3.1 Grade strain (mandatory): generable ≠ aux ≠ full, upstream ≠ facsimile

- **Generable ≠ aux:** upstream itself states (ZeroKnowledge.lean:162–165, quoted in §4) that `GenerableZeroKnowledge` "is not shown to imply" the instance-indexed aux form "since it covers only generable families", and proves only Aux⇒Generable (`:252`). The restricted theorem in §5 (`gen_aux_on_generable`) therefore carries its generable-families hypothesis in its statement, in every stamp; reading it as full Aux would be exactly the silent restriction this room refuses.
- **Premise split (named in every stamp):** uniform `OneWay f` buys a bundled `GenerableZeroKnowledge` only (GK-2's applied direction, `Amplification.lean:331` — NOT re-run or re-claimed here; this file does not import `Amplification`). The nonuniform premise / `GMW.AdvicePRG` buys aux upstream (`Nonuniform/ZeroKnowledge.lean:140`, quoted in GK-2 §4; not applied here). Neither premise is a hypothesis or conclusion of any theorem in the target file.
- **Upstream ≠ GJ-2 facsimile:** GJ-2's `gen_not_aux` is complete at facsimile grade (declared lists, exact equality). It is cited here as a banked row and never upgraded; the upstream-grade refutation in this file (`leak_not_generable`) is a different theorem about a different (explicit, upstream-typed) system, and it refutes Generable for that system — it does not exhibit `Generable ∧ ¬Aux` and is never stamped (b).

**One pool, not two witnesses.** CF 1609/1610, GJ-2 (1756), GK-2 (1759), GL-1 row 25, and this room's upstream readings all draw on one evidence pool: the same cslib-frontier bodies (`ZeroKnowledge.lean`, `ZeroKnowledge/View.lean`, `ZeroKnowledge/Amplification.lean`, `GMW/Simulator.lean`, `Nonuniform/ZeroKnowledge.lean`), read in place. Their agreement that "uniform buys generable only; the converse Generable⇒Aux is not shown upstream" is one witness (the upstream body), not independent confirmations (Fig 2 :40). The kernel receipts below are a second *kind* of evidence (checked applications/refutations over the actual defs) pointed at the same body, not a second upstream witness; the strain is recorded, not doubled.

## 4. WORLD — banked rows cited (not re-run) + upstream bodies quoted verbatim

Banked rows cited, NOT re-screened as reach (corroboration only; a world conflict would send us back to the census, never flip a figure verdict):

- **GL-1 row 25** (`papers/room_gl1_answer_inventory.md` §6 row 25): "Generable ⇒ Aux (upstream): NOT CLAIMED, NOT REFUTED. No theorem in the file has this shape; no upstream-grade counterexample … is exhibited." Stamp there: NOT SEARCHED cell. This room is that cell's search.
- **GK-2 Run 1759, §5.3 case 3** (`papers/room_gk2_cf_upstream_build.md`): "Generable ⇒ Aux (upstream): NOT CLAIMED, NOT REFUTED. No theorem in the file has this shape; no upstream-grade counterexample (a checked system with Generable ∧ ¬Aux over the actual defs) is exhibited. The GJ-2 facsimile counterexample (`pGood`, `gen_not_aux`) is banked at facsimile grade and is not upgraded here."
- **GJ-2 Run 1756** (`papers/room_gj2_cf_generable_build.md`): primary (c) at facsimile grade; facsimile sub-stamps include `gen_not_aux : ∃ P, ToyGenerable P ∧ ¬ ToyAux P` at FACSIMILE-GRADE (declared lists `genTriples`/`allTriples`, exact Bool equality). Cited, not re-run, never upgraded.
- **CF 1609/1610 premise split:** uniform buys generable only; nonuniform/`GMW.AdvicePRG` buys aux (upstream docstrings quoted in GK-2 §4 / GJ-2 §4). One pool with the rows above (§3.1).
- **Route ceiling:** no circuit lower bound attempted or banked anywhere in this room.

Upstream bodies read in place (no vendoring). Verbatim quotes, with the file's own locators; leading doc-comment markers trimmed, wording otherwise exact:

`CslibFrontier/Crypto/Computational/ZeroKnowledge.lean:171-185` — the generable definition:

> def GenerableZeroKnowledge {α : Type} (enc : α ↪ List Bool)
>     (prover : ℕ → α → List Bool → Prover Unit)
>     (isWitness : α → List Bool → Bool) : Prop :=
>   ∀ Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool),
>     IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
>     ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
>       IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
>       ∀ (a : ℕ → α) (w z : ℕ → List Bool),
>         ComputableInPolyTime a encUnary enc →
>         ComputableInPolyTime w encUnary encBits →
>         ComputableInPolyTime z encUnary encBits →
>         (∀ n, isWitness (a n) (w n) = true) →
>         ComputationallyIndistinguishable
>           (fun n => zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
>           (fun n => ProbComp.eval (S n (a n) (z n)))

Same file, `:229-246` — the auxiliary-input definition:

> def AuxiliaryInputZeroKnowledge {α : Type} (enc : α ↪ List Bool)
>     (prover : ℕ → α → List Bool → Prover Unit)
>     (isWitness : α → List Bool → Bool) : Prop :=
>   ∀ Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool),
>     IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
>     ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
>       IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
>       ∀ (a : ℕ → α) (w z z' : ℕ → List Bool),
>         PolynomiallyBounded (fun n => (enc (a n)).length) →
>         PolynomiallyBounded (fun n => (w n).length) →
>         PolynomiallyBounded (fun n => (z n).length) →
>         PolynomiallyBounded (fun n => (z' n).length) →
>         (∀ n, isWitness (a n) (w n) = true) →
>         ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
>           Negligible (fun n => Game.advantage
>             (distinguishingGame (zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
>               (adversary n (a n) (z' n)))
>             (distinguishingGame (ProbComp.eval (S n (a n) (z n))) (adversary n (a n) (z' n))))

Same file, `:248-255` — the banked direction and its docstring (the only implication between the two predicates proved upstream):

> General auxiliary-input zero-knowledge implies poly-time-generable zero-knowledge.
> Every deterministic polynomial-time-generable family has polynomially bounded encoded output length, and every unary-indexed `ComputationallyIndistinguishable` distinguisher lifts to a full-input distinguisher by ignoring the extra `(a, z)` component.
> theorem AuxiliaryInputZeroKnowledge.generableZeroKnowledge {α : Type} {enc : α ↪ List Bool}
>     {prover : ℕ → α → List Bool → Prover Unit} {isWitness : α → List Bool → Bool}
>     (h : AuxiliaryInputZeroKnowledge enc prover isWitness) :
>     GenerableZeroKnowledge enc prover isWitness

Same file, `:267-283` — the upstream bridge used for the restricted subcase (statement head; the full statement was also printed by Lean probe in this pass):

> theorem GenerableZeroKnowledge.advantage_negligible {α : Type} {enc : α ↪ List Bool}
>     {prover : ℕ → α → List Bool → Prover Unit} {isWitness : α → List Bool → Bool}
>     (h : GenerableZeroKnowledge enc prover isWitness)
>     {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
>     (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z)) :
>     ∃ S : ℕ → α → List Bool → ProbComp (List Bool),
>       IsPPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => S n a z) ∧
>       ∀ (a : ℕ → α) (w z : ℕ → List Bool),
>         ComputableInPolyTime a encUnary enc →
>         ComputableInPolyTime w encUnary encBits →
>         ComputableInPolyTime z encUnary encBits →
>         (∀ n, isWitness (a n) (w n) = true) →
>         ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
>           Negligible (fun n => Game.advantage
>             (distinguishingGame (zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
>               (adversary n (a n) (z n)))
>             (distinguishingGame (ProbComp.eval (S n (a n) (z n))) (adversary n (a n) (z n))))

Same file, docstring `:153-154` and `:162-165` — why the converse is not upstream:

> This notion is novel to this library, and incomparable with [Goldreich1998Fragments], Definition 4.3.8, pp. 151–152.
> It follows from `AuxiliaryInputZeroKnowledge` (`AuxiliaryInputZeroKnowledge.generableZeroKnowledge`). Unlike that notion, it is not shown to imply the library's instance-indexed form of Definition 4.3.8, `InstanceAuxiliaryInputZeroKnowledge`, since it covers only generable families.

Same file, `:361` and `:390-391` — the bundled fields (why `ZKProof` carries generable only):

>   zero_knowledge : GenerableZeroKnowledge enc prover isWitness
> def AuxiliaryInputZeroKnowledge (zk : ZKProof enc A soundness) : Prop :=
>   Cslib.Crypto.AuxiliaryInputZeroKnowledge enc zk.prover zk.isWitness

`CslibFrontier/Crypto/Computational/ZeroKnowledge/View.lean:38-40` — the real view:

> noncomputable abbrev zkRealView (P : Prover Unit) (verifier : WordOracleComp Unit (List Bool)) :
>     PMF (List Bool) :=
>   (P.run verifier P.init).map Prod.fst

`CslibFrontier/Computability/Complexity/Classes/Hierarchy.lean:130-133,152` — the deterministic diagonal (read in place for §5.3 case 7; NOT imported by the target file):

> theorem not_forall_halted_diagonal {k : ℕ} {State : Type} [Finite State]
>     (tm : MultiTapeTM k Bool State) {t : List Bool → ℕ} (ht : PolyBounded List.length t)
>     (h : ∀ x, (tm.runFrom (tm.initCfg x) (t x)).Halted ∧
>       (tm.runFrom (tm.initCfg x) (t x)).output = [diagonal x]) : False
> theorem diagonal_notMem_P : {x | diagonal x = true} ∉ P encBits

`Negligible` unfolding (probe-verified in this pass, scratch `probe12.lean`): `Cslib.Crypto.Negligible ε` is `Asymptotics.SuperpolynomialDecay` at `atTop` with weight `n ↦ (n : ℝ≥0)`, i.e. `∀ k, Tendsto (fun a => (a : ℝ≥0) ^ k * ε a) atTop (nhds 0)`; at `k = 0` this gives `Tendsto ε atTop (nhds 0)` by `simpa`. No effective modulus/threshold bound is part of the definition — the uniformity gap priced in §5.3 case 4.

The upstream sources named in those docstrings ([Goldreich1998Fragments] Definition 4.3.8; Goldreich–Micali–Wigderson [GoldreichMicaliWigderson1991], ZeroKnowledge.lean:125–129) were not separately opened in this pass — cited only as the bodies cite them, never as read primaries.

## 5. BUILD — `lean/GenerableAuxToy.lean` (one scoped build, upstream-generable grade)

### 5.1 Imports executed (precise import; Amplification NOT used)

Exact import lines at the head of `lean/GenerableAuxToy.lean`:

```
import Mathlib.Tactic
import CslibFrontier.Crypto.Computational.ZeroKnowledge
```

No `ZeroKnowledge.Amplification` import: the uniform builder is GK-2's applied direction and is not used, re-proved, or re-claimed here (premise split, §3.1). GK-2 lane discipline is followed: imports first, `set_option autoImplicit false / maxHeartbeats 100000000 / maxRecDepth 5000000 / linter.unusedVariables false`, namespace `GenerableAuxToy`, axiom audit at the file bottom. Upstream definitions are NOT reproduced — they are imported and applied; the degenerate systems (`encU`, `proverU`, `VstarU`, `advTrue`) are new explicit definitions over upstream types, named in §5.2.

### 5.2 Theorems (each kernel-checked; Rule-10 stamp per declaration)

| declaration | statement (short) | Rule-10 stamp |
|---|---|---|
| `isOraclePPTOn_VstarU` | `VstarU` (take-1 query verifier) is oracle-PPT over `encU`, via upstream `IsOraclePPTOn.query_take` | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** (lemma over actual PPT defs) |
| `zkRealView_leak` | real view of leaky prover vs `VstarU` is `PMF.pure (List.take 1 w)` | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** |
| `isPPT_advTrue`, `succProb_true`, `succProb_false` | test distinguisher PPT; success probabilities `1`/`0` on `[true]`/`[false]` | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** |
| `aux_imp_gen_upstream` | upstream Aux ⇒ Generable, proof term = upstream `:252` applied | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** (control; mathematics upstream's, cited) |
| `gen_aux_on_generable` | Generable ⇒ Aux-shaped conclusion **restricted to generable** `a,w,z,z'` (independent `z'`), upstream `advantage_negligible` + `preprocess` | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE, restricted families named in statement** |
| `falseWitness_gen_aux` | vacuous system: both predicates hold | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** |
| `leak_not_generable` | leaky system: `¬ GenerableZeroKnowledge encU proverU isWitnessU` | **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** (negative; not an implication counterexample — see case 5) |
| `generableAuxReceipt` | capstone conjunction of the above | stamped as its conjuncts; no grade merge |

### 5.3 Per-case dispositions

1. **Aux ⇒ Generable (upstream, actual defs): LANDS (control).** `aux_imp_gen_upstream` is the application of `ZeroKnowledge.lean:252-255`. Banked direction only; not the room's target, included so the lane is kernel-visible in-file.
2. **Generable ⇒ Aux ON GENERABLE FAMILIES (independent `z'`): LANDS, RESTRICTED.** `gen_aux_on_generable`: from `h.advantage_negligible` (advice `z`) the distinguisher is preprocessed by `fun p => ((p.1.1, p.1.2.1, z' p.1.1), p.2)`, which is polytime exactly because `z'` is assumed `ComputableInPolyTime … encUnary encBits` (probe14, EXITCODE 0). The restriction is in the theorem statement — all four families carry `ComputableInPolyTime` hypotheses, not `PolynomiallyBounded` — and in every stamp. This closes the subcase where the wider door's quantifier is narrowed back to generable families; it does not close full Aux.
3. **Full Generable ⇒ Aux (arbitrary polynomially-bounded families): NOT BUILT.** The same proof skeleton with Aux's hypotheses substituted (scratch probe15, `gen_implies_aux_attempt`) fails at exactly two points, logged verbatim:

   ```
   error: Application type mismatch: The argument ha has type
     Cslib.PolynomiallyBounded fun n => (enc (a n)).length
   but is expected to have type
     ComputableInPolyTime a encUnary enc
   in the application hSzk a w z ha
   error: `fun_prop` was unable to prove `ComputableInPolyTime (fun p => ((p.1.1, p.1.2.1, z' p.1.1), p.2)) (encPair (encInstanceAuxInput enc) encBits) (encPair (encInstanceAuxInput enc) encBits)`
     No theorems found for `z'` in order to prove `ComputableInPolyTime (fun a0 => z' a0) encUnary encBits`
   ```

   `PolynomiallyBounded f := ∃ d, f ≤ᶠ[atTop] fun x => x ^ d` (probe2 print) supplies a length bound, not a machine; there is no lemma in the opened bodies deriving `ComputableInPolyTime` from it, and the implication is false for arbitrary sequences as functions. This is a proof-break receipt, not an impossibility theorem (Fig 8 :39).
4. **Spike-family strengthening of the proof attempt: NOT BUILT (uniformity break, priced analysis — no theorem claimed).** A single bad triple at `n₀` can be spiked into a generable family (hardcoded at `n₀`, dummy elsewhere), and `advantage_negligible` applied to the spike gives negligibility in the parameter `m`; but the negligible bound's threshold depends on the spike family, the distinguisher, and the prover, while the bad point is at `m = n₀` itself. `Negligible`/`SuperpolynomialDecay` carry no uniform modulus over machine descriptions (§4), so no contradiction at `n₀` follows. Closing this route needs an effective uniform-modulus lemma (§7), which is not in the opened bodies.
5. **Naive leaky counterexample candidate: REFUTED AT GENERABLE GRADE (in-file theorem, different from (b)).** For `encU`/`proverU`/`isWitnessU` the real view against `VstarU` is `pure (take 1 w)` (`zkRealView_leak`). The constant families `w ≡ [true]` and `w ≡ [false]` are generable (`ComputableInPolyTime.const`), valid, and share `(a,z)`; negligibility against `advTrue` forces the simulator's `[true]`-success probability `p n` to tend to `1` (first family, `succProb_true`) and to `0` (second, `succProb_false`) — eventually `dist 1 p < 1/2` and `dist 0 p < 1/2`, contradiction by `linarith`. Hence this system is `¬Generable`, so it cannot witness `Generable ∧ ¬Aux`: outcome (b) is not obtained from it. The facsimile analogue (`pBad`/`pGood` hiding at `n = 0`) does not transfer: upstream generability includes constant families at every `n`, where hiding at finitely many `n` buys nothing asymptotically.
6. **Vacuous degenerate system: BOTH HOLD.** `falseWitness_gen_aux`: validity `∀ n, false = true` is contradictory, so both predicates hold with the constant pure simulator. Generable = Aux here; vacuity separates nothing. (The dual vacuity — an empty instance type — was not needed and not built.)
7. **Diagonal-leak candidate (`isWitness a w := (w = [diagonal a])`, prover leaks `w`): NOT BUILT (priced obstruction).** Upstream supplies a DETERMINISTIC diagonal outside P (`Hierarchy.lean:152`, quoted §4; not imported here per the import fence). Generable for this system would require a PPT (probabilistic, oracle-PPT-clocked) simulator computing `diagonal (a n)` on all generable families — planted/padded-description families are generable, and the deterministic theorem does not rule a probabilistic simulator in or out on the restricted family set. Aux failure would require defeating every PPT simulator on some polynomially-bounded family — a probabilistic diagonal against `IsPPTOn`-extracted machines, for which no theorem was FOUND in the sources read this pass (Hierarchy head + statement read; never ABSENT). Formalizing either direction is the named next piece (§7), not a missing tactic.
8. **GJ-2 facsimile `gen_not_aux`: CITED, NEVER UPGRADED.** Complete at facsimile grade (1756); a different grade (declared lists, exact equality, no PPT/`ComputableInPolyTime` atoms). No theorem in this file re-derives it and no stamp here rests on it (G4 shadow held).
9. **Scalarization:** none occurs. No bits/actions price is computed or summed in the file or this paper; predicates are kept separate per object (stated as required).

### 5.4 Compile receipt (kernel arbiter; main session to re-verify before PAID)

Compiled in `PvNP-Lean/lean/` with the project toolchain (Lean 4.36.0 lane, upstream oleans reused from the GK-2 lane; no rebuild of the ZeroKnowledge target was needed — the import resolved against the existing oleans):

```
lake env lean -o GenerableAuxToy.olean GenerableAuxToy.lean
EXITCODE 0
OLEAN 268560 bytes
SHA256 4D2811565CD59A7202ED60BBB92462CA58184EEAC900DA876AB74E6450494924
SHA256-16 4D2811565CD59A72
lean/GenerableAuxToy.lean SHA256-16 DBBF4025A925B8AF (17130 bytes)
```

A second compile to scratch (`C:/Users/Admin/Documents/PvNP-thread/gm1/GenerableAuxToy_recompile.olean`) returned EXITCODE 0 with an identical SHA256 (hash-deterministic). The only environment warning (`FormalPapers: repository has local changes`) is emitted by `lake env` itself, unrelated to this file; no errors, no linter warnings from the file. One earlier compile failed on a parenthesis in the capstone statement (parse error at the capstone `:=`, `sorryAx` in the recovered capstone only); that receipt is superseded by the two clean compiles above and the capstone now audits clean.

Full axiom audit (`#print axioms` at the file bottom, kernel-run on both compiles, identical):

| declaration | axioms |
|---|---|
| `isOraclePPTOn_VstarU` | `[propext, Classical.choice, Quot.sound]` |
| `zkRealView_leak` | `[propext, Classical.choice, Quot.sound]` |
| `isPPT_advTrue` | `[propext, Classical.choice, Quot.sound]` |
| `succProb_true` | `[propext, Classical.choice, Quot.sound]` |
| `succProb_false` | `[propext, Classical.choice, Quot.sound]` |
| `aux_imp_gen_upstream` | `[propext, Classical.choice, Quot.sound]` |
| `gen_aux_on_generable` | `[propext, Classical.choice, Quot.sound]` |
| `falseWitness_gen_aux` | `[propext, Classical.choice, Quot.sound]` |
| `leak_not_generable` | `[propext, Classical.choice, Quot.sound]` |
| `generableAuxReceipt` | `[propext, Classical.choice, Quot.sound]` |

0 `sorryAx` everywhere. `Classical.choice` enters only through the upstream lemmas applied (`query_take`, `advantage_negligible`, `preprocess`, `fun_prop` machine constructions, PMF/`runWith` lemmas) — reported per declaration, not hidden. No `sorry`, no custom `axiom`, no `native_decide` in the file (grep-verified; the single `sorryAx` substring match is the audit-section header comment).

### 5.5 Probe log (what the outcome-(c) stamp cost, priced per source)

All probes in scratch `C:/Users/Admin/Documents/PvNP-thread/gm1/`, compiled with `lake env lean` in the PvNP-Lean lane; logs retained there (`probe15.out.txt` quoted in case 3):

- **Definition probes (probe1–probe4, probe12):** `#print` of both predicates, `ComputableInPolyTime`, `PolynomiallyBounded`, `Game.Indistinguishable`, `IsPPTOn`/`IsOraclePPTOn`, `Negligible`/`SuperpolynomialDecay`; identified the lemma names (`coe_nndist`, `Iio_mem_nhds`, `NNReal.dist_eq`, `NNReal.coe_lt_coe`) and the `k = 0` tendsto extraction form subsequently used, compiled clean, in probe13 and the final file (probe12 standalone retained the `ℝ≥0`-scope parse error in its example line; the extraction itself is probe-verified via probe13/final EXITCODE 0).
- **Building-block probe (probe8):** `query_take` PPT proof for `VstarU`, real-view computation, `advTrue` PPT and success probabilities — EXITCODE 0. (Probe6/7 intermediate errors — noncomputable `Prover.const`, `ProbOracleComp` qualified name, missing `StateT.run` — fixed in place and recorded here so they are not re-paid.)
- **Restricted-subcase probes:** probe9 (explicit `have hadv'` annotation) timed out at `isDefEq` under default heartbeats; probe10 (same route, `maxHeartbeats 100000000`) exceeded a 900 s foreground timeout, was moved to background and killed by PID (no output beyond the lake warning). Probe14 (inline upstream-pattern `hadv.preprocess`, no annotation) — EXITCODE 0. The timeout was a formalization-route cost, not a mathematical break; it is priced here and superseded by probe14/final.
- **Full-implication probe (probe15):** EXITCODE 1 with the two errors quoted in case 3 — the priced proof break.
- **Target compiles:** two compiles EXITCODE 0, hash-identical (§5.4). No upstream rebuild was needed; the GK-2 lane oleans resolved the import directly.

Currency discipline: no bits/actions price is computed; probe/compile counts above are process receipts (source: this pass's shell logs in scratch), never summed with predicate currencies, and no scalarization occurs (§5.3 case 9).

## 6. VERDICT

**Primary stamp: (c) `GENERABLE-AUX-NOT-BUILT`** — scoped exactly as registered: over the ACTUAL upstream definitions in `lean/GenerableAuxToy.lean` (EXITCODE 0, OLEAN `4D2811565CD59A72…`, audit in §5.4), the full implication Generable⇒Aux over arbitrary polynomially-bounded families is neither proved nor refuted in this pass. Sub-stamps, per object, never averaged:

- `aux_imp_gen_upstream`: **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** (Rule 10: proof term exhibited over actual defs with definitions matched; mathematics upstream's `:252`, cited not re-derived);
- `gen_aux_on_generable`: **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE (RESTRICTED — generable families only, independent `z'`)** (proof term exhibited; the generability hypotheses are in the statement, so no silent restriction occurs — the restricted theorem is never stamped as full Aux);
- `leak_not_generable`: **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** (negative theorem over actual defs; the leaky candidate is `¬Generable`, hence not a (b)-witness);
- `falseWitness_gen_aux`: **SUPPLIED-AT-UPSTREAM-GENERABLE-GRADE** (both predicates, vacuous validity);
- full Generable⇒Aux: **NOT BUILT** (no theorem either direction at full quantifier scope in-file; facsimile refutation banked at GJ-2, not upgraded);
- full ZK bridge: **EXCLUDED** by construction (premise split in every stamp; generable != aux != full).

Why (c) and not (a) or (b):

- **Not (a):** the only proof skeleton available in the opened bodies (`advantage_negligible` + distinguisher preprocessing) provably needs `ComputableInPolyTime` for `a, w, z` and for `z'`; probe15 logs both mismatches verbatim (§5.3 case 3). The spike-family strengthening needs a uniform negligible modulus that the definitions do not carry (§5.3 case 4). No (a)-grade theorem over the actual defs at full quantifier scope landed.
- **Not (b):** no checked system with `Generable ∧ ¬Aux` over the actual defs was exhibited. The explicit leaky candidate satisfies `¬Generable` (case 5, in-file theorem) — the opposite failing conjunct. The diagonal candidate (case 7) needs a probabilistic diagonal against PPT simulators on generable families vs polynomially-bounded families; upstream's deterministic `diagonal_notMem_P` does not supply it, and none was FOUND in the sources read here (never ABSENT, Fig 8 :39).
- **(c) is honest only with its scope written in:** (c) asserts this pass built neither the implication nor a counterexample at full upstream quantifier scope. It does not assert the implication is false, independent, or unprovable — those would be (b)-grade or metaframe claims this pass refuses. Under any stronger reading — full Aux from the restricted theorem, (b) from the leaky refutation, or upstream grade from the facsimile — the stamp would overclaim, and this paper refuses those readings explicitly (G4 shadow).

## 7. NEXT PIECE (per branch)

- **Branch (c) — taken (primary):** the single next piece is the **uniform-modulus / spike lemma**: formalize spike families (`a,w,z` constantly dummy except a hardcoded triple at `n₀`, `ComputableInPolyTime.const`-style generators with the triple as finite advice) and distinguisher-with-hardcoded-advice at `n₀`, applied through upstream `advantage_negligible`, and determine whether the resulting negligible threshold admits a bound in terms of the spike description (polynomially-bounded in `n₀`) provable from the upstream definitions of `Negligible`/`IsPPTOn`/`ComputableInPolyTime`. If yes, the spike argument closes (a) with the Generable simulator itself. If the threshold provably cannot be so bounded, that negative lemma is the priced residue redirecting to branch (b). Expected stamps: a proved spike lemma + assembly would be `GENERABLE-IMPLIES-AUX-PROVED-UPSTREAM` (a); a proved non-uniformity obstruction would keep (c) with a formal receipt in place of §5.3 case 4's analysis.
- **Branch (b) — not taken; its would-be next piece is a probabilistic diagonal counterexample:** extract, from `IsPPTOn`, the machine and clock `(c, d)` of an arbitrary simulator candidate and construct (i) a PPT simulator for generable families and (ii) for each PPT simulator a polynomially-bounded defeating family, for one fixed `enc/prover/isWitness` — equivalently a BPP-style hard function on generable sequences, which the deterministic `diagonal_notMem_P` (Hierarchy.lean:152) does not provide. Until such a construction is kernel-checked over the actual defs, (b) stays unclaimed; the facsimile `gen_not_aux` is complete at its own grade and needs no reprise.
- **Branch (a) — not taken; its would-be next piece is the same spike/uniformity lemma above**, after which the assembly is: Aux family + distinguisher ⇒ spike generable family/distinguisher per bad `n₀` ⇒ negligible bound at `n₀` contradicting non-negligibility. No other route to (a) was found in the opened bodies this pass (the direct skeleton's breaks are logged in probe15).

---

## 8. Six-question between-loop audit

1. **Where did we start / how far?** Started from GL-1 row 25 / GK-2 §5.3 case 3's NOT CLAIMED, NOT REFUTED cell at upstream grade; ended with that cell searched: restricted subcase closed, leaky and vacuous degenerate systems decided, full implication stamped NOT BUILT with two logged break points. Residual narrowed to the uniformity/probabilistic-diagonal piece, now the sole named gap on this edge.
2. **What traction was found?** One compiling file (EXITCODE 0, deterministic hash `4D2811565CD59A72`) carrying: Aux⇒Gen control, Generable⇒Aux-on-generable-families (independent `z'`) as a proved restricted theorem, `¬Generable` for the explicit leaky system, both-predicates for the vacuous system — all at `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx` — plus the priced probe15 break log.
3. **What is still open / what would close it?** The full implication (§7). Closing conditions: (a) via a uniform spike-modulus lemma over the actual defs, or (b) via a kernel-checked `Generable ∧ ¬Aux` system (probabilistic diagonal). No full-bridge statement is banked or closable by this file.
4. **What did the aggregate surface (unbundled)?** Ten census objects (§2), each with its own actor/currency/anchor and stamp; generable, aux-on-generable-families, full aux, facsimile generable, and the two degenerate systems are distinct objects, never averaged into "the implication (almost) holds."
5. **Status per item?** Must-remain-true: generable ≠ aux at full quantifier scope (upstream docstring §4; restricted theorem never stamped wider); NOT BUILT ≠ ABSENT (Fig 8 :39); dependency forcing ≠ supplying, exhibition at matched grade = supplying (Rule 10). Possibly true: the full implication (nothing in this pass excludes it — the spike route is blocked on uniformity, not refuted). Excluded: (a) at full scope from this pass's evidence; (b) from the leaky candidate (proved `¬Generable`); any merge of facsimile/restricted/full grades; any P/NP or circuit-bound reading (route ceiling).
6. **Which is a room?** The §7 spike/uniformity (or probabilistic-diagonal) pass is the one live room. The (c) receipts are banked; re-running the leaky/vacuous decisions would be repetition. A ≠ B check: the next room differs from this room in closure (a uniform-modulus lemma or a checked counterexample system vs applied upstream theorems), so it is run-worthy as a separate pass (Rule 11).

## 9. Five named failures — check

1. **Renamed closure?** No: the verdict is NOT BUILT with the obstacle named (non-generable families enter at `advantage_negligible` application and at `z'` preprocessing, probe15 log), not "the implication needs more work." The file differs from GJ-2 in closure (imported upstream atoms vs declared lists; A ≠ B, preamble), and from GK-2 in closure (targeted Generable⇒Aux cell vs applied banked directions).
2. **Anchor read too narrowly?** No: three anchors are kept apart and each is load-bearing — the kernel (axiom audit + hash) for in-file receipts, the upstream bodies quoted with file/line locators for the quantifier shapes, and the figures for grade discipline. No citation is accepted as a kernel receipt; no `fun_prop` success is accepted as the implication verdict (Fig 9 :60).
3. **Inert vocabulary?** No: "generable", "aux", "restricted", "spike", "uniform modulus", "NOT BUILT" each decide a stamp. Deleting the generable/aux distinction would collapse the fence in §3.1 and falsely upgrade `gen_aux_on_generable`; deleting "restricted" would overclaim full Aux; deleting "leaky/vacuous" would hide which degenerate systems were actually decided. Every term changes a verdict if removed.
4. **Descriptive pricing?** Prices are given with unit, count, and source, and never summed across currencies: probe exit codes and the probe10 900 s timeout/KILL (source: scratch shell logs §5.5), OLEAN bytes and SHA256 (source: §5.4 hashes), axiom profiles (source: kernel `#print axioms`). No bits/actions price is computed; no scalarization occurs (§5.3 case 9).
5. **Repetition as traction?** No: GL-1 row 25, GK-2 §5.3 case 3, GJ-2 facsimile, and CF premise split are cited as banked rows, not re-derived; the upstream bodies were read in place for this room's quotes and applications (one pool, §3.1, counted once). This pass adds exactly the new objects stamped in §5.2 and stamps the full implication NOT BUILT. A ≠ B with GJ-2/GK-2 is the distinctness witness (Rule 11).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM. GENERABLE ≠ AUX ≠ FULL ZK. FACSIMILE ≠ UPSTREAM. NOT BUILT IS NEVER ABSENT. THE KERNEL IS THE ARBITER.
