# ROOM GK-3 — corridor lift build: OneWayToyC -> upstream OneWay (generable scope)

**A corridor premise that holds at toy grade and an upstream conclusion that fails for the named lift is a refutation of that named lift, not of every lift, and never a statement about zero-knowledge at any grade.** The whole room turns on that sentence: instantiating the corridor table over actual upstream `Cslib.Crypto.OneWay` through a named encoding `enc4` and a named lift `liftPi` is possible without new axioms, and the lift is then kernel-refuted — the lift is poly-time computable, yet an explicit upstream-PPT first-preimage inverter inverts it everywhere, because upstream inversion accepts *any* preimage at *every* length against *all* uniform PPT inverters, while the corridor predicate asks only exact-recovery escape from 8 closed forms on one 16-cell window. This document never merges generable with full ZK, toy with upstream, or the named lift with all lifts.

```
## ROOM GK-3 - corridor lift build (OneWayToyC -> upstream OneWay, generable scope)

- DECIDES: BUILD on ONE named next piece from GK-2 (Run 1759) - the corridor lift: does corridor OneWayToyC (GenerableBridgeToy corridor shape) map to actual upstream Cslib.Crypto.OneWay (as built in GK-2 lane, oleans in lean/.lake)? Outcomes named BEFORE search: (a) CORRIDOR-LIFT-PROVED-AT-GENERABLE - Lean-checked lift statement over actual upstream OneWay definitions (axiom profile named, GENERABLE stamp, full ZK excluded); (b) CORRIDOR-LIFT-REFUTED - mismatch proved (counterexample/statement checked); (c) CORRIDOR-LIFT-NOT-BUILT - obstruction receipts (import/toolchain/shape mismatch priced). FENCES: generable != full ZK mandatory grade strain; corridor lift proved/refuted/not-built only, never full bridge; NOT FOUND/NOT SEARCHED never ABSENT; no scalarization assumed; no P/NP claim; route ceiling; kernel arbiter; main session independently recompiles + hash-verifies before PAID. HONEST CEILING before search: one of three stamps at generable grade. A = B -> do not run it (outcomes differ: lift proved unlocks upstream-route continuation, refuted closes corridor-shape route, not-built prices obstruction).
- HOURS: one build pass (medium-high; upstream oleans already built in GK-2 lane, reuse them).
- PRIOR CASE: GK-2 1759 (upstream correspondence proved generable, lift named next), GJ-2 1756 facsimile sub-stamps, CF 1609/1610 premise split, DY 1672, ZkShapeSpec 1528, route ceiling.
- ANALOGUE: fitting the corridor's key blank to the upstream lock [actors / currency / anchor = corridor OneWayToyC / upstream OneWay defs / lift verdict].
- LIMIT: no P!=NP claim, no circuit bound; generable grade only; lean/ build discipline; scratch PvNP-thread only (upstream read in place, no vendoring).
- Closure searched: corridor-lift correspondence alone.
- Atom hoped for: one of three stamps, never the full bridge.
- Artifact: `papers/room_gk3_corridor_lift_build.md` (+ lean/ toy file named in room).
- Status: REGISTERED / OPEN / UNBANKED.
```

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class attempted or banked (ROUTE CEILING); no collapse proof; the grades (corridor TOY shape / upstream `OneWay` premise / upstream generable ZK conclusion) are NEVER merged; every conditional premise stays formally open; the kernel is the arbiter. This file writes ONLY its own artifact and `lean/CorridorLiftToy.lean` (+ its olean); it appends to no record, commits nothing, and touches no other Lean file. Upstream bodies were read in place under `PvNP-Lean/lean/.lake/packages/cslib-frontier/`; nothing was vendored or copied into the repo. (The upstream oleans from the GK-2 lane were reused in place under the git-ignored `lean/.lake/` tree; they were present this pass and no rebuild was run, priced in §5.6.)

**Honest ceiling, declared BEFORE the build** (as required; the three stamps, named in the registration before any search): exactly one of

- **(a) `CORRIDOR-LIFT-PROVED-AT-GENERABLE`** — a kernel-checked lift statement over the actual upstream `OneWay` definitions, axiom profile reported, grade stamped GENERABLE (never full ZK);
- **(b) `CORRIDOR-LIFT-REFUTED`** — a proved mismatch for the named lift (checked counterexample / checked statement that the lift implication fails, with witness data);
- **(c) `CORRIDOR-LIFT-NOT-BUILT`** — finite obstruction receipts (import/toolchain/shape mismatch priced): the lift does not build in this pass for a named obstacle, no `sorry` papers over it;

at generable scope only, the full bridge excluded by construction, the premise split (uniform buys generable only; nonuniform / `GMW.AdvicePRG` buys auxiliary-input) named in every stamp. A build is paid only if a clean axiom-audited receipt (proved lift, proved refutation, or priced obstruction theorems/receipts) actually lands; an unproved claim stamps NOT BUILT. Any `sorry` in the target file would stamp (c) by honesty, regardless of compilation (no `sorry` occurs; 0 `sorryAx` everywhere, §5.4).

**A ≠ B check (run gate).** The precedents are not the target:

- `UpstreamGenerableToy` (GK-2, Run 1759) applied the Aux⇒Generable theorem and the uniform builder over actual upstream definitions, and stamped the corridor lift **NOT PROVED, NOT REFUTED**, naming it as the priced next piece. This room's target differs in closure: a named encoding + named lift checked *against* the upstream `OneWay` predicate itself (proved, refuted, or obstructed), not two upstream theorems joined by a capstone conjunction.
- `GenerableBridgeToy` (GJ-2, Run 1756) reproduced facsimile shapes with declared lists; it instantiated no upstream definition. `ZkShapeSpec` (Run 1528) mated the corridor shape to the corridor predicate by `Iff.rfl`; DY's `ZkBondSeatToy` (Run 1672) exhibited a finite bond seat. None transported a corridor function into `List Bool → List Bool` and checked it against `Cslib.Crypto.OneWay`.

The target is GK-2 §7's named next piece executed: fix `enc16`-style encoding and lift, then prove or refute `OneWayToyC piTableToy → Cslib.Crypto.OneWay (lift piTableToy)`. Neither precedent renamed is the target; A ≠ B confirmed, so the room is run. (Rule 11, verbatim in §3: outcomes differ checkably — (a) lands only with a kernel-checked `OneWay liftPi`, (b) only with a checked `¬OneWay liftPi` for the named lift, (c) only with priced obstruction receipts.)

---

## 1. QUESTION — the residual in effect terms

Can a Lean statement be built that joins

- the **corridor one-way shape** (`OneWayToyC`: for each of 8 closed-form inverters on the 16-cell window `Fin 16`, some `x` escapes exact recovery, `∃ x, candInvToy i (f x) ≠ x`), for the genuine candidate `piTableToy`,

to

- the **ACTUAL upstream one-way predicate** (`Cslib.Crypto.OneWay f` for `f : List Bool → List Bool`: poly-time evaluation, plus negligible inversion success for *every* uniform strict PPT inverter, over uniform `n`-bit inputs for *every* `n`, where *any* preimage wins),

through a **named encoding** `enc4 : Fin 16 → List Bool` and a **named lift** `liftPi : List Bool → List Bool` agreeing with `piTableToy` on the encoded window —

with the **premise split named in every stamp**:

- uniform one-way premise → generable conclusion only (GK-2's builder);
- nonuniform premise / `GMW.AdvicePRG` → auxiliary-input conclusion;
- generable conclusion ↛ auxiliary-input conclusion; generable ≠ full ZK. No ZK conclusion is drawn in this room at all: upstream `OneWay` is the *premise* side of GK-2's generable builder, and this room checks whether the corridor lift supplies that premise.

Failed condition ⇒ (b) if a mismatch over the actual upstream definition is proved for the named lift, (c) if instantiation itself is obstructed (import/toolchain/shape). A pass ⇒ (a) with kernel receipt and GENERABLE stamp, scoped exactly as registered. Posed per object (actor / currency / anchor = corridor `OneWayToyC` / upstream `OneWay` defs / lift verdict), never averaged.

**Instantiation question, answered up front (per the room brief):** upstream `OneWay` *can* be instantiated over corridor types without new axioms or assumptions — `enc4` and `liftPi` below are explicit computable definitions, the poly-time certificates are upstream `fun_prop` proofs over the actual `encBits`, and 0 `sorryAx` occurs. Instantiability is therefore **not** evidence for (c); what fails is the lift's security field, which is evidence for (b), scoped to the named lift. No assumption is papered over: the off-window clause of `liftPi` (identity) is part of its name and is priced in §5/§6.

## 2. TARGET CENSUS (per object, actor / currency / anchor)

| object | actor | currency | anchor | status in this pass |
|---|---|---|---|---|
| corridor predicate `OneWayToyC f` (reproduced) | 8 closed-form inverters | exact-recovery escape `∃ x, candInvToy i (f x) ≠ x` | the finite window `Fin 16` (length 4) | **held for `piTableToy`** (`piTable_shape`, `decide`); `id` refused |
| genuine corridor candidate `piTableToy` | the candidate table `[3,1,4,1,5,9,2,6,5,3,5,8,9,7,9,3]` | the 16-cell window | `decide` over the window | held |
| named encoding `enc4 : Fin 16 → List Bool` | MSB-first 4-bit code (`testBit 3,2,1,0`) | length 4, injective | `decide` (`enc4_injective`) | **named + checked** |
| named lift `liftPi : List Bool → List Bool` | table on 4-bit words, identity off-window | restriction = `piTableToy` (`lift_agrees`, `decide`) | upstream `OneWay liftPi` | **REFUTED** (`lift_not_oneWay`); poly-time held, security failed |
| table inverse `liftInvPi` (witness inverter) | first-preimage lookup (0 off-image), identity off-window | right inverse on image (`hinv_rightInverse`) | upstream PPT (`liftInvPi_ppt`) | **supplied**: explicit PPT inverter, success everywhere |
| non-injectivity witness | `enc4 1 = liftPi`-preimage of `enc4 3`'s image | any-preimage acceptance | `liftPi_not_injective` | **checked** (any-preimage ≠ exact recovery face) |
| upstream `OneWay` (`OneWay.lean:106-111`) | all uniform strict PPT inverters | poly-time + negligible any-preimage success, all `n` | `encBits`, inversion game | **quoted verbatim (§4); APPLIED as refutation target** |
| upstream refutation `not_oneWay_of_inverse` (`OneWay.lean:188-193`) | PPT right-inverse inverter | validity (kernel) | actual upstream defs | **applied in-file** (`lift_not_oneWay`) |
| upstream poly/PPT certificates (`fun_prop`, `ComputableInPolyTime.isPPT`) | deterministic programs | PPT clocks over `encBits` | machine certificates | **applied in-file** (`liftPi_poly`, `liftInvPi_poly`, `liftInvPi_ppt`) |
| other lifts / extensions off-window | unnamed extensions | unknown | — | **NOT PROVED, NOT REFUTED** (named gap, §5.3 case 6) |
| upstream `OneWayOn` variant (`OneWay.lean:222`) | domain-restricted game | valid-length answers | `valid` clause | **NOT decided**; injective bridge unavailable (`liftPi_not_injective`) |
| axiom audit / grade | kernel | axiom profiles | grade stamp | corridor choice-free faces named; choice only via `decide`-instance/`fun_prop`/upstream applies (§5.4); 0 `sorryAx` |
| upstream import | the GK-2 lane oleans | presence check only | precise imports (§5.6) | **REUSED, not rebuilt** (oleans present) |

Partition: the named lift is refuted over actual upstream definitions; other lifts and the `OneWayOn` variant are not decided. No averaging into "the corridor route is closed" — the (b) stamp's scope is the named encoding/lift pair (§6).

## 3. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → GK-2's capstone conjunction composed corridor and upstream theorems inside two closures without transporting the candidate. This pass is the transport GK-2 priced: explicit `enc4`/`liftPi` atoms over `List Bool`, checked against the upstream predicate itself.
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → the corridor frame (8 inverters, exact recovery, length 4) and the upstream frame (all PPT inverters, any preimage, all lengths) differ in closure; contact is the named instantiation executed in §5, and the mismatch it exposes is exactly where the closures differ (§5.3 cases 3–4).
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → the `lake env lean` successes are filters (the file compiles); the witnesses are the kernel proof terms (`hinv_rightInverse`, `liftPi_poly`, applied `not_oneWay_of_inverse`) and their `#print axioms` profiles. A compiling import never hands down the lift verdict by itself — the applied refutation does.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → other lifts and the `OneWayOn` variant below are NOT PROVED / NOT REFUTED in this pass, never ABSENT and never impossibility theorems; only the named lift carries a verdict.
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" → see the one-pool paragraph below.
- **Fig 10 :42** — "A verifier that can reconstruct the claim cannot verify it." Supporting lines **Fig 10 :43** — "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues" and **Fig 10 :44** — "none." (read as :43–44 jointly) → upstream, the inverter in the refutation is a *witness-producing* party by design (it must return a preimage to win the game); our file's checker side is the kernel, which verifies the PPT certificate and the right-inverse identity without producing either. No soundness face of our own is claimed.

**Rule 11 (verbatim, `papers/room_registrations.md` common rule 11):**

> 11. Room gates are Tether criteria, not user whim (Run 1757 correction): a room opens when closure is distinct, DECIDES outcomes differ (A!=B checkable), fifth-failure distinctness stated, shadow stated before search. Keep opening rooms that pass those gates until the queue is exhausted (every route stamped decided/negative/gated-with-reverser). User decision gates only commitments outside corridor discipline (external claims, new habitat census scope beyond opened bodies).

**Rule 10 (verbatim, `papers/room_registrations.md` common rule 10):**

> 10. Dependency forcing ≠ supplying; structural exhibition = supplying at its grade (Run 1734 scoped replacement of the blanket Run 1733 form, beside named ≠ paid and spec ≠ receipt). Dependency-forced consequences exhibit necessity, never possession: no audit or synthesis may upgrade a dependency-FORCED edge (limit⇒descent, import⇒fields, crossing⇒atom) to SUPPLIED. But a genuine exhibition (type-instance whose invariants force the outcome, kernel-checked at stated grade with definitions matched) IS supplied at that grade/model and must not be denied supplied status for being "forced". Every room DECIDES declares each outcome stamp DEP-FORCED / SUPPLIED-AT-GRADE / NOT FOUND accordingly.

**Strain tests.** Fig 6 :21/:23 govern where the missing transport atom could come from (named instantiation vs composition), not whether a given file compiles. Fig 9 :60 governs the filter/witness status of the compile logs vs the kernel receipts, not the soundness of the inversion game as a model of anything. Fig 8 :39 governs the epistemic status of the NOT-PROVED cells (other lifts, `OneWayOn`) only. Fig 2 :40 governs evidential weight only. Fig 10 :42–44 governs the kernel-verifier vs witness-producing-inverter split, not protocol soundness (no protocol is modelled in our file). No line is read against a quantity it does not govern.

### 3.1 Grade strain (mandatory): generable ≠ full, corridor ≠ upstream OneWay, named lift ≠ all lifts

- **Generable ≠ full (auxiliary-input):** upstream states `AuxiliaryInputZeroKnowledge.generableZeroKnowledge` (Aux ⇒ Generable, `ZeroKnowledge.lean:252`) and bundles only the generable property in `ZKProof` (`zero_knowledge : GenerableZeroKnowledge …`, `ZeroKnowledge.lean:361`); the aux property is obtained only under the nonuniform/`AdvicePRG` premise. No theorem in the target file mentions `GenerableZeroKnowledge` or `AuxiliaryInputZeroKnowledge` at all: the room's upstream target is the *premise* predicate `OneWay` of GK-2's uniform builder (`Amplification.lean:331`). A stamp claiming any ZK conclusion from this file is refused.
- **Corridor shape ≠ upstream `OneWay`:** `OneWayToyC` quantifies over 8 closed forms, exact recovery, one window length; upstream `OneWay f` requires poly-time evaluation plus negligible *any-preimage* success against all uniform strict PPT inverters over `List Bool` at all lengths (quoted §4). The file proves the two sides differ *for the named lift* (`lift_implication_refuted`); it does not identify them anywhere.
- **Named lift ≠ all lifts:** `liftPi` = table on 4-bit words + identity off-window. The identity clause is what the exhibited inverter exploits at lengths ≠ 4, and the table clause is what it exploits at length 4 (any-preimage). An extension with a different off-window clause is a different named object; this file decides none of them (§5.3 case 6). Conversely, the window clause is forced by agreement: any lift of `piTableToy` through `enc4` agrees with `liftPi` on 4-bit words, so the length-4 mechanism (first-preimage table, non-injectivity) is shared by every `enc4`-lift — stated as observation, proved only for `liftPi`.

**One pool, not two witnesses.** CF 1609, its Run-1610 amendment, GJ-2 (1756), GK-2 (1759), and this room's upstream readings all draw on one evidence pool: the same cslib-frontier bodies (`ZeroKnowledge.lean`, `ZeroKnowledge/Amplification.lean`, `OneWay.lean`, `GMW/Simulator.lean`, `Nonuniform/ZeroKnowledge.lean`), read in place. Their agreement that "uniform buys generable only; nonuniform/advice buys aux" is one witness (the upstream body), not independent confirmations (Fig 2 :40). The kernel receipts below are a second *kind* of evidence (checked refutation over the actual defs) pointed at the same body, not a second upstream witness; the strain is recorded, not doubled.

## 4. WORLD — banked rows cited (not re-run) + upstream bodies quoted verbatim

Banked rows cited, NOT re-screened as reach (corroboration only; a world conflict would send us back to the census, never flip a figure verdict):

- **CF 1609** (`papers/room_cf_zk_mild_owf.md`): `ZK-BRIDGE-KERNEL-GAP-UNFILLED`; **Amendment 1610**: upstream ZK body searched — full GMW needs nonuniform OWF; uniform `OneWay` buys only generable; `GMW.AdvicePRG` "not known to follow from uniform one-wayness". The premise split this room's stamps carry.
- **GJ-2 1756** (`papers/room_gj2_cf_generable_build.md`, BANKED): `CF-BUILD-NOT-BUILT-AT-GENERABLE` (outcome (c) at facsimile grade, NOT PAID); facsimile sub-stamps; upstream import NOT BUILT with the precise import named. Cited, not re-run.
- **GK-2 1759** (`papers/room_gk2_cf_upstream_build.md`, BANKED): `UPSTREAM-CORRESPONDENCE-PROVED-AT-GENERABLE` PAID — OLEAN `48686E121D11788C`, upstream theorems choice named; corridor lift NOT proved/refuted, named as §7 next piece. This room is that next piece; GK-2's (a) is untouched by this room's (b) (different objects: applied builder theorems vs the lift's premise).
- **ZkShapeSpec 1528** (`BF8703D9EA049B03`): corridor mating `ZkShape f := OneWayToy f`, `zk_iff_oneway` at `Iff.rfl`, audit negative. **DY 1672** (`ZkBondSeatToy`): PAID at TOY grade, general bond NAMED NOT EXHIBITED — the grade discipline this build follows.
- **Route ceiling:** no circuit lower bound attempted or banked anywhere in this room.

Upstream bodies read in place (no vendoring). Verbatim quotes, with the file's own locators; leading doc-comment markers trimmed, wording otherwise exact:

`CslibFrontier/Crypto/Computational/OneWay.lean:24-27` — any-preimage semantics (the load-bearing mismatch face):

> A polynomial-time function on binary words is one-way when, given its value on a uniform `n`-bit input and the unary parameter `n`, every uniform PPT inverter has negligible probability of finding **any** preimage. Recovering the sampled input is not required, and the inverter's answer is not restricted to the sampled input's length.

Same file, `:34-39` — `OneWayOn` relation (the variant NOT decided here):

> `OneWayOn f valid` is one-wayness on a declared domain, as in [BonehShoup2023], Definition 8.6, where the inverter must output a preimage in the message space: an answer `x'` wins only when `valid n x'`. With `valid n w = decide (w.length = n)` it is Definition 8.6 on `M = {0,1}ⁿ`. `OneWay` is the case `valid := fun _ _ => true` (`oneWayOn_true_iff`), so it implies `OneWayOn` on every domain (`OneWay.oneWayOn`); for an injective function the two agree (`OneWayOn.oneWay_of_injective`).

Same file, `:100-111` — the target definition (structure; both fields):

> /-- One plain polynomial-time algorithm evaluates the function. Every uniform strict PPT inverter has negligible success over the uniform input and its own independent random coins.
>
> This is strong one-wayness, [Goldreich1998Fragments], Definition 2.2.1, p. 29: the inverter receives `f x` for a uniform `n`-bit `x` together with `n` in unary, and succeeds when it outputs any preimage of `f x`, of any length. -/
> structure OneWay (f : List Bool → List Bool) : Prop where
>   /-- A deterministic polynomial-time algorithm evaluates the function. -/
>   polyTime : ComputableInPolyTime f encBits encBits
>   /-- Inversion is indistinguishable from certain failure in the common game calculus. -/
>   secure : Game.Indistinguishable (fun adversary n => ProbComp.eval (inversionGame f adversary n))
>     (fun _ _ => PMF.pure false) (IsPPT encBits)

Same file, `:188-193` — the upstream refutation theorem applied in-file (witness inverter form):

> theorem not_oneWay_of_inverse (f : List Bool → List Bool) (inverse : ℕ → List Bool → List Bool)
>     (hPPT : IsPPT encBits (fun n y => pure (inverse n y)))
>     (hinv : ∀ x, f (inverse x.length (f x)) = f x) : ¬ OneWay f :=

Same file, `:181-185` — the bounded-away-from-zero variant (quoted; not applied here, the right-inverse form above suffices):

> theorem not_oneWay_of_le_succProbability {f : List Bool → List Bool} {c : ℝ≥0} (hc : c ≠ 0)
>     (inverter : Inverter) (hPPT : IsPPT encBits inverter)
>     (h : ∀ n, c ≤ Game.succProbability (ProbComp.eval (inversionGame f inverter n))) :
>     ¬ OneWay f

`CslibFrontier/Crypto/Computational/ZeroKnowledge/Amplification.lean:326-337` — the uniform builder whose premise this room checks (premise `OneWay f`, conclusion generable only; quoted, not applied):

> Existence of a `ZKProof` with uniform `GenerableZeroKnowledge` only (#6044; see `GenerableZeroKnowledge` — not Goldreich's auxiliary-input GMW theorem of [Goldreich1998Fragments], Definition 4.3.8 and Theorem 4.4.10, proved under nonuniform one-way functions in `NonuniformOneWay.exists_zkProof_of_mem_NP`) and negligible soundness `(1 / 3) ^ (n + 1)` against unbounded provers for every language `A ∈ NP enc`, from any uniform one-way function.
> theorem OneWay.exists_generableZKProof_of_mem_NP
>     {α : Type} {enc : α ↪ List Bool} {A : Set α}
>     {f : List Bool → List Bool} (hf : OneWay f) (hA : A ∈ NP enc) :
>     ∃ zk : ZKProof enc A (fun n => (1 / 3 : ENNReal) ^ (n + 1)),
>       zk.NegligibleSoundness

`CslibFrontier/Crypto/Computational/ZeroKnowledge.lean:171-185` — the generable definition's skeleton (quoted for the grade fence; no ZK predicate is applied in the target file):

> def GenerableZeroKnowledge {α : Type} (enc : α ↪ List Bool)
>     (prover : ℕ → α → List Bool → Prover Unit)
>     (isWitness : α → List Bool → Bool) : Prop :=
>   ∀ Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool),
>     IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun ⟨n, a, z⟩ => Vstar n a z) →
>     ∃ S : ℕ → α → List Bool → ProbComp (List Bool), …

Same file, `:252-255` — Aux ⇒ Generable (the direction GK-2 applied; quoted for the split):

> theorem AuxiliaryInputZeroKnowledge.generableZeroKnowledge {α : Type} {enc : α ↪ List Bool}
>     {prover : ℕ → α → List Bool → Prover Unit} {isWitness : α → List Bool → Bool}
>     (h : AuxiliaryInputZeroKnowledge enc prover isWitness) :
>     GenerableZeroKnowledge enc prover isWitness

`CslibFrontier/Computability/Probabilistic/Parameter.lean:82-86` — the deterministic-to-PPT lift (§5.2, `liftInvPi_ppt`):

> theorem Turing.MultiTapeTM.ComputableInPolyTime.isPPT {β : Type}
>     {output : β ↪ List Bool} {f : List Bool → β}
>     (h : ComputableInPolyTime f encBits output) :
>     Cslib.Probability.IsPPT output (fun _ input => pure (f input)) :=

The upstream sources named in those docstrings ([BonehShoup2023] Definition 8.6; [Goldreich1998Fragments] Definition 2.2.1; [AroraBarak09] Section 9.2) were not separately opened in this pass — cited only as the bodies cite them, never as read primaries.

## 5. BUILD — `lean/CorridorLiftToy.lean` (one scoped build, named-lift grade)

### 5.1 Imports executed (GK-2 lane oleans reused, not rebuilt)

Exact import lines at the head of `lean/CorridorLiftToy.lean`:

```
import Mathlib.Tactic
import CslibFrontier.Crypto.Computational.ZeroKnowledge
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification
```

Identical to GK-2's executed imports (its `OneWay` names resolve transitively; `Cslib.Crypto.OneWay` and `Cslib.Crypto.not_oneWay_of_inverse` were probe-checked, §5.6). `Mathlib.Tactic` first (GJ-2/GK-2 discipline). The corridor shape is reproduced (not imported) exactly as in GJ-2/GK-2 §5.1: the antecedent `ZkShapeSpec.lean` imports `OwfAcceptSpec`, which a plain `lake env lean` in this project cannot resolve without `LEAN_PATH` extension; reproducing keeps the main session's plain recompile working. Upstream definitions are NOT reproduced — they are imported and applied. The file additionally opens `Turing.MultiTapeTM` for the upstream `encBits`/`ComputableInPolyTime` names (GK-2 needed no such names).

### 5.2 The named encoding, lift, and inverter (witness data)

- **Encoding** `enc4 k = [k.val.testBit 3, k.val.testBit 2, k.val.testBit 1, k.val.testBit 0]` (MSB-first; `enc4 1 = [false,false,false,true]`, `enc4 3 = [false,false,true,true]`). Length 4 by `rfl`; injective by `decide`.
- **Lift** `liftPi`: nested decidable tests — if `w.length = 4`, the 16-pattern table `enc4 (piTableToy (decode w))` with `piTableToy = [3,1,4,1,5,9,2,6,5,3,5,8,9,7,9,3]`; else identity. Agreement on the window is `lift_agrees` (by `decide`).
- **Inverter** `liftInvPi`: if `w.length = 4`, first-preimage lookup (image values: `1↦1, 2↦6, 3↦0, 4↦2, 5↦4, 6↦7, 7↦13, 8↦11, 9↦5`; off-image ↦ `0`); else identity.
- **Concrete witness (any-preimage face):** sampled `x = enc4 3`; challenge `liftPi x = enc4 1`; inverter answers `liftInvPi (enc4 1) = enc4 1`; `liftPi (enc4 1) = enc4 1` — the upstream game is won although the answer `≠ x`. Corridor exact-recovery escape (`candInvToy i (f x) ≠ x` for the 8 forms at window length) is blind to this inverter: different type (`List Bool`), different quantifier (all PPT), different success condition (any preimage, all lengths).
- **Concrete witness (off-window face):** sampled `x = [true]` (length 1); `liftPi x = x`; inverter answers `x`; won. `hinv_rightInverse` is this check at every `x` simultaneously.

### 5.3 Theorems (each kernel-checked; Rule-10 stamp per declaration)

| declaration | statement (short) | Rule-10 stamp |
|---|---|---|
| `piTable_shape` | `CorridorZkShape piTableToy` (toy grade, by `decide`) | **SUPPLIED-AT-TOY-GRADE** (reproduced corridor) |
| `id_not_shape` | `¬ CorridorZkShape id` | **SUPPLIED-AT-TOY-GRADE** |
| `enc4_length` | `(enc4 k).length = 4` (`rfl`) | **SUPPLIED-AT-NAMED-ENCODING-GRADE** |
| `enc4_injective` | `Function.Injective enc4` (by `decide`) | **SUPPLIED-AT-NAMED-ENCODING-GRADE** (choice via the `decide` Fintype instance, §5.4) |
| `lift_agrees` | `∀ k, liftPi (enc4 k) = enc4 (piTableToy k)` (by `decide`) | **SUPPLIED-AT-NAMED-LIFT-GRADE** |
| `liftPi_not_injective` | `¬ Function.Injective liftPi` (witnesses `enc4 1`, `enc4 3`) | **SUPPLIED-AT-NAMED-LIFT-GRADE** |
| `liftPi_poly` | `ComputableInPolyTime liftPi encBits encBits` (upstream `fun_prop`) | **SUPPLIED-AT-UPSTREAM-GRADE** (certificate over actual `encBits`) |
| `liftInvPi_poly` | `ComputableInPolyTime liftInvPi encBits encBits` | **SUPPLIED-AT-UPSTREAM-GRADE** |
| `liftInvPi_ppt` | `IsPPT encBits (fun _ y => pure (liftInvPi y))` (upstream `.isPPT` applied) | **SUPPLIED-AT-UPSTREAM-GRADE** |
| `hinv_rightInverse` | `∀ x, liftPi (liftInvPi (liftPi x)) = liftPi x` | **SUPPLIED-AT-NAMED-LIFT-GRADE** (16-case table + off-window identity cases) |
| `lift_not_oneWay` | `¬ Cslib.Crypto.OneWay liftPi` (upstream `not_oneWay_of_inverse`, OneWay.lean:188-193, applied) | **SUPPLIED-AT-UPSTREAM-GRADE** — the (b) receipt (mathematics cited upstream, not re-derived; definitions matched) |
| `lift_implication_refuted` | `¬ (OneWayToyC piTableToy → OneWay liftPi)` | **SUPPLIED-AT-UPSTREAM-GRADE** (formal outcome-(b) statement) |
| `corridorLiftReceipt` | capstone conjunction of the above | stamped as its conjuncts; no grade merge behind the conjunction |

### 5.4 Per-case dispositions

1. **Named lift restriction to the window: LANDS (agreement).** `lift_agrees` + `enc4_injective`: `liftPi` is a genuine lift of `piTableToy`, not a strawman — every `enc4`-mediated lift agrees with it on 4-bit words.
2. **Poly-time evaluation: LANDS for both maps.** `liftPi_poly`, `liftInvPi_poly` over actual upstream `encBits`. The `¬OneWay` verdict is therefore located in the `secure` field, not in a computability failure of the lift — the refutation is non-vacuous.
3. **Security over upstream `OneWay`: FAILS for `liftPi` (the (b) core).** `liftInvPi` is certified upstream-PPT and is a right inverse on the image at every input (`hinv_rightInverse`); applying upstream `not_oneWay_of_inverse` (`OneWay.lean:188-193`) yields `lift_not_oneWay`. Three checked mismatch mechanisms, kept separate: (i) *any-preimage vs exact recovery* — witness §5.2 (`enc4 3` challenged, `enc4 1` accepted; `liftPi_not_injective`); (ii) *all lengths vs one window* — identity off-window wins at every `n ≠ 4` with probability 1, and the table inverse wins at `n = 4`; asymptotic negligibility never gets started; (iii) *all PPT inverters vs 8 closed forms* — `liftInvPi_ppt` is an upstream machine certificate, an object the corridor quantifier cannot name.
4. **Corridor premise: LANDS at toy grade, unchanged.** `piTable_shape` holds, `id` refused; the lift implication nevertheless fails (`lift_implication_refuted`). The corridor predicate is not impugned at its own grade — it is shown not to transport through the named encoding/lift pair.
5. **Injectivity bridge (`OneWayOn.oneWay_of_injective`, OneWay.lean:288-294): UNAVAILABLE, checked.** Its hypothesis fails for `liftPi` (`liftPi_not_injective`), so no route from a domain-restricted verdict to `OneWay` exists for this lift. (The `OneWayOn` predicate itself is not decided; case 7.)
6. **Other lifts / off-window clauses: NOT PROVED, NOT REFUTED.** No theorem quantifies over extensions. An extension that behaved as a genuine one-way function at large lengths would need an object whose existence is established nowhere here; an extension with any other efficiently invertible off-window clause would fall to the same method as case 3. Both directions are open and are named as such — never ABSENT (Fig 8 :39).
7. **`OneWayOn` variant: NOT DECIDED.** No `OneWayOn` statement is proved or refuted; only the injectivity hypothesis of its upstream bridge to `OneWay` is checked false for `liftPi` (case 5).
8. **Generable / full ZK: EXCLUDED.** No ZK predicate is applied; GK-2's (a) (builder theorems over actual upstream defs) stands at its grade, now with its premise known *not* to be supplied by `liftPi`/`piTableToy`. The premise split is the content: uniform `OneWay` buys generable — and `liftPi` is not uniform-one-way.
9. **Scalarization:** none occurs. No bits/actions price is computed or summed in the file or this paper; predicates are kept separate per object (stated as required).

### 5.5 Compile receipt (kernel arbiter; main session to re-verify before PAID)

Compiled in `PvNP-Lean/lean/` with the project toolchain (Lean 4.36.0):

```
lake env lean -o CorridorLiftToy.olean CorridorLiftToy.lean
EXITCODE 0
OLEAN 337112 bytes
SHA256 82759EC7E2A11BE0B99E1F48E0C1DA2DE6FE40670DF16DD29AE26285C5A2A40B
SHA256-16 82759EC7E2A11BE0
lean/CorridorLiftToy.lean SHA256-16 B902A7CCAA8C41B0 (15171 bytes)
```

A second compile to scratch (`C:/Users/Admin/Documents/PvNP-thread/gk3/CorridorLiftToy_recompile.olean`) returned EXITCODE 0 with an identical SHA256 (hash-deterministic). The only environment warning (`FormalPapers: repository has local changes`) is emitted by `lake env` itself, unrelated to this file; no errors, no linter warnings from the file.

Full axiom audit (`#print axioms` at the file bottom, kernel-run on both compiles, identical):

| declaration | axioms |
|---|---|
| `piTable_shape` | `[propext, Quot.sound]` |
| `id_not_shape` | `[propext]` |
| `enc4_length` | `[propext]` |
| `enc4_injective` | `[propext, Classical.choice, Quot.sound]` |
| `lift_agrees` | `[propext]` |
| `liftPi_not_injective` | `[propext, Classical.choice, Quot.sound]` |
| `liftPi_ne` | `[propext]` |
| `liftInvPi_ne` | `[propext]` |
| `liftPi_poly` | `[propext, Classical.choice, Quot.sound]` |
| `liftInvPi_poly` | `[propext, Classical.choice, Quot.sound]` |
| `liftInvPi_ppt` | `[propext, Classical.choice, Quot.sound]` |
| `hinv_rightInverse` | `[propext]` |
| `lift_not_oneWay` | `[propext, Classical.choice, Quot.sound]` |
| `lift_implication_refuted` | `[propext, Classical.choice, Quot.sound]` |
| `corridorLiftReceipt` | `[propext, Classical.choice, Quot.sound]` |

0 `sorryAx` everywhere. `Classical.choice` enters at three named sites, never hidden: (i) `enc4_injective` by `decide` (the Fintype decidable-forall instance over `Fin 16`); (ii) the two `fun_prop` poly-time certificates (upstream machine-certificate constructions); (iii) the upstream-applied theorems (`ComputableInPolyTime.isPPT`, `not_oneWay_of_inverse`), whose proof terms are upstream's own. The corridor/list computations themselves (`piTable_shape` modulo `Quot.sound` from `decide` on `Fin`, `id_not_shape`, `lift_agrees`, `hinv_rightInverse`, the `*_ne` helpers, `enc4_length`) are choice-free. No `sorry`, no custom `axiom`, no `native_decide` in the file (grep-verified; the single `sorryAx` substring match is the audit-section header comment).

### 5.6 Import/build log (what the outcome-(b) stamp cost, priced per source)

All work in the PvNP-Lean project lane (`PvNP-Lean/lean/`), scratch in `C:/Users/Admin/Documents/PvNP-thread/gk3/`:

- **Olean reuse (no rebuild):** the GK-2 lane oleans were present in the package build tree under `lean/.lake/packages/cslib-frontier/.lake/build/lib/lean/CslibFrontier/Crypto/Computational/` (`OneWay.olean`, `ZeroKnowledge.olean`, `ZeroKnowledge/Amplification.olean` present; Amplification.olean 82336 bytes, verified by directory listing this pass). Per the brief, `lake build …ZeroKnowledge.Amplification` was **not** re-run (targets present). The main session's independent recompile needs the same present oleans; if the cache is absent, rebuild with the two GK-2 project-lane commands (`lake build CslibFrontier.Crypto.Computational.ZeroKnowledge`, then `…ZeroKnowledge.Amplification`; GK-2 priced them at 7712 + 7762 jobs) — priced there, not re-charged here.
- **Probe 1 (scratch, EXITCODE 1, priced):** `#check` on `OneWay`/`not_oneWay_of_inverse`/`not_oneWay_of_le_succProbability`/`not_oneWay_const`/`OneWay.of_inversion_negligible` resolved; unqualified `ComputableInPolyTime`/`IsPPT` failed (namespaces are `Turing.MultiTapeTM.` / `Cslib.Probability.`) — a name correction taken into the target before compiling, exactly as GK-2's probe corrected `Prover`.
- **Probes 2–3 (scratch, EXITCODE 1, priced):** upstream `fun_prop`/`ppt` cannot certify pattern-match definitions (`No theorems found for …match_1`), while inline `if w.length = 4 …` / `if w = […]` forms certify. This was a real (c)-grade obstruction for the pattern-match presentation, discharged by writing `liftPi`/`liftInvPi` in nested-`if` form; it does not touch the taken route's receipts.
- **Probe 4 (scratch pre-assembly, EXITCODE 0):** the full lift/inverter/refutation assembled in scratch with identical statements and profiles, before the target file was written.
- **Target compiles:** two compiles EXITCODE 0, hash-identical (§5.5).

Currency discipline: no Lake jobs were spent this pass (0 rebuilds); compiles are counted as compiles, bytes/hashes as bytes/hashes (source: §5.5), axiom profiles from the kernel. No bits/actions price is summed with them, and no scalarization occurs (§5.4 case 9).

## 6. VERDICT

**Primary stamp: (b) `CORRIDOR-LIFT-REFUTED`** — scoped exactly as registered: the named encoding `enc4` and named lift `liftPi` (table on 4-bit words, identity off-window) do not transport the corridor candidate to upstream `OneWay`, kernel-checked over the ACTUAL upstream definitions in `lean/CorridorLiftToy.lean` (EXITCODE 0, OLEAN `82759EC7E2A11BE0…`, audit in §5.5), at generable scope (the refuted predicate is the uniform premise of GK-2's generable builder; no ZK conclusion is drawn or denied at any grade). Sub-stamps, per object, never averaged:

- `lift_not_oneWay`, `lift_implication_refuted`: **SUPPLIED-AT-UPSTREAM-GRADE** (Rule 10; upstream theorem `OneWay.lean:188-193` applied over matched definitions; mathematics cited upstream, not re-derived);
- `liftPi_poly`, `liftInvPi_poly`, `liftInvPi_ppt`: **SUPPLIED-AT-UPSTREAM-GRADE** (upstream certificates over actual `encBits`);
- `lift_agrees`, `liftPi_not_injective`, `hinv_rightInverse`, `enc4_length`, `enc4_injective`: **SUPPLIED-AT-NAMED-LIFT/ENCODING-GRADE** (choice only via `enc4_injective`'s `decide` instance where named);
- `piTable_shape`, `id_not_shape`: **SUPPLIED-AT-TOY-GRADE** (reproduced corridor, choice-free modulo `Quot.sound` on `decide`);
- `corridorLiftReceipt`: conjunct stamps (choice only via the named sites in §5.5);
- other lifts/extensions and `OneWayOn`: **NOT PROVED, NOT REFUTED** in this pass (named gaps §5.4 cases 6–7) — never ABSENT (Fig 8 :39);
- full ZK bridge: **EXCLUDED** by construction (premise split in every stamp).

Why (b) and not (a) or (c):

- **Not (a):** the scoped (a) would require a kernel-checked `OneWay liftPi`. The file proves its negation over the actual upstream structure (both fields read in place, §4): evaluation holds (`liftPi_poly`) and security fails everywhere (`hinv_rightInverse` + `liftInvPi_ppt` through upstream `not_oneWay_of_inverse`). Any (a) stamp here would have to change the lift — i.e., change the named object — which is a different room (§7), not this receipt.
- **Not (c):** instantiation was not obstructed. The GK-2 oleans were present and reused (no rebuild, §5.6); probe corrections (namespaces, match-vs-`if` presentation) were priced and discharged inside the pass; the target compiles twice hash-identically with 0 `sorryAx`. The one genuine obstruction encountered (pattern-match `fun_prop` failure) is a presentation-level receipt in §5.6, not a load-bearing blocker for the taken route.
- **(b) is honest only with its scope written in:** it refutes the transport for the canonical finite-table lift through `enc4` — including the window clause shared by every `enc4`-lift (§3.1) — and it refutes no other extension. Under any stronger reading ("the corridor route is closed for all lifts", "generable correspondence damaged"), the stamp would overclaim, and this paper refuses those readings explicitly. GK-2's (a) is untouched: its builder theorems quantify over an abstract `f` with `OneWay f`; this room shows `liftPi` is not such an `f`.

## 7. NEXT PIECE (per branch)

- **Branch (b) — taken:** the single next piece is a **classification of off-window clauses**: for lifts agreeing with `liftPi` on 4-bit words (forced, §3.1), determine which off-window behaviours are PPT-invertible by the present method (identity, constant, table — refutable by the same right-inverse route) versus which re-import an unproved one-wayness premise. Expected stamps: each invertible clause is a (b)-grade receipt at its clause's grade; a clause that escapes the method does so by assuming the premise, which must be stamped DEP-FORCED/NOT FOUND, never SUPPLIED. Companion piece, distinct closure: the **`OneWayOn` lift** with `valid n w := decide (w.length = n)` at the single window length — finite, decidable, and a different upstream predicate (OneWay.lean:222); its verdict decides nothing about `OneWay` (the injective bridge is checked false here) and must be stamped at its own grade.
- **Branch (a) — not taken; its would-be next piece is a different named lift** proved `OneWay` at large lengths. That object would be a genuine one-way function, not a finite table extension, and no smaller corridor-side statement in the banked rows supplies it; pricing it here would be naming a premise as a piece of work. It stays OPEN only as an unnamed-object gap (Fig 8 :39), not as a room.
- **Branch (c) — not taken; its priced residue is presentation-level:** upstream `fun_prop` does not certify pattern-match definitions (`match_1`, §5.6 probes 2–3); future lifts in this lane should be written in nested-`if` form or carry supplied `fun_prop` lemmas. Re-running those probes would be repetition (guard #5).

---

## 8. Six-question between-loop audit

1. **Where did we start / how far?** Started from GK-2's NOT-PROVED-NOT-REFUTED lift cell with the encoding/lift unnamed; ended with `enc4`/`liftPi`/`liftInvPi` named, instantiated over actual upstream types without new axioms, and the transport implication kernel-refuted for that pair. Residual narrowed to off-window clause classification and the `OneWayOn` variant, both named.
2. **What traction was found?** One compiling file (EXITCODE 0, deterministic hash `82759EC7E2A11BE0`) carrying the mismatch as upstream-grade theorems: agreement on the window, poly-time both maps, explicit PPT right-inverse inverter, `¬OneWay liftPi`, `¬(OneWayToyC piTableToy → OneWay liftPi)`, 0 `sorryAx` — plus the priced probe log (namespace correction; match-vs-`if` obstruction discharged).
3. **What is still open / what would close it?** Off-window clause classification and the `OneWayOn` variant (§7, §5.4 cases 6–7). Closing condition: a named clause family quantified over, with each clause either refuted by an exhibited PPT right-inverse inverter or stamped as importing the unproved premise. No full-bridge or generable statement is banked or closable by this file.
4. **What did the aggregate surface (unbundled)?** Thirteen census objects (§2), each with its own actor/currency/anchor and stamp; corridor exact-recovery escape, upstream any-preimage security, generated-ZK conclusion, and `OneWayOn` domain security are four different objects, never averaged into "the lift holds/fails" without the named pair attached; the three mismatch mechanisms (any-preimage, all-lengths, all-PPT) are kept as separate per-case dispositions (§5.4 case 3), each with its own witness data, and none is discharged into another.
5. **Status per item?** Must-remain-true: generable ≠ aux (upstream form quoted; this file draws no ZK conclusion); a reproduced shape is not an instantiation (Fig 6 :21); NOT PROVED ≠ ABSENT (Fig 8 :39); dependency forcing ≠ supplying, exhibition at matched grade = supplying (Rule 10) — the (b) receipt is SUPPLIED-AT-UPSTREAM-GRADE for the named lift and nothing wider. Possibly true: some other named extension is upstream-one-way (nothing here excludes it; case 6). Excluded: `OneWay liftPi` (kernel-refuted); any (a)-grade claim for `enc4`/`liftPi` from this pass's evidence; any P/NP or circuit-bound reading (route ceiling); any merge of toy/named-lift/upstream grades.
6. **Which is a room?** The §7 off-window classification (with its `OneWayOn` companion at its own grade) is the one live room. The (b) receipts are banked; re-running them would be repetition. A ≠ B check: the classification room differs from this room in closure (quantification over clause families vs one named pair), so it is run-worthy as a separate pass (Rule 11).

## 9. Five named failures — check

1. **Renamed closure?** No: the verdict is (b) at a scoped grade with the undecided extensions named as the obstacle for any stronger claim, not "the lift needs more work." The file differs from GK-2 in closure (checked transport against the `OneWay` structure vs applied builder theorems; A ≠ B, preamble), and GK-2 §7 named this exact pass as its next piece.
2. **Anchor read too narrowly?** No: three anchors are kept apart and each is load-bearing in its place — the kernel (axiom audit + hash) for the in-file receipts, the upstream bodies quoted with file/line locators for the predicate semantics, and the figures for the grade discipline. No citation is accepted as a kernel receipt; no compile success is accepted as the lift verdict (Fig 9 :60).
3. **Inert vocabulary?** No: "named lift", "any-preimage", "exact recovery", "off-window clause", "SUPPLIED-AT-UPSTREAM-GRADE" and "corridor lift" each decide a stamp. Deleting the any-preimage/exact-recovery distinction would hide mechanism (i) and falsify case 3; deleting "named" would merge `liftPi` with all extensions and overclaim the (b) stamp; deleting "off-window" would hide mechanism (ii). Every term changes a verdict if removed.
4. **Descriptive pricing?** Prices are given with unit, count, and source, and never summed across currencies: 0 Lake rebuild jobs (oleans present, source: §5.6 listing; GK-2's 7712/7762 job counts cited from that paper, not re-charged), 2 target compiles + 4 scratch probes (source: shell receipts §5.6), OLEAN bytes and SHA256 (source: §5.5 hashes), axiom profiles (source: kernel `#print axioms`). No bits/actions price is computed; no scalarization occurs (§5.4 case 9).
5. **Repetition as traction?** No: CF 1609/1610, GJ-2 1756, GK-2 1759, ZkShapeSpec 1528 and DY 1672 are cited as banked rows, not re-derived; the upstream bodies were read in place for this room's quotes and applications (the 1610 reading is corroboration from the same pool, §3 one-pool note, counted once). This pass adds exactly one new object — the named encoding/lift pair checked against upstream `OneWay` — and stamps it at its grade. A ≠ B with GK-2 is the distinctness witness (Rule 11).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM. TWO GRADES NEVER MERGED. GENERABLE ≠ FULL. NOT PROVED IS NEVER ABSENT. THE KERNEL IS THE ARBITER.
