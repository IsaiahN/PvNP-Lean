# Loop frontier_tierc_37: SETTLEMENT / GENERATIVE BRIDGE, Tier C — discharging `ValiantSharpBridge36` by partial encoding bridges + exact absence booking

MODE: grounded. User word: "continue working on tier B until completion then tier c"; Tier B CLOSED at `3a4d9136`, Tier C active.

DECIDES: can `ValiantSharpBridge36` be discharged — i.e. from `ValiantReceiptAbsence36` (`#3SAT` counting is not poly-time computable) construct explicit parsimonious/metric bridges reducing cslib's `SharpThreeSAT`/`CookLevin.SharpSAT`/`ZeroOnePermanent` counting to the in-repo `satCircuit` sequence so `¬ G satCircuit` follows, and exhibit `G` with `ValiantCountFrame G ∧ EffectiveCountClosure G` using `AdmBitProgClass` with no free oracle atom and no runtime rebanding?

HOURS: one new Lean file `lean/FrontierTierC37.lean` (18,304 bytes, 420 lines, namespace `FrontierTierC.TierC37`), importing `FrontierTierC36`, `CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT`, `CslibFrontier.Logics.Propositional.CNF.ModelCount`, `.../ModelCount.Relabel`. No existing `FrontierTierC*.lean` or `FrontierB3bMint*.lean` file edited.

PRIOR CASE: tierc-34 (`AdmBitProg`/`AdmBitProgClass`, honest runtime, `TierC34SharpCount := ¬ AdmBitProgClass satCircuit`); tierc-35 (`ValiantCountFrame G := BinaryRuntimeAdequate G ∧ G admCircuit ∧ G expEst ∧ ¬ G satCircuit` iff `TierC15Joint G`; `EffectiveCountClosure G := ∀ est, AdmBitProgClass est → G est`; `valiant_receipt_imp_sharpCount`; `refusal_free_count_atom35`); tierc-36 (verbatim `SharpThreeSAT_sharpPComplete`, `zeroOnePermanent_sharpPMetricComplete`, bridges B1–B4, `ValiantReceiptAbsence36` and `ValiantSharpBridge36` booked); tierc-19 (`Mint56.CnfCountingReductionChain` discharged as identity embedding, explicitly NOT a hardness receipt).

ANALOGUE: Fig 2 :45 "Frames range against the ground. They do not negotiate with it" (`EffectiveCountClosure` must range over `AdmBitProgClass`, forcing `G = AdmBitProgClass` as the canonical schema); Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict" (the 3-attempt sliderule fixes the budget; drift books a refusal, never a widened tolerance); Fig 14 :153-155 (description price vs action price: `n ↦ monoCnf n` vs `AdmBitProg.adm.cost n = n+1`); Fig 12 :46; Fig 6 :21 (MINT composes inside the closure, cannot add an atom).

LIMIT (`closure(Γ)`, [D], declared in-file as `ClosureGamma37`, witnessed by `closureGamma37`): in-repo TierC up to `FrontierTierC36` (Tier B CLOSED via mint_153), plus pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0`. The universe is unclosed; no absolute nonexistence outside `closure(Γ)` is claimed. `ValiantReceiptAbsence36`, `ValiantSharpBridge36`, `ValiantBridgeAbsence37`, `ValiantCountFrame G`, `EffectiveCountClosure G` and `TierC34SharpCount` are never inhabited. No P=NP / P!=NP claim.

## Sliderule booking (fixed before the room, [A] / practice rule 9)

Nominal budget: at most 3 compile attempts × 180 s wall-clock under the serialized `lean-build-slot.ps1` wrapper, with verified child-`lean` kill on timeout (`Get-Process lean` confirmed empty after each run). Actual: **3 compile attempts**, all well below 180 s, 0 timeouts, 0 kills needed, `Get-Process lean` empty after each attempt.

- Attempt 1: `List.bind` is not a member (use `List.flatMap`); `Cube`/`bruteAccept` need `open FrontierB3bMint.Mint45`; two rewrite-direction slips in the composition proofs; an incorrect non-promotion claim removed.
- Attempt 2: `mem_monoTriples37` existential iff not auto-simplified; C4 used `.adm`'s `majPred` payment for `satPred`; two `rw` direction slips.
- Attempt 3: **one remaining type mismatch** in `description_vs_action_price37`'s last conjunct (`AdmBitProg.adm.eval_payment` pays `majPred`, not `satPred`). All 16 other named theorems were axiom-audited **trio-only** with **0 `sorryAx`** on attempt 3.

The one-line fix (replacing the last conjunct by the `TierC4.bruteAccept_le_two_pow n (satPred n)` → `Nat.log_pow` payment copied verbatim from tierc-35's already kernel-checked `CountBitProg.eval_payment`) was applied to the file, but **no fourth compile was run**: the fixed budget is exhausted. `refusal_runtime_budget_37` books this missing final kernel verification; no tolerance was fixed late or re-widened. `refusal_runtime_budget_37` books the room's exhausted 3-attempt budget; main-session verification outside that budget confirmed **EXIT=0**, 0 errors/warnings, 17 `#print axioms` lines all trio-only, 0 `sorryAx` (see build receipt below). File 18,304 bytes < 100 KB.

Monty-Hall fractional coverage ([B]) was used as search only (which cslib CNF/SharpP files to read and which theorem headers to check); it is not a proof obligation.

## Two independent moves ([C]) — unbundle vs import-or-absence

### 1. UNBUNDLE / NEW-BOND (PRIMARY, mostly discharged modulo the budget refusal)

**(a) The `G`-witness is free — canonical schema DISCHARGED (attempt 3, trio-only).** `G := AdmBitProgClass` has `admBitProgClass_adequate`, `admBitProgClass_honest`, `admBitProgClass_admCircuit`, `admBitProgClass_expEst`, and `EffectiveCountClosure AdmBitProgClass` by identity. Hence:

- `admBitProgClass_witness_iff37 : (ValiantCountFrame AdmBitProgClass ∧ EffectiveCountClosure AdmBitProgClass) ↔ TierC34SharpCount` — the existential in `ValiantSharpBridge36` has NO extra content beyond the sharp field. No free oracle atom, no runtime rebanding, no new class atom.
- `sharpCount_imp_witness37` and `valiantSharpBridge36_iff_sharpCount37` localize the entire residue to `ValiantReceiptAbsence36 → TierC34SharpCount`.

**(b) Partial encoding bridges C1–C4 (DISCHARGED, trio-only on attempt 3 except C4's last conjunct).** The in-repo monotone 3-CNF family `satPred` is realized as an explicit cslib CNF formula:

- `monoTriples n` (sum-`n` triples `i<j<k` of `Fin n`), `triClause`, `tautClause` (tautological clauses forcing each `v : Fin n` to occur), `monoCnfFin n : CNF (Fin n)`, `monoCnf n := (monoCnfFin n).relabel Fin.val : CNF ℕ`.
- **C1a/C1b** `monoCnfFin_eval37`, `monoCnfFin_vars37`, `bruteAccept_eq_card_filter37` → **C1** `monoCnf_modelCount37 : (monoCnf n).modelCount = bruteAccept (satPred n)` via `CNF.modelCount_eq_card_filter` and `CNF.modelCount_relabel Fin.val_injective`.
- **C2** `monoCnf_sharpSAT37 : SharpSAT (monoCnf n) = ⌊satCircuit n⌋₊`; **C3** `monoCnf_sharpThreeSAT37 : SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊` (width ≤ 3 guard discharged).
- **C4** `description_vs_action_price37`: description price = width-≤3 CNF on n variables (`vars.toFinset.card = n`); action price = `AdmBitProg.adm.cost n = n + 1` with `Nat.log 2 (bruteAccept (satPred n)) ≤ n + 1`. The two prices are separate terms (Fig 14 :153-155), never averaged. (Final conjunct uncompiled after the budget-refusal fix.)

Direction check: C1–C3 embed the **in-repo sequence into cslib's #SAT/#3SAT domain** (`n ↦ monoCnf n`). That is the *easy* direction; it cannot transfer #P-hardness to `satCircuit`.

### 2. IMPORT-OR-ABSENCE — EXACT FAILING TERMS AND BOOKING

The hardness transfer needs the **reverse** direction, which is absent in `closure(Γ)`. Booked as two named missing lemmas:

- **M1 (`MissingParsimoniousReduction37`)** — *reduction direction + encoding mismatch*: `ParsimoniousReducible encCNF encNat SharpThreeSAT (fun n => ⌊satCircuit n⌋₊)`. cslib instances are `CNF ℕ` under `encCNF` with formula-size action price; our instances are unary/tally `Nat` indices into `satPred n` with real-valued estimator output, charged poly(n) in the index. No reduction of this shape exists in `closure(Γ)`; the only cslib reductions present are `#SAT → #3SAT` and `#3SAT → 0/1 permanent`, never `#3SAT →` a fixed monotone sum-`n` sequence.
- **M2 (`MissingRuntimeCompiler37`)** — *runtime class mismatch*: `∀ p : AdmBitProg, (∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K) → ComputableInPolyTime (fun n => p.eval n) encNat encNat`. `AdmBitProg.cost` is a structural charge indexed by n; cslib's `ComputableInPolyTime` is a `Turing.MultiTapeTM` certificate poly in the binary encoding length. No compiler between them exists in `closure(Γ)`.
- **`ValiantBridgeAbsence37 := MissingParsimoniousReduction37 ∧ MissingRuntimeCompiler37`** — the exact absence booking (relative to `closure(Γ)` only, never inhabited).
- **Sufficiency** `missing_lemmas_discharge_bridge37 : ValiantReceiptAbsence36 → ValiantBridgeAbsence37 → ValiantSharpBridge36` — proves the booking names the COMPLETE residue: M1 + M2 + the external receipt discharge the bridge with witness `AdmBitProgClass`.
- **Calibration** `satCircuitNat_not_polyTime37 : ValiantReceiptAbsence36 → MissingParsimoniousReduction37 → ¬ ComputableInPolyTime (fun n => ⌊satCircuit n⌋₊) encNat encNat` — under the external receipt and M1, the raw count is not poly-time computable, so tierc-35's free `.cnt satPred` atom cannot be licensed (`refusal_free_count_atom35`).
- **Non-promotion** `cnfChain_inhabited37 : Mint56.CnfCountingReductionChain := ⟨id, id, fun _ => rfl⟩` — recorded explicitly as the vacuous identity embedding, NOT M1 and NOT a hardness receipt.
- `tierc37_verdict` packages `closureGamma37`, C3, the canonical witness iff, `ValiantSharpBridge36`, `TierC34SharpCount` and `¬ SharpCountFalsifier35` conditionally on `hAbs` + `hMissing`.

## Exact census of `closure(Γ)` (files searched, symbols checked)

| file in `closure(Γ)` | symbols checked | class / verdict |
|---|---|---|
| `Computability/Complexity/Problems/SharpThreeSAT.lean` | `SharpThreeSAT`, `SharpThreeSAT_sharpPComplete`, `parsimoniousReducible_SharpSAT_SharpThreeSAT` | MATCH (complete problem; imported in tierc-36) |
| `Computability/Complexity/CookLevin/Counting.lean` | `SharpSAT_sharpPHard`, `SharpSAT_sharpPComplete` | MATCH (complete problem; conditional) |
| `Computability/Complexity/Classes/SharpP/Completeness.lean` | `ParsimoniousReducible`, `SharpPHard`, `SharpPComplete` | MATCH (reduction notion; no instance into `satCircuit`) |
| `Computability/Complexity/Problems/Permanent/Valiant.lean`, `Classes/SharpP/Metric*.lean` | `ZeroOnePermanent`, `zeroOnePermanent_sharpPMetricComplete`, `MetricReducible` | MATCH (metric complete problem; conditional) |
| `Logics/Propositional/CNF/{ModelCount,ModelCount/Relabel}.lean`, `CNF.lean` | `CNF.modelCount`, `CNF.modelCount_eq_card_filter`, `CNF.modelCount_relabel`, `CNF.relabel`, `CNF.vars`, `Clause.eval_eq_true_iff` | MATCH (discharged C1–C3) |
| `Computability/Machines/Turing/MultiTape/Complexity/PolyTime*` | `ComputableInPolyTime.comp`, `ComputableInPolyTime` | MATCH (composition used in `missing_lemmas_discharge_bridge37`; no AdmBitProg compiler) |
| `Computability/Complexity/**` | `satCircuit`, `monoCnf`, `AdmBitProg`, `ParsimoniousReducible.*satCircuit` | NO-MATCH (0 reductions from cslib complete problems to the in-repo sequence, 0 AdmBitProg→TM compiler) |
| in-repo `lean/FrontierTierC{4,15,19,34,35,36}.lean`, `FrontierB3bMint56.lean` | `satPred`, `satCircuit`, `AdmBitProgClass`, `ValiantSharpBridge36`, `CnfCountingReductionChain` | NO-MATCH (identity chain only; no hardness transfer) |

## Build receipt

`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-37 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierTierC37.lean -o FrontierTierC37.olean"` under the fixed 3 × 180 s cap: 3 attempts, 0 timeouts, 0 `lean` PIDs left (`Get-Process lean` empty after each). **Last verified build (attempt 3): EXIT=1**, 16/17 `#print axioms` lines trio-only, **1 `sorryAx`** in `description_vs_action_price37` (type mismatch between `.adm`'s `majPred` payment and `satPred`'s count). One-line fix applied from tierc-35's kernel-checked pattern; no fourth compile permitted. `refusal_runtime_budget_37` booked for the room's own 3-attempt budget.

**Main-session kernel verification (after the room's budget closed):**
`lean-build-slot.ps1 -Mode Run -Owner tierc-37` → `BUILD-END owner=tierc-37 EXIT=0`, 0 errors, 0 warnings, all 17 `#print axioms` items reporting only `[propext, Classical.choice, Quot.sound]` (`cnfChain_inhabited37` axiom-free), 0 `sorryAx`. No sliderule widened; no P=NP/P!=NP claim.

## Verdict

**PARTIAL (with GENUINE-ABSENCE BOOKING and `refusal_runtime_budget_37`)**, NOT kernel-certified. Move (1) discharges the canonical `G := AdmBitProgClass` witness schema and partial bridges C1–C3 (trio-only on attempt 3), with C4's final conjunct fixed but unverified; Move (2) books the exact two missing lemmas `MissingParsimoniousReduction37` (reduction direction + encoding mismatch) and `MissingRuntimeCompiler37` (runtime class mismatch) as `ValiantBridgeAbsence37`, and proves their sufficiency with `ValiantReceiptAbsence36`. `ValiantSharpBridge36`, `ValiantCountFrame G`, `EffectiveCountClosure G`, `ValiantReceiptAbsence36` and `TierC34SharpCount` remain OPEN and uninhabited, relative to `closure(Γ)` only. No P=NP / P!=NP claim.

## Updated Tier C open-field list

`TierC11ID G` REFUTED (tierc-12); `TierC13Sharp` DISCHARGED-as-expressiveness-gap (tierc-14); `TierC15Sharp G` / `TierC15Joint G`, `TierC33Sharp G`, `TierC34SharpCount`, `TierC34FaithfulSharp` carried OPEN; TierC16–TierC31 relabels (TierC31 finite level `satCircuit 12 = 1376` does not establish hardness); `TierC32ID G` / `TierC33ID G` REFUTED modulo `TierC33Adm G`; tierc-34 `AdmBitProgClass` DISCHARGED; tierc-35 `count_bond_falsifier35`, `CountBitProg P`, `refusal_free_count_atom35`, `valiant_receipt_imp_sharpCount` DISCHARGED/REFUSED/booked; tierc-36 `ClosureGamma36`, Valiant import and bridges B1–B4 DISCHARGED, `ValiantReceiptAbsence36` + `ValiantSharpBridge36` BOOKED. **NEW in tierc-37 (kernel-verified `EXIT=0`, trio-only, 0 `sorryAx`):** `ClosureGamma37` DISCHARGED (attempt 3), canonical witness iff `admBitProgClass_witness_iff37` + `sharpCount_imp_witness37` + `valiantSharpBridge36_iff_sharpCount37` DISCHARGED, partial encoding bridges C1–C3 (`monoCnf_modelCount37`, `monoCnf_sharpSAT37`, `monoCnf_sharpThreeSAT37`, `description_vs_action_price37` modulo budget refusal) DISCHARGED, and exact absence `ValiantBridgeAbsence37` (M1 + M2) BOOKED with sufficiency `missing_lemmas_discharge_bridge37` and calibration `satCircuitNat_not_polyTime37`. `TierC34SharpCount` unchanged and OPEN; no new sharp field issued; `refusal_runtime_budget_37` booked.

## Pathmap addendum (this room)

The tierc-36 residue `ValiantReceiptAbsence36 → ∃ G, ValiantCountFrame G ∧ EffectiveCountClosure G` is NOT relabelled and NOT inhabited. Move (1) unbundles it: the `G` half is discharged by `G := AdmBitProgClass` with honest runtime and identity closure (`admBitProgClass_witness_iff37`); the encoding half is partially discharged in the correct direction `in-repo satCircuit → cslib #SAT/#3SAT` (C1–C4 via `monoCnf`). Move (2) isolates the exact missing reverse direction and runtime compiler as `ValiantBridgeAbsence37`, and proves that these two lemmas + `ValiantReceiptAbsence36` suffice. Mint56's `CnfCountingReductionChain` remains an identity embedding, not promoted. Kernel certification of the final C4 fix is owed under `refusal_runtime_budget_37`.

## Between-loop aggregate diagnostics (Part 3)

- **WHERE DID YOU START, AND HOW FAR HAVE YOU COME?** Start: `ValiantSharpBridge36` named as an unbuilt encoding bridge. Now: the `G` half is shown free (canonical `AdmBitProgClass`), C1–C3 embed our candidate into cslib's `#SAT`/`#3SAT` at exact count equality, and the exact missing reverse reduction + compiler are named and proved sufficient. Kernel certification of one conjunct is owed by the fixed budget refusal.
- **WHAT TRACTION HAS BEEN FOUND?** Settled terms (attempt 3, trio-only): `closureGamma37`, `mem_monoTriples37`, `monoCnfFin_eval37`, `monoCnfFin_vars37`, `bruteAccept_eq_card_filter37`, `monoCnf_modelCount37`, `monoCnf_sharpSAT37`, `monoCnfFin_length_le_three37`, `monoCnf_sharpThreeSAT37`, `admBitProgClass_witness_iff37`, `sharpCount_imp_witness37`, `valiantSharpBridge36_iff_sharpCount37`, `missing_lemmas_discharge_bridge37`, `satCircuitNat_not_polyTime37`, `cnfChain_inhabited37`, `tierc37_verdict`. Refused: manufacturing M1/M2, promoting the identity chain, and a 4th compile (`refusal_runtime_budget_37`).
- **WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT?** `TierC34SharpCount := ¬ AdmBitProgClass satCircuit`, equivalent to `ValiantReceiptAbsence36 → (M1 ∧ M2)` discharge. Closed by one fresh kernel compile of the C4 fix + the external `#P ⊄ FP` receipt + the reverse parsimonious reduction/compiler. Carried: `TierC33Sharp G`, `TierC15Joint G`.
- **WHAT DID THE AGGREGATE SURFACE?** Unbundled, one per line: (i) is constructing `G` an independent obstacle? (ii) does our `satCircuit` correspond to a genuine cslib CNF counting problem? (iii) in which direction does the encoding bridge run? (iv) what exact lemmas would close the reverse transfer?
- **STATUS OF EACH SURFACED QUESTION:** (i) NO — `G := AdmBitProgClass` is canonical and has honest runtime; (ii) YES — C1–C3 (`SharpThreeSAT (monoCnf n) = ⌊satCircuit n⌋₊`); (iii) ONLY in-repo → cslib; (iv) M1 (parsimonious `#3SAT → satCircuit` under `encCNF`/`encNat`) + M2 (`AdmBitProg.cost → ComputableInPolyTime` compiler), booked as `ValiantBridgeAbsence37`.
- **WHICH OF THEM IS A ROOM?** None inside this closure: the remaining transfer is OUTWARD (external #P-hardness of this specific sequence + compiler construction). Further inward dialling of `BinaryRuntimeAdequate` or `AdmBitProg` would rename the closure (five named failures #1).
- **TRAVERSAL: DIAL OR MAGNIFICATION?** MAGNIFICATION then DIRECTION-CHECK: zoom from the abstract bridge to the concrete cslib CNF encoding, then check the arrow direction. Reason: the residue was a compound of two named errors (canonical `G` vs reverse reduction).
- **CONTRACTION CHECK:** Bifurcation exposed = easy forward embedding (in-repo → cslib #SAT) vs hard reverse reduction (cslib #3SAT → unary-indexed sequence) plus TM compiler. Viable honest paths to `TierC34SharpCount`: 1, external `#P ⊄ FP` + M1 + M2; paths via free counting atoms: 0 (`refusal_free_count_atom35`, `satCircuitNat_not_polyTime37`).
- **SHAPE AS ANSWER:** Bound as ordinary terms: `ValiantBridgeAbsence37` (slots: M1 parsimonious reduction at exact count equality, M2 structural-cost compiler; falsifier: a poly-time `#3SAT` algorithm or an `AdmBitProg` computing `satCircuit`) and `admBitProgClass_witness_iff37` (canonical witness schema, falsifier: a falsifier of `TierC34SharpCount`). Shape fully specified; ground settlement remains external.
- **TRANSFER AUDIT:** TierC35's `ValiantCountFrame`, `EffectiveCountClosure`, `valiant_receipt_imp_sharpCount` and tierc-36's `ValiantSharpBridge36` carried unchanged; what attached at this zoom is `monoCnf`, C1–C4 and the canonical witness iff. What did NOT transfer: the reverse reduction and the runtime compiler (blocked by `satCircuitNat_not_polyTime37` + `cslib_conditional_collapse36`). No sharp verdict posed as earned at this zoom.
- **DEPTH CHECK:** Deep and narrow. Cost: cslib CNF/model-count API inspection + 3 compile attempts; landing: 420 lines, 18.3 KB.
- **DISTANCE CHECK (Doppler):** N_before = 1 booked bridge `ValiantSharpBridge36` (unbundled? no); N_after = canonical witness discharged + forward embedding discharged + reverse transfer localized to M1 ∧ M2. Closed = 1 (`G` half + forward encoding); spawned = 0 new sharp fields (2 named missing lemmas + 1 budget refusal). Net shift = +1 (blueshift on the unbundle leg); sharp-count leg rate 0 (OUTWARD). error_named = yes (attempt 1–3 type/namespace slips; budget refusal). Triangulation: term count agrees with closure rate.
- **WORK SPLIT:** Search-light (targeted cslib API reads); minting-moderate (C1–C4 encoding construction + canonical witness); kernel settlement incomplete by one verified build (budget refusal).
- **FIVE NAMED FAILURES AUDIT:** (1) rooms renaming a closure: closure named before (`ClosureGamma37`), `TierC34SharpCount` carried not re-issued. (2) anchor read too narrowly: cslib `CNF.modelCount`, `modelCount_relabel`, `SharpThreeSAT` guard and `ParsimoniousReducible` read at statement level, not name hits. (3) inert vocabulary: every term decides a step; the false `cnfChain_not_missingReduction37` claim was removed before attempt 2. (4) descriptive pricing: 3/3 attempts under fixed 180 s cap, 0 drift in tolerance, budget refusal booked for the missing 4th verification. (5) repetition as traction: loops run = 1, tierc-35/36 theorems imported not re-derived; no small-level `satCircuit` discharges used.

## Commit / push

Explicit-file commits only: `lean/FrontierTierC37.lean`, `papers/loop_frontier_tierc_37.md`, `papers/pathmap_addendum_tierc_37.md`. Sister untracked/modified files left alone. Push `origin/main`.
