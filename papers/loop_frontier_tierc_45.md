# Loop frontier_tierc_45: reduced final synthesis, substituting Arora-Barak Lemma 17.7 into tierc_40, Tier C

MODE: grounded. User word: "TIERC_45 (REDUCED FINAL SYNTHESIS, Tier C - substitute the now-complete Lemma 17.7 into tierc_40)."

```
DECIDES:     if tierc_42's pp_eq_p_imp_sharpP_eq_FP42 (PP = P => #P = FP)
             and tierc_43's sharpPEqFP43_imp_pPEqP43 (#P = FP => PP = P)
             make MissingSharpCountToPNeNP40 <-> (PEqNP40 -> PPEqP43) an
             unconditional kernel theorem in closure(Gamma), -> discharge
             p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF != NP encCNF
             and characterize the single remaining open leg; if the two
             directions disagree on effect terms -> unbundle the bridge
             before touching the synthesis. A = B -> do not run anything.
HOURS:       one new Lean file lean/FrontierTierC45.lean (namespace
             FrontierTierC.TierC45), importing FrontierTierC42,
             FrontierTierC43, FrontierTierC40 plus pinned cslib leaves in
             their transitive cone. No existing FrontierTierC*.lean or
             FrontierB3bMint*.lean file edited.
PRIOR CASE:  tierc_40 (c445c46b, EXIT=0) booked MissingSharpCountToPNeNP40
             and proved missing_iff_PEqNP_imp_sharpPSubset40 :
             MissingSharpCountToPNeNP40 <-> (PEqNP40 -> SharpPSubsetFP40),
             stating p_vs_NP_conditional40 (hAbs) (hMissing).
             tierc_41 (6d1b4654, EXIT=0) closed MissingUnarySharpBridge40 as
             genuine absence. tierc_43 (e6417d03, EXIT=0) proved
             sharpPEqFP43_imp_pPEqP43 and wired the Toda/PP hub, naming
             PPHubConverse43 and the single open leg PEqNP_imp_PPEqP43.
             tierc_42 (50d8329c, EXIT=0) proved
             pp_eq_p_imp_sharpP_eq_FP42, discharging PPHubConverse43.
             Tier B CLOSED at 3a4d9136; cslib-frontier pinned at
             4e3058677529fddd9cbef66184387b976c00e4b0.
ANALOGUE:    none introduced. Shape-only corroboration from WATSON world
             reads (Fortnow 1994; Aaronson et al. 2021, The Acrobatics of
             BQP) on oracle separability, never averaged with the kernel
             receipt (Fig 6 :30, Fig 8 :40-43).
LIMIT:       closure(Gamma) = in-repo TierC up to FrontierTierC42 + TierB
             CLOSED (3a4d9136) + pinned cslib rev, declared in-file as
             ClosureGamma45 := TierC42.ClosureGamma42 and witnessed by
             closureGamma45. hAbs : ValiantReceiptAbsence36 and the reduced
             open leg PEqNP_imp_PPEqP45 : PEqNP40 -> PPEqP43 are FORMAL
             CONDITIONS PER ROOM, NEVER INHABITED. No unconditional
             P=NP/P!=NP claim; universe outside closure(Gamma) unclosed.
```

## Before-room closure declaration ([D])

`ClosureGamma45 := TierC42.ClosureGamma42` (definitionally `TierC40.ClosureGamma40`, since `FrontierTierC41`..43 add no closure atom), witnessed by `closureGamma45`. Declared as a formal condition per room; the unclosed universe outside it is not asserted. `hAbs : ValiantReceiptAbsence36` and `PEqNP_imp_PPEqP45 : PEqNP40 → PPEqP43` (also booked as `ReducedOpenLeg45`) are never inhabited.

## Single question and verdict

Question: with Arora-Barak Lemma 17.7 now fully kernel-checked (`pp_eq_p_imp_sharpP_eq_FP42` + `sharpPEqFP43_imp_pPEqP43`), prove the reduced final synthesis `p_vs_NP_conditional45 (hAbs) (hPP : PEqNP40 → PPEqP43) : P encCNF ≠ NP encCNF`, confirm the reduction `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)` as a kernel theorem, and characterize the single remaining open leg, leaving no other hypothesis in the conclusion.

**VERDICT: REDUCED FINAL SYNTHESIS DISCHARGED (kernel-checked, conditional). Single external condition booked: `PEqNP_imp_PPEqP45` (equivalently `MissingSharpCountToPNeNP40`), oracle-separable; `hAbs` carried as the formal Valiant-absence condition.**

- `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 : PPEqP43 ↔ SharpPEqFP43` is an unconditional kernel theorem, via the two effect-term bridges `sharpPEqFP42_imp_sharpPEqFP43` (using `Set.ext_iff`) and `sharpPEqFP43_imp_sharpPEqFP42` (using `mem_SharpP_of_polyTime`).
- `ppHubConverse43_holds : PPHubConverse43` is now a kernel theorem; tierc-43's named condition is discharged by tierc-42.
- `missing_iff_PEqNP_imp_PPEqP45 : MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)` is an unconditional kernel theorem. Forward: `missingSharpCount43_imp_pEqNP_imp_pPEqP43`. Reverse: `leg45_imp_sharpPSubsetFP40` (tierc-42 applied to `hLeg hN`) contradicts `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs`.
- `p_vs_NP_conditional45 (hAbs : ValiantReceiptAbsence36) (hPP : PEqNP40 → PPEqP43) : P encCNF ≠ NP encCNF := p_vs_NP_conditional40 hAbs (missing_iff_PEqNP_imp_PPEqP45.2 hPP)`. No `hMissing`, no `PPHubConverse43`, no other hypothesis in the conclusion.
- `tierc45_reduced_synthesis (hAbs) (hLeg)` packages all settled fields with `MissingSharpCountToPNeNP40` and `PPHubConverse43` OUT of the conclusion.

### Exact equivalent forms of the single remaining open leg (all kernel theorems)

| name | statement | proof |
|---|---|---|
| `PEqNP_imp_PPEqP45` | `PEqNP40 → PPEqP43` (`P = NP ⇒ PP = P`) | booked reduced open leg, never inhabited |
| `missing_iff_PEqNP_imp_PPEqP45` | `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)` | unconditional iff, kernel |
| `leg45_iff_PEqNP_imp_sharpPSubsetFP45` | `(PEqNP40 → PPEqP43) ↔ (PEqNP40 → SharpPSubsetFP40)` (`P = NP ⇒ #P = FP`) | tierc-42 + tierc-43 |
| `leg45_iff_PEqNP_iff_PPEqP45` | `(PEqNP40 → PPEqP43) ↔ (PEqNP40 ↔ PPEqP43)` | `pPEqP43_imp_pEqNP40` for reverse |
| `pEqNP_iff_pPEqP_iff_missingSharpCount45` | `(PEqNP40 ↔ PPEqP43) ↔ MissingSharpCountToPNeNP40` | tierc-43 + `ppHubConverse43_holds` |
| `leg45_iff_NPSubsetP_imp_PPSubsetP45` | `(PEqNP40 → PPEqP43) ↔ NPSubsetPImpPPSubsetP45` (`NP ⊆ P ⇒ PP ⊆ P`) | `PEqNP40_iff_NP_subset_P45`, `PPEqP43_iff_PP_subset_P45` |
| `PEqNP40_iff_PNPSubsetP45`, `leg45_iff_PNPSubsetP_imp_PPSubsetP45` | `PEqNP40 ↔ (∀ enc, PWithOracle NPOracle45 enc ⊆ P enc)` and `(PEqNP40 → PPEqP43) ↔ (P^NP ⊆ P ⇒ PP ⊆ P)` at canonical NP oracle `NPOracle45 := encCNF '' SAT` | `sat_mem_PWithOracle_NPOracle45`, `PWithOracle_eq_P`, `image_SAT_mem_NP`, Cook-Levin |

### Oracle-separability (external corroboration only, NOT a kernel receipt)

The reduced leg `P = NP ⇒ PP = P` does not relativize: there are oracles A with `P^A = NP^A` but `#P^A ≠ FP^A`, equivalently `PP^A ≠ P^A`. Banked in `papers/read_arxiv_2603_22211.md` :122 and `papers/loop_frontier_tierc_40.md` :35, corroborated by Fortnow (Bull. EATCS 52, 1994, ref [5]) and Aaronson et al. (*The Acrobatics of BQP*, 2021: "There exists an oracle relative to which P = NP ≠ BQP = P^#P"). In-closure relativization baseline: cslib `baker_gill_solovay` (`P^A = NP^A` and `P^B ≠ NP^B` relative to oracles). No kernel theorem in pinned cslib asserts the PP separating oracle, so oracle-separability is reported in effect terms as the reason no relativizing proof from `closure(Gamma)` can settle `PEqNP_imp_PPEqP45`; it is never presented as a Lean receipt.

## Sliderule booking (fixed before the room, [A] / practice rule 9)

Nominal budget: at most 3 compile attempts x 180 s wall-clock under the serialized `lean-build-slot.ps1` wrapper (`-Owner tierc-45`), with verified child-`lean` kill on timeout and `Get-Process lean` confirmed empty after every attempt. Actual: **3 compile attempts**, 0 timeouts, 0 `lean` PID kills needed, `LEAN-REMAINING=0` after each attempt. No drift, no refusal booked, no tolerance widened, no fourth compile. Monty-Hall fractional coverage ([B]) was search only and is not a proof obligation.

## Two independent moves ([C]) - unbundle vs import-or-absence

1. **UNBUNDLE.** The formerly compound residue (`MissingSharpCountToPNeNP40`, `PPHubConverse43`, `PEqNP_imp_PPEqP43`) is split into two named directions of Lemma 17.7 (both already closed in tierc_42/43) and ONE reduced open leg. The exact effect-term conversion between `TierC42.SharpPEqFP42` (`SharpP enc = FP enc`) and `TierC43.SharpPEqFP43` (`∀ enc f, f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat`) is manufactured as `sharpPEqFP42_imp_sharpPEqFP43` / `sharpPEqFP43_imp_sharpPEqFP42`; attempt 1's `congrArg`-on-Prop mismatch was settled by `Set.ext_iff`.
2. **IMPORT-OR-ABSENCE.** Imported verbatim: tierc-40 `p_vs_NP_conditional40`, `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40`, `missing_iff_PEqNP_imp_sharpPSubset40`; tierc-42 `pp_eq_p_imp_sharpP_eq_FP42`; tierc-43 `sharpPEqFP43_imp_pPEqP43`, `pPEqP43_imp_pEqNP40`, `missingSharpCount43_imp_pEqNP_imp_pPEqP43`, `pEqNP_iff_pPEqP43_iff_missingSharpCount43`; cslib `image_SAT_mem_NP`, `PWithOracle_eq_P`, `computableInPolyTimeWithOracle_mem`, `mem_SharpP_of_polyTime`, `CookLevin.SAT_npComplete.P_eq_NP_of_mem_P`. Booked and NEVER inhabited: `PEqNP_imp_PPEqP45` (single remaining external condition) and `hAbs : ValiantReceiptAbsence36`.

## Exact census of the relevant terms in `closure(Gamma)`

| term / file | shape checked | verdict |
|---|---|---|
| `FrontierTierC40.{PEqNP40, SharpPSubsetFP40, ValiantReceiptAbsence36, MissingSharpCountToPNeNP40, missing_iff_PEqNP_imp_sharpPSubset40, p_vs_NP_conditional40}` | `#P ⊄ FP`, `P = NP`, booked converse, conditional P vs NP theorem | DISCHARGED EXIT=0 trio-only (`c445c46b`) |
| `FrontierTierC41` (`ClosureGamma41`, `MissingUnarySharpBridge40` three-way) | bridge genuine absence | DISCHARGED EXIT=0 trio-only (`6d1b4654`) |
| `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` | `PP = P ↔ #P = FP` | DISCHARGED EXIT=0 trio-only (`50d8329c`, `e6417d03`) |
| `FrontierTierC45` (18 named theorems, 5 named Props) | reduced synthesis, exact reduction, equivalent forms | **DISCHARGED EXIT=0**, 0 errors/warnings, 18/18 trio-only, 0 `sorryAx` |
| `PEqNP_imp_PPEqP45` (`P = NP ⇒ PP = P`) and `hAbs` | formal conditions per room | **OPEN / NEVER INHABITED**, oracle-separable |

## Build receipt

Command:
`powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner tierc-45 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierTierC45.lean -o FrontierTierC45.olean"`

Attempt 1: EXIT=1, 8 localized errors (Prop equality vs iff from `congrArg`, deprecated `Set.mem_setOf_eq`, missing `open` for `ValiantReceiptAbsence36`/`CNF`/`ZeroSatFrame39`, reversed `.subset` orientation); 0 timeouts, `LEAN-REMAINING=0`.
Attempt 2: EXIT=0, 1 unused-tactic warning (`change` did not change the goal), all 18 `#print axioms` trio-only, 0 `sorryAx`.
Attempt 3: **EXIT=0**, 0 errors, 0 warnings, all 18 `#print axioms` lines report only `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 timeouts, `LEAN-REMAINING=0`. File size: 14,185 bytes (< 100 KB), 334 lines. No `sorry`, `admit`, `axiom`, `native_decide`, or new external theorem claimed as a receipt. Verified `Get-Process lean` empty after every attempt.

## Figures compliance (all fifteen upheld simultaneously)

| figure | governing line applied in this room |
|---|---|
| Fig 1 | :19 residual indexed by object slot (`hAbs`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, `PPHubConverse43` never averaged); :23 ground = kernel receipt |
| Fig 2 | :29-30 pinned cslib rev + kernel as anchor; :40 tierc-42/43/tierc-40 evidence pool shared, reduction composition is one witness not three |
| Fig 3 | :20-21 chain ordered by dependency: Lemma 17.7 both directions -> `PPEqP43 ↔ SharpPEqFP43` -> `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)` -> `p_vs_NP_conditional45`; no reading below the break |
| Fig 4 | :20-21 same terms at class-equality, set-inclusion, and oracle-class zooms; :28-29 round-trip `PEqNP40 ↔ PNPSubsetP45` measured as 0 |
| Fig 5 | :65-66 sought shape as ordinary terms (`PEqNP_imp_PPEqP45`, `NPSubsetPImpPPSubsetP45`, `PNPSubsetP45`); :43-44 every term earns its keep in a proof |
| Fig 6 | :21 MINT composes inside `closure(Gamma)` and adds no atom; :30 oracle-separability imported in effect terms only, never as a machine mechanism |
| Fig 7 | :36 this room differs from tierc-42 (one direction), tierc-43 (hub wiring), tierc-40 (compound booking): exact reduction now closed, one leg left |
| Fig 8 | :39-50 searched cslib for `PP = P ⇒ P = NP`: absent, booked as open/oracle-separable, not promoted to unprovability; :51-52 imported vs derived provenance per theorem |
| Fig 9 | :4-5 compound residue unbundled into two named directions of Lemma 17.7 plus one open leg; :60 kernel EXIT=0 settles the reduction, filters (budget, axiom audit) are not the verdict |
| Fig 10 | :45-46 closure declaration and room names are conventions, not claims; :42-43 kernel cannot author its own receipt; :65-66 world oracle citations are corroboration, not rightness |
| Fig 11 | :43, :61, :66 habitat enumerated (`closure(Gamma)`), introduction only (named reduced leg), exclusion never claimed outside the closure |
| Fig 12 | :5, :94 bond is the typed implication between classes; :46-47 unbundle vs import-or-absence; :125-126 description bits (`enc`) and action price (`encNat`, oracle query) kept separate, never summed |
| Fig 13 | :115-118 set closed, arrangements not; no new atom minted, only arrangements of cslib and in-repo TierC atoms |
| Fig 14 | :3, :58, :90 class-equality, set-inclusion, and oracle-hub readings kept distinct; never score one reading with another's quantity |
| Operators table | :68 seven bonds plus negation; load-bearing bonds are `=>` (`PEqNP40 → PPEqP43`), `<->` (reduction), and `not` (booking of the uninhabited leg) |
| Symbols table | `closure(Gamma)` declared as `ClosureGamma45`, `R` per slot, `Gamma` = pinned cslib + in-repo TierC <= C42, `hAbs` and `PEqNP_imp_PPEqP45` never introduced |

## Verdict

**REDUCED FINAL SYNTHESIS DISCHARGED (EXIT=0, trio axioms, 0 `sorryAx`), SINGLE EXTERNAL CONDITION BOOKED.** With Arora-Barak Lemma 17.7 fully kernel-checked, `PPEqP43 ↔ SharpPEqFP43` and `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)` are unconditional theorems of `closure(Gamma)`. `p_vs_NP_conditional45 (hAbs) (hPP : PEqNP40 → PPEqP43) : P encCNF ≠ NP encCNF` carries no other hypothesis. The single remaining open implication `PEqNP40 → PPEqP43` (`P = NP ⇒ PP = P`, `NP ⊆ P ⇒ PP ⊆ P`, `P^NP ⊆ P ⇒ PP ⊆ P`, `P = NP ⇒ #P = FP`, `P = NP ↔ PP = P`, `MissingSharpCountToPNeNP40`) is oracle-separable and NEVER inhabited; `hAbs` remains a formal condition. No unconditional P=NP/P!=NP claim.

## Updated Tier C open-field list

Carried OPEN unchanged: `TierC15Sharp G`, `TierC15Joint G`, `TierC33Sharp G`, `TierC34SharpCount`, `TierC34FaithfulSharp`, `ValiantReceiptAbsence36` (`hAbs`), `ValiantSharpBridge36` (≡ `MissingUnarySharpBridge40`), `ZeroSatSharpCount39`, `ZeroSatFrame39 G`, `BinomialMajorityAtom38`; TierC16 to TierC31 relabels. **REDUCED in tierc-45:** `PPHubConverse43` is now DISCHARGED (`ppHubConverse43_holds`); `MissingSharpCountToPNeNP40`, `PEqNP_imp_PPEqP43`, `PEqNP_imp_PPEqP45` and `ReducedOpenLeg45` are one single open field (exact kernel equivalences proved). **NEW in tierc-45 (all 18 named theorems EXIT=0, trio-only, 0 `sorryAx`):** `ClosureGamma45`, `PEqNP_imp_PPEqP45`, `ReducedOpenLeg45`, `NPSubsetPImpPPSubsetP45`, `NPOracle45`, `PNPSubsetP45` DEFINED; `closureGamma45`, `sharpPEqFP42_imp_sharpPEqFP43`, `sharpPEqFP43_imp_sharpPEqFP42`, `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`, `ppHubConverse43_holds`, `leg45_imp_sharpPSubsetFP40`, `missing_iff_PEqNP_imp_PPEqP45`, `leg45_iff_PEqNP_imp_sharpPSubsetFP45`, `leg45_iff_PEqNP_iff_PPEqP45`, `pEqNP_iff_pPEqP_iff_missingSharpCount45`, `p_vs_NP_conditional45`, `PEqNP40_iff_NP_subset_P45`, `PPEqP43_iff_PP_subset_P45`, `leg45_iff_NPSubsetP_imp_PPSubsetP45`, `sat_mem_PWithOracle_NPOracle45`, `PEqNP40_iff_PNPSubsetP45`, `leg45_iff_PNPSubsetP_imp_PPSubsetP45`, `tierc45_reduced_synthesis` DISCHARGED. No sliderule widened; `TierCSharp` not re-issued; `BinaryRuntimeAdequate` not rebanded; no free oracle atom.

## Between-loop aggregate diagnostics (Part 3, in order)

- **WHERE DID YOU START:** `closure(Gamma)` = in-repo TierC up to `FrontierTierC42` + TierB CLOSED (`3a4d9136`) + cslib pinned rev `4e305867...`, with tierc-40's `p_vs_NP_conditional40 (hAbs) (hMissing)` requiring TWO external bookings (`hAbs` and `MissingSharpCountToPNeNP40`), tierc-43's conditional `PPHubConverse43`, and tierc-42's newly closed nontrivial Lemma 17.7 direction. Now: one kernel theorem `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)`, one reduced synthesis `p_vs_NP_conditional45 (hAbs) (hPP)`, and ONE remaining open implication, characterized in seven kernel-proved equivalent forms.
- **WHAT TRACTION:** 18/18 named theorems settled EXIT=0 with trio-only axioms and 0 `sorryAx`. Settled: `PPEqP43 ↔ SharpPEqFP43`, `PPHubConverse43`, the exact reduction, `p_vs_NP_conditional45`, inclusion and `P^NP` oracle equivalents, and `tierc45_reduced_synthesis`. Refused: claiming `PEqNP_imp_PPEqP45` or `hAbs` from `closure(Gamma)`, a fourth compile past the fixed budget, and any unconditional P!=NP claim.
- **STILL OPEN:** the single reduced leg `PEqNP40 → PPEqP43` (`P = NP ⇒ PP = P`, equivalently `#P ⊆ FP^NP` / `PP ⊆ P^NP`), closed only by an external non-relativizing proof or a new kernel receipt outside `closure(Gamma)`; and `hAbs : ValiantReceiptAbsence36`, carried unchanged and OUT of any unconditional claim.
- **AGGREGATE SURFACED:** unbundled, one per line: (a) do tierc-42's and tierc-43's `#P = FP` effect terms agree? (b) is `PP = P ⇔ #P = FP` now a kernel theorem in `closure(Gamma)`? (c) is `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)` now unconditional? (d) does `p_vs_NP_conditional45` leave no other hypothesis in its conclusion? (e) what inclusion-form equivalent holds? (f) what `P^NP` oracle-form equivalent holds at a canonical NP oracle? (g) why does the remaining leg not relativize?
- **STATUS PER QUESTION:** (a) MUST (`sharpPEqFP42_imp_sharpPEqFP43`, `sharpPEqFP43_imp_sharpPEqFP42`); (b) MUST (`lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`); (c) MUST (`missing_iff_PEqNP_imp_PPEqP45`); (d) MUST (`p_vs_NP_conditional45`); (e) MUST (`leg45_iff_NPSubsetP_imp_PPSubsetP45`); (f) MUST (`PEqNP40_iff_PNPSubsetP45`, `leg45_iff_PNPSubsetP_imp_PPSubsetP45`); (g) POSSIBLY true in the real world, EXCLUDED as a relativizing proof (external oracle corroboration, never a kernel receipt).
- **WHICH ARE ROOMS:** (g) is an OUTWARD question: the non-relativizing collapse `P = NP ⇒ PP = P` needs a new external frame not in `closure(Gamma)`. No inward room remains on the reduction or on Lemma 17.7; further dialling of `SharpP`/`GapP` characterizations would rename closed theorems (five named failures #1).
- **TRAVERSAL:** MAGNIFICATION out to the oracle-hub stratum (`P^{encCNF '' SAT} ⊆ P`) and back down to the class-inclusion and `#P = FP` strata, then DIAL across equivalent formulations of the single leg. Check after the room: reduction closed, exactly one open leg left.
- **CONTRACTION:** bifurcation exposed = discharged equivalence `PP = P ↔ #P = FP` vs open leg `P = NP ⇒ PP = P`. Viable honest paths to `P ≠ NP` from `hAbs` inside `closure(Gamma)`: 0. Close range on the reduced frontier: one implication, seven kernel-proved equivalent forms, one external oracle obstruction.
- **SHAPE AS ANSWER:** bound as ordinary terms: `PEqNP_imp_PPEqP45` (slot: `PEqNP40 → PPEqP43`; bond: `<-> MissingSharpCountToPNeNP40`; falsifier: a `P = NP` world with `PP ≠ P` as in the separating oracle; price: external non-relativizing collapse), `hAbs` (slot: `#P ⊄ FP`; bond: `→ ¬ PEqNP40` modulo the leg; falsifier: a poly-time `#3SAT` algorithm; price: external). Shape fully specified; settlement external.
- **TRANSFER AUDIT:** carried unchanged from tierc-40/42/43 at exact statements: `PEqNP40`, `SharpPSubsetFP40`, `MissingSharpCountToPNeNP40`, `ValiantReceiptAbsence36`, `p_vs_NP_conditional40`, `pp_eq_p_imp_sharpP_eq_FP42`, `sharpPEqFP43_imp_pPEqP43`, `pPEqP43_imp_pEqNP40`. Did NOT transfer: `mint_153`'s unconditional Tier B frontier link into any `PP` collapse; oracle-separability citations into a Lean receipt; `hAbs` into `P ≠ NP` without the leg.
- **DEPTH CHECK:** Deep and narrow: one reduced class-hub question, one closure, 3 compile attempts with single-line error localization, landing compact (334 lines, 14,185 bytes), 18/18 named theorems kernel-settled EXIT=0 trio-only.
- **DISTANCE CHECK (Doppler):** N_before = 3 named open/conditional terms (`MissingSharpCountToPNeNP40`, `PPHubConverse43`, `PEqNP_imp_PPEqP43`) + 2 external conditions in `p_vs_NP_conditional40`; N_after = 1 named open leg (`PEqNP_imp_PPEqP45` = `ReducedOpenLeg45`) + `hAbs` carried + 18 settled theorems. Closed = 2 (the reduction and `PPHubConverse43`), spawned = 1 naming of the reduced leg (a rename of an existing term, not a new blocker); net shift = +1 (blueshift). Depth = encoding-polymorphic class-equality / set-inclusion / oracle-class stratum. error_named = yes (Prop equality vs iff, `Set.mem_setOf_eq` deprecation, missing `open`s, `.subset` orientation, unused `change`). ETA = 1 external non-relativizing collapse, assumption stated; rate on the open leg = 0 in `closure(Gamma)`. Triangulation: combinatorial (1 leg), temporal (reduction closed in 3 attempts), qualitative (named cslib/TierC gaps) agree.
- **PATH MAPPING:** verdict node `P encCNF ≠ NP encCNF` -> (1) `hAbs` and the reduced leg: kernel-discharged composition via `missing_iff_PEqNP_imp_PPEqP45` and `p_vs_NP_conditional40`; (2) `PEqNP40 → PPEqP43` -> `SharpPSubsetFP40`: kernel-discharged via tierc-42; (3) `SharpPSubsetFP40 → PPEqP43`: kernel-discharged via tierc-43; (4) `PPEqP43 ↔ SharpPEqFP43`: kernel-discharged; (5) `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)`: kernel-discharged; (6) equivalent inclusion and `P^NP` oracle forms: kernel-discharged; (7) proof of `PEqNP_imp_PPEqP45` itself: honestly external/open (oracle-separable). Every leaf is kernel-discharged or honestly external.
- **MANUFACTURE:** manufactured ordinary terms (`ClosureGamma45`, `PEqNP_imp_PPEqP45`, `ReducedOpenLeg45`, `NPSubsetPImpPPSubsetP45`, `NPOracle45`, `PNPSubsetP45`), the two effect-term bridges, `sat_mem_PWithOracle_NPOracle45`, and the candidate proofs; the ground killed the `congrArg` Prop-equality arrangement and the unused `change` on named errors and settled the rest.
- **COST PROFILE AT DEPTH:** deep/narrow: search cheap (closure already mapped by tierc-40/42/43/44), minting cheap (~334 lines), kernel settlement cheap (3 attempts, 8 errors on attempt 1, 1 warning on attempt 2, 0 on attempt 3); choosing the exact conversion between `SharpPEqFP42` and `SharpPEqFP43` was the load-bearing step.
- **WORK SPLIT:** search-light, minting-moderate, kernel-settlement-dominated. Rebalance: no further inward dialling on Lemma 17.7 or the reduction; the next step is OUTWARD on the single oracle-separable leg `P = NP ⇒ PP = P`.

## Five named failures audit

1. **Rooms renaming a closure:** closure named before (`ClosureGamma45`); what changed reported above (`PPHubConverse43` discharged, reduction closed, one leg left); `TierCSharp` not re-issued; no `BinaryRuntimeAdequate` rebanding.
2. **Anchor read too narrowly:** tierc-40/42/43 theorem statements and cslib `image_SAT_mem_NP`, `PWithOracle_eq_P`, `computableInPolyTimeWithOracle_mem`, `mem_SharpP_of_polyTime` read at exact statements before minting; attempt-1 errors were exact type/orientation errors, settled by `Set.ext_iff`, explicit `open`s, and `(h enc).symm.subset`.
3. **Inert vocabulary:** every new term decides a step (`PEqNP_imp_PPEqP45` is the single open leg, `NPOracle45`/`PNPSubsetP45` price its `P^NP` form, `NPSubsetPImpPPSubsetP45` its inclusion form, `ReducedOpenLeg45` books the external condition). No descriptive term kept.
4. **Pricing that is descriptive:** 3/3 attempts under the fixed 180 s cap, 0 drift, 0 timeouts, `LEAN-REMAINING=0` after each; 14,185 bytes; no refusal booked and no sliderule widened.
5. **Repetition as traction:** loops run = 1 on a new closure (tierc-42 + tierc-43 landed after tierc-40); tierc-40/42/43 theorems imported, not re-derived; no `satCircuit` re-attempt; no attempt to prove the oracle-separable leg from `closure(Gamma)`.

## Commit / push

Explicit-file commits only: `lean/FrontierTierC45.lean`, `papers/loop_frontier_tierc_45.md`, `papers/pathmap_addendum_tierc_45.md`. Sister untracked/modified files left alone. Push to `origin/main`.
