# ROOM 103 / b05 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 151–200)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json rows 151..200 (2 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             YES — 2 substantive field-native REDUCED-TO-NAMED-ATOM receipts:
             (1) CallNumberShelvingRank101 (deterministic hierarchical-faceted
             call-number order) => PPEqP43 / hPP and EQMemP48; (2)
             HenkinTermModelCount101 (exact Henkin witness-closure term-model
             count) => SharpPSubsetFP40 / hAbs refutation at every k. 48
             own-currency UNCONDITIONALLY-INHABITED trivialities, 0 refuted,
             0 NEW-ATOM-CANDIDATE, 0 OUT-OF-INTERFACE. 2/2 currency-preserving
             candidates are substantive. EXIT=0 on attempt 2/3; 53/53
             `#print axioms` lines strictly within
             [propext, Classical.choice, Quot.sound], 0 `sorryAx`, 0 errors,
             0 warnings. Neither hAbs nor hPP is inhabited; REACHABILITY = 0,
             CROSSES = 0.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per batch file under
             `lean-build-slot.ps1 -Mode Run -Owner tierc-103`. b05 consumed
             2/3 (attempt 1 EXIT=1 on 4 local type errors from one missing
             `encList` nesting; attempt 2 EXIT=0, 0 timeouts);
             `refusal_runtime_budget_103_b05` is NOT booked, no tolerance
             widened. Separate room papers and disjoint files for b04 (also
             EXIT=0).
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/translation_room_95.md` :148 (known-good build command),
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`,
             `papers/kernel_sweep_101_b01.md`, `papers/kernel_sweep_101_b02.md`
             (b02 kernel-grade template and shared receipt helpers).
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (base-10 faceted call-number folding, Henkin witness
             deduplication closure, ADD degree-day sum, NIOSH multiplicative
             limit, Modigliani-Miller invariance, finite LTI convolution,
             truncated Leontief Neumann series, Amoroso-Robinson markup);
             currency = exact integer / rational / additive / order; anchor =
             `#print axioms` receipt. Effects travel, causes do not.
             [B] fractional coverage is search only, never a proof obligation;
             [C] unbundle-vs-import remain two independent moves.
LIMIT:       `ClosureGamma101B05 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma101B05` (trio-only). Declared as a formal condition
             per room ([D]); the universe outside it is unclosed and a compound
             of ∞. `hAbs` and `hPP` are never inhabited and never used as
             hypotheses of a proved bridge; no unconditional P=NP or P≠NP claim.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Exact compile receipts and axiom audit (fixed budget 3 × 180 s)

Command (serialized slot, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner tierc-103 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b05.lean -o FrontierKernelSweep101_b05.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | 4 errors from one local encoding nesting: `:770:54` and `:771:46` `Application type mismatch: The argument encBool has type Bool ↪ List Bool but is expected to have type List Bool ↪ List Bool in the application encList encBool` (in `HenkinTermModelCount101`); `:780:4` and `:786:4` `Application type mismatch: The argument formulaList has type CNF ℕ → List (List Bool) but is expected to have type CNF ℕ → List Bool` in `countMap101_imp_sharpPSubsetFP40` / `countMap101_refuted_by_hAbs`. Repaired by replacing all 4 occurrences of `encList encBool` with `encList (encList encBool)` (encoding of `List (List Bool)`). |
| 2 | **`EXIT=0`** | 0 errors, 0 warnings; `lean/FrontierKernelSweep101_b05.olean` = 317,648 bytes, `lean/FrontierKernelSweep101_b05.lean` = 50,537 bytes. |

Axiom audit (attempt 2, **53/53** `#print axioms` lines): **30/53 strictly `[propext, Classical.choice, Quot.sound]`**, **23/53 "does not depend on any axioms"** (empty set, strict subset of the trio), **0 `sorryAx`**, 0 `sorry`/`admit`/`axiom`/`native_decide` constants, sole import `FrontierTranslation95` (in-repo). **KERNEL GRADE MET.**

## Anti-alias compliance (papers/recheck_26_102.md)

All 50 candidate `def`s in `lean/FrontierKernelSweep101_b05.lean` are field-native and built from their real counterpart's mechanism: `CallNumberShelvingRank101` (`callNumberFacetRank101` base-10 deterministic hierarchical-faceted call-number folding with exact integer shelving order), `HenkinTermModelCount101` (`henkinWitnessClosure101` deterministic finite witness-deduplication closure and `henkinTermModelCount101` exact term-model assignment count), plus 48 exact rational/list finite recurrences and closed forms (`AccumulatedDegreeDays101`, `RecommendedWeightLimit101`, `ModiglianiMillerValue101`, `FiniteConvolution101`, `TaylorRuleRate101`, `AmorosoRobinsonMarkup101`, `LeontiefNeumannTruncation101` via `leontiefSeries101`, `DenavitHartenbergChainProduct101`, …). **Zero** candidate `def` aliases `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, or `SAT ∈ P encCNF`. Reduction theorems are proved separately via shared kernel helpers.

## Verdict counts and face ledger (50 candidates; 2 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 2 | 2 |
| `UNCONDITIONALLY-INHABITED` | 48 | 0 |
| `UNCONDITIONALLY-REFUTED` | 0 | 0 |
| `NEW-ATOM-CANDIDATE` | 0 | 0 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 1, `hPP` = 1, `both` = 0, `neither` = 48. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (whose negation is `hAbs`) or `hAbs`-refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48` (conditional hPP-facing); `neither` = own-currency finite triviality. By `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 : PPEqP43 ↔ SharpPEqFP43`, the `CallNumberShelvingRank101` reduction also bears conditionally on `hAbs`, but that chain is not separately receipted here.

**Every currency-preserving / substantive kernel-checked finding:**

| Candidate | Field-native def | Kernel-checked target / face |
|---|---|---|
| `MyBond92_Library_classification_02` | `CallNumberShelvingRank101` (`callNumberFacetRank101` deterministic hierarchical-faceted integer shelving rank) | `PPEqP43` ⇒ `hPP`, `EQMemP48` (`monotoneOrder101_imp_hPP`, `monotoneOrder101_imp_EQMemP48`) |
| `MyBond92_Mathematical_logic_01` | `HenkinTermModelCount101` (`henkinWitnessClosure101` + `henkinTermModelCount101`) | `SharpPSubsetFP40` (`hAbs` refutes at every `k`; `countMap101_refuted_by_hAbs`) |

The exact failing terms spent by the real counterparts are recorded per row in `papers/kernel_sweep_101_b04_b05.json` (e.g. `Library_classification_02`: `C1 SignExact` notation/shelving equality rather than additive `<1` at `2^(n-1)`, `C13` abstraction collapses document multiplicity, `C14 CodeLevelNonBlackBox`; `Mathematical_logic_01`: proof-theoretic equality, `C4 UniformCircuitDomain` first-order languages, `C14` no SharpSAT encoding, Gödel incompleteness wave-1 barrier).

## Every `NEW-ATOM-CANDIDATE` in b05

None in this batch. The one `NEW-ATOM-CANDIDATE` of the room is `MyBond92_Electricity_01` (`KirchhoffConductanceInvariant101`) in sibling batch `papers/kernel_sweep_101_b04.md`, whose unpaid reverse obligation `KirchhoffConductanceInvariant101_unpaid_reverse` remains uninhabited.

## CROSS-COMPARISON (single-face finds → opposite-face shortlist)

Four-world shadow profile (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both faces fail / oracle-separated). None is claimed inside `closure(Γ101B05)`.

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (1): `HenkinTermModelCount101` (`SharpPSubsetFP40`; `hAbs` refutes at every `k`) | Exact integer count recovery from a finite witness-closure / term-model assignment count; `C1,C2,C4,C14,C58.2`; core `exists_cnfOfCount49` + `exactCertShape_iff_sharpPSubsetFP40` | W2, W3, W4; excludes W1 if an `hPP` inhabitant is also present (Lemma 17.7 would contradict `hAbs`) | To reach `hPP` from `SharpPSubsetFP40`, one needs `PEqNP40` or an independent `PP = P` collapse; `#P = FP` does **not** yield `hPP` in this interface. Shortlist counterpart in the opposite (`hPP`) pool: `CallNumberShelvingRank101` — same exact finite-code/deterministic enumeration mechanism (`C1,C3,C14`), but only order preservation instead of exact count recovery; cross-batch counterpart: b04's `HammingBallVolumeCount101` (`hAbs`) vs `HIndexRankFixedPoint101` (`hPP`). |
| `hPP` (1): `CallNumberShelvingRank101` → `PPEqP43`, `EQMemP48` | Exact monotone integer order comparator from deterministic faceted call-number rank; `C1,C2,C3,C7,C9,C13,C14`; core `tieCert_of_threshold_decider` + `exists_cnfOfCount49` | W1, W3; **incompatible with W2** via Lemma 17.7 ⇒ ¬`hAbs` | Opposite (`hAbs`) face shares `C14 CodeLevelNonBlackBox` and uniform CNF; the missing ingredient for `CallNumberShelvingRank101` to become an `hAbs` finding is only `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (it already conditionally refutes `hAbs`). To move from `¬hAbs` (count recovery) to `hPP`, an `hAbs`-pool candidate needs a full integral threshold decider at `2^(p-1)`, not just an exact count. |
| `neither` (48 own-currency trivialities) | Exact rational/list finite closed forms and finite recurrences, empirical/qualitative currencies; signatures derived from each `blocking_term` in the JSON | All four worlds (no kernel content) | To enter either face, each needs an explicit `C14 CodeLevelNonBlackBox` transform to `SharpSAT` — the exact failing term recorded per row in `papers/kernel_sweep_101_b04_b05.json`. |

## Escape circumstances and ledger

Every candidate's `escape_circumstance` is recorded in `papers/kernel_sweep_101_b04_b05.json`: the 48 own-currency trivialities escape needing `hAbs`/`hPP` because their exact finite/rational closed forms are inhabited with no CNF/`SharpSAT` term; `HenkinTermModelCount101` escapes `hPP` because exact term-model count recovery produces no half-threshold `TieCert`; `CallNumberShelvingRank101` escapes `hAbs` because deterministic shelving order supplies only a monotone integer comparator and no count-recovery witness. [C] unbundle-vs-import remains two independent moves: e.g. `HenkinTermModelCount101`'s finite witness closure is unbundled from the imported `SharpPSubsetFP40` reduction, and `Mathematical_logic_01`'s Gödel wave-1 barrier is not collapsed into the `C14` import obligation.

`ClosureGamma101B05`, `closureGamma101B05`, all 14 shared kernel helpers, all 50 field-native candidate definitions, and all 53 audited verdict/closure theorems are kernel-receipted (`EXIT=0`, trio-only / axiom-free, 0 `sorryAx`). `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; `refusal_runtime_budget_103_b05` NOT booked; no unconditional P=NP or P≠NP claim.
