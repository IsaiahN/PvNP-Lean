# Room conjunction_112: kernel receipt of `hAbs ∧ hPP ↔ ¬ PEqNP40`, and the shortcut closed honestly

MODE: grounded. User direction: "at this point, it might be easier just to prove ¬(hAbs ∧ hPP)" — motivated by the (currently paper-level) logical consequence `hAbs ∧ hPP ↔ ¬ PEqNP40`, which makes `¬(hAbs ∧ hPP)` equivalent to `P = NP`.

```
DECIDES:     if the exact equivalence hAbs ∧ hPP ↔ ¬ PEqNP40 is a kernel theorem
             from tierc_40/43/45 + cslib, -> receipt it and show
             p_vs_NP_conditional45's two hypotheses are equivalent to uniform
             ¬ PEqNP40 (hence to its own conclusion P encCNF ≠ NP encCNF), so
             the shortcut is a repackaging, not a weakening; if any direction
             fails on effect terms -> unbundle the named errors and stop.
             A = B -> do not run anything.
HOURS:       1 new Lean file lean/FrontierConjunction112.lean (namespace
             FrontierTierC.Conjunction112), sole in-repo import
             FrontierTierC45; 2 compile attempts of 3x180 s fixed budget under
             lean-build-slot.ps1 -Owner conjunction-112; 1 paper + 1 ledger.
PRIOR CASE:  tierc_40 (EXIT=0) proved valiantReceiptAbsence36_iff_not_sharpPSubsetFP40
             and sharpPSubsetFP40_imp_pEqNP40; tierc_43 (EXIT=0) defined
             SharpPEqFP43 := SharpPSubsetFP40 and proved
             sharpPEqFP43_imp_pPEqP43; tierc_42 (EXIT=0) proved
             pp_eq_p_imp_sharpP_eq_FP42; tierc_45 (EXIT=0) proved
             lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 (PPEqP43 ↔ SharpPEqFP43),
             missing_iff_PEqNP_imp_PPEqP45 and p_vs_NP_conditional45.
             Tier B CLOSED at 3a4d9136; cslib-frontier pinned at
             4e3058677529fddd9cbef66184387b976c00e4b0.
ANALOGUE:    none introduced. The shortcut is an accounting identity between
             two named bookings, not a new proof mechanism; no living-system
             analogue is owed for an equivalence of uninhabited Props.
LIMIT:       closure(Γ) = in-repo TierC up to FrontierTierC42 + TierB CLOSED
             (3a4d9136) + pinned cslib rev, declared in-file as
             ClosureGamma112 := TierC45.ClosureGamma45 and witnessed by
             closureGamma112. Proving ¬(hAbs ∧ hPP) IS proving P = NP;
             proving hAbs ∧ hPP IS proving uniform P ≠ NP. Neither is proved
             or refuted; universe outside closure(Γ) unclosed and unasserted.
```

## Verbatim between-room questions

- [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
- [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
- [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
- [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

## Before-room closure declaration ([D])

`ClosureGamma112 := TierC45.ClosureGamma45` (definitionally `TierC42.ClosureGamma42` = `TierC40.ClosureGamma40`), witnessed by `closureGamma112`. Declared as a formal condition per room; the unclosed universe / compound-of-∞ outside it is not asserted. `hAbs : ValiantReceiptAbsence36`, `hPP : PEqNP40 → PPEqP43`, `PPEqP43`, `PEqNP40`, `hAbs ∧ hPP`, and `¬(hAbs ∧ hPP)` are NEVER inhabited in `closure(Γ)`.

## Verdict and plain statement of the shortcut

**EXACT EQUIVALENCE KERNEL-RECEIPTED (EXIT=0, trio axioms, 0 `sorryAx`). SHORTCUT CLOSED HONESTLY: IT IS P = NP.**

- Proving `¬(hAbs ∧ hPP)` IS proving uniform `P = NP` (`not_hAbs_and_hPP_iff_PEqNP40 : ¬ (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ PEqNP40`).
- Proving `hAbs ∧ hPP` IS proving uniform `P ≠ NP` (`hAbs_and_hPP_iff_not_PEqNP40 : (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ ¬ PEqNP40`, equivalent to `P encCNF ≠ NP encCNF` by Cook–Levin globalization).
- `p_vs_NP_conditional45 (hAbs) (hPP)` does not weaken `P ≠ NP`: its two hypotheses are equivalent to uniform `¬ PEqNP40`, which is equivalent to (and implies) its own stated conclusion `P encCNF ≠ NP encCNF` (`conditional45_hypotheses_equivalent_to_conclusion_uniform`, `conditional45_hypotheses_iff_conclusion_only`). No third hypothesis hides in `p_vs_NP_conditional45`.
- **NO unconditional proof or refutation** of `PEqNP40`, `ValiantReceiptAbsence36`, `PPEqP43`, `hAbs ∧ hPP`, or `¬(hAbs ∧ hPP)` is possible or claimed; none of them is smuggled as a hypothesis of an unconditional theorem. Every theorem in `FrontierConjunction112.lean` is either a relation between these uninhabited Props or a conditional statement whose hypothesis is explicitly one of them.

## Proved theorem statements (all in `FrontierTierC.Conjunction112`)

| theorem | statement | role |
|---|---|---|
| `closureGamma112` | `ClosureGamma112` (`:= TierC45.ClosureGamma45`) | [D] closure witness |
| `not_hAbs_iff_PPEqP43` | `¬ ValiantReceiptAbsence36 ↔ PPEqP43` | E1: from `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40` (`FrontierTierC40.lean:149`), classical `not_not`, `SharpPEqFP43 = SharpPSubsetFP40` (`FrontierTierC43.lean:120`), `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (`FrontierTierC45.lean:122`) |
| `not_hAbs_imp_hPP` | `¬ ValiantReceiptAbsence36 → (PEqNP40 → PPEqP43)` | excludes the `(F,F)` world |
| `hAbs_and_hPP_imp_not_PEqNP40` | `ValiantReceiptAbsence36 → (PEqNP40 → PPEqP43) → ¬ PEqNP40` | assume `PEqNP40`, apply `hPP`, convert via Lemma 17.7 to `SharpPSubsetFP40`, contradict `hAbs` |
| `not_PEqNP40_imp_hAbs_and_hPP` | `¬ PEqNP40 → ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)` | `hAbs` by contrapositive of `sharpPSubsetFP40_imp_pEqNP40` (`FrontierTierC40.lean:180`); `hPP` vacuous |
| `hAbs_and_hPP_iff_not_PEqNP40` | `(ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ ¬ PEqNP40` | **exact equivalence** |
| `not_hAbs_and_hPP_iff_PEqNP40` | `¬ (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ PEqNP40` | **classical negation; the shortcut is P = NP** |
| `not_PEqNP40_iff_P_ne_NP_encCNF112` | `¬ PEqNP40 ↔ P encCNF ≠ NP encCNF` | Cook–Levin globalization (`FrontierTierC40.lean:192`) |
| `not_PEqNP40_imp_P_ne_NP_encCNF112` | `¬ PEqNP40 → P encCNF ≠ NP encCNF` | uniform negation implies conditional45's conclusion |
| `conditional45_hypotheses_equivalent_to_conclusion_uniform` | `(ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ ¬ PEqNP40 ∧ P encCNF ≠ NP encCNF` | **hypotheses ↔ uniform negation ⇒ conclusion**; forward direction invokes `p_vs_NP_conditional45 h.1 h.2` |
| `conditional45_hypotheses_iff_conclusion_only` | `(ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ P encCNF ≠ NP encCNF` | composition: no weakening |

`ShortcutTarget112 : Prop := ¬ (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43))` is defined for booking only and never inhabited.

### Proof-chain detail

1. `not_hAbs_iff_PPEqP43`: `ValiantReceiptAbsence36 ↔ ¬ SharpPSubsetFP40` ⇒ `¬ ValiantReceiptAbsence36 ↔ ¬¬ SharpPSubsetFP40 ↔ SharpPSubsetFP40 = SharpPEqFP43 ↔ PPEqP43` (classical double-negation elimination; `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45.symm`).
2. `hAbs_and_hPP_imp_not_PEqNP40 hAbs hPP hN`: `hPP hN : PPEqP43` ⇒ `SharpPEqFP43` via Lemma 17.7 ⇒ definitionally `SharpPSubsetFP40` ⇒ `False` from `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs`.
3. `not_PEqNP40_imp_hAbs_and_hPP hNot`: `hS : SharpPSubsetFP40` ⇒ `PEqNP40` by `sharpPSubsetFP40_imp_pEqNP40` (Toda + oracle space) ⇒ contradiction with `hNot`, so `hAbs` via `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.2`; `hPP := fun hN => False.elim (hNot hN)`.
4. Conjunction equivalence and its classical negation: `not_hAbs_and_hPP_iff_PEqNP40` is `not_congr hAbs_and_hPP_iff_not_PEqNP40` followed by `not_not`, produced in Lean by `simp only [hAbs_and_hPP_iff_not_PEqNP40]` on `not_not`.
5. `conditional45_hypotheses_equivalent_to_conclusion_uniform`: forward maps `h` to `⟨hAbs_and_hPP_imp_not_PEqNP40 h.1 h.2, p_vs_NP_conditional45 h.1 h.2⟩`; reverse maps `⟨hNot, _⟩` to `not_PEqNP40_imp_hAbs_and_hPP hNot`. Hence `p_vs_NP_conditional45`'s hypotheses are exactly uniform `¬ PEqNP40`, and uniform `¬ PEqNP40 ↔ P encCNF ≠ NP encCNF` by `cookLevin_PEqNP40_iff_encCNF`.

## Four-world consistency check of the equivalence

Let `A := ValiantReceiptAbsence36` (`hAbs`), `B := PEqNP40 → PPEqP43` (`hPP`), `E := PEqNP40`. Kernel facts: (E1) `¬A ↔ PPEqP43`; (E2) `(A ∧ B) ↔ ¬E`; (E3) `¬(A ∧ B) ↔ E`.

| world | A (`hAbs`) | B (`hPP`) | `A ∧ B` | forced `E = PEqNP40` | forced `PPEqP43` | consistency |
|---|---|---|---|---|---|---|
| W1 | true | true | true | false (uniform `P ≠ NP`) | false (`PP ≠ P`, by E1) | **CONSISTENT**: `B` vacuous on false antecedent; `hAbs ∧ hPP` gives uniform `P ≠ NP` |
| W2 | true | false | false | true (`P = NP`) | false (`PP ≠ P`, by E1 and `¬B`) | **CONSISTENT**: `¬(A ∧ B)` holds via `¬B` while `A` holds; `P = NP` with `#P ≠ FP` / `PP ≠ P` is exactly the failure of the reduced open leg (external oracle corroboration only, not a kernel receipt) |
| W3 | false | true | false | true (`P = NP`) | true (`PP = P`, by E1) | **CONSISTENT**: `B` vacuous; `#P = FP` by Lemma 17.7 |
| W4 | false | false | false | — | true (forced by E1) | **INCONSISTENT**: `¬A` forces `PPEqP43`, hence `E → PPEqP43` is true; `B` cannot be false. Kernel-witnessed by `not_hAbs_imp_hPP` |

Consequences of the check: (i) `hAbs` alone does NOT decide `P` vs `NP` (it is true in both W1 and W2); (ii) `¬(hAbs ∧ hPP)` does NOT require `¬ hAbs` (W2 has `hAbs` true and `¬(hAbs ∧ hPP)` true); (iii) the only inconsistent assignment is `(¬hAbs, ¬hPP)`, excluded by E1. The kernel proves the equivalences and the exclusion of W4, but proves NO world actual: W1/W2/W3 remain uninhabited in `closure(Γ)`.

## Exact compile receipt ([A])

Command (workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`, serialized slot `-Owner conjunction-112`, fixed 3 × 180 s, no widening):

`powershell -NoProfile -ExecutionPolicy Bypass -File "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run -Owner conjunction-112 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierConjunction112.lean -o FrontierConjunction112.olean"`

- **Attempt 1: `EXIT=1`.** One error at `FrontierConjunction112.lean:103:4`: `Type mismatch` — `simpa only [SharpPEqFP43]` on `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45.1 (hPP hN)` left an unresolved universe metavariable `∀ (enc : ?m.11 ↪ List Bool) (f : ?m.11 → ℕ), ...` against expected `∀ (enc : α✝ ↪ List Bool) (f : α✝ → ℕ), ...`; plus one warning at line 138: `` `simp` already closes the goal `` (`linter.unnecessarySimpa`). 0 timeouts, `LEAN-REMAINING=0`; 4 of 11 named theorems carried `sorryAx` from the single error.
- **Attempt 2: `EXIT=0`.** Exact fixes: replaced the `simpa` coercion with `have hS : SharpPEqFP43 := lemma17_7_pp_eq_p_iff_sharpP_eq_FP45.1 (hPP hN)` and passed `hS` directly to `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs` (definitional unfolding of `SharpPEqFP43`); replaced `simpa only [cookLevin_PEqNP40_iff_encCNF]` with `simp only [cookLevin_PEqNP40_iff_encCNF]`. 0 errors, 0 warnings, 0 timeouts, `LEAN-REMAINING=0`; slot released (`build-1.lock`).
- Budget used: 2 of 3 attempts; **no refusal booked** (`refusal_runtime_budget_112` not triggered), tolerance NOT re-widened, no 3rd compile needed. `Get-Process lean` confirmed empty after the final attempt.
- Artifacts: `lean/FrontierConjunction112.lean` (8,088 bytes, 189 lines) and `lean/FrontierConjunction112.olean` (33,128 bytes).

## Axiom audit

All 11 `#print axioms` lines (verbatim from attempt 2), every one strictly within `[propext, Classical.choice, Quot.sound]`:

```
'FrontierTierC.Conjunction112.closureGamma112' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.not_hAbs_iff_PPEqP43' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.not_hAbs_imp_hPP' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.hAbs_and_hPP_imp_not_PEqNP40' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.not_PEqNP40_imp_hAbs_and_hPP' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.hAbs_and_hPP_iff_not_PEqNP40' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.not_hAbs_and_hPP_iff_PEqNP40' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.not_PEqNP40_iff_P_ne_NP_encCNF112' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.not_PEqNP40_imp_P_ne_NP_encCNF112' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.conditional45_hypotheses_equivalent_to_conclusion_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierTierC.Conjunction112.conditional45_hypotheses_iff_conclusion_only' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Source-level constant audit (`Select-String` over `FrontierConjunction112.lean` for `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`): 0 matches. 0 `sorryAx` in any axiom printout. Sole in-repo import: `FrontierTierC45`.

## Between-room moves ([B], [C]) and no-receipt / no-crossing statement

- **[A] sliderule / how tolerance:** fixed 3 × 180 s in advance under serialized `-Owner conjunction-112`; attempt 1's localized type error fixed in one step; attempt 2 `EXIT=0`; no re-widening, no 4th compile.
- **[B] Monty-Hall fractional coverage:** search only, never a proof obligation; 2 attempts, 1 localized error, no fractional-coverage claim.
- **[C] two independent moves on the compound residue:** (i) UNBUNDLE into named errors E1 (`¬ hAbs ↔ PP = P`), forward (`hAbs ∧ hPP → ¬ PEqNP40`), reverse (`¬ PEqNP40 → hAbs ∧ hPP`), and the `(F,F)` exclusion (`not_hAbs_imp_hPP`); (ii) IMPORT-OR-ABSENCE: import exact tierc_40/43/45 + cslib receipts verbatim, book the reduced open leg and `hAbs`, never inhabit them. No new primitive, no new closure atom, no renamed theorem re-issued.
- **[D] unclosed universe / compound-of-∞:** `ClosureGamma112` declared as a formal condition per room; nothing asserted outside it.

**NO-RECEIPT / NO-CROSSING:** This room delivers an equivalence receipt ONLY. It does NOT deliver `PEqNP40`, `¬ PEqNP40`, `ValiantReceiptAbsence36`, `¬ ValiantReceiptAbsence36`, `PPEqP43`, `¬ PPEqP43`, `hAbs ∧ hPP`, or `¬(hAbs ∧ hPP)` as a theorem; there is no crossing from the conditional tierc_45 synthesis to an unconditional complexity-class separation or collapse. No existing file edited, 0 git commands, no `REMAINING_TASKS.md` touch. The ledger companion is `papers/conjunction_112.json`.
