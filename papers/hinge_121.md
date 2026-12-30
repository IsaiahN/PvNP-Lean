# ROOM hinge_121 — code-level self-reducibility of CNF syntax: tautological-variable padding and canonical-prefix Shannon descent against `OrderPredicate110` / `PPSubsetPCeqP48` (kernel-graded)

MODE: grounded. User direction (verbatim): **"work on 1-3"**; item 3 = Gap 1 directly, a genuinely NEW non-relativizing counting/order technique to inhabit `OrderPredicate110` / `PPSubsetPCeqP48` ≡ `thresholdComparisonEQ49`. This room attempts **two genuinely new, mutually distinct C14 non-black-box mechanisms** on the actual clause/variable syntax of `CNF ℕ` under `encCNF` / `SharpSAT`, explicitly distinct from the excluded `nonrel_118` (GapP sign / arithmetization, uniform diagonalization, counting-fiber transfer), `unlimited_108` (equality-only binary search), and `boundary_117` (field-native translation protocol). Sole authored in-repo import in both batches: `FrontierBoundary117_b02`. Fixed sliderule [A]: **3 × 180 s per batch, 2 batches declared before first compile**, serialized slot `-Owner hinge-121`; no re-widening. Batch b01 was refused at 3/3 with `refusal_runtime_budget_121_b01`; batch b02 is kernel grade (`EXIT=0` at attempts 2/3 and 3/3, 38/38 trio-only, 0 `sorryAx`). **0 landmark faces advanced.** Closure declared as a formal condition per room ([D]): `closure(Γ121) := closure(Γ121B) := FrontierBoundary117_b02.ClosureGamma117b02`, witnessed by `closureGamma121` (b01 source) and `closureGamma121B` (b02 receipt) with no added constant and no hypothesis; the universe outside it is unclosed, a compound of ∞. **0 git commands, 0 edits to existing files, no `REMAINING_TASKS.md` touch**, no unconditional P=NP or P≠NP claim.

```
DECIDES:     whether two code-level, syntax-driven self-reducibility mechanisms
             on CNF Nat — (M1) tautological-variable padding with exact 2^m
             count amplification and (M2) canonical-prefix Shannon descent via
             SharpSAT.verifier / SharpSAT.isFirst — can convert exact #SAT
             counting into the fixed-degree granularity-1 additive-0 Set.univ
             order predicate OrderPredicate110 (equivalently
             PPSubsetPCeqP48 / thresholdComparisonEQ49). NO landmark was
             advanced: M1 is stopped at the kernel-checked
             `padding_ladder_no_halving121` (padding-equality queries reduce
             to ordinary equality queries and cannot halve the count range),
             and M2 is stopped at `canonical_shannon_needs_count121` (the
             syntax descent carries an exact false-branch sub-count). b01 was
             refused at 3/3 (`refusal_runtime_budget_121_b01`, exact single
             remaining error `FrontierHinge121_b01.lean:375:15: invalid 'by'
             tactic, expected type has not been provided`); repaired M1 plus
             M2 are kernel-graded in `FrontierHinge121_b02.olean` (38/38
             `#print axioms` strictly within `[propext, Classical.choice,
             Quot.sound]`, 0 `sorryAx`). Proved: exact syntax-padding
             count-doubling `sharpSAT_padTautAt121` and iteration
             `sharpSAT_padTautIter121`, restricted padded-fiber order
             `paddedFiberOrder121_correct`, exact canonical-prefix split
             `canonical_shannon_split121`, non-first-occurrence pruning
             `canonical_nonFirst_zero_branch121` and count conservation
             `canonical_nonFirst_conserves_count121`, equality-cancellation
             and padding-ladder adversary, and Theorem 58.2 full-read floors
             for both mechanisms. CROSSES = 0; REACHABILITY(hAbs, hPP) = 0;
             0 landmark faces advanced.
HOURS:       Fixed sliderule [A]: 3 x 180 s per batch, 2 batches declared
             before first compile, serialized slot -Owner hinge-121, sole
             in-repo import FrontierBoundary117_b02. b01: 3/3 compiles,
             all EXIT=1, refusal booked `refusal_runtime_budget_121_b01`,
             no b01.olean, no 4th compile. b02: attempt 1/3 EXIT=1 (3 M2
             errors), attempt 2/3 EXIT=0 (38/38 trio-only, 0 sorryAx, 0
             warnings), attempt 3/3 EXIT=0 verification recompile (38/38
             trio-only, 0 sorryAx, 0 warnings); slot build-1.lock released
             after every attempt; Get-Process lean empty at end. Cone read:
             `FrontierBoundary117_b02.lean` (sole import),
             `FrontierThreshold110.lean:70` (`OrderPredicate110`), :164
             (`OrderPredicate110 ↔ PPEqP43`), :486
             (`eqOnly_adversary_no_halving`),
             `FrontierTierC49.lean:117` (`exists_cnfOfCount49`),
             `CslibFrontier/Computability/Complexity/AcceptCount.lean:46/83`
             (`acceptCount`, `acceptCount_add`),
             `CslibFrontier/Computability/Complexity/Problems/SharpSAT.lean:69/84/89/94/113`
             (`SharpSAT`, `isFirst`, `canonical`, `verifier`,
             `acceptCount_verifier`),
             `CslibFrontier/Logics/Propositional/CNF/ModelCount.lean:214/224/245`
             (`CNF.extendAssignment`, `CNF.modelCount`,
             `CNF.modelCount_eq_card_filter`),
             `CslibFrontier/Logics/Propositional/CNF.lean:67/150/170`
             (`CNF`, `CNF.vars`, `CNF.mem_vars`),
             `papers/face_census_103.md:66-71` (corrected four worlds).
             Literature obstructions read (never imported as axioms):
             Green 1993 / Rothe 1999 Thm 4.12
             `PP^A ⊄ P^{C_=P^A}`, Beigel 1994 ODD-MAX-BIT lower bound.
PRIOR CASE:  `papers/threshold_110.md` / `FrontierThreshold110.lean:70`
             (`OrderPredicate110`, fixed target);
             `papers/boundary_117.md` / `FrontierBoundary117_b02.lean:244`
             (`CrossesZeroCondition117b02` protocol-relative condition,
             :291 `CrossingTechnique117b02 := OrderPredicate110`);
             `papers/nonrel_118.md` (excluded GapP-sign / diagonalization /
             fiber-transfer mechanisms and their exact failing terms);
             `papers/unlimited_108.md` (equality-only binary search);
             `papers/face_census_103.md:66-71` (corrected shadow profile).
             No prior room has proved a syntax-level tautological-variable
             count-doubling identity or a canonical-prefix Shannon split in
             our currency, nor kernel-checked their exact order-gap terms.
ANALOGUE:    The typed bond is `CNF SYNTAX (C14 CODE-LEVEL) → COUNT
             AMPLIFICATION / PREFIX BRANCHING`:
             `[tautClause121 v in C's clause list; v fresh in C.vars]` ≡
             `[exact 2-fold count doubling]`, and
             `[SharpSAT.isFirst on encCNF's first-occurrence variable order]`
             ≡ `[exact 0/1 pruning of canonical certificate trie branches]`
             → `[attempted deterministic order predicate]`. Effects travel
             inside `closure(Γ121B)` (exact identities, substrate witnesses,
             adversary and price floors travel); causes do not (no degree-`k`
             deterministic order evaluator is produced).
             `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`: `[syntax]` does
             not exchange for `[order]` or `[deterministic evaluator]`;
             `[bits]` and `[actions]` are in different units and are never
             summed. A relativizing counting-to-order construction is ruled
             out by Green 1993 / Rothe 1999 and Beigel's ODD-MAX-BIT bound,
             so substrate-specific code leverage is necessary — and exactly
             where both mechanisms stop.
LIMIT:       closure-relative finding only ([D]). `OrderPredicate110`,
             `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k`,
             `ExactCertShape k`, `SharpPSubsetFP40`, `hAbs`, and `hPP` remain
             uninhabited formal conditions on `closure(Γ121)` /
             `closure(Γ121B)`; none is used as a hypothesis of any claimed
             unconditional bridge. `paddedFiberOrder121_correct` (unary
             padding length) and `canonical_nonFirst_conserves_count121`
             are restricted-fiber theorems, NOT `Set.univ` and NOT
             landmarks. Price is stated in separate `[bits]`/`[actions]` over
             Theorem 58.2's `N = 2^n` full-read floor. `CROSSES = 0`,
             `REACHABILITY(hAbs, hPP) = 0`, 0 landmark faces advanced.
             No unconditional P=NP and no unconditional P≠NP claim.
```

## Verbatim between-room questions

> [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
> [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
> [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
> [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

## Before-room closure declaration ([D])

`ClosureGamma121 := FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49` in b01 (refused source) and `ClosureGamma121B := FrontierBoundary117_b02.ClosureGamma117b02` in b02 (kernel-receipted witness `closureGamma121B`), with no hypothesis and no added constant. Declared as a formal condition per room; the unclosed universe / compound-of-∞ outside it is not asserted. `hAbs`, `hPP`, `OrderPredicate110`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k` and `ExactCertShape k` are NEVER inhabited and NEVER used as hypotheses.

## 1. Fixed target and tolerance [A] (never widened)

`OrderPredicate110` (`lean/FrontierThreshold110.lean:70`):

```lean
∃ k : ℕ, ∃ D : CNF ℕ × ℕ → Bool,
  ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
  ∀ C : CNF ℕ, ∀ q : ℕ, D (C, q) = true ↔ q ≤ SharpSAT C
```

Granularity 1, additive 0, `Set.univ`, fixed polynomial degree `k`, separate `[bits]`/`[actions]` over Theorem 58.2 `N = 2^n` full-read floor. `FrontierThreshold110.lean:164` proves `OrderPredicate110 ↔ PPEqP43` and `:151` proves `OrderPredicate110 ↔ ∃ k, HalfCertShape k`; `FrontierTierC49.lean:232` proves `PPSubsetPCeqP48 ↔ thresholdComparisonEQ49`. Any inhabitant of `OrderPredicate110`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k`, `hAbs` or `hPP` is a first-class landmark. **None was inhabited.** Tolerance was never re-widened; `refusal_runtime_budget_121_b01` was booked on b01's 3rd/3rd failed attempt, with no 4th compile.

## 2. New mechanisms, non-relativization justification, and exact kernel-checked failing terms

Machine-readable mechanism ledger: `papers/hinge_121.json`. Both mechanisms are field-native (authored from CNF syntax, no field import), mutually distinct from every excluded room mechanism, and kernel-graded in `lean/FrontierHinge121_b02.olean`.

### Mechanism M1 — Code-level tautological-variable padding (`FrontierHinge121_b02.lean`, section `MechanismM1_SyntaxPadding`)

**Construction attempted.** Define on `CNF ℕ`'s own clause list `tautClause121 v := [(v, false), (v, true)]` and `padTautAt121 C v := C ++ [tautClause121 v]`. The clause is a tautology (`eval_tautClause121`), so evaluation is unchanged (`eval_padTautAt121`), while `vars_padTautAt121` gives `(padTautAt121 C v).vars = C.vars ++ [v, v]`. When `v` is absent from `C.vars`, a bijection `(C.vars.toFinset → Bool) × Bool ≃` satisfying assignments of the padded CNF proves exact doubling via `CNF.modelCount_eq_card_filter`:

- `sharpSAT_padTautAt121 : v ∉ C.vars → SharpSAT (padTautAt121 C v) = 2 * SharpSAT C` (granularity 1, additive 0);
- `padTautIter121 C m` iterates along the provably fresh ladder `padBase121 C + i` (`padTautIter121_fresh`), giving `sharpSAT_padTautIter121 : SharpSAT (padTautIter121 C m) = 2^m * SharpSAT C`;
- `paddedFiberOrder121_correct` + `paddedFiberOrder121_deg` give an exact degree-`k` order decider on the padded parsimonious fiber (padding length in unary, matching syntax length): **honest restricted progress, NOT `Set.univ`, NOT a landmark**.

**Why this is genuinely non-relativizing (exact property an oracle lacks).** The amplification is gated by `padTautAt121_freshness_signal : v ∉ C.vars ↔ (padTautAt121 C v).vars.toFinset.card = C.vars.toFinset.card + 1` — a property of the *occurring-variable list of the actual CNF syntax*. An arbitrary oracle (an equality oracle `C_=P^A`, or `EQMemP48`'s count-equality decider) exposes no clause list, no `CNF.vars`, and no fresh-variable test on which to insert a tautological clause; there is no oracle-relative analogue of `padTautAt121`. Green 1993 / Rothe 1999 `PP^A ⊄ P^{C_=P^A}` and Beigel's ODD-MAX-BIT lower bound rule out any relativizing counting-to-order construction, which is precisely why the only possible escape must be this kind of code-level leverage — and why M1's syntax-specific doubling is the right place to test the gap.

**Exact kernel-checked failing term.** `padding_ladder_equality_cancels121 : 2^t * s = 2^t * s' ↔ s = s'`, `padding_ladder_order_cancels121 : 2^t * q ≤ 2^t * K ↔ q ≤ K`, and `padding_ladder_no_halving121`: any degree-`k` strategy issuing a polynomial list `Q` of padded equality queries `2^t * s = K` (equality against `SharpSAT (padTautIter121 C t)` targets) yields a decider determined by those answers that provably cannot decide `lo + 2^(j-1) ≤ s` on `[lo, lo + 2^j)` once `Q.length + 2 ≤ 2^(j-1)`. Proof: `paddedTargets121` projects divisible padded queries to ordinary equality targets (`length_paddedTargets121_le`, `padded_equality_iff_of_dvd121`) and invokes `eqOnly_adversary_no_halving` (`FrontierThreshold110.lean:486`). **Syntax-level doubling cancels under exact equality; it supplies no new order signal.** `padding_ladder_full_read_floor121` pairs this with `exists_cnfOfCount49` (`FrontierTierC49.lean:117`) to show the count is unbounded (Theorem 58.2 `N = 2^n` floor).

### Mechanism M2 — Canonical-prefix Shannon descent on `SharpSAT.verifier` (`FrontierHinge121_b02.lean`, section `MechanismM2_CanonicalShannonDescent`)

**Construction attempted.** Use the code-level counting verifier `SharpSAT.verifier` and `acceptCount_add` (`AcceptCount.lean:83`) to split the canonical certificate trie at its first bit: `suffixVerifier121 b (C, w) := SharpSAT.verifier (C, b :: w)`, `suffixCount121 C b n := acceptCount (suffixVerifier121 b) C n`, with the exact identity `canonical_shannon_split121 : acceptCount SharpSAT.verifier C (n+1) = suffixCount121 C false n + suffixCount121 C true n` (granularity 1, additive 0, via `Equiv.funUnique (Fin 1) Bool`, `Fintype.sum_bool`, `ofFn_fin_one_append121`). The goal is a deterministic descent on the syntax-indexed trie whose branching skeleton is fixed by `SharpSAT.isFirst` on `C.vars` rather than by an oracle.

**Why this is genuinely non-relativizing (exact property an oracle lacks).** `canonical_nonFirst_zero_branch121 : SharpSAT.isFirst C 0 = false → suffixCount121 C true n = 0`, proved from `SharpSAT.canonical_eq_true_iff`, says that the `true` branch is pruned exactly when bit 0 is not a first-occurrence position of a variable in `C.vars`. This first-occurrence syntax order is the substrate-specific feature making `SharpSAT.acceptCount_verifier` multiplicity-1; `canonical_nonFirst_conserves_count121` shows count conservation on the surviving branch. No oracle supplies `isFirst` or a first-occurrence certificate order, so this pruning is unavailable to the `PP^A ⊄ P^{C_=P^A}` / ODD-MAX-BIT oracle worlds.

**Exact kernel-checked failing term.** `canonical_shannon_needs_count121`:

```lean
q ≤ SharpSAT C ↔
  q ≤ suffixCount121 C false n ∨
  q - suffixCount121 C false n ≤ suffixCount121 C true n
```

for `(encCNF C).length = n + 1`. The deterministic descent carries the exact false-branch count `suffixCount121 C false n` as its state: the recursion is **count-driven, not order-driven**. Combined with `canonical_shannon_equality_failing_term121` (inheriting `padding_ladder_no_halving121`), equality-only information at the syntax trie's nodes cannot halve the count range. `canonical_shannon_full_read_floor121` gives the exact `2^|encCNF C|` leaf count against unbounded `SharpSAT C`.

**Unbundle-vs-import ([C]) is applied as two independent moves.** Unbundle the compound residue into (i) the exact syntax-level identities (PROVED: count doubling, exact prefix split, non-first pruning) and (ii) the missing deterministic `Set.univ` sign/order evaluator (NOT supplied, blocked at the two named failing terms). Import-or-absence keeps `FrontierBoundary117_b02`'s receipts verbatim and refuses to inhabit any named atom; no field import was made and no tolerance turn occurred.

## 3. Exact compile receipts ([A])

Declared before attempt 1 (no widening, serialized slot `-Owner hinge-121`, sole authored in-repo import `FrontierBoundary117_b02`, 3 × 180 s per batch, 2 batches):

`powershell -NoProfile -ExecutionPolicy Bypass -File "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run -Owner hinge-121 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierHinge121_b01.lean -o FrontierHinge121_b01.olean"`

(and identically with `FrontierHinge121_b02.lean` / `.olean` for b02).

| batch | attempt | EXIT | receipt / exact errors |
|---|---:|---:|---|
| `b01` | 1/3 | **1** | Multiple errors: 4 unsolved `hf`/`hP` goals in `sharpSAT_padTautAt121`; `change` failures at `:240`, `:265` (`List.range (m+1)` not defeq to `List.range m ++ [m]`); 200000-heartbeat timeout at `:283` (`fun_prop`); `rfl` failure at `:303`; `Nat.mul_div_right` rewrite failure at `:338`; `omega` failures at `:355`, `:357`; `List.mem_filterMap` goal at `:387`; divisibility witness orientation at `:395`, `:398`; unknown `unboundedSharpSAT101` at `:410` (outside the `FrontierBoundary117_b02` cone). |
| `b01` | 2/3 | **1** | 6 errors after repairs: `rfl` on `p.1 ⟨u,huF⟩ = C.extendAssignment p.1 u` (`:189`); `dif_pos` on non-dependent `if` (`:194`); `binary_two_pow` expects `encUnary` exponent, not `encNat` (`:300`); `binary_le` operand order (`:301`); `Nat.mul_div_right` orientation (`:350`); `simpa` using `ih` in `length_paddedTargets121_le` (`:375`). |
| `b01` | 3/3 | **1** | **ONE remaining error**: `FrontierHinge121_b01.lean:375:15: error: invalid 'by' tactic, expected type has not been provided`. `refusal_runtime_budget_121_b01` booked; no 4th compile; `FrontierHinge121_b01.olean` does not exist. Its `#print axioms` lines containing `sorryAx` are Lean error-recovery artifacts of a failed compile, **NOT kernel receipts**; repaired M1 is kernel-graded in b02. |
| `b02` | 1/3 | **1** | 3 M2 errors: `Fintype.sum_bool` order (`true + false`) at `:424`; `hver.2` invalid projection on a Bool equality at `:441`; `.symm` orientation of `SharpSAT.acceptCount_verifier` at `:496`. M1 already clean (trio-only prints). |
| `b02` | 2/3 | **0** | 0 errors, 0 warnings, 0 timeouts; **38/38 `#print axioms` within `[propext, Classical.choice, Quot.sound]`**, 0 `sorryAx`; slot released (`build-1.lock`). |
| `b02` | 3/3 | **0** | Verification recompile: 0 errors, 0 warnings, 0 timeouts; **38/38 `#print axioms` within `[propext, Classical.choice, Quot.sound]`**, 0 `sorryAx`; slot released (`build-1.lock`); `Get-Process lean` empty. |

Budget used: 3/3 b01 + 3/3 b02 = 6 compiles of 6 declared; 1 refusal booked (`refusal_runtime_budget_121_b01`), 0 tolerance turns, no 4th compile of any batch.

Artifacts:
- `lean/FrontierHinge121_b01.lean` (20,485 bytes; refused source, **no `.olean`**, not a kernel receipt).
- `lean/FrontierHinge121_b02.lean` (23,243 bytes, 575 lines) + `lean/FrontierHinge121_b02.olean` (541,464 bytes; **kernel grade**).
- `papers/hinge_121.md`, `papers/hinge_121.json`.

## 4. Axiom audit (verbatim from `b02` attempt 2/3, confirmed identical at 3/3)

```
'FrontierHinge121_b02.closureGamma121B' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.tautClause121' does not depend on any axioms
'FrontierHinge121_b02.padTautAt121' does not depend on any axioms
'FrontierHinge121_b02.eval_tautClause121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.eval_padTautAt121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.vars_padTautAt121' depends on axioms: [propext]
'FrontierHinge121_b02.padTautAt121_freshness_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.mem_lt_sum_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.padBase121' depends on axioms: [propext]
'FrontierHinge121_b02.lt_padBase121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.sharpSAT_padTautAt121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.padTautIter121' depends on axioms: [propext]
'FrontierHinge121_b02.padTautIter121_succ' depends on axioms: [propext, Quot.sound]
'FrontierHinge121_b02.vars_padTautIter121_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.padTautIter121_fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.sharpSAT_padTautIter121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.paddedFiberOrder121' depends on axioms: [propext]
'FrontierHinge121_b02.paddedFiberOrder121_polyTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.paddedFiberOrder121_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.paddedFiberOrder121_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.padding_ladder_equality_cancels121' depends on axioms: [propext]
'FrontierHinge121_b02.padding_ladder_order_cancels121' depends on axioms: [propext]
'FrontierHinge121_b02.padded_equality_iff_of_dvd121' depends on axioms: [propext]
'FrontierHinge121_b02.paddedTargets121' depends on axioms: [propext]
'FrontierHinge121_b02.paddedTargets121_cons' depends on axioms: [propext]
'FrontierHinge121_b02.length_paddedTargets121_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.padding_ladder_no_halving121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.padding_ladder_full_read_floor121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.suffixVerifier121' depends on axioms: [propext, Classical.choice]
'FrontierHinge121_b02.suffixCount121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.ofFn_fin_one_append121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.canonical_shannon_split121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.canonical_nonFirst_zero_branch121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.canonical_shannon_needs_count121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.canonical_nonFirst_conserves_count121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.canonical_shannon_full_read_floor121' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierHinge121_b02.canonical_shannon_equality_failing_term121' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FrontierHinge121_b02.hinge121_nonbridge_ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
```

38/38 prints strictly within `[propext, Classical.choice, Quot.sound]`; **0 `sorryAx`**; 7 axiom-free prints. Source-level lexical audit over both `.lean` files excluding `#print axioms` and header comments: **0 `sorry`, 0 `sorryAx`, 0 `admit`, 0 `axiom`, 0 `native_decide`**. Sole authored in-repo import: `FrontierBoundary117_b02`.

## 5. Price (Theorem 58.2 full-read floor, separate currencies)

- **`[bits]`**: `padBase121 C + m` fresh-variable addresses (`padding_ladder_full_read_floor121`); `(encCNF C).length` canonical certificate bits (`canonical_shannon_full_read_floor121`); `paddedFiberOrder121` uses unary padding length `t`, matching syntax length.
- **`[actions]`**: `2^m` syntactic padding doublings / `Q.length` padded equality queries (`padding_ladder_no_halving121`); `2^(encCNF C).length` canonical trie leaves (`canonical_shannon_full_read_floor121`).
- **`[count]`**: `SharpSAT C`, granularity 1, additive 0 (`sharpSAT_padTautAt121`, `canonical_shannon_split121`).
- **`[precision]`**: `0` throughout (no tolerance widening [A]).
- **No sum of currencies** (Fig 12 :125-126; room 66 `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`).
- **Theorem 58.2 `N = 2^n` full-read floor**: `FrontierTierC49.exists_cnfOfCount49` yields counts exceeding any `w` in both mechanisms.

## 6. Four-world shadow profile (CORRECTED — `papers/face_census_103.md:66-71`)

| World | Governing separation | `hAbs` | `hPP` | Effect on M1 / M2 |
|---|---|---|---|---|
| Beigel 1994 all-purpose oracle | `P^{NP^A} ⊄ PP^A` ⇒ `P^A ≠ NP^A`, `PP^A ≠ P^A` | TRUE | **TRUE (vacuous)** | `OrderPredicate110` fails; no relativizing sign-sum or padding ladder supplies order. |
| PSPACE-complete oracle | `P^A = NP^A = PSPACE^A`, `#P^A ⊆ FP^A` | FALSE | TRUE | Exact count available relative to oracle, but no code-level `CNF.vars` freshness / `isFirst` structure is guaranteed by relativization. |
| folklore oracle | `P^A = NP^A`, `PP^A ≠ P^A` | TRUE | **FALSE (non-vacuous)** | `OrderPredicate110` fails; M1/M2 substrate specificity is exactly what a relativizing method lacks. |
| Green 1993 / Rothe 1999 | `PP^A ⊄ P^{C_=P^A}` ⇒ `PP^A ≠ P^A` | TRUE | depends on `P^A =? NP^A` | Kills the *bridge* and equality-ladder transfer; matches `padding_ladder_no_halving121` / `canonical_shannon_equality_failing_term121`. |

Governing relation (`face_census_103.md:73`): `hAbs ∧ hPP ↔ ¬ PEqNP40`; no oracle falsifies both faces. **No world is claimed to hold inside `closure(Γ121)` / `closure(Γ121B)`** ([D]). All four rows agree that no kernel-receipted degree-`k` deterministic `Set.univ` order predicate was produced in this room.

## 7. Full 16-figure verbatim compliance (13 figures + Fig 14 + Operators + Symbols)

| row | governing line (verbatim, `Fig N :line`) | independent application in `hinge_121` |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | Two mechanisms indexed by their named failing terms (`padding_ladder_no_halving121`, `canonical_shannon_needs_count121`) in §2 and `papers/hinge_121.json`; ground = exact `EXIT` / attempt index / 38-of-38 trio-only / `0 sorryAx` receipts and named Lean theorems, never [B] coverage counts or an aggregate "non-relativization score". |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome." ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Anchors = `CNF.modelCount_eq_card_filter`, `CNF.vars`, `SharpSAT.acceptCount_verifier`, `SharpSAT.canonical_eq_true_iff`, `acceptCount_add`, `eqOnly_adversary_no_halving`, `exists_cnfOfCount49`, and `FrontierHinge121_b02.olean`; Green/Rothe and Beigel are read from a separate published evidence pool, never imported as axioms. [B] mechanism-candidate coverage is a search filter, never an anchor. |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can." | Dependency chain: `FrontierBoundary117_b02` → syntax padding / canonical prefix split → exact failing term. M1: `vars_padTautAt121` → `sharpSAT_padTautAt121` → `sharpSAT_padTautIter121` → `padding_ladder_no_halving121`. M2: `acceptCount_add` → `canonical_shannon_split121` → `canonical_shannon_needs_count121`. No claim above the break (no `Set.univ` order decider). |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Same granularity-1 `#SAT` target across M1 and M2; actors/currency/anchor change (tautological clause and `CNF.vars.toFinset` freshness vs canonical certificate trie and `SharpSAT.isFirst`). Round trip = 38/38 `#print axioms` receipt and the separate `[bits]`/`[actions]` price ledger. |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | Every mechanism term is an ordinary declared Lean constant (`padTautAt121`, `sharpSAT_padTautAt121`, `paddedFiberOrder121`, `suffixVerifier121`, `suffixCount121`, `canonical_shannon_split121`); `OrderPredicate110`, `PPSubsetPCeqP48`, `HalfCertShape k`, `hAbs`, `hPP` remain unpaid ordinary terms, never settled here. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :29 "inward: is our representation adequate to hold it? The instrument extends access. Fails by refining forever on an axis that cannot carry it. Sharpen in our own terms." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." ; :42 "What is recorded only grows. What is reachable is derived, and it can fall." ; :43 "something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not." | **GOVERNING SHAPE RULE:** effects travel, causes do not. Exact syntax-doubling identity, canonical-prefix split, restricted-fiber order and substrate witnesses are minted inside `closure(Γ121B)` as outward-effect receipts; 0 atoms added, 0 atoms imported, `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | `hinge_121` differs from `boundary_117` (protocol-relative `CROSSES = 0`), `threshold_110` (lattice / equality-vs-order gap), and `nonrel_118` (GapP sign, diagonalization, fiber transfer) exactly as their residuals demand: two new syntax-level mechanisms and their kernel-checked failing terms. |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | All verdicts formal on `closure(Γ121)` / `closure(Γ121B)` ([D]); `CROSSES = 0` is closure-relative, not a proof that no external frame holds `OrderPredicate110`. Blocking M1/M2 is a failed construction, not a refutation of `OrderPredicate110`. |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :30 "your words are borrowed too, so describe the effect" ; :31 "rather than the cause" ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] UNBUNDLE and IMPORT stay independent: unbundle into (i) exact syntax identities (PROVED) and (ii) missing deterministic `Set.univ` order evaluator (NOT supplied). [B] mechanism-candidate coverage is a filter; the 38 kernel-checked theorems are the witnesses. |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | Fixed `3 × 180 s` × 2 batches sliderule, `ClosureGamma121`/`ClosureGamma121B`, `tautClause121`, `padBase121`, `paddedTargets121`, `suffixVerifier121`, `suffixCount121`, and the JSON mechanism-ledger schema are authored conventions; none yields an unconditional P=NP or P≠NP verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = `CNF ℕ`, `CNF.vars`, `CNF.modelCount_eq_card_filter`, `SharpSAT.verifier`/`canonical`/`isFirst`/`acceptCount_verifier`, `acceptCount_add`, `encCNF`/`encNat`/`encUnary`/`encBool`, `ComputableInPolyDeg`, `exists_cnfOfCount49`; `paddedFiberOrder121_correct` and `canonical_nonFirst_conserves_count121` prove wiring on restricted fibers only, never `Set.univ` capability. |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | Typed bond `CNF SYNTAX (C14 CODE-LEVEL) → COUNT AMPLIFICATION / PREFIX BRANCHING`, not an `EXCHANGEABLE-CURRENCY-BOND66`: `padTautAt121` (evaluation invariance) and `sharpSAT_padTautAt121` (count doubling) are bond isomers invisible in CNF syntax and decisive in behavior; `suffixVerifier121` (single-bit branch) and `canonical_shannon_split121` (exact count split) are likewise isomers. Separate `[bits] = padBase121 C + m / (encCNF C).length / unary t`, `[actions] = 2^m / Q.length / 2^(encCNF C).length`, `[count] = SharpSAT C`, `[precision] = 0`, no sum. |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | All six Figure-13 atoms remain in the ledger while `REACHABILITY(hAbs, hPP) = 0` and `CROSSES = 0`; reported explicitly via `padding_ladder_no_halving121` and `canonical_shannon_needs_count121` and the 0-landmark verdict, not silence. |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Padding-amplification reading (`sharpSAT_padTautIter121`, `padding_ladder_no_halving121`), canonical-trie reading (`canonical_shannon_split121`, `canonical_shannon_needs_count121`), restricted-order reading (`paddedFiberOrder121_correct`), and price reading (`padding_ladder_full_read_floor121`, `canonical_shannon_full_read_floor121`) stay separate; `papers/hinge_121.json` + this paper keep full lineage to `FrontierBoundary117_b02`, `FrontierThreshold110`, `FrontierTierC49`, `CslibFrontier` `SharpSAT.lean` / `AcceptCount.lean` / `CNF/ModelCount.lean`, and published Green/Rothe/Beigel separations. |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `→` (fresh clause to doubled count; prefix bit to branch sum), `≡` (same granularity-1 `#SAT` target across M1/M2), `=` (exact count and cardinality identities, no `⋛` slack), `¬` (no degree-`k` `Set.univ` order evaluator produced; `CROSSES = 0`). Price of the missing C14/C40/C46 order bond is the `2^m` / `Q.length` / `2^|encCNF C|` full-read floor against unbounded `SharpSAT C`. |
| Symbols table | currency separation and closure/reach notation | `[bits] = padBase121 C + m / (encCNF C).length / unary t`, `[actions] = 2^m / Q.length / 2^(encCNF C).length`, `[count] = SharpSAT C`, `[precision] = 0`; `closure(Γ121)`, `closure(Γ121B)`, `SUPPORT × REACHABILITY × NOVELTY = 0`, `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`, 1 refusal booked (`refusal_runtime_budget_121_b01`). |

## 8. Guard, shape rule and five-failures audit

- **Guard:** `SUPPORT = 1` (both mechanisms are anchored to named kernel receipts: `CNF.modelCount_eq_card_filter`, `CNF.vars`, `SharpSAT.acceptCount_verifier`, `SharpSAT.canonical_eq_true_iff`, `acceptCount_add`, `eqOnly_adversary_no_halving`, `exists_cnfOfCount49`), `NOVELTY = 1` relative to `atoms(Γ117)` (first kernel-graded syntax-padding count-doubling identity and canonical-prefix Shannon split ledger in our currency), `REACHABILITY(hAbs, hPP) = 0` ⇒ `SUPPORT × REACHABILITY × NOVELTY = 0` → `PROPOSAL / INERTNESS`, `CROSSES = 0`. Fixed sliderule [A] declared before attempt 1; b01 refused at 3/3 (`refusal_runtime_budget_121_b01`), b02 `EXIT=0` at 2/3 and 3/3, no tolerance re-widening; [B] coverage is a search/filter diagnostic only and never a proof obligation; [C] `UNBUNDLE` and `IMPORT` remain independent moves; [D] every verdict is formal on `closure(Γ121)` / `closure(Γ121B)` only. **0 git commands, 0 edits to existing files, no `REMAINING_TASKS.md` touch.**
- **Shape rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Field vocabulary is free (`tautClause121`, `padTautAt121`, `padTautIter121`, `paddedFiberOrder121`, `paddedTargets121`, `suffixVerifier121`, `suffixCount121`); the required **shape** is fixed: granularity 1, zero additive slack, half-width `< 1` at `2^(n−1)`, fixed cost index `k`, `Set.univ`, separate `[bits]`/`[actions]`/`[count]`/`[precision]`, C1..C49 (in particular C1/C3/C14/C40/C46/C49), Theorem 58.2 / Cor 58.3 and S1/S2 shadow survival. **Room 66 bond separation (verbatim names):** `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` (`papers/watson_currency_exchange_bond_66.md` :110-160, :172); `+`, `∥`, `≡`, `→`, `⇒`, `−`, `⋛` are not interchangeable (Fig 12 :46).

**Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415; Fig 2 :40):**

1. **Rooms that rename a closure.** No prior room or atom is renamed: there is no `def Foo := OrderPredicate110`, no `def Foo := HalfCertShape k`, no alias of `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `SharpPSubsetFP40`, `ExactCertShape k`, `hAbs` or `hPP`. Every definition in `FrontierHinge121_b01.lean` and `FrontierHinge121_b02.lean` is authored from M1/M2 syntax mechanisms, and the reductions/obstructions are proved separately.
2. **The anchor read too narrowly.** Kernel receipts get exact `EXIT` + attempt index + `38/38` trio-only `#print axioms` + `0 sorryAx` + `.olean` byte count; b01's refusal gets its exact final error verbatim, and its error-recovery `sorryAx` prints are explicitly disqualified as non-receipts. Green 1993 / Rothe 1999 and Beigel 1994 get exact role statements (why relativizing versions of M1/M2 are impossible), explicitly NOT imported as axioms; [A]–[D] and user direction get verbatim user-word grade; C_i, Theorem 58.2 and 16 verbatim figure rows get elementary/theorem grade.
3. **Inert vocabulary.** Every operative term names a declared Lean constant (`sharpSAT_padTautAt121`, `padTautAt121_freshness_signal`, `paddedFiberOrder121_correct`, `padding_ladder_no_halving121`, `canonical_shannon_split121`, `canonical_nonFirst_zero_branch121`, `canonical_shannon_needs_count121`, `exists_cnfOfCount49`, `eqOnly_adversary_no_halving`), a room condition (`ClosureGamma121`, `ClosureGamma121B`), or a JSON ledger field and decides a slot; "non-relativizing" is anchored to the kernel-checked `CNF.vars` freshness gate and `SharpSAT.isFirst` pruning, not a metaphor.
4. **Pricing that is descriptive.** Separate `[bits]`, `[actions]`, `[count]`, `[precision] = 0` against Theorem 58.2's `N = 2^n` full-read floor and unbounded `SharpSAT C`; explicit no-sum condition, no Pareto trade-off passed off as a conversion rate (Fig 12 :125-126; room 66). HOURS is stated separately from what the mechanisms tell us.
5. **Repetition as traction.** Two genuinely distinct code-level mechanisms with 38 kernel-checked declarations, each stopped at its own exact failing term (`padding_ladder_no_halving121`; `canonical_shannon_needs_count121`), plus two honest restricted-fiber positive theorems; 0 tolerance turns, 0 imported atoms, `CROSSES = 0`; 1 refusal booked honestly under [A], no silent re-widening.

## 9. Explicit no-crossing statement

**No crossing.** No face and no named atom was advanced: `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`. `OrderPredicate110`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k`, `ExactCertShape k`, `SharpPSubsetFP40`, `hAbs : ValiantReceiptAbsence36` and `hPP : PEqNP40 → PPEqP43` remain uninhabited formal conditions on `closure(Γ121)` / `closure(Γ121B)`. Batch b01 was refused at 3/3 (`refusal_runtime_budget_121_b01`, exact final error `FrontierHinge121_b01.lean:375:15: invalid 'by' tactic, expected type has not been provided`) and has no `.olean`; batch b02 is kernel grade (`EXIT=0` at 2/3 and 3/3, 38/38 `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`). No `sorry`, `admit`, `axiom` or `native_decide` used or smuggled; **no smuggled `hAbs`/`hPP`** as hypotheses of a claimed unconditional bridge; **no unconditional P=NP claim and no unconditional P≠NP claim**. The restricted positive results `paddedFiberOrder121_correct` and `canonical_nonFirst_conserves_count121` are explicitly NOT `OrderPredicate110` at `Set.univ`.

Exact deliverables:
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\FrontierHinge121_b01.lean` (refused source, no `.olean`)
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\FrontierHinge121_b02.lean` + `.olean` (kernel grade)
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\papers\hinge_121.json`
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\papers\hinge_121.md`
