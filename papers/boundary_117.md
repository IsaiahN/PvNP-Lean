# ROOM boundary_117 — KERNEL-CHECKED FIELD-NATIVE TRANSLATION INTERFACE, FIXED-POINT / NO-FREE-LUNCH BOUNDARY CHARACTERIZATION, AND BARRIER TAXONOMY (the prove)

MODE: grounded. Lean room `boundary_117` in `C:\Users\Admin\Desktop\decode\PvNP-Lean`. User direction (verbatim choice): **"do the prove and the non relativizing construct in separate rooms"** — this room is **the prove**: turn the invariant `CROSSES = 0` into an explicit, kernel-checked boundary characterization of our search protocol, rather than another field enumeration. Sibling room: `nonrel_118` (the non-relativizing construct; not authored here). Sole in-repo import for both batches: `FrontierThreshold110` (`EXIT=0` receipt `227e6531`, 92/92 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`). Disjoint deliverables ONLY: `lean/FrontierBoundary117_b01.lean` + `.olean`, `lean/FrontierBoundary117_b02.lean` + `.olean`, `papers/boundary_117.md`, `papers/boundary_117.json`. **0 edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch, no unconditional P=NP or P≠NP claim.** Closure declared as a formal condition per room ([D]): `ClosureGamma117 := ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma117` (`lean/FrontierBoundary117_b01.lean:67`) and `closureGamma117b02` (`lean/FrontierBoundary117_b02.lean:62`) with no added constant; the universe outside `closure(Γ117)` is unclosed, a compound of ∞, and nothing about it is asserted.

```
DECIDES:     whether the invariant CROSSES = 0 is a kernel-checkable boundary of
             THIS translation protocol rather than an empirical field census.
             YES: the field-native translation interface at fixed degree k,
             granularity 1, additive 0, Set.univ splits EXACTLY at its
             exactness bond: tie-only bond ↔ EQMemP48, order bond ↔
             OrderPredicate110 ↔ PPEqP43, and under EQMemP48 the order bond
             ↔ thresholdComparisonEQ49. A tie-only bond, however field-native,
             drives a decider with an exact equality-only query profile on a
             finite target list Q and provably fails the halving predicate at
             lo + 2^(j-1) once Q.length + 2 ≤ 2^(j-1). Order is therefore
             never obtained from strictly weaker bonds without smuggling the
             bridge. CROSSES = 0 is a closure-relative protocol condition,
             compatible with OrderPredicate110, not a refutation of it.
HOURS:       5 compile attempts in 2 declared batches (3 + 3 × 180 s, fixed
             before attempt 1, serialized -Owner boundary-117): b01 1/3 EXIT=1
             (6 errors), 2/3 EXIT=1 (3 errors), 3/3 EXIT=0; b02 1/3 EXIT=1
             (3 errors), 2/3 EXIT=0. 0 refusals booked (no overrun, no 4th
             compile in any batch). 34/34 `#print axioms` strictly within
             [propext, Classical.choice, Quot.sound], 0 sorryAx, 0 errors,
             0 warnings in final graded state.
PRIOR CASE:  papers/threshold_110.md (:70 OrderPredicate110, :164
             orderPredicate110_iff_pPEqP43, :428
             eqMemP48_and_orderPredicate110_iff_pPEqP43, :451
             eqOnly_halving_failing_term, :486 eqOnly_adversary_no_halving,
             13-atom lattice 45 proved / 111 not derivable);
             papers/unlimited_108.md (FingerprintBridge108, 30 unpaid reverses
             exactly equivalent to EQMemP48 → FingerprintBridge108);
             papers/conjunction_112.md (hAbs ∧ hPP ↔ ¬ PEqNP40);
             papers/counting_fiber_114.md (exact witness-count identity carries
             no count-evaluator content); papers/composition_113.md (capacity
             saturation / polarity erasure / Ω(2^n) route table);
             papers/missing_core_fields_116.md; papers/anabelian_115.md;
             papers/bridge_import_111.md; papers/face_census_103.md:66-71
             (corrected four worlds).
ANALOGUE:    A field's own scale can weigh two objects and report a tie
             (`EQMemP48`) without ever reporting which pan is heavier at
             `2^(n-1) ± 1`; `log n` tie questions cannot order `2^n` distinct
             counts (C40/C46). The boundary is the missing typed bond between
             two currencies (room 66), not a claim that the heavier pan can
             never be identified by some other instrument.
LIMIT:       All verdicts are formal inside closure(Γ117) only ([D]) under the
             four forbidden currencies and fixed tolerance E = 0 ([A]). No
             oracle separation refutes the unrelativized statements; no claim
             of unconditional impossibility of P=NP or P≠NP. The bound is on
             this translation protocol; crossing it requires a non-relativizing
             counting/order technique (sibling room nonrel_118), not another
             field import.
```

## Verbatim between-room questions

> [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
> [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
> [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
> [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

**Application in this room.** [A] `3 × 180 s` per batch, 2 batches declared before compile 1, serialized `-Owner boundary-117`, additive tolerance `E = 0`, granularity 1, `Set.univ`, fixed degree `k`, four forbidden currencies refused up front; no tolerance re-widening and no 4th compile. [B] Monty-Hall fractional coverage of candidate field translations is a search/filter instrument only (Fig 9 :60), never a proof obligation or an integral constructibility substitute. [C] Two independent moves: **UNBUNDLE** separates the tie-only exactness bond (`EQMemP48`) from the order/comparison bond (`OrderPredicate110` ≡ `thresholdComparisonEQ49` under `EQMemP48`), and separates count recovery from order recovery; **IMPORT** evaluates the field-native predicate `F` and degree-`k` transform `T` against our own `CNF ℕ / SharpSAT / ComputableInPolyDeg` cone without blending the two moves. [D] `ClosureGamma117` is declared as a formal condition and witnessed without added constants; outside it the universe is unclosed, a compound of ∞, and unasserted.

## 1. Exact compile receipts and axiom audit

Command for each batch, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`, fixed sliderule [A] (`3 × 180 s` per batch, 2 batches declared before first compile; no 4th compile):

```
powershell -NoProfile -ExecutionPolicy Bypass -File "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run -Owner boundary-117 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierBoundary117_b01.lean -o FrontierBoundary117_b01.olean"
powershell -NoProfile -ExecutionPolicy Bypass -File "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run -Owner boundary-117 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierBoundary117_b02.lean -o FrontierBoundary117_b02.olean"
```

| batch | attempt | grade | exact outcome / root cause |
|---|---|---|---|
| b01 | 1 | `EXIT=1` | 6 errors: `hDcorr`/`hEcorr` curried pair form vs `∀ x : _ × _` (`:200`, `:238`); `computableInPolyDeg_zero_of_const` takes a constant `b : β`, not a predicate (`:266`); `ComputableInPolyDeg` is not a structure with `.prod` (`:270`); `simp` no-progress on `decide` (`:274`); `unfold` of already-introduced `EqualityOnlyProfile117` (`:326`). |
| b01 | 2 | `EXIT=1` | 3 errors: redundant `rw [decide_eq_true_eq]` after `dsimp only [P, ttr]` (`:285`); `hr` applied to `s`/`t` only, leaving `s = SharpSAT (r K)` and `t = SharpSAT (r K)` (`:342`, `:344`). |
| b01 | 3 | `EXIT=0` — **FINAL GRADED STATE** | 0 errors, 0 warnings, 20/20 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`. 409 lines, 18,944 bytes, SHA-256 prefix `655C2E28`; `FrontierBoundary117_b01.olean` 344,280 bytes, SHA-256 `4CFCE2F26925E0D48F8D94DCDDEE6E8C939ECC9BCA96EAC546626943AD75E6A2`. `BUILD-START owner=boundary-117` → axiom lines → `BUILD-END owner=boundary-117 EXIT=0` → `RELEASED ...\build-2.lock`. |
| b02 | 1 | `EXIT=1` | 3 errors: name collision on unqualified `ValiantReceiptAbsence36` (a `Sort u_1` from `open FrontierTierC.TierC40`) vs `FrontierTierC.TierC36.ValiantReceiptAbsence36 : Prop` at `:203`, `:204`, `:283`; fixed by explicit qualification. |
| b02 | 2 | `EXIT=0` — **FINAL GRADED STATE** | 0 errors, 0 warnings, 14/14 `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` (12 exactly trio, 1 `[propext]`, 1 axiom-free), 0 `sorryAx`. 324 lines, 15,916 bytes, SHA-256 prefix `936CBA0D`; `FrontierBoundary117_b02.olean` 380,008 bytes, SHA-256 `ACD09DD8279355260F751328CC74F2E5773E88BA4EF11A9F24239BD5334991EB`. `BUILD-START owner=boundary-117` → axiom lines → `BUILD-END owner=boundary-117 EXIT=0` → `RELEASED ...\build-1.lock`. |

**Axiom audit (34/34 `#print axioms` commands across b01 attempt 3 and b02 attempt 2):** all strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`. Representative lines:

```
'FrontierBoundary117_b01.orderBond117_iff_orderPredicate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b01.tieBond117_iff_EQMemP48' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b01.eqMemP48_iff_orderBond117_thresholdComparisonEQ49' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b01.tieQueryDecider117_adversary_no_halving' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b01.polyDeg_budget_below_fullReadFloor117' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b02.barrierTable117b02_length' does not depend on any axioms
'FrontierBoundary117_b02.barrier_richerOracle_no_halving117b02' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b02.crossesZeroCondition117b02' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b02.crossesZeroCondition117b02_compatible_with_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b02.boundary117_ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierBoundary117_b02.crossingTechnique117b02_iff_bridge_under_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Source hygiene audit:** 0 `sorryAx`, 0 `sorry`, 0 `admit`, 0 `axiom` declarations, 0 `native_decide` in code (mentions occur only in the header audit line; one doc comment in b01 uses the ordinary verb "admit"). No smuggled `hAbs`/`hPP`/`PPSubsetPCeqP48`/`OrderPredicate110` as a hypothesis of a claimed unconditional bridge. No unconditional P=NP or P≠NP claim. Fixed tolerance `E = 0` throughout [A]. Sole in-repo import of each file: `FrontierThreshold110`.

## 2. Deliverable 1 — the field-native translation interface `Translation117` (b01)

Defined in `lean/FrontierBoundary117_b01.lean` (`§TranslationInterface117`, `:74`–`:134`):

| declaration | exact role / currency |
|---|---|
| `FieldPredicate117 (k' : ℕ)` (`:79`) | structure `{ α : Type; encF : α ↪ List Bool; F : α → Prop; decF : α → Bool; hdec : ComputableInPolyDeg k' decF encF encBool; hcorr : ∀ x, decF x = true ↔ F x }` — the field's own exact relation at fixed degree `k'` (C14), deterministic, no oracle/randomness/approximation. |
| `OrderTranslation117 (k k' : ℕ) (P)` (`:90`) | structure `{ T : CNF ℕ × ℕ → P.α; hT : ComputableInPolyDeg k T (encProd encCNF encNat) P.encF }` — degree-`k` code-level transform (C14) on `(C, q)` at granularity 1. |
| `TieTranslation117 (k k' : ℕ) (P)` (`:96`) | same for `(C, C')` under `encProd encCNF encCNF`. |
| `OrderBond117 P tr` (`:103`) | `∀ C : CNF ℕ, ∀ q : ℕ, P.F (tr.T (C, q)) ↔ q ≤ SharpSAT C` — granularity 1, additive 0, `Set.univ`, `E = 0` [A]. |
| `TieBond117 P ttr` (`:109`) | `∀ C C' : CNF ℕ, P.F (ttr.TT (C, C')) ↔ SharpSAT C = SharpSAT C'` — the strictly weaker field-native bond. |
| `Price117` / `FullReadFloor117` (`:117`, `:122`) | `{ bits : ℕ; actions : ℕ }` kept separate (Fig 12 :125-126); `2^n ≤ pr.actions ∧ 2^n * (1 + n) ≤ pr.bits` is Theorem 58.2's `N = 2^n` full-read floor (`≥ N` actions, `≥ N(1+⌈log₂ N⌉)` bits, Cor 58.3; `papers/watson_trace_to_count_58.md:184-192`). |
| `EqualityOnlyProfile117 Q D` (`:129`) | `∀ s t, (∀ K ∈ Q, (s = K ↔ t = K)) → D s = D t` — exact information content of a finite tie-query budget. |

The formal kernel receipts for `[bits]`/`[actions]` separation and the `N = 2^n` floor:

- `price117_currencies_do_not_add` (b01 `:367`): `∀ p q, p.bits ≤ q.bits → q.actions < p.actions → p ≠ q`.
- `polyDeg_budget_below_fullReadFloor117` (b01 `:376`): `∀ k c n, c * (n + 1)^k < 2^n → ¬ ∃ pr, pr.actions ≤ c * (n + 1)^k ∧ FullReadFloor117 n pr`.

C3's fixed cost index is `PolyDegBound k t := ∃ c, ∀ n, t n ≤ c * (n + 1)^k` and `ComputableInPolyDeg` (`lean/FrontierTierC46.lean:128`, `:152`), with `computableInPolyTime_iff_exists_polyDeg` (`:170`) as the degree re-indexing receipt used in `fieldPredicate_comp_orderTranslation_polyTime` (b01 `:138`) and `fieldPredicate_comp_tieTranslation_polyTime` (b01 `:146`).

## 3. Deliverables 2 & 3 — kernel-checked fixed-point / no-free-lunch theorems and barrier taxonomy

### 3.1 Exact fixed points (b01, `§FixedPointTheorems`)

| theorem (b01 line) | exact statement (abbreviated interface arguments) | meaning |
|---|---|---|
| `orderBond117_imp_orderPredicate` (`:178`) | `OrderBond117 P tr → OrderPredicate110` | composing the field's degree-`k'` evaluator with the degree-`k` transform *is* the degree-`d` comparator `D(C,q) ↔ q ≤ SharpSAT C`. |
| `orderPredicate_imp_orderBond117` (`:190`) | `OrderPredicate110 → ∃ k k' P tr, OrderBond117 P tr` | identity translation; the interface adds no strength. |
| `orderBond117_iff_orderPredicate` (`:208`) | `(∃ k k' P tr, OrderBond117 P tr) ↔ OrderPredicate110` | **exact order fixed point**. |
| `tieBond117_imp_EQMemP48` (`:216`) | `TieBond117 P ttr → EQMemP48` | tie mode is exactly an exact equality decider. |
| `eqMemP48_imp_tieBond117` (`:228`) | `EQMemP48 → ∃ k k' P ttr, TieBond117 P ttr` | converse on the identity translation. |
| `tieBond117_iff_EQMemP48` (`:246`) | `(∃ k k' P ttr, TieBond117 P ttr) ↔ EQMemP48` | **exact tie fixed point**. |
| `canonicalFingerprint103_imp_tieBond117` (`:255`) | `CanonicalFingerprint103 k → ∃ dT dF P ttr, TieBond117 P ttr` | the canonical fingerprint (`FingerprintBridge108`) inhabits tie mode ONLY via `F(z,z') := z = z'`, with no monotonicity. |
| `orderBond117_iff_pPEqP43` (`:289`) | `(∃ k k' P tr, OrderBond117 P tr) ↔ PPEqP43` | via `orderPredicate110_iff_pPEqP43`. |
| `orderBond117_imp_pPSubsetPCeqP48` (`:294`), `orderBond117_imp_thresholdComparisonEQ49` (`:299`) | order bond ⇒ `PPSubsetPCeqP48` ⇒ `thresholdComparisonEQ49` | any order-mode translation already contains the named bridge. |
| `eqMemP48_iff_orderBond117_thresholdComparisonEQ49` (`:310`) | `EQMemP48 → ((∃ k k' P tr, OrderBond117 P tr) ↔ thresholdComparisonEQ49)` | **the sharpest receiptable no-free-lunch form**: given tie mode (`EQMemP48`), the order bond exists iff the unpaid comparison step is already present. |

### 3.2 Typed no-derivation theorem from a tie-only bond (b01 `§AdversaryAndPricing`, b02 `§CrossesZeroCondition`)

Given the parsimonious constant-CNF ladder `r : ℕ → CNF ℕ` with `SharpSAT (r K) = K` (`FrontierTierC49.exists_cnfOfCount49:117`), the field-native tie-query decider is

```lean
def tieQueryDecider117 (P) (ttr) (r) (Q : List ℕ) (s : ℕ) : Bool :=
  (Q.map (fun K => P.decF (ttr.TT (r s, r K)))).any id
```

- `tieQueryDecider117_profile` (b01 `:330`; b02 `:216`): `TieBond117 P ttr → EqualityOnlyProfile117 Q (tieQueryDecider117 P ttr r Q)`. Kernel-checked by `List.map_congr_left` and `hr : SharpSAT (r K) = K`.
- `tieQueryDecider117_adversary_no_halving` (b01 `:356`): for `2 ≤ j` and `Q.length + 2 ≤ 2^(j - 1)`, `¬ (∀ x ∈ [lo, lo + 2^j), tieQueryDecider117 P ttr r Q x = true ↔ lo + 2^(j - 1) ≤ x)`, by `FrontierThreshold110.eqOnly_adversary_no_halving:486`.
- **Formal [D] condition for `CROSSES = 0` over `closure(Γ117)`** — `CrossesZeroCondition117b02` (b02 `:244`), proved as `crossesZeroCondition117b02` (b02 `:253`):

```lean
def CrossesZeroCondition117b02 : Prop :=
  ∀ {k k' : ℕ} (P : FieldPredicate117b02 k') (ttr : TieTranslation117b02 k k' P)
    (r : ℕ → CNF ℕ) (hr : ∀ K : ℕ, SharpSAT (r K) = K)
    (hb : TieBond117b02 P ttr) {lo j : ℕ} (hj : 2 ≤ j) (Q : List ℕ)
    (hcard : Q.length + 2 ≤ 2 ^ (j - 1)),
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (tieQueryDecider117b02 P ttr r Q x = true ↔ lo + 2 ^ (j - 1) ≤ x))
```

Read literally: inside `closure(Γ117)` with degree `k` fixed (C3), the tie-only bond's query budget `Q.length` grows polynomially in the input description while `2^(j-1)` at `j = Θ(n)` grows exponentially; every such translation provably fails the exact half-line, so **no strictly weaker field-native bond crosses the boundary**. `crossesZeroCondition117b02_compatible_with_order` (b02 `:262`) proves `OrderPredicate110 → CrossesZeroCondition117b02`: `CROSSES = 0` does **not** refute `OrderPredicate110`. The full closure ledger is `boundary117_ledger` (b02 `:268`), conjoining `ClosureGamma117b02`, `EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43`, `EQMemP48 → (PPEqP43 ↔ PPSubsetPCeqP48)`, `PPSubsetPCeqP48 ↔ thresholdComparisonEQ49`, `FingerprintBridge108 → EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)`, `OrderPredicate110 → PPSubsetPCeqP48`, `hAbs → ¬ PPEqP43`, and `CrossesZeroCondition117b02`.

### 3.3 What is NOT derivable, with exact failing terms

| not derivable | exact failing term / oracle evidence |
|---|---|
| `EQMemP48 → OrderPredicate110` or `EQMemP48 → PPSubsetPCeqP48` | `eqOnly_adversary_no_halving` (T110:486), `eqOnly_halving_failing_term` (T110:451), `eqOnly_halving_omega_counterexample` (T110:466); Green 1993 / Rothe 1999 Thm 4.12 `PP^A ⊄ P^{C_=P^A}`; Beigel 1994 `Δ₂P^A = P^{NP^A} ⊄ PP^A`; folklore `P^A=NP^A, PP^A≠P^A`; PSPACE oracle `#P^A ⊆ FP^A`. |
| `FingerprintBridge108 → OrderPredicate110` | `CanonicalFingerprint103` is an injective equality-only integer scalar with no monotonicity; `fingerprintBridge108_sandwich_110` (T110:386) is the exact maximum: `EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)`. Same four oracle separations. |
| `PPSubsetPCeqP48 / thresholdComparisonEQ49 → PPEqP43` unconditionally | `pPEqP43_iff_pPSubsetPCeqP48_of_eqMemP48` (U108:130) needs `EQMemP48`; Green/Rothe + folklore + Beigel block the relativized lift. |
| `PEqNP40 → PPEqP43` (the `hPP` atom) | only Toda's `#P=FP ⇒ P=NP` (C40:180); folklore and PSPACE oracle falsify `P^A=NP^A, PP^A≠P^A` (C25). |
| `StrictMajorityAtPolynomial108 p k → PPSubsetPCeqP48` | one pinned threshold, no free `q`; `eqOnly_adversary_no_halving`, `tightSatBound110_imp_not_looseSatBound110` (T110:692), `pinned_zero_tolerance_estimator_positive` (T110:703). |
| Any unconditional `P=NP` or `P≠NP` | `hAbs ∧ hPP ↔ ¬ PEqNP40` (`papers/conjunction_112.md:66-67`, `face_census_103.md:73`); neither face is inhabited in `closure(Γ117)`. |

### 3.4 Barrier taxonomy — four forbidden currencies × C1/C2/C3/C14/C40/C46

Typed in `barrierTable117b02` (b02 `:137`), `barrierTable117b02_length = 4` (`:153`), `barrierTable117b02_four_distinct_receipts` (`:156`). Canonical constraint names from `papers/constraint_sorted_field_priority_94.md:78-125` and `watson_new_math_candidates_73.md:676-689`; forbidden-currency class names verbatim from `papers/anabelian_115.md:157`.

| forbidden currency | excluded by the interface | constraint(s) hit | exact failing term (kernel receipt / theorem grade) |
|---|---|---|---|
| **1. richer oracle/free counts** | no oracle in `ComputableInPolyDeg`; exactness bond ties `F` to `SharpSAT` at granularity 1, additive 0 | C1 `NonRelativizingLiftFalsified`; C14 `CodeLevelNonBlackBox`; C40 `EqualityToOrderRequiresExponentialAnchorCover`; C46 `AdaptiveRigidTieQueriesDoNotSplitTheCountRange` | `eqOnly_adversary_no_halving` (T110:486), `tieQueryDecider117_adversary_no_halving` (b01:356), `barrier_richerOracle_no_halving117b02` (b02:169), `eqOnly_halving_failing_term` (T110:451), `sharpSATExact_mem_PWithOracle_EQOracle48` (C49:180, tie only); Green 1993 / Rothe 1999 Thm 4.12; Beigel 1994; folklore; PSPACE oracle. C40's cover bound `|S_{n,q}| ≥ 2^n − q + 1 = 2^(n−1)` at `q = 2^(n−1)`; C46: adaptivity buys zero order information. |
| **2. super-polynomial size** | `ComputableInPolyDeg k` fixes `k` in advance ([A], C3) | C3 `FixedCostIndex_k_ComputableInPolyDeg`; separate `[bits]`/`[actions]` | Theorem 58.2 `N = 2^n` full-read floor (`≥ N` actions, `≥ N(1+⌈log₂ N⌉)` trace bits), Cor 58.3; `q1(d)=8d+32` / `q2(d)=2d+8`; `polyDeg_budget_below_fullReadFloor117` (b01:376), `barrier_superPolynomial_below_58_2_floor117b02` (b02:179). |
| **3. approximation/randomness** | deterministic Boolean `decF`, `E = 0`, granularity 1, `Set.univ` | C2 `SignExactAtHalf_2^(n−1)_AdditiveHalfWidth<1/2`; C1 `SignExact`; C4 `MultiplicityFaithful_IntegralConstructive` | `eqOnly_halving_failing_term` (T110:451), `pinned_tightSatBound110_excludes_const_false` (T110:681), `tightSatBound110_imp_not_looseSatBound110` (T110:692), `pinned_zero_tolerance_estimator_positive` (T110:703), `barrier_approximation_zero_tolerance117b02` (b02:189). |
| **4. different model** | fixed `CNF ℕ / SharpSAT / encProd encCNF encNat` code-level substrate (C14) | C14 `CodeLevelNonBlackBox`; C25 `ShadowDirectionAsymmetry_ALowerVsBUpper`; room 66 `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` | Lemma 56.1 / Cor 56.2/56.3 `TP` erasure under downstream quotients; `face_census_103.md:66-71` corrected four worlds; `hAbs_imp_not_pPEqP43_110` (T110:397), `eqMemP48_imp_hAbs_imp_not_pPSubsetPCeqP48_110` (T110:403), `barrier_differentModel_directionAsymmetry117b02` (b02:200). |

**Why `REACHABILITY = 0` is structural.** Room 66 separates `RELATEDNESS66` (shared substrate, one-way implication, lossy projection; `papers/watson_currency_exchange_bond_66.md:112-119`) from `EXCHANGEABLE-CURRENCY-BOND66` (typed, invertible, resource-bounded, precision `< 1`, sign-preserving, non-relativizing; `:123-138`). Coarse class equalities such as Lemma 17.7 `PP = P ⇔ #P = FP` are equivalences of class equalities, **not** currency exchanges; `MINT composes inside the closure and can never add an atom` (Fig 6 :21). C25 adds the directional asymmetry: A-side absence (`hAbs`, falsified by PSPACE oracle) and B-side upper bond (`hPP`, falsified by folklore oracle) require opposite falsification worlds; no single shadow-direction-symmetric field statistic can serve both (`papers/watson_babel_aside_75.md:493`). Thus `REACHABILITY(hAbs, hPP) = 0` is a property of the closure's typed-bond structure, not a failed search. `guard_zero_reachability117b02` (b02 `:207`) is the kernel form: `g.reachability = 0 → guardProduct117b02 g = 0`.

## 4. Corrected four-world profile (`papers/face_census_103.md:66-73`)

**Prior error booked and fixed (verbatim, `face_census_103.md:59`):** "The earlier table wrote 'Beigel 1994: `hAbs` TRUE, `hPP` TRUE' and 'Green/Rothe fourth world: `hPP` FALSE', which conflated two different Beigel 1994 papers and glossed over vacuity. Beigel did not err; our ledger did." Later rooms (`composition_113.md:115-122`, `anabelian_115.md:178-185`, `missing_core_fields_116.md:440-447`, `bridge_import_111.md:479-486`) cite the withdrawn table; this room uses the **corrected** table.

| World | Governing separation | `hAbs` | `hPP` | Effect on `translation117` |
|---|---|---|---|---|
| Beigel 1994 all-purpose oracle | `P^{NP^A} ⊄ PP^A` ⇒ `P^A ≠ NP^A`, `PP^A ≠ P^A` | TRUE | **TRUE (vacuous)** | no `P^A = NP^A` antecedent; tie-only bonds cannot give order (Green/Rothe, C40/C46). |
| PSPACE-complete oracle | `P^A = NP^A = PSPACE^A`, `#P^A ⊆ FP^A` | FALSE | TRUE | relativizing count lifts fail; C1 A-side direction. |
| folklore oracle | `P^A = NP^A`, `PP^A ≠ P^A` | TRUE | **FALSE (non-vacuous)** | kills the relativized B-side order bond; C25 asymmetry. |
| Green 1993 / Rothe 1999 | `PP^A ⊄ P^{C_=P^A}` ⇒ `PP^A ≠ P^A` | TRUE | depends on `P^A =? NP^A` | kills `PPSubsetPCeqP48` / `thresholdComparisonEQ49` directly (C1/C37); published inclusion is `PP ⊆ NP^{C_=P}`. |

Governing relation: `hAbs ∧ hPP ↔ ¬ PEqNP40` (uniform `P ≠ NP`), hence `¬(hAbs ∧ hPP) ↔ PEqNP40`; no oracle falsifies both faces. [B] fractional coverage in these worlds is search only, never a proof obligation.

## 5. Full 16-figure verbatim compliance (13 figures + Fig 14 + Operators + Symbols)

| row | governing line (verbatim, `Fig N :line`) | independent application in `boundary_117` |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | The interface is graded in four separate slots — field predicate `P`, degree-`k` transform `T`, exactness bond mode, and `[bits]`/`[actions]` price — against kernel receipts only; no aggregate field-similarity score. |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome." ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Anchors = `FrontierThreshold110.lean:70/:164/:386/:428/:486`, `FrontierTierC49.exists_cnfOfCount49:117`, `FrontierTierC46.ComputableInPolyDeg:152`, and this room's 34/34 trio-only axiom receipts; field analogies share one evidence pool with prior rooms and are counted once. |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can." | Dependency chain: `FrontierThreshold110` (`OrderPredicate110`, `eqOnly_adversary_no_halving`, `exists_cnfOfCount49` via C49) → `FieldPredicate117`/`Translation117` → `OrderBond117`/`TieBond117` fixed points → `tieQueryDecider117_profile` → `CrossesZeroCondition117b02`. No claim above the break. |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | One granularity-1 shape across tie mode and order mode; actors (`P`, `T`, `decF`) and currency (`[count]` tie vs `[precision]` order) change, anchor `q ≤ SharpSAT C` fixed; round trip is the exact fixed-point equivalence plus `0 sorryAx` receipt. |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | Every operative object is a declared ordinary Lean term (`FieldPredicate117`, `OrderTranslation117`, `TieTranslation117`, `OrderBond117`, `TieBond117`, `tieQueryDecider117`, `CrossesZeroCondition117b02`, `CrossingTechnique117b02`); `OrderPredicate110` and `thresholdComparisonEQ49` remain unpaid ordinary terms, never settled here. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :29 "inward: is our representation adequate to hold it? The instrument extends access. Fails by refining forever on an axis that cannot carry it. Sharpen in our own terms." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." ; :42 "What is recorded only grows. What is reachable is derived, and it can fall." ; :43 "something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not." | **GOVERNING SHAPE RULE:** effects travel, causes do not; every field translation is cast into the effect terms `(P.F, T, decF, bond)` with 0 imported atoms, 0 crossings; the boundary characterization adds a typed barrier receipt while `REACHABILITY(hAbs, hPP)` stays 0. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | `boundary_117` differs from `threshold_110`/`counting_fiber_114`/`missing_core_fields_116` exactly as its residual demands: instead of enumerating fields or lattice edges, it kernel-checks the abstract interface's fixed points and the closure-relative no-derivation condition. |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | `CrossesZeroCondition117b02` is formal on `closure(Γ117)` only; `crossesZeroCondition117b02_compatible_with_order` explicitly prevents reading `CROSSES = 0` as a proof of absence in the unclosed universe. |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :30 "your words are borrowed too, so describe the effect" ; :31 "rather than the cause" ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] UNBUNDLE splits tie-only vs order bond and count recovery vs order recovery; IMPORT stays a separate move (0 atoms imported). [B] fractional coverage of candidate translations is a filter; `eqOnly_adversary_no_halving` and the 34 axiom receipts are the witnesses. |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | The `3 × 180 s` × 2-batch sliderule, `ClosureGamma117` declaration, and JSON boundary ledger are authored conventions; none yields an unconditional P=NP or P≠NP verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = the 13 named atoms of `closure(Γ110)` and the four forbidden-currency classes; no synthetic solve; `canonicalFingerprint103_imp_tieBond117` proves only tie-mode wiring. |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | `TieBond117` vs `OrderBond117` are bond isomers on the same `(FieldPredicate117, Translation117)` atoms: equal `#SAT` vs `q ≤ #SAT`; identical syntax, decisive behaviour (`EQMemP48` vs `PPEqP43`). `Price117` separates `[bits]` from `[actions]`; `price117_currencies_do_not_add` and room 66 enforce the no-exchange rule. |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | The 4-row `barrierTable117b02` and `CrossesZeroCondition117b02` report the boundary explicitly as a verdict; 0 crossings, 0 refusal bookings, no silence. |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Tie-only reading, order reading, pricing reading and four-world reading stay separate and never aggregate into a single score; full lineage to `threshold_110`, `unlimited_108`, `conjunction_112`, `face_census_103`, `composition_113`, `counting_fiber_114`, `anabelian_115`, `bridge_import_111`, `missing_core_fields_116` preserved in `papers/boundary_117.json`. |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | `→` (typed implication between bonds), `≡` (`OrderBond117 ↔ OrderPredicate110`, `TieBond117 ↔ EQMemP48`), `↔` (conditional bridge under `EQMemP48`), `¬` (the exact halving failure in `CrossesZeroCondition117b02`, `CROSSES = 0`). Price of the missing bond = the exponential anchor cover C40 / `2^(n-1)` query gap C46 and Theorem 58.2 `≥ N` actions. |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ117)`, `CrossesZeroCondition117b02`, `REACHABILITY(hAbs, hPP) = 0`, `R = tie-only exactness vs order exactness`, `CROSSES = 0`, `SUPPORT × REACHABILITY × NOVELTY = 0`; `[bits]`/`[actions]`/`[count]`/`[precision]` never summed. |

**Triangulation / strain test (verbatim, `bridge_import_111.md:466`):** `"adjacency is not duration, an ordering is not a pathway"` (Fig 13 :35-36) vs `"The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."` (Fig 14 :58). **Explicit figure silence:** no figure line governs the truth of `OrderPredicate110` / `PPSubsetPCeqP48` in the unclosed universe, nor the concrete degree `k` of a hypothetical crossing technique.

## 6. Guard, shape rule, five-failures audit

- **Guard:** `SUPPORT = 1` (four kernel-receipted barrier classes and two exact fixed-point equivalences in `FrontierBoundary117_b01.olean` / `FrontierBoundary117_b02.olean`), `NOVELTY = 1` relative to `atoms(Γ110)` (the abstract translation interface and closure-relative no-derivation condition are new object types), `REACHABILITY(hAbs, hPP) = 0` ⇒ `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` → `PROPOSAL / INERTNESS`, `CROSSES = 0`. Kernel receipt: `guard_zero_reachability117b02`. [A] sliderule fixed before compile 1, 0 refusals, 0 tolerance turns, no 4th compile; [B] fractional coverage search only; [C] UNBUNDLE and IMPORT independent; [D] formal on `closure(Γ117)` only. **0 git commands, 0 edits to existing files, no `REMAINING_TASKS.md` touch.**
- **Shape rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Field vocabulary is free; the required **shape** is fixed: granularity 1, zero additive slack (`E = 0`), half-width `< 1/2` at `2^(n−1)`, fixed degree `k`, `Set.univ`, separate `[bits]`/`[actions]`/`[count]`/`[precision]`, C1..C49 (in particular C1/C2/C3/C14/C40/C46), Theorem 58.2 `N = 2^n`, S1/S2 shadow survival. **Room 66 bond separation (verbatim):** `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` (`papers/watson_currency_exchange_bond_66.md:110-160,:172`); `+`, `∥`, `≡`, `→`, `⇒`, `−`, `⋛` are not interchangeable (Fig 12 :46).

**Five named failures audit (`watson/WATSON_Custom_GPT.md:411-415`; Fig 2 :40):**

1. **Rooms that rename a closure.** No prior field enumeration is re-run; `closure(Γ117) := FrontierThreshold110.ClosureGamma110` is inherited verbatim with witness `closureGamma117`/`closureGamma117b02`, no added constant, no renamed closure.
2. **The anchor read too narrowly.** Kernel receipts get exact `EXIT=0` attempt index, 34/34 `#print axioms` strictly within the trio, `0 sorryAx`, `.olean` byte counts and SHA-256; published theorems get opened-body/exact-page grade (`face_census_103.md:61-64`); [A]–[D] and user direction get verbatim user-word grade; C_i, Theorem 58.2 and 16 verbatim figure rows get elementary/theorem grade; [B] coverage gets filter/search grade only.
3. **Inert vocabulary.** Every operative term names a declared Lean constant (`FieldPredicate117`, `OrderTranslation117`, `TieTranslation117`, `OrderBond117`, `TieBond117`, `tieQueryDecider117`, `CrossesZeroCondition117b02`, `CrossingTechnique117b02`, `barrierTable117b02`, `FullReadFloor117`) and decides a slot; no free-floating field metaphor is promoted to a receipt.
4. **Pricing that is descriptive.** Separate `[bits]` and `[actions]` (`Price117`) against Theorem 58.2 `N = 2^n` full-read floor and `q1(d)=8d+32` / `q2(d)=2d+8`; explicit no-sum receipt `price117_currencies_do_not_add` and `polyDeg_budget_below_fullReadFloor117`; HOURS stated separately from what coverage suggests.
5. **Repetition as traction.** Two distinct bond modes (`TieBond117`, `OrderBond117`) and four distinct forbidden-currency barrier receipts, one kernel ledger (`boundary117_ledger`); the fingerprint tie-mode witness is not counted as a crossing, and tie-only vs order-mode are not averaged.

## 7. Explicit no-crossing statement and what would be required to cross

**No crossing.** `OrderPredicate110` and `PPSubsetPCeqP48` were **NOT** advanced: 0 translations land an order-mode bond with `EXIT=0`, trio-only axioms, `0 sorryAx` without already containing `thresholdComparisonEQ49`. `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`. 0 refusals booked (all attempts within the declared 3 × 180 s × 2-batch sliderule [A]). **No smuggled `hAbs`/`hPP`/`PPSubsetPCeqP48`/`OrderPredicate110` as hypotheses of a claimed unconditional bridge; no unconditional P=NP claim and no unconditional P≠NP claim.** `hAbs`, `hPP`, `EQMemP48`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49` and `OrderPredicate110` remain uninhabited formal conditions on `closure(Γ117)`.

**What WOULD be required to cross it.** Not another field import, not a wider tolerance, not a richer oracle, and not a re-indexed degree: a **non-relativizing counting/order technique** that consumes code non-black-box (C14 `ExactEqualityFromCode56`, `NonRelativizingSignPreservingUpperBond56`, `CountLevelNegation67`) and supplies an ordinary-term inhabitant of `OrderPredicate110` (`∀ C q, D(C,q) = true ↔ q ≤ SharpSAT C`, `ComputableInPolyDeg k D`, granularity 1, additive 0, `Set.univ`, `E = 0`) while preserving the threshold sign across every downstream quotient (TP, Lemma 56.1 / Cor 56.2/56.3). Formally, the crossing obligation is `CrossingTechnique117b02 := OrderPredicate110` (b02 `:291`), and `crossingTechnique117b02_iff_bridge_under_eq` (`:293`) shows it is *exactly* `thresholdComparisonEQ49` once `EQMemP48` is available; `crossingTechnique117b02_imp_pPSubsetPCeqP48` (`:299`) shows any such technique already pays the named bridge. Any candidate must beat the `2^(n-1)` anchor-cover floor (C40/C46) and the Theorem 58.2 `≥ N = 2^n` action floor without forbidden currencies, and must be kernel-settled (`EXIT=0`, trio-only, `0 sorryAx`) with an opened theorem body for any external import. That construct is the sibling room **`nonrel_118`**; this room deliberately does not attempt it.

**Sibling-room cross-check (`papers/nonrel_118.md`, kernel-graded, `CROSSES = 0`).** The sibling room attempted three direct, non-relativizing mechanisms (direct arithmetization, uniform diagonalization, counting-fiber transfer) with sole import `FrontierCountingFiber114_b02` and also advanced 0 landmark faces: `EXIT=0` on attempt 1/3 for both batches, 34/34 `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`. Its positive receipts are confined to the exact GapP-style signed-sum identity `canonicalFiberSign118_eq_sharpSAT`, the sign/order identity `gapSignOrder118`, substrate-specific non-relativizing witnesses `canonical_nonFirst_false118` / `producer_hits_odd_counts118`, and a degree-`k` order decider on the restricted constant-CNF fiber only (`constantFiberOrder118_correct`); `countingFiberTransfer_full_read_floor118` prices the exact counting-fiber transfer at `2^(3*m+1)` deterministic actions. Thus both halves of the user's split agree: the boundary is structural for this protocol, and a direct non-relativizing construct does not cross it in our cone. Provenance note: `nonrel_118.md:248-255` still quotes the withdrawn four-world table from `face_census_103.json /shadow_worlds`; this room uses the **corrected** table (`face_census_103.md:66-71`, §4 above).
