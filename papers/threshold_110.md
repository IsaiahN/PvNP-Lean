# ROOM threshold_110 — EXACT IMPLICATION LATTICE, EQUALITY-VS-ORDER GAP, PINNED vs UNPINNED ε-NET, AND CORPUS CROSS-CHECK (grounded Lean room)

MODE: grounded. Fresh Lean room `threshold_110` in `C:\Users\Admin\Desktop\decode\PvNP-Lean`. Sole in-repo import: `FrontierUnlimited108` (`EXIT=0` receipt `227e6531`, 78/78 trio-only, 30/30 `*_unpaid_reverse_iff_fingerprintBridge108`). Disjoint deliverables only: `lean/FrontierThreshold110.lean` (874 lines, 41,177 bytes, SHA-256 prefix `86b6c05a`), `lean/FrontierThreshold110.olean` (634,104 bytes), `papers/threshold_110.md`, `papers/threshold_110.json`. **0 edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch, no unconditional P=NP or P≠NP claim.** Closure declared as a formal condition per room ([D]): `closure(Γ110) := FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma110` (`lean/FrontierThreshold110.lean:55`) with no added constant; the universe outside it is unclosed, a compound of ∞, and no statement about it is asserted.

```
DECIDES:     if the single unpaid link EQMemP48 + OrderPredicate110 → PPEqP43 is
             kernel-receiptable from the corpus → we book a crossing; if not → we
             map the exact 13-atom implication lattice (45 off-diagonal derivable
             edges, 13 reflexive, 111 NOT derivable), prove the equality-vs-order
             gap in ordinary terms, settle pinned vs unpinned ε-net, and cross-check
             the corpus for an existing supplier. Outcome: NO supplier, NO crossing;
             the sole unpaid named ingredient remains PPSubsetPCeqP48 ≡
             thresholdComparisonEQ49. Fixed sliderule [A]: 3 × 180 s per batch,
             2 batches declared before first compile, no 4th compile, no tolerance
             re-widening.
HOURS:       6 compile attempts in 2 batches (3 + 3 × 180 s), all serialized
             through -Owner threshold-110; final attempt 6/6 `EXIT=0`, 0 errors,
             0 warnings, 92/92 `#print axioms` strictly within
             [propext, Classical.choice, Quot.sound], 0 sorryAx. No
             `refusal_runtime_budget_110` booked (within the declared sliderule).
PRIOR CASE:  papers/unlimited_108.md + lean/FrontierUnlimited108.lean (EXIT=0
             receipt `227e6531`, 78/78 trio-only): 30/30 `*_unpaid_reverse ↔
             (EQMemP48 → FingerprintBridge108)`, `PPEqP43 ↔ PPSubsetPCeqP48`
             under `EQMemP48`, degenerate unpinned ε-net witness, compile-1
             equality-only binary-search failure with 3 `omega` counterexamples.
             Inherits FrontierTierC40.lean:149/180, C45.lean:122, C46.lean:199/
             224/232/246/279/340/350/369/378/399, C48.lean:122/205/229,
             C49.lean:208/225/232, papers/complement_in_lean_103.json,
             papers/substitute_hPP_106.json, papers/face_census_103.md:44.
ANALOGUE:    A tie-only comparator is a scale that reports equality of two
             weights but never which pan is heavier; binary search needs the
             heavier pan (the order), not the tie. The living-system analogue is
             Fig 12's separate currencies: `[count]` equality ≠ `[actions]`
             threshold decision, and no amount of equality queries converts one
             into the other without paying the named order bond.
LIMIT:       At 10^6 queries / one year of lifetime, an equality-only halving
             search over an interval of 2^j counts still needs ≥ 2^(j-1) − 1
             queries to exclude the adversary pair (`eqOnly_adversary_no_halving`);
             the cost grows with the count interval, not with the input length.
             All lattice verdicts are formal inside closure(Γ110) only ([D]);
             oracle separations are structural compatibility evidence, never an
             unrelativized refutation of P=NP or P≠NP.
```

## Verbatim between-room questions

> [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
> [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
> [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
> [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

## 1. Exact compile receipt and axiom audit

Command, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean` (declared before first compile, fixed 3 × 180 s per batch, 2 batches):

`powershell -NoProfile -ExecutionPolicy Bypass -File "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run -Owner threshold-110 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierThreshold110.lean -o FrontierThreshold110.olean"`

| batch | attempt | grade | exact outcome / root cause |
|---|---|---|---|
| 1 | 1 | `EXIT=1` | 30 errors from 6 root causes: missing `E` binder in `ExactEqualityDecider` constructor (`:122`); namespace `FrontierTierC43.PEqNP_imp_PPEqP43` (`:179`, actually `FrontierTierC.TierC43`); consecutive doc comments (`:190`); omitted parentheses around substituted proof terms in 34 generated lattice edges (`:217`–`:349`); `rw [hj', pow_succ]` rewriting `j` inside `j-1` (`:456`, `:470`); `Finset.card_Ico` name (`:493`, actually `Nat.card_Ico`); ledger `#print axioms` self-reference (`:835`). |
| 1 | 2 | `EXIT=1` | 8 errors: 4 within-PP-class/cross-degree edge directions (`:254`, `:286`, `:314`, `:350`); `omega` needed `2 ≤ 2^(j-1)` rather than `0 <` for strict upper-half failing term (`:459`); `Nat.card_Ico` subtraction needed `2^j = 2^(j-1)*2` (`:498`). |
| 1 | 3 | `EXIT=1` | 1 error: `hUcard` in `eqOnly_adversary_no_halving` (`:498`) required the explicit `hpow : 2^j = 2^(j-1)*2` identity in context. |
| 2 | 4 | `EXIT=0` | **First clean kernel grade**: 0 errors, 0 warnings, 92/92 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`. |
| 2 | 5 | `EXIT=0` | Corrected off-diagonal non-derivable count in section comment to 111; 92/92 trio-only. |
| 2 | 6 | `EXIT=0` — **FINAL GRADED STATE** | Rechecked 13×13 = 169 pairs (45 off-diagonal derivable + 13 reflexive + 111 non-derivable); 92 unique `#print axioms` lines all strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 errors, 0 warnings. `BUILD-START owner=threshold-110` → axiom lines → `BUILD-END owner=threshold-110 EXIT=0` → `RELEASED C:\Users\Admin\AppData\Local\Temp\opencode\lean-build-slot\build-1.lock`. |

**Axiom audit (attempt 6/6, `EXIT=0`):** all 92 `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`. Representative lines:

```
'FrontierThreshold110.closureGamma110' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.orderPredicate110_iff_pPEqP43' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.eqMemP48_and_orderPredicate110_iff_pPEqP43' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.eqOnly_adversary_no_halving' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.pinned_tightSatBound110_excludes_const_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.imp_PPEqP43_EQMemP48_110' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.imp_FingerprintBridge108_EQMemP48_110' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierThreshold110.threshold110_ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Source hygiene audit:** 0 `sorryAx`, 0 `sorry`, 0 `admit`, 0 `axiom`/`constant` declarations, 0 `native_decide` in code (the single mention of each word is the header's audit statement). No smuggled `hAbs`/`hPP`/`PPSubsetPCeqP48`/`thresholdComparisonEQ49` as a hypothesis of a claimed unconditional bridge. `OrderPredicate110` (`lean/FrontierThreshold110.lean:70`) contains no named atom in its body. Fixed tolerance `E = 0` in all pinned sign-exact statements ([A]); no tolerance re-widening.

## 2. Exact implication lattice in `closure(Γ110)` (deliverable 1)

13 named atoms: `EQMemP48`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `FingerprintBridge108`, `HalfCertShape k`, `ExactCertShape k`, `SharpPSubsetFP40`, `SharpPEqFP43`, `PPEqP43`, `PEqNP40`, `ValiantReceiptAbsence36`, `hPP (PEqNP40 → PPEqP43)` (room spelling `hPP110 := PEqNP40 → PPEqP43`, `:64`), and `StrictMajorityAtPolynomial108 p k`. `k`/`p` are arbitrary but fixed; uncosted `∃ k` consequences are stated separately.

**Result:** 169 directed pairs = 13 reflexive (`Iff.rfl`) + **45 off-diagonal kernel-receiptable named theorems** (`imp_<From>_<To>_110`, `lean/FrontierThreshold110.lean:192`–`:369`, section `:185`–`:418`) + **111 off-diagonal NOT derivable** pairs. Full machine-readable matrix with exact per-pair blocker is `papers/threshold_110.json` → `implication_lattice.matrix`.

### Derivable edges (source ⇒ targets; one theorem per pair)

| source atom | kernel-receiptable targets (all via `imp_<source>_<target>_110` unless noted) | base receipts |
|---|---|---|
| `PPEqP43` | `EQMemP48`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `FingerprintBridge108`, `SharpPSubsetFP40`, `SharpPEqFP43`, `PEqNP40`, `hPP110` | `b_PP_EQMemP48_110` (:107, NEW), `pPSubsetPCeqP48_of_pPEqP43` (U108:122), C49:232, `fingerprintBridge108_of_pPEqP43` (U108:140), C45:122, `sharpPSubsetFP40_imp_pEqNP40` (C40:180) |
| `SharpPSubsetFP40` | same 8 targets (via `b_sharpPSubset_PP_110` → `PPEqP43`), plus `PPEqP43`, `SharpPEqFP43` (`Iff.rfl` / C45:122) | C43:120 (defeq), C45:122 |
| `SharpPEqFP43` | same 8 targets, plus `PPEqP43`, `SharpPSubsetFP40` | C43:120, C45:122 |
| `HalfCertShape k` (fixed k) | `EQMemP48`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `FingerprintBridge108`, `PEqNP40`, `hPP110`, `SharpPSubsetFP40`, `SharpPEqFP43`, `PPEqP43` | `halfCertShape_imp_PPEqP43` (C46:369), `halfCertShape_imp_sharpPEqFP43` (:350) |
| `ExactCertShape k` (fixed k) | same 9 targets | `exactCertShape_imp_PPEqP43` (C46:246), `exactCertShape_imp_sharpPEqFP43` (:206) |
| `PPSubsetPCeqP48` | `thresholdComparisonEQ49` | C49:232 `PPSubsetPCeqP48_iff_thresholdComparisonEQ49` |
| `thresholdComparisonEQ49` | `PPSubsetPCeqP48` | C49:232 |
| `FingerprintBridge108` | `EQMemP48` | U108:110 `fingerprintBridge108_imp_EQMemP48` |
| `EQMemP48`, `PEqNP40`, `ValiantReceiptAbsence36`, `hPP110`, `StrictMajorityAtPolynomial108 p k` | **none** (off-diagonal) | see non-derivable blockers below |

### Conditional / negative facts (not positive edges)

- `eqMemP48_imp_pPEqP43_iff_pPSubsetPCeqP48_110` (`:375`): `EQMemP48 → (PPEqP43 ↔ PPSubsetPCeqP48)`.
- `fingerprintBridge108_sandwich_110` (`:386`): `FingerprintBridge108 → EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)` — **not** `EQMemP48 ∧ PPSubsetPCeqP48`.
- `hAbs_iff_not_sharpPSubsetFP40_110` (`:392`), `hAbs_imp_not_pPEqP43_110` (`:397`), `eqMemP48_imp_hAbs_imp_not_pPSubsetPCeqP48_110` (`:403`), `hPP110_imp_not_PEqNP40_and_hAbs_110` (`:408`), `hAbs_and_pPEqP43_explosion_110` (`:414`).

### Non-derivable pairs: exact failing terms / published oracle separations

All 111 are enumerated per-pair in `papers/threshold_110.json`. Grouped blockers:

1. **`EQMemP48 →` (any other atom):** exact failing term `eqOnly_adversary_no_halving` (:486) + `eqOnly_halving_failing_term` (:451); published: Green 1993 / Rothe 1999 Thm 4.12 `PP^A ⊄ P^{C_=P^A}`, Beigel 1994 `Δ₂P^A ⊄ PP^A`, folklore `P^A=NP^A ∧ PP^A≠P^A`, PSPACE oracle. `EQMemP48` supplies the tie `SharpSATExact ∈ P^{EQOracle48}` (C49:180) and nothing else.
2. **`FingerprintBridge108 →` (anything but `EQMemP48`):** `CanonicalFingerprint103` is an injective equality-only integer scalar with no monotonicity; `fingerprintBridge108_sandwich_110` is the exact maximum. Same four oracle separations.
3. **`PPSubsetPCeqP48` / `thresholdComparisonEQ49 →` (anything but each other):** `pPEqP43_iff_pPSubsetPCeqP48_of_eqMemP48` (U108:130) requires `EQMemP48` as a hypothesis; Beigel 1994 + Green/Rothe block the relativized lift.
4. **Fixed-degree loss (`{PPEqP43, SharpPSubsetFP40, SharpPEqFP43, HalfCertShape k, ExactCertShape k} → HalfCertShape k / ExactCertShape k` at an arbitrary given `k`):** C46:378 / C46:224 / C46:358-359 give only `∃ k'`, never a uniform index.
5. **Fixed pinned polynomial (`… → StrictMajorityAtPolynomial108 p k`):** `p` may fail `∀ C, SharpSAT C ≤ 2^p.eval`; `strictMajorityAtPolynomial108_succ_of_halfCertShape_110` (:586) supplies the comparator only at `p+1` given a bound at `p` (or at some `∃ p`).
6. **`PEqNP40 →` (any atom, including `hPP110`):** `PEqNP40 → hPP110` is equivalent to `hPP110`; only Toda's direction `#P=FP ⇒ P=NP` (C40:180) is proved; folklore and PSPACE oracle falsify `P^A=NP^A, PP^A≠P^A`.
7. **`hPP110 →` (any positive atom):** conditional `PEqNP40 → PPEqP43` supplies no antecedent.
8. **`ValiantReceiptAbsence36 →` (any positive atom):** negative atom `¬ SharpPSubsetFP40` (C40:149); only compound explosion with `PPEqP43`.
9. **`StrictMajorityAtPolynomial108 p k →` (any atom):** single pinned threshold, no free `q`; `eqOnly_adversary_no_halving` + Green/Rothe.

### Compact ASCII dependency diagram (the single unpaid link marked)

```
                        [PPEqP43] <==> [SharpPSubsetFP40] <==> [SharpPEqFP43]
                        (Arora-Barak Lemma 17.7, FrontierTierC45.lean:122)
                          |      |       |        |        |         |
                exists k' |      |       |        |        |         | Toda
                          v      v       v        v        v         v
               [HalfCertShape k]  [ExactCertShape k]      [PEqNP40]  [hPP110]
                          \       /
                           \     /  (via PPEqP43)
                            v   v
                    [OrderPredicate110]  (plain Prop: ∃ k D, D(C,q) ↔ q ≤ SharpSAT C)
                            ^
                            |  *** SINGLE UNPAID LINK ***
                            |  EQMemP48 + OrderPredicate110 <-> PPEqP43
                            |  EQMemP48 alone supplies ONLY the tie predicate
                            |
  [EQMemP48] <---- [FingerprintBridge108] ----> (PPEqP43 <-> PPSubsetPCeqP48 | EQMemP48)
       ^                    |
       | tie only           | injective equality-only scalar, NO order
       |                    v
  [PPSubsetPCeqP48] <==> [thresholdComparisonEQ49]   *** SOLE UNPAID NAMED INGREDIENT ***
                                  (FrontierTierC49.lean:232)

  [ValiantReceiptAbsence36] = ¬[SharpPSubsetFP40]: negative atom, no positive edge;
  [StrictMajorityAtPolynomial108 p k]: one pinned threshold only, strictly below
  [OrderPredicate110]; no edge upward without the missing order at arbitrary q.
  Isolated (no outgoing positive edges): EQMemP48, PPSubsetPCeqP48,
  thresholdComparisonEQ49, FingerprintBridge108, PEqNP40, hPP110,
  ValiantReceiptAbsence36, StrictMajorityAtPolynomial108 p k.
```

## 3. Equality-vs-order gap, made exact (deliverable 2)

**Minimal order predicate (ordinary Prop, no smuggled named atom)** — `FrontierThreshold110.OrderPredicate110` (`:70`):

```lean
def OrderPredicate110 : Prop :=
  ∃ k : ℕ, ∃ D : CNF ℕ × ℕ → Bool,
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ∀ C : CNF ℕ, ∀ q : ℕ, D (C, q) = true ↔ q ≤ SharpSAT C
```

**Exact minimal relation (kernel-receipted, `EXIT=0`, trio-only):**

| theorem (`lean/FrontierThreshold110.lean`) | exact statement |
|---|---|
| `orderPredicate110_iff_exists_halfCertShape` (:151) | `OrderPredicate110 ↔ ∃ k, HalfCertShape k` (uses `tieCert_of_threshold_decider`, C46:279) |
| `orderPredicate110_iff_pPEqP43` (:164) | `OrderPredicate110 ↔ PPEqP43` |
| `eqMemP48_and_orderPredicate110_iff_pPEqP43` (:428) | `EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43` |
| `eqMemP48_and_orderPredicate110_imp_fingerprintBridge108` (:438) | `EQMemP48 ∧ OrderPredicate110 → FingerprintBridge108` |
| `orderPredicate110_imp_fingerprintBridge108` (:444) | `OrderPredicate110 → FingerprintBridge108` |
| `fingerprintBridge108_sandwich_110` (:386) | `FingerprintBridge108 → EQMemP48 ∧ (PPEqP43 ↔ PPSubsetPCeqP48)` |
| `minimal_order_relation_summary_110` (:553) | conjunction of the three relations above |

**Why the literal `EQMemP48 ∧ OrderPredicate110 ↔ FingerprintBridge108` is replaced by the exact sandwich:** `EQMemP48 ∧ OrderPredicate110 → FingerprintBridge108` holds, but `FingerprintBridge108 → OrderPredicate110` does **not**: `CanonicalFingerprint103` (U108:106 via FrontierNewAtom103:95) requires only `score C = score C' ↔ SharpSAT C = SharpSAT C'` (injective equality, no monotonicity), so `FingerprintBridge108` cannot compare `q ≤ SharpSAT C`; the exact failing term is `eqOnly_adversary_no_halving` plus Green 1993 / Rothe 1999 Thm 4.12. Conversely, `FingerprintBridge108 → EQMemP48` and `EQMemP48 → (PPEqP43 ↔ PPSubsetPCeqP48)` are both proved, so the sandwich is the tightest kernel-receiptable statement.

**Reconstruction of unlimited_108 compile 1's failure (explicit general lemmas, pure finite arithmetic, no named atom, no tolerance widening [A]):**

```lean
theorem eqOnly_halving_failing_term {lo j : ℕ} (hj : 2 ≤ j) :
    ∃ s : ℕ, lo + 2 ^ (j - 1) ≤ s ∧ s < lo + 2 ^ j ∧ s ≠ lo + 2 ^ (j - 1)
theorem eqOnly_halving_omega_counterexample :
    0 + 2 ^ (2 - 1) ≤ 3 ∧ 3 < 0 + 2 ^ 2 ∧ 3 ≠ 0 + 2 ^ (2 - 1)
theorem eqOnly_adversary_no_halving {lo j : ℕ} (hj : 2 ≤ j) (Q : List ℕ)
    (hcard : Q.length + 2 ≤ 2 ^ (j - 1)) (D : ℕ → Bool)
    (hD : ∀ s t : ℕ, (∀ K ∈ Q, (s = K ↔ t = K)) → D s = D t) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x))
```

`eqOnly_halving_omega_counterexample` (`lo=0, j=2, s=3`) is the concrete instance of compile 1's three `omega` counterexamples: from `lo + 2^(j-1) ≤ s < lo + 2^j` the equality `s = lo + 2^(j-1)` is NOT forced. `eqOnly_adversary_no_halving` (:486) generalizes this: an equality-query decider with `< 2^(j-1) − 1` queries `s = K` (using `exists_cnfOfCount49`, C49:117, `SharpSAT (r K) = K`, so `EQMemP48` gives exactly `SharpSAT C = K`) cannot decide the halving predicate on `[lo, lo + 2^j)`. It supplies the **tie** but **no deterministic choice of half**, which is exactly `thresholdComparisonEQ49` (C49:225) / `PPSubsetPCeqP48` (C48:205). No additive tolerance was widened: the predicate is exact at `lo + 2^(j-1)` throughout ([A]).

## 4. Pinned vs unpinned ε-net (deliverable 3)

`StrictMajorityAtPolynomial108 p k` (U108:311) = `(∀ C, SharpSAT C ≤ 2^p.eval(|encCNF C|)) ∧ ∃ D, ComputableInPolyDeg k D encCNF encBool ∧ ∀ C, D C = true ↔ 2^p.eval(|encCNF C|) < 2 * SharpSAT C`.

**Exact relation to `PPSubsetPCeqP48` and `FingerprintBridge108`:**

- `StrictMajorityAtPolynomial108 p k` is **strictly weaker** than `PPSubsetPCeqP48` / `OrderPredicate110` / `PPEqP43` in `closure(Γ110)`: it answers only the single pinned threshold `2^p.eval(|encCNF C|) − 1 < SharpSAT C`, whereas `OrderPredicate110` answers `q ≤ SharpSAT C` at arbitrary binary `q`; no binary search over `K` is possible from one pinned threshold (exact failing term `eqOnly_adversary_no_halving`; Green 1993 / Rothe 1999 Thm 4.12 for the relativized lift).
- Positive bridges **into** it: `exists_strictMajorityAtPolynomial108_of_pPEqP43_110` (:576) `PPEqP43 → ∃ p k, StrictMajorityAtPolynomial108 p k`; `strictMajorityAtPolynomial108_succ_of_halfCertShape_110` (:586) `(∀ C, SharpSAT C ≤ 2^p.eval) → HalfCertShape k' → ∃ k, StrictMajorityAtPolynomial108 (p+1) k` (uses `2^(p+1) < 2*s ↔ 2^p + 1 ≤ s`, no subtraction); `fingerprintBridge108_and_pPSubsetPCeqP48_imp_exists_strictMajority_110` (:626) `FingerprintBridge108 → PPSubsetPCeqP48 → ∃ p k, StrictMajorityAtPolynomial108 p k`.
- Neither `StrictMajorityAtPolynomial108 p k → PPSubsetPCeqP48` nor `FingerprintBridge108 → ∃ p k, StrictMajorityAtPolynomial108 p k` is derivable; `pinned_vs_unpinned_relation_summary_110` (:744) records the exact positive half.
- `epsilonNetHalfSign101_pinned_signExact_iff` (U108:333) is `Iff.rfl`: the pinned obligation is `∀ p A, degree-k A with tolerance E at p and count bound at p → StrictMajorityAtPolynomial108 p k`.

**Degenerate witness impossibility once `p` is pinned to the `#SAT` bound:**

Define `LooseSatBound110 p := ∀ C, 2*SharpSAT C ≤ 2^p.eval(|encCNF C|)` (:77) and `TightSatBound110 p := (∀ C, SharpSAT C ≤ 2^p.eval(|encCNF C|)) ∧ ∃ C, 2^p.eval(|encCNF C|) < 2*SharpSAT C` (:82). Kernel-receipted:

| theorem | statement / meaning |
|---|---|
| `looseSatBound110_of_q_plus_one` (:635) | `SharpP.exists_le_two_pow` bound `q` ⇒ `LooseSatBound110 (q+1)`: the unpinned witness `p := q+1, D := false` has slack ≥ factor 2 everywhere |
| `const_false_comparator_iff_looseSatBound110` (:645) | `D := false` satisfies `D C = true ↔ 2^p.eval < 2*SharpSAT C` **iff** `LooseSatBound110 p` |
| `strictMajorityAtPolynomial108_const_false_of_loose` (:666) | loose pinned bound ⇒ degenerate `StrictMajorityAtPolynomial108 p k` (degree 0) |
| `pinned_tightSatBound110_excludes_const_false` (:681) | `TightSatBound110 p → ∀ D, (∀ C, D C = true ↔ 2^p.eval < 2*SharpSAT C) → ∃ C, D C = true` — **the degenerate `D := false` witness is impossible at a tight pinned `p`** |
| `tightSatBound110_imp_not_looseSatBound110` (:692) | `TightSatBound110 p → ¬ LooseSatBound110 p` |
| `pinned_zero_tolerance_estimator_positive` (:703) | fixed `E = 0` ([A]) estimator at tight pinned `p` has `∃ C, 0 < A C` |
| `pinned_signExact_zero_tolerance_nonvacuous` (:723) | `EpsilonNetHalfSign101_pinned_signExact 0 k` + tight pinned `p` + zero-tolerance estimator ⇒ comparator with a true output (not `D := false`) |

**Honesty caveat ([A], [B]): syntactic pinning alone is not enough.** If `p` is pinned to a *loose* count bound (slack ≥ 2, e.g. `p := q + 1`), `D := false` remains a valid degree-0 comparator; the exact condition excluding it is `TightSatBound110 p` (non-vacuity at the pinned `p`), together with the fixed zero tolerance `E = 0`. This is a genuine refinement of unlimited_108's honesty note: the unpinned `p := q + 1` escape is closed exactly when the pinned `p` is tight somewhere, with no re-widening of `E`.

## 5. Corpus cross-check for an existing import of the missing link (deliverable 4)

**Verdict: NONE EXISTS.** No statement in the six named JSON files, the 770 kernel-tested statements (`papers/face_census_103.md:44`: 709 TIP + 61 recovered), or any `lean/Frontier*.lean` theorem signature supplies `PPSubsetPCeqP48` / `thresholdComparisonEQ49` / `StrictMajorityAtPolynomial108` unconditionally without smuggling it.

| searched source | occurrence of target atoms | exact status |
|---|---|---|
| `papers/complement_in_lean_103.json` | 23 `PPSubsetPCeqP48`, 65 `thresholdComparisonEQ49`, 43 `EQMemP48` | all `pair_verdict: still_owes_unpriced_atom`; 21 records state verbatim *"The deterministic threshold step is NOT supplied: … `PPSubsetPCeqP48_iff_thresholdComparisonEQ49` identifies it as `thresholdComparisonEQ49`, and `pp_subset_NPWithOracle_EQOracle48` is only the nondeterministic published inclusion (Green 1993 / Rothe 1999 wall)"* (e.g. row 7 `MyBond92_Animal_communications_02`, row 45 `MyBond92_Mathematical_statistics_01`, row 3 `MyBond92_VLSI_design_02`) |
| `papers/substitute_hPP_106.json` | 4 `PPSubsetPCeqP48`, 6 `thresholdComparisonEQ49`, 1 `SharpSATAtLeast` | `manufactured_substitutes` S1 `HalfThresholdTieSubstitute106` (`lean/FrontierSubstituteHPP106.lean:133`, requires `S`, `D`, `tie` simultaneously) and S2 `CanonicalFingerprintTieSubstitute106` (:176, adds deterministic comparison `L`): **UNPAID / NOT INHABITED / NOT PROVED / hAbs-refuted conditionally**; `anchors.named_atoms_uninhabited` lists both `thresholdComparisonEQ49` and `PPSubsetPCeqP48` |
| `papers/substitute_hAbs_105.json` | 0 | no target atom |
| `papers/non_tip_rescreen_107.json` (1,897 records) | 0 | no target atom |
| `papers/kernel_sweep_104_verdicts.json` | 45 `EQMemP48`, 0 target atoms | 10 `NEW-ATOM-CANDIDATE` reverses land on `EQMemP48 → FingerprintBridge108`, never on the named bridge |
| `papers/mislabel_109_verdicts.json` | 0 | no target atom |
| 770 kernel-tested statements | see `papers/face_census_103.md:44` | 156 `REDUCED-TO-NAMED-ATOM`, 31 `NEW-ATOM-CANDIDATE`, 571 `UNCONDITIONALLY-INHABITED`, 12 `UNCONDITIONALLY-REFUTED`; `CROSSES = 0` |

**Nearest non-suppliers (exact `file:line`):**

- `lean/FrontierRealImport100.lean:344` `shannonSwitchingAlgebra98_imp_thresholdComparisonEQ49` (also `:343` in `FrontierRealImport98`, `:344` in `FrontierRealImport99`): direction `ShannonSwitchingAlgebra98 k → thresholdComparisonEQ49` — field-native ⇒ named atom (import direction), antecedent uninhabited.
- `lean/FrontierTranslation95.lean:292` `combinatoricsEnumerative95_imp_thresholdComparisonEQ49`: same import direction from `CombinatoricsEnumerative95 k`.
- `lean/FrontierTierC49.lean:232` `PPSubsetPCeqP48_iff_thresholdComparisonEQ49`: equivalence between two names of the **same** unpaid atom; supplies no inhabitant.
- `lean/FrontierTierC49.lean:208` `pp_subset_NPWithOracle_EQOracle48`: `PP ⊆ NP^{EQOracle48}` — only the published nondeterministic inclusion.
- `lean/FrontierUnlimited108.lean:252` `epsilonNetHalfSign101_unpaid_sign_exact_unconditional`: inhabits only the unpinned degenerate shape `p := q+1, D := false` with zero `#SAT` content.

**Exact obstruction:** Every theorem with one of the three target conclusions either assumes an uninhabited field-native antecedent (import direction), restates the same unpaid atom under another name, or is an unproved manufactured substitute. The deterministic inclusion `PP ⊆ P^{C_=P}` is **not** a published theorem: Green 1993 / Rothe 1999 Thm 4.12 give `PP^A ⊄ P^{C_=P^A}`, refuting any relativizing proof; Beigel 1994 (`Δ₂P^A ⊄ PP^A`), folklore `P^A=NP^A ∧ PP^A≠P^A`, and the PSPACE oracle block the associated faces. ([C] keeps UNBUNDLE of `EQMemP48` from `thresholdComparisonEQ49` independent from IMPORT of Lemma 17.7 / `HalfCertShape` only for explicitly assumed named bridges.)

## 6. Four-world shadow profile per link

| link | W1 Beigel 1994 `Δ₂P^A ⊄ PP^A` | W2 PSPACE oracle `P^A=NP^A=PSPACE^A ⊋ PP^A` | W3 folklore `P^A=NP^A ∧ PP^A≠P^A` | W4 Green 1993 / Rothe 1999 Thm 4.12 `PP^A ⊄ P^{C_=P^A}` |
|---|---|---|---|---|
| **sole unpaid link** `EQMemP48 + OrderPredicate110 → PPEqP43` (tie + order ⇒ PP=P) | falsified in lift: `PP^A ≠ P^A`; equality and order are not interchangeable | falsified in lift: `P^A=NP^A` but `PP^A≠P^A` | falsified in lift: `P^A=NP^A`, `PP^A≠P^A` | falsified in lift: exact `C_=P^A` equality oracle supplies tie only, no deterministic threshold |
| conditional `EQMemP48 ∧ PPSubsetPCeqP48 → FingerprintBridge108` (`b_EQMemP48_bridge_PP_110` + `b_PP_FingerprintBridge108_110`, U108:146) | kernel-receipted conditionally; at least one antecedent fails in each world, so no unconditional crossing | same | same | same |
| open leg `PEqNP40 → hPP110` | not derivable in `closure(Γ110)` | falsified in lift (`P^A=NP^A, PP^A≠P^A`) | falsified in lift; kills `ExactEqualityFromCode56` | equality/order bridge fails |
| `StrictMajorityAtPolynomial108 p k → PPSubsetPCeqP48` | not derivable: one pinned threshold, no free `q` (`eqOnly_adversary_no_halving`) | same | same | same, plus relativized lift of the target is false |

Shadow worlds are structural compatibility evidence only; none is an unrelativized proof of P=NP or P≠NP.

## 7. Full 16-figure verbatim compliance (13 figures + Fig 14 + Operators + Symbols)

| row | governing line (verbatim, `Fig N :line`) | independent application in `threshold_110` |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | All 169 pairs are indexed individually in `papers/threshold_110.json`; the only metric is the kernel-checked `imp_<A>_<B>_110` receipt, never the aggregate 45/111 coverage ([B] search only). |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome." ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Anchors = `FrontierTierC40.lean:149/180`, `C45.lean:122`, `C46.lean:279/340/350/369/378/399`, `C48.lean:122/205/229`, `C49.lean:180/208/225/232`, `FrontierUnlimited108.lean:110/130/140/146/252/311/333`, and `FrontierThreshold110.olean`. The 111 non-derivable pairs share one equality/order evidence pool, so they are one unbundled named gap, not 111 crossings. |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Dependency chain: `EQMemP48` + `OrderPredicate110` → `PPEqP43` → `HalfCertShape`/`ExactCertShape` → `FingerprintBridge108`; `EQMemP48` alone stops at the tie (`sharpSATExact_mem_PWithOracle_EQOracle48`). Claiming `EQMemP48 → FingerprintBridge108` is a reading below the break; `eqOnly_adversary_no_halving` locates the break exactly. |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | One granularity-1 exact `#SAT` count shape across 13 atoms; actors/currency/anchor vary; the round trip is the 92-line `EXIT=0` / trio-only `#print axioms` receipt. |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `OrderPredicate110`, `LooseSatBound110`, `TightSatBound110`, and all 45 `imp_*_110` are ordinary Lean terms; `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k`, `ExactCertShape k`, `hAbs`, `hPP` remain unsettled ordinary terms. The degenerate ε-net witness pays only for the unpinned formal shape, never the intended sign-exact step. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | GOVERNING SHAPE RULE: effects travel, causes do not. Corpus cross-check (§5) searched 6 JSONs + 770 statements for an existing supplier and found none; 0 new field-native atoms minted, 0 atoms imported unconditionally, `CROSSES = 0`. `OrderPredicate110` is a helper predicate in ordinary terms, not a new field-native atom. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | `threshold_110` differs from `unlimited_108` exactly as the residual demanded: instead of accepting `EQMemP48 → FingerprintBridge108` as an opaque minimal bridge, it unbundles it into `EQMemP48` + explicit `OrderPredicate110`, proves the full lattice, reconstructs compile 1's failing term as general lemmas, and refines the pinned ε-net impossibility to `TightSatBound110`. |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | All verdicts are formal on `closure(Γ110) := FrontierTierC49.ClosureGamma49` under [D]; 6 compiles added no atom. "No corpus supplier" is a closure-relative finding, not an impossibility proof outside `closure(Γ110)` ([D]); oracle separations are compatibility evidence only. |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :30 "your words are borrowed too, so describe the effect" ; :31 "rather than the cause" ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] `UNBUNDLE` splits `EQMemP48` (tie) from `thresholdComparisonEQ49` (order), keeping `IMPORT` (Lemma 17.7 / `HalfCertShape`) independent and only for explicitly assumed named bridges; [B] 45/156 lattice coverage is a filter, never a witness; the witnesses are the 92 `#print axioms` lines. |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | Fixed sliderule [A] (3 × 180 s × 2 batches), `ClosureGamma110` [D], `hPP110`, `OrderPredicate110`, `LooseSatBound110`, `TightSatBound110`, and verdict strings are authored conventions; none yields an unconditional P=NP or P≠NP verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = the 13 named atoms (169 directed pairs) + 770 corpus statements + `EpsilonNetHalfSign101_pinned_signExact`; the degenerate `p := q+1, D := false` witness is a *synthetic* solve of the unpinned formal shape, explicitly graded as wiring without capability. |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | Separate `[bits]`, `[actions]`, `[count]`, `[precision]`: `EQMemP48` supplies tie only; `OrderPredicate110` supplies the threshold at arbitrary `q`; `StrictMajorityAtPolynomial108 p k` supplies only one pinned half; `HalfCertShape` adds `TieCert`. `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`; no currency sum, no tolerance re-widening ([A]). |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | The six Figure-13 atoms recur as named obstacles; 6 compiles never reached `EQMemP48 → OrderPredicate110`; §2/§5 report `UNREACHABLE (sole unpaid named ingredient PPSubsetPCeqP48 ≡ thresholdComparisonEQ49)` explicitly rather than silence. |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Equality-fibre reading (`EQMemP48`), threshold/order reading (`OrderPredicate110`), exact-count reading (`SharpPSubsetFP40` / `hAbs`), and ε-net tolerance reading (`E = 0`, pinned vs unpinned, loose vs tight `p`) stay separate; full lineage to `newatom_103`, `newatom_104`, `substitute_hPP_106`, `unlimited_108`, and compile 1's `omega` counterexamples is kept in §1–§5. |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing ⇒ (`EQMemP48 ∧ OrderPredicate110` ⇒ `PPEqP43` ⇒ `FingerprintBridge108`, never inhabited unconditionally), ⋛ (exact half `2^(p−1)` at fixed zero tolerance [A]), ¬ (`hAbs = ¬ SharpPSubsetFP40`; `CROSSES = 0`). Price of the missing bond = `thresholdComparisonEQ49`; price of compile 1's false search = 3 `omega` counterexamples generalized by `eqOnly_adversary_no_halving`. |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ110) := FrontierTierC49.ClosureGamma49` declared under [D]; `R` = the explicit order predicate `OrderPredicate110` + tight pinned ε-net non-vacuity; the reach is `FrontierThreshold110.lean` + `.olean` + this paper, 0 new field-native atoms. |

**Triangulation / strain test:** Fig 1 :19/:23, Fig 2 :29-30/:40, Fig 3 :20-23, Fig 6 :21-22/:30, Fig 7 :36, Fig 8 :32/:39, Fig 9 :5/:30-31/:54/:60, Fig 11 :70, Fig 12 :46/:117/:125-126, Fig 13 :113/:134, Fig 14 :3/:58 converge on *field free, shape fixed, effects travel, causes do not, search filters are never witnesses*. Strain reported verbatim, never averaged: Fig 13 :35-36 ("adjacency is not duration, an ordering is not a pathway, a pathway is not a direction") vs Fig 14 :58 ("the projection is never the web"). **Explicit figure silence:** no figure line governs whether `PPSubsetPCeqP48` is true outside `closure(Γ110)`, the truth of `hAbs` or `hPP`, or the concrete degree `k` of a future kernel witness.

## 8. Guard, shape rule and five-failures audit

- **Guard:** `SUPPORT × REACHABILITY × NOVELTY` applied per pair: `SUPPORT = 1` (named live Lean theorem at exact `file:line` in `FrontierThreshold110.lean` or inherited batches), `NOVELTY = 1` relative to `atoms(Γ110)` (0 new field-native atoms, 0 unconditional crossings), `REACHABILITY(hAbs, hPP) = 0` (0 face inhabitations, `CROSSES = 0`). Fixed sliderule 3 × 180 s per batch × 2 batches [A], `-Owner threshold-110`; [B] coverage is a search diagnostic only; [C] `UNBUNDLE` and `IMPORT` stay independent; [D] every verdict is formal on `closure(Γ110)` only. **0 edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch**, disjoint deliverables only.
- **Shape rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Field vocabulary is free; the required **shape** is fixed: granularity 1, exact integer currency, polynomial degree `k`, exponential magnitude bound `2^p.eval(|encCNF C|)`, uniform CNF, separate currencies, `C1..C229`, Theorem 58.2 `N = 2^n` full-read floor and S1/S2 shadow survival. **Room 66 bond separation (verbatim names):** `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` (`papers/watson_currency_exchange_bond_66.md` :110-160, :172); `+`, `∥`, `≡`, `→`, `⇒`, `−`, `⋛` are not interchangeable (Fig 12 :46).

**Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415; Fig 2 :40):**

1. **Rooms that rename a closure.** No batch proof is re-run and no theorem statement is changed; all 13 atoms are inherited unchanged, and `closure(Γ110)` is definitionally `closure(Γ49)`. Compile 1's failed equality-only search was repaired by exact `file:line` kernel errors, not renamed into a pass (Fig 7 :36).
2. **The anchor read too narrowly.** Kernel receipts get exact `file:line` + `EXIT=0` / trio-only / `0 sorryAx` grade; [A]-[D] and user words get verbatim grade; `C_i`, Lemma 17.7, Theorem 58.2, S1/S2 and the 16 verbatim figure rows get elementary/theorem grade; [B] coverage gets filter/search grade only. The unpinned degenerate ε-net witness is graded as settling the literal formal shape only.
3. **Inert vocabulary.** Every operative term (`closure(Γ110)`, `OrderPredicate110`, `LooseSatBound110`, `TightSatBound110`, `hPP110`, `EQMemP48`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k`, `ExactCertShape k`, `FingerprintBridge108`, `StrictMajorityAtPolynomial108 p k`, `ValiantReceiptAbsence36`, `PPEqP43`, `SharpPSubsetFP40`) names a declared Lean constant, room condition or JSON field and decides a slot.
4. **Pricing that is descriptive.** Separate `[bits]`, `[actions]`, `[count]`, `[precision]`; no bits-actions sum, no Pareto trade-off passed off as a conversion rate, no re-widening of the fixed `E = 0` tolerance or of the exact half `2^(p−1)` ([A]); the loose-vs-tight pinned `p` distinction is reported as an exact non-vacuity condition, not exploited as a proof of the intended step.
5. **Repetition as traction.** The 45 lattice edges share 18 base link theorems and one transitive closure; they are counted as one unbundled named-obligation reduction, not 45 crossings; `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`.

## 9. No-receipt / no-crossing statement and settlement ([A])

**Final compile receipt:** attempt 6/6 in batch 2 under `-Owner threshold-110`, `EXIT=0`, 0 errors, 0 warnings, 92/92 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`; `lean/FrontierThreshold110.lean` 874 lines / 41,177 bytes / SHA-256 `86b6c05a…`; `lean/FrontierThreshold110.olean` 634,104 bytes. No `refusal_runtime_budget_110` booked.

**Settlement:** `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`, `hAbs_inhabited = false`, `hpp_inhabited = false`, `eqMemP48_inhabited = false`, `pPSubsetPCeqP48_inhabited = false`, `thresholdComparisonEQ49_inhabited = false`, `orderPredicate110_inhabited = false`, `fingerprintBridge108_inhabited = false`. **No unconditional P=NP or P≠NP claim.** The sole remaining unpaid named ingredient is `PPSubsetPCeqP48 ≡ thresholdComparisonEQ49`, equivalently the ordinary-term gap `EQMemP48 → OrderPredicate110`, blocked for relativizing proofs by Green 1993 / Rothe 1999 Thm 4.12, Beigel 1994, folklore, and the PSPACE oracle. The corpus contains no existing import of that link. All verdicts are relative to `closure(Γ110)` ([D]); outside it nothing is asserted.

Exact deliverable paths:
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\FrontierThreshold110.lean`
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\FrontierThreshold110.olean`
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\papers\threshold_110.md`
- `C:\Users\Admin\Desktop\decode\PvNP-Lean\papers\threshold_110.json`
