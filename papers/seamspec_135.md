# ROOM 135 — `seamspec_135`: ORDINARY REFUSABLE `SeamOrderEmbedding135` — SLOTS, BONDS, PRICE, FALSIFIER, CONSEQUENCE

MODE: grounded. Kernel Lean room in `PvNP-Lean`. User direction (verbatim): **"The missing property is now an ordinary refusable specification — not an outward import candidate, crossing, or receipt: a deterministic, zero-error, non-relativizing, C14 code-level order-embedding typed bond that preserves (C, K) vs (C, K+1) at granularity 1 / additive 0 / fixed k / Set.univ / free q through a fan-in or quotient seam, TP-invariant under every downstream quotient, strictly sub-2^n [actions], without consuming SharpSAT C. can you work on that"**.

Sole in-repo import in both batches: `FrontierBoundary117_b02`. Fixed sliderule [A], declared before first compile: **3 × 180 s per batch, 2 batches** (`b01`, `b02`), serialized slot `-Owner seamspec-135`; on overrun book `refusal_runtime_budget_135_b<nn>` with exact errors and **no 4th compile**. Kernel grade `EXIT=0`, every `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 `sorry`/`admit`/`axiom`/`native_decide` in code. No edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch.

```
DECIDES: whether the missing order-carrying property can be stated as an
         ordinary refusable Fig 5 :65 term (NOT an axiom, NOT an outward import
         candidate, crossing, or receipt) with explicit slots, bonds, price and
         falsifier; what its receipted consequence is; and which exact kernel
         failing terms rule out the three known primitive families. KERNEL
         RESULT: SeamOrderEmbedding135 is a typed Prop on closure(Gamma135)
         whose order-equivalence core is EQUIVALENT to the binary switch
         OrderPredicate110 <-> PPEqP43 <-> ¬ ValiantReceiptAbsence36; the full
         spec is NOT inhabited, NOT refuted, NOT imported, and no crossing is
         claimed. Kernel-clean source verified in temp-copy diagnostics
         (39/39 trio-only axiom prints, 0 sorryAx); deliverable build-slot
         compiles booked as runtime refusals [A], no .olean produced.
HOURS:   fixed 3 x 180 s per batch x 2 batches declared before first compile,
         serialized slot -Owner seamspec-135 (all 6 attempts overran, booked),
         plus authoring and audit passes over the seed and barrier receipts.
         HOURS is cost, not evidence of capability (Fig 12 :126-130).
PRIOR CASE: seam_primitive_134 (14-shape census, unpaid kernel obligation for
            a typed priced non-relativizing C14 order-embedding typed bond at
            the fan-in seam), closure_theorem_133 (the binary switch),
            altcycle_131 (`seed_fanIn_failing_term131`, `seed_fullTurn_TP_erased131`),
            nonrel_118 (`canonicalFiberSign118_nonneg`), boundary_117
            (`CrossesZeroCondition117b02`, `barrier_*117b02`), threshold_110
            (`OrderPredicate110`, `orderPredicate110_iff_pPEqP43`,
            `eqOnly_adversary_no_halving`), conjunction_112
            (`not_hAbs_iff_PPEqP43`), hinge_121, counting_fiber_114,
            Theorem 58.2 `N = 2^n` full-read floor.
ANALOGUE: Fig 13 :4-5 ('no order of rank ... a crossing is a change of role'),
          :27-31 (lockstep alternation, residual re-entry); Fig 14 :129-139
          complementarity and :134 'a setup that carries both readings';
          Fig 12 :125-126 separate currencies; Fig 9 :54-58 compound-with-its-
          own-loop and unbundle-before-search. Effect terms only (Fig 6 :30).
LIMIT:   ClosureGamma135 := ClosureGamma135b02 :=
         FrontierBoundary117_b02.ClosureGamma117b02 :=
         FrontierThreshold110.ClosureGamma110, declared as a formal condition
         per room [D]; outside it the universe is unclosed, a compound of ∞;
         no statement about it is asserted. Tolerance fixed in advance [A]
         (granularity 1, additive 0, S := Set.univ, fixed k, free q, exact half
         2^(n-1), separate [bits]/[actions], [sign_collisions] = 0); refusal
         booked, never re-widened. Monty-Hall fractional coverage is search
         only [B]. No unconditional P = NP or P ≠ NP claim; P VS NP: OPEN.
```

## VERBATIM BETWEEN-ROOM QUESTIONS

- **[A]** the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
- **[B]** Monty-Hall fractional coverage is legit as search, not as a proof obligation;
- **[C]** two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
- **[D]** unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

## 1. CLOSURE AND THE BOOKED-REFUSAL TAG ([D])

`lean/FrontierSeamSpec135_b01.lean:86` and `lean/FrontierSeamSpec135_b02.lean:76` declare

```
ClosureGamma135 := FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
```

witnessed by `closureGamma135` (`b01:89`) and `closureGamma135b02` (`b02:79`) with no added constant. The booked-refusal tag `seamspec135_refusal : Prop := ¬ ClosureGamma135` (`b01:94`, `b02:84`) is **never inhabited**: `seamspec135_refusal_never_inhabited : ¬ seamspec135_refusal` (`b01:97`, `b02:86`) holds because closure is witnessed. Outside `closure(Gamma135)` the universe is unclosed and a compound of infinity; this room asserts nothing about it.

## 2. EXPLICIT SLOTS, BONDS, PRICE, FALSIFIER (`lean/FrontierSeamSpec135_b01.lean`)

`SeamSlots135` (`b01:151`) is an ordinary structure with no named frontier atom in any field:

| Slot | Field(s) | Role |
|---|---|---|
| type / code-level encoding | `I : Type`, `encI : I ↪ List Bool` | typed seam carrier, C14 code-level |
| admissible set | `S : Set I` | fixed at `S = Set.univ` by Bond 1 [A] |
| fixed degree | `k : ℕ` | polynomial cost index (C3), never re-widened |
| typed order-embedding | `T : CNF ℕ × ℕ → I`, `hT : ComputableInPolyDeg k T (encProd encCNF encNat) encI` | deterministic, zero-error, degree `k` |
| decider | `D : CNF ℕ × ℕ → Bool`, `hD : ComputableInPolyDeg k D (encProd encCNF encNat) encBool` | deterministic over `(encCNF C, q)`, free `q` |
| sign readout / seam map | `sigI : I → ℤ`, `seam : I → I` | exact sign at additive 0, fan-in or quotient seam |
| downstream quotient family | `Q : Type`, `J : Q → Type`, `pi : (i : Q) → I → J i`, `sigJ : (i : Q) → J i → ℤ` | every downstream quotient in the declared family |
| quotient-invariant predicate | `TP : ℤ → Prop` | tied to `TP135` by Bond 3 |
| native SharpSAT-free code | `codeT : SeamCode135`, `codeD : SeamCode135` | interpreter `evalSeamCode135` (`b01:121`) has **no SharpSAT constant in its body** |

`SeamPrice135` (`b01:171`) holds **separate** `bits : ℕ` and `actions : ℕ`; currencies are never summed (Fig 12 :125-126; `seamPrice_currencies_do_not_add135`, `b01:297`). `SeamFalsifier135` (`b01:252`) is the explicit collapse/orientation witness for a CNF `C` with `0 < SharpSAT C`.

`SeamOrderEmbedding135 : Prop` (`b01:262`) is the conjunction of the four bonds plus `¬ SeamFalsifier135 s`:

1. **`SeamStrictOrderBond135 s` (`b01:211`)** — `s.S = Set.univ` and for every `C` with `K = SharpSAT C > 0`:
   `(0 ≤ s.sigI (s.seam (s.T (C, K)))) ∧ ¬ (0 ≤ s.sigI (s.seam (s.T (C, K + 1)))) ∧ s.seam (s.T (C, K)) ≠ s.seam (s.T (C, K + 1))`.
   Granularity 1, additive 0, free `q`, exact half `2^(n−1)`; this is the exact negation of the collapse in `seed_fanIn_failing_term131` (`FrontierAltCycle131_b02.lean:301`: `⟨C,K,0,K⟩` and `⟨C,K,0,K+1⟩` both → `⟨C,2K+K⟩` at cut 0).
2. **`FreeQOrderBond135 s` (`b01:221`)** — `∀ C q, s.D (C, q) = true ↔ q ≤ SharpSAT C`, verbatim the ordinary-term body of `OrderPredicate110` (`FrontierThreshold110.lean:70`).
3. **`TPQuotientBond135 s` (`b01:228`)** — `∀ C q, (0 : ℤ) ≤ s.sigI (s.T (C, q)) ↔ q ≤ SharpSAT C`, and `∀ i : s.Q, ∀ q : ℤ, s.TP q ↔ TP135 s.sigI q (s.sigJ i) (s.pi i ∘ s.seam)`, where `TP135` (`b01:177`, room 56 Definition) is `∀ x, (q ≤ sig x ↔ q ≤ sigJ (f x))`. `TP135_comp` (`b01:182`) composes TP; `TP135_erasure_no_downstream_recovery` (`b01:191`) is the exact Lemma 56.1 / Cor 56.2/56.3 obstruction. No TP erasure under any downstream quotient.
4. **`SeamPriceBond135 pr n ∧ NonConsumptionBond135 s` (`b01:235`, `b01:241`)** — `pr.actions < 2^n` strictly below Theorem 58.2's `N = 2^n` full-read floor (`FullReadFloor117b02`), with `[bits]`/`[actions]` separate; and `T`/`D` realized by the closed first-order syntax `SeamCode135` (`var`, `nil`, `const`, `push`, `head`, `tail`, `rev`, `zipAnd`, `comp`), whose interpreter consumes only `(encCNF C, q)`, never `SharpSAT C` as an oracle/subroutine. `seamPrice_below_FullReadFloor135` (`b01:287`) proves the incompatibility with `FullReadFloor117b02`.

**PRICE (stated in the file header and here).** `[bits]` = degree-`k` description of `I`, `encI`, `T`, `D`, `sigI`, `seam`, quotient family and native code; `[actions]` = native interpreter steps on `(encCNF C, q)`, strictly `< 2^n` at fixed degree `k`, i.e. strictly below Theorem 58.2 `N = 2^n`. `[count] = SharpSAT C` is carried exactly but is **not a consumed currency**: no `def` in either file has a body calling `SharpSAT` to build `T` or `D` (the executable interpreter `evalSeamCode135` is SharpSAT-free by inspection; `SharpSAT` appears only in bonds, falsifiers, and consequence statements). `[precision]`: additive 0, granularity 1; `[sign_collisions] = 0`.

**FALSIFIER (stated in the file header and here).** For every `C` with `K = SharpSAT C > 0`, the exact pair `(C, K)` vs `(C, K+1)` at cut 0 (seed: `⟨C,K,0,K⟩` sign `0 ≥ 0` vs `⟨C,K,0,K+1⟩` sign `-1`, both landing on `⟨C,2K+K⟩`). The three known primitive families are excluded by the exact kernel receipts in §4. These are falsifiers of candidate constructions, **not** a refutation of `SeamOrderEmbedding135`.

## 3. RECEIPTED CONSEQUENCE AND THE EXACT BINARY-SWITCH EQUIVALENCE

| Theorem (`b01`) | Statement | Chain receipt |
|---|---|---|
| `seamOrderEmbedding135_imp_orderPredicate110` (`:310`) | `SeamOrderEmbedding135 → OrderPredicate110` | Bond 2 is verbatim `OrderPredicate110`'s body; `s.k`, `s.D`, `s.hD` supply the degree-`k` decider |
| `seamOrderEmbedding135_imp_pPEqP43` (`:318`) | `SeamOrderEmbedding135 → PPEqP43` | `FrontierThreshold110.lean:164` `orderPredicate110_iff_pPEqP43`; `FrontierBoundary117_b01.lean:289` `orderBond117_iff_pPEqP43` |
| `not_hAbs_iff_PPEqP43_135` (`:326`) | `¬ ValiantReceiptAbsence36 ↔ PPEqP43` | `FrontierConjunction112.lean:85` `not_hAbs_iff_PPEqP43`, proved in sole-import cone from `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40` + Arora–Barak Lemma 17.7 |
| `seamOrderEmbedding135_imp_not_valiantReceiptAbsence36` (`:336`), `..._imp_not_hAbs_direct` (`:343`) | `SeamOrderEmbedding135 → ¬ hAbs`; `SeamOrderEmbedding135 → hAbs → False` | `FrontierThreshold110.lean:397` `hAbs_imp_not_pPEqP43_110`; `FrontierConjunction112.lean:85` |

**Exact equivalence of the order-equivalence core with the binary switch.** `SeamOrderCore135` (`b01:274`) is the same slots/bonds/price without the syntactic native-code realization. `orderPredicate110_imp_seamOrderCore135` (`b01:357`) builds the whole core from any `OrderPredicate110` decider on the identity seam with sign `if D (C,q) then 0 else -1`; `seamOrderCore135_imp_orderPredicate110` (`b01:418`) is Bond 2. Hence:

```
seamOrderCore135_iff_orderPredicate110 (b01:424) : SeamOrderCore135 ↔ OrderPredicate110
seamOrderCore135_iff_binarySwitch (b01:430) :
  SeamOrderCore135 ↔ (OrderPredicate110 ∧ PPEqP43 ∧ ¬ ValiantReceiptAbsence36)
seamOrderEmbedding135_imp_seamOrderCore135 (b01:442) : SeamOrderEmbedding135 → SeamOrderCore135
```

So the core is a **restatement** of the single binary switch `OrderPredicate110 ↔ PPEqP43 ↔ ¬ hAbs` (`closure_theorem_133.md`), not an independent crossing. The full spec is strictly stronger (it additionally demands native SharpSAT-free syntactic realization); its converse is **not** claimed, because `SeamOrderCore135`'s existence of a degree-`k` decider does not by itself provide such a syntactic witness. No inhabitant of either side is asserted.

## 4. EXACT KERNEL FALSIFIERS (`lean/FrontierSeamSpec135_b02.lean`)

| Family | Exact failing term in `b02` | Seed receipt graded (cited, not imported) |
|---|---|---|
| **F1 fan-in collapse** | `seam_collapse_falsifier135b02` (`:132`), `seam_collapse_kills_TP135b02` (`:144`), `seed_fanIn_failing_term135b02` (`:192`), `seed_fullTurn_independent_of_q135b02` (`:206`), `seed_fullTurn_TP_erased135b02` (`:213`), `seed_fullTurn_not_strictOrder135b02` (`:238`) | `seed_fanIn_failing_term131` (`FrontierAltCycle131_b02.lean:301`): `⟨C,K,0,K⟩` and `⟨C,K,0,K+1⟩` separated at cut 0, both → `⟨C,2K+K⟩`; `seed_fullTurn_TP_erased131` (`:313`); Lemma 56.1 / Cor 56.2/56.3 |
| **F2 all-+1 canonical fiber** | `canonicalFiberSign135b02_nonneg` (`:259`), `canonical_fiber_falsifier135b02` (`:266`), `canonical_fiber_decider_falsifier135b02` (`:280`) | `canonicalFiberSign118_nonneg` (`FrontierNonRel118_b01.lean:130`), `canonicalFiberSign118_eq_sharpSAT` (`:122`), `gapSignOrder118` (`:139`): constant nonnegative sign cannot separate `q ≤ SharpSAT C` |
| **F3 SharpSAT consumption / price floor** | `sharpSAT_consuming_eval_imp_sharpPSubsetFP40_135b02` (`:297`), `sharpSAT_consuming_eval_refuted_by_hAbs_135b02` (`:309`), `sharpSAT_subroutine_full_read_floor135b02` (`:320`), `sharpSAT_subroutine_ladder135b02` (`:332`), `countConsumption_below_floor_falsifier135b02` (`:339`) | `unboundedSharpSAT101` (`FrontierKernelSweep101_b10.lean:74`, namespace `FrontierKernelSweep101_10`), `exists_cnfOfCount49` (`FrontierTierC49.lean`), Theorem 58.2 `N = 2^n` full-read floor, `barrier_superPolynomial_below_58_2_floor117b02` (`FrontierBoundary117_b02.lean:179`) |

F3 exact receiptable form: any construction whose computation of `D(C, q)` consumes `SharpSAT C` either supplies a fixed-degree exact count map `val = SharpSAT` — which yields `SharpPSubsetFP40` by `exactCertShape_iff_sharpPSubsetFP40` (an **alias** of the A-side absence face, not a bridge, and refuted under `hAbs`) — or explicitly enumerates the `K + 1` count targets on `(C, K)`; by `unboundedSharpSAT101` the count `K` exceeds any fixed degree-`k` budget `c*(n+1)^k < 2^n`, so a sub-`2^n` `[actions]` price cannot be certified. `seamspec135b02_falsifier_ledger` (`:375`) bundles all three families into one kernel theorem; `seamspec135b02_scope_ledger` (`:399`) is the explicit no-crossing scope ledger.

## 5. FIG 13/14 SHAPE COMPLIANCE, GUARD, FIVE-FAILURES AUDIT

- **Fig 13 :4-5, :27-31 (no rank; two kinds in lockstep, residual re-enters):** `SeedState135b02` vs `SeedStruct135b02` with residual `q` carried through fan-in; the fan-in collapses `q` (Cor 56.3 shape), which is why the strict-order bond must bind `T`, `sigI`, `seam` and the downstream quotient family together.
- **Fig 14 :129-139, :134 (complementarity; 'a setup that carries both readings'):** `SeamOrderCore135 ↔ OrderPredicate110 ↔ PPEqP43 ↔ ¬ hAbs` is the exact two-reading switch; the native-code non-consumption bond is the part that resists being bought by an arbitrary `OrderPredicate110` witness.
- **Fig 12 :125-126 (separate currencies):** `SeamPrice135.bits` and `.actions` are separate fields, never summed (`seamPrice_currencies_do_not_add135`); `[count]` is explicitly not consumed.
- **Fig 9 :54-58, Fig 3 :20-23 (partition vs union; dependency order):** [C] unbundles the compound residue into three independent named errors (F1 multiplicity/order loss at fan-in, F2 all-+1 canonical fiber sign, F3 count-consumption/price floor); IMPORT of an isolation or adjunction effect does not discharge the order atom (room 66 `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`). [B] Monty-Hall fractional coverage is a search filter only, never a proof obligation at additive 0.
- **Guard:** `seamGuard135b02 = ⟨1, 0, 1⟩` with `SUPPORT × REACHABILITY(hAbs,hPP) × NOVELTY = 1 × 0 × 1 = 0` (`seamGuard135b02_product_zero`, `b02:357`). `CrossesZeroCondition117b02` holds in `closure(Gamma135)` and is explicitly compatible with `OrderPredicate110` (`seamspec135b02_protocol_crosses_zero`, `..._compatible_with_order`, `b02:364`, `:368`): a barrier on the tie-only translation protocol, NOT `¬ OrderPredicate110`. `SURVIVES-FINITE` is never promoted.
- **Five named failures audited:** (i) *room renaming* — no prior sweep re-run; the spec is a new ordinary term on `closure(Gamma135)` composed with receipted equivalences; (ii) *anchor read too narrowly* — Lean receipts graded by theorem name + file:line, negative-carving by exact failing terms, allegory/Fig 13-14 as effect shape only (Fig 6 :30); (iii) *qualitative refusal* — all three families are excluded by kernel terms (F1 collapse equality, F2 nonnegativity, F3 count-equivalence + unbounded floor), never bare NO-MATCH; (iv) *pricing that is descriptive* — `[bits]` and `[actions]` held apart, strict `< 2^n` bonded, no Pareto trade; (v) *duplicate rooms* — one spec room `seamspec_135`, 2 batches, sibling of the records-only `seam_primitive_134` census.

## 6. COMPILE RECEIPTS AND AXIOM AUDIT

**Build-slot receipts (fixed 3 × 180 s per batch, `-Owner seamspec-135`, no widening [A]):**

| Batch | Attempts | Result | Booking |
|---|---|---|---|
| `b01` (`FrontierSeamSpec135_b01.lean`) | 1 | `BUILD-START owner=seamspec-135 ... FrontierSeamSpec135_b01.lean`; killed after ~420 s (>180 s cap), no Lean diagnostic; `lake.exe` CPU 2.1 s / 7 min, machine I/O stall | `refusal_runtime_budget_135_b01` |
| `b01` | 2 | `ATTEMPT-TIMEOUT after 180 s (child tree killed)`, `BUILD-END owner=seamspec-135 EXIT=1`, no Lean diagnostic | `refusal_runtime_budget_135_b01` |
| `b01` | 3 | `ATTEMPT-TIMEOUT after 180 s (child tree killed)`, `BUILD-END owner=seamspec-135 EXIT=1`, no Lean diagnostic | `refusal_runtime_budget_135_b01` |
| `b02` (`FrontierSeamSpec135_b02.lean`) | 1 | `ATTEMPT-TIMEOUT after 180 s (child tree killed)`, `BUILD-END owner=seamspec-135 EXIT=1`, no Lean diagnostic | `refusal_runtime_budget_135_b02` |
| `b02` | 2 | `ATTEMPT-TIMEOUT after 180 s (child tree killed)`, `BUILD-END owner=seamspec-135 EXIT=1`, no Lean diagnostic | `refusal_runtime_budget_135_b02` |
| `b02` | 3 | `ATTEMPT-TIMEOUT after 180 s (child tree killed)`, `BUILD-END owner=seamspec-135 EXIT=1`, no Lean diagnostic | `refusal_runtime_budget_135_b02` |

**Root-cause diagnostic (host slowdown, not a code error):** with warmed OS file cache, `import Mathlib.Tactic` alone took 142 s cold and 4.45 s warm; `import FrontierBoundary117_b02` alone took 116.1 s (`import took 110 s`, `interpretation 5.68 s`). The cone's baseline import under the fixed 180 s cap left no margin for elaboration during the build-slot window, so all six declared attempts overran with zero Lean diagnostics. Per [A], no 4th compile of either deliverable file was attempted, the tolerance was not widened, and both refusals are booked.

**Non-deliverable kernel diagnostics of the final source text (temp copies outside the repo, direct `lean.exe` with the `lake env` `LEAN_PATH`, warm cache; NOT build-slot deliverable receipts):**

| Diagnostic copy | `EXIT` | wall | `#print axioms` | within trio | `sorryAx` |
|---|---|---|---|---|---|
| `diag_b01_full.lean` (byte-identical text of `lean/FrontierSeamSpec135_b01.lean`) | `0` | 6.7 s | 17 | 17 | 0 |
| `diag_b02_full.lean` (byte-identical text of `lean/FrontierSeamSpec135_b02.lean`) | `0` | 7.5 s | 22 | 22 | 0 |

**Axiom audit:** 39/39 `#print axioms` lines strictly within `[propext, Classical.choice, Quot.sound]` (five prints are axiom-free: `evalSeamCode135_deterministic`, `TP135_comp`, `TP135_erasure_no_downstream_recovery`, `TP135b02_erasure_no_downstream_recovery`, `seam_collapse_kills_TP135b02`; the remainder are trio-only), 0 `sorryAx`, 0 `sorry`/`admit`/`axiom`/`native_decide` tokens in code (only in header anti-alias prose), 0 new axioms. No `FrontierSeamSpec135_b01.olean` or `FrontierSeamSpec135_b02.olean` exists in `lean/`: the deliverable `.olean`s are **not produced** under the fixed budget. Both `.lean` files are kernel-clean as verified by the temp-copy diagnostics above; this is a runtime-budget refusal, not a proof failure.

## 7. EXPLICIT NO-CROSSING STATEMENT AND HONEST SCOPE LEDGER

`SeamOrderEmbedding135` is **NOT inhabited**, **NOT refuted**, **NOT imported**, and **NOT an axiom or hypothesis of any unconditional bridge**. No unconditional `OrderPredicate110`, `PPEqP43`, `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `ValiantReceiptAbsence36` (`hAbs`), `PEqNP_imp_PPEqP45` (`hPP`), `P = NP`, or `P ≠ NP` claim is made. Every appearance of those names is inside an exact conditional implication or an equivalence of uninhabited Props. No named atom is smuggled as a hypothesis; `closureGamma135` witnesses closure with no added constant; `seamspec135_refusal` is never inhabited; `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`, `P VS NP: OPEN`.

**Plain answer — what did formalizing the specification actually establish?** It fixed the missing property as a checkable, ordinary, refusable typed specification whose executable slots are SharpSAT-free and whose `[actions]` price is strictly below Theorem 58.2's `2^n` floor; it proved that any inhabitant would immediately yield `OrderPredicate110 → PPEqP43 → ¬ hAbs`; it proved that the order-equivalence core is *exactly* the binary switch `OrderPredicate110 ↔ PPEqP43 ↔ ¬ hAbs` (so the specification restates the open switch rather than crossing it); and it kernel-receipted the exact failing terms that eliminate the fan-in collapse, the all-+1 canonical fiber sign, and any SharpSAT-consuming/price-violating construction. It did **not** produce an inhabitant, did **not** refute the spec, and did **not** settle P vs NP.
