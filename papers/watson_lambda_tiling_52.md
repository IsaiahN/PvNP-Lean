# WATSON ROOM 52: records-only exact finite-ground test of the TILING condition for the minority acceptance fiber (unbundled from C-PROD)

MODE: grounded. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced. Deliverables: this file plus `scripts/newmath_52_ground.py` and its exact output `scripts/newmath_52_ground_results.json`. `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, `scripts/newmath_48_ground.py`, `scripts/newmath_50_ground.py`, and `scripts/newmath_51_ground.py` are imported, never modified. No P = NP claim and no P != NP claim.

```
DECIDES:     if exact finite ground on small TRIBES / CNF / AC0 / read-once
             circuits admits a polynomial-size exact-cover / pairing tiling
             of the minority acceptance fiber by valid cosets -> name the
             syntax-indexed recursion and its unbundled price; if exact
             finite ground names a covering obstruction that density cannot
             cross -> book the named tiling/overlap falsifier with its exact
             finite witness and leave polynomial-size syntax-indexed tiling
             production UNINHABITED (A != B: different acts, so the ground
             test was run).
HOURS:       one records-only derivation + one exact integer Python ground
             test (859.69 s wall clock; 24 exact circuit evaluations on the
             imported full-coset lattice n <= 7 up to 387,987 cosets /
             3,351,149 split edges, 2 COMPLETE full-coset censuses at n = 8
             over 7,866,259 cosets each, 52 exact integer set-partition
             searches for tau_fiber and tau_pair, exact cover-witness
             verifications, 0 identity failures, 0 covering-chain
             violations; 0 Lean compiles, 0 wrapper calls, 0 kernel receipts).
PRIOR CASE:  PvNP-Lean/papers/newmath_48.md + scripts/newmath_48_ground.py
             (HEAD 3b82ad14: Lambda-bond invented, T1 0/68,563);
             PvNP-Lean/papers/watson_lambda_production_50.md +
             scripts/newmath_50_ground.py (HEAD a3a1e034: C-EXIST refuted
             by ELCS / C1-C2); PvNP-Lean/papers/watson_lambda_circuit_51.md
             + scripts/newmath_51_ground.py (HEAD 5524fffc: LB1,
             TribesMinorityFiberCovering, LinearInCircuitSize51 falsified,
             density sufficiency falsified, structural condition =
             minority-fiber coset covering with density necessary but NOT
             sufficient).
ANALOGUE:    exact warehouse slotting with a fixed pallet vocabulary
             (actors: scarce minority items / bulk majority items / standard
             pallet shapes / a written packing recursion; currency: exact
             item counts and pallet labels, additive precision 1; anchor:
             the shipped count). A fractional fill plan (Monty-Hall coverage)
             is a legitimate search heuristic, never a proof obligation: the
             scarce items can be fractionally covered at 81/16 pallets while
             no integral disjoint packing exists below 9 pallets, because
             pallets that fit the scarce load overlap on the dock floor
             (majority fiber) and cannot be simultaneously placed.
LIMIT:       at n = 10^6 / one year of lifetime, the tiling question is
             tau_fiber(C) <= poly(|C|), tau_pair(C) <= poly(|C|), and
             Lambda*(C) <= poly(|C|) with additive precision < 1 and
             desc(T_C) <= poly(|C|) [bits], act(T_C) <= poly(|C|) [SAT
             actions], held apart. A family whose exact fiber-cover number
             grows exponentially in |C| is not the conversion, however
             cheap its circuit description.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed finite-ground budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_52_ground.py` and emitted verbatim into `scripts/newmath_52_ground_results.json`:

| item | fixed value | outcome |
|---|---|---|
| B1 max n for imported full-coset lattice + `Λ*` DP | n = 7; cosets ≤ 388,000; split edges ≤ 3,600,000 | reached (387,987 cosets; 3,351,149 edges at n=7) |
| B2 max exact circuit evaluations on n ≤ 7 lattice | 24 named circuits only; ≤ 60 gates / ≤ 1,000 syntax bits | 24 used |
| B3 max functions for COMPLETE n = 8 coset census | 2 functions (TRIBES_4, CNF_AND_4); ALL subspaces d = 1..8 + 256 d=0 singletons; ≤ 8,000,000 cosets scanned per function; **NO `Λ*` DP at n=8** | 7,866,259 cosets per function (exact full lattice), 2 functions |
| B4 exact cover search caps (per call, exact integer) | k ≤ 9 blocks at n=8 (k ≤ 12 at n≤7); ≤ 300,000 nodes; ≤ 180 s; on cap → named refusal | see §S5.3; `CNF_AND_4` k=9 refusal booked if cap fires, no re-widening |
| B5 wall-clock cap | 900 s, hard abort → `BUDGET_ABORTED` + named refusal booked | see results JSON `status` |
| B6(i) T1 identity tolerance | **0** failures allowed, exact integer arithmetic | 0 failures |
| B6(ii) LB1 + four-stage covering chain consistency | 0 violations allowed | 0 violations |
| B6(iii) candidate-law tolerance | exact stated bounds only; witnesses book named failing terms, no re-widening | `DensitySufficiency52`, `FractionalTiling52`, `LinearTilingRecursion52` booked |
| B6(iv) two currencies | `desc` [bits] and `act` [SAT actions] reported separately, **never summed** | held apart |
| B6(v) claim boundary | no P = NP / P != NP claim | held |

**Code-defect aborts (no tolerance widened, no verdict written):** four defects were caught before any results JSON was emitted, all fixed at **identical budget and identical fixed battery**: (1) `assert len(battery) == BUDGET["max_exact_evaluations_n7"]` fired (23 named entries vs budget 24); the named room-51 circuit `CNF_6_M2_W3_S62` was added to reach the identical declared count 24. (2) `verify_witness` asserted on H-block pair images because the `enforce_pairs=False` candidate dedupe had replaced the pair-image field by 0; the dedupe now retains the true `(maskM, maskMp)` witness data while ignoring `maskMp` in the search constraints. (3) the same dedupe's dominance comparison indexed the newly stored `(mp, v)` pair with `old[1], old[0]` instead of `old[1][1], old[1][0]`; a `TypeError` fired on the first circuit, fixed by correcting the index. (4) `verify_witness` compared the `M`-index bitmask `maskM` directly against the `2^n`-bit point mask `qm` on a Z leaf; the verifier now recomputes `maskM` from `qm` over `Mpoints` for every leaf label before checking Z/F/H/A validity. No budget value, n bound, k bound, node cap, or wall cap was widened.

- **[B] Monty-Hall fractional coverage.** The exact fractional dual bound `|M|/B_M` (uniform weight `1/B_M` on every minority point, feasible because every valid coset covers ≤ `B_M` points of `M`) and the fractional set-partition LP relaxation are **search/diagnosis only**, never a proof obligation and never a receipt. Every verdict below is discharged by exact integer coset enumeration, exact integer set-partition search, exact cover-witness verification, or exact full-coset DP (n ≤ 7). At TRIBES_4 the fractional dual is exactly `81/16 = 5.0625` (ceil 6) while the exact integral fiber-cover number is 9: the fractional/integral gap is itself a measured obstruction, not a tolerance dial.

- **[C] Two independent moves: unbundle vs import, when a compound residue is actually two named errors.** Room 50 unbundled C-EXIST (truth-table existence, refuted by ELCS/C1-C2) from C-PROD (syntax-indexed production). Room 51 took C-PROD alone and isolated `TribesMinorityFiberCovering` (LB1 density necessary but not sufficient), while explicitly leaving its own structural condition "minority-fiber coset tiling" uninspected. This room **unbundles that structural condition into four separately priced stages** `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*` (Lemma 52.1) and separates **three independent named failures** (a) density shortfall, (b) tiling/overlap obstruction (itself split into fiber packing, pair collision, majority overlap), (c) constructibility obstruction, per §S5.5. Room 48 T1, room 50 C1/C2 and ELCS, room 51 LB1, `TribesMinorityFiberCovering`, `Rec_Tribes`, `Rec_LinearSyntax`, `Rec_JuntaBounded`, and M2 (`PP = P ⇔ #P = FP`, Arora-Barak Lemma 17.7 / `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43`) are **IMPORTED**, never re-derived or re-refuted.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Γ52)` = `closure(Γ51)` (HEAD `5524fffc`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `circuit_angle_relativization.md`, `downloads_reference_scan.md`, `banked_new_math_derivation.md`, `watson_new_math_T.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms-48/50/51 ground scripts/results/papers and `watson/FIGURES_TEXT.md` + `watson/LOCAL_PRACTICE.md`) + this room's `scripts/newmath_52_ground.py`, `scripts/newmath_52_ground_results.json`, and `papers/watson_lambda_tiling_52.md`. Outside `closure(Γ52)` the universe is **unclosed and a compound of infinity**: all poly-size circuit families, all asymptotic price laws, all m beyond the verified finite rungs, and the evolving literature are not closed by this declaration. Lemma 52.1 and the exact integer lower bounds on `τ_fiber`, `τ_pair`, `Λ*` are elementary finite theorems about the Boolean cube (valid for every n); every "no construction found in closure" is a formal condition on this declared closure and on the stated finite ground, never a mathematical impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook theorems anchor to published statement plus exact PDF page; ground identities, coset censuses, lower bounds and cover witnesses anchor to exact integer/bitmask computation in `scripts/newmath_52_ground_results.json`. No citation is promoted to a kernel receipt and no kernel term is demanded for a finite counting or covering argument.

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** one circuit truth table `f_C`, one minority acceptance fiber `M`, one syntax-indexed exact-cover / pairing-tiling recursion `Π`. Symmetry: `f_C` and `T_C` are not interchangeable; `M` and its complement `M'` are not interchangeable (Z/F swap under complementation, H and A are self-dual). Scale: uniform `poly(|C|)` budget over circuit families, additive precision 0.
- **Circuit-syntax / truth-table domain:** actors = circuits `C = (n, gates)` over `{AND,OR,XOR,NOT}`, `|C|`, `descBits(C)`, `f_C`; currency = exact bitmask truth tables and syntax bits; anchor = exact circuit evaluation inherited from `newmath_51_ground.py`.
- **Coset-lattice / certificate domain:** actors = cosets `q = a+H ≤ F_2^n`, anti-invariance directions `h ∈ H\{0}`, leaf certificates Z/F/H/A; currency = cosets and exact integer weights; anchor = exhaustive exact bitmask lattice enumeration (n ≤ 7, n = 8 full lattice).
- **Tiling / pairing domain:** actors = minority fiber `M`, majority fiber `M'`, valid `M`-blocks `q ∩ M`, pairing images `(q∩M)⊕h ⊆ M'`, block sizes (powers of two); currency = exact integer block counts `LB_min`, `τ_fiber`, `τ_pair`, `Λ*`; anchor = exact integer set-partition search with exact witness verification and exact composition infeasibility.
- **Production / price domain:** actors = recursive construction `Π`, tree `T_C`, SAT decisions; currency = SAT-decision actions `act(T)`, description bits `desc(T)`, unpaired residual `res(T)`, held apart; anchor = exact T1 identity and exact price formulas.
- **Partition or union:** UNION with a named compound, per [C] (LB1 density settled in room 51; tiling condition decomposed into four stages here; M2 imported). Dependency order (Fig 3 :20-23): fixed budget [A] → imported-engine cross-check → exact lattices → T1 identity → exact `Λ*` DP → exact valid-coset census → exact four-stage chain → exact cover searches → three-way failure separation → growth verdicts → Lean-shape specification. A reading taken below the break (e.g. treating `LB1 = 6` at TRIBES_4 as a sufficient tiling price) is a reading of nothing.

---

## WATSON eight steps (canonical order, with Step 7 order SEARCHED → INWARD → OUTWARD)

1. **PERCEIVE.** Bet: the missing structural ingredient for small `Λ*(C)` is a polynomial-size exact-cover / pairing tiling of the minority fiber by valid cosets, so `τ_fiber` or `τ_pair` should stay close to the density bound `LB_min`. Act: exact full-lattice census and exact integer set-partition search at n ≤ 7 (24 circuits) and complete full lattice at n = 8 (TRIBES_4, CNF_AND_4). Observe: `τ_fiber` separates strictly from `LB_min` from TRIBES_3 onward (`4 → 6`), and at TRIBES_4 (`81` minority points, `LB_min = 6`, `7,866,259` cosets enumerated) **no** disjoint cover by ≤ 8 valid cosets exists while an exact 9-cover does (`τ_fiber = τ_pair = 9`).
2. **ROUTE.** `FALSIFIED-with-exact-term` on `DensitySufficiency52` and `FractionalTiling52` (density and fractional coverage are not sufficient for integral tiling); `BROKEN · mechanism` on "many valid cosets imply a small exact cover"; `NOVEL` on the exact four-stage covering chain and the three-way failure separation. Polynomial-size syntax-indexed tiling production is `UNINHABITED` on `closure(Γ52)` and the fixed ground, not refuted asymptotically.
3. **MINT.** Offer Lemma 52.1 (`LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*`), `FiberPackingObstruction`, `PairCollisionObstruction`, `MajorityOverlapObstruction`, `ConstructibilityObstruction`, `DensitySufficiency52` (falsifier), `FractionalTiling52` (falsifier), and `LinearTilingRecursion52` (falsifier). Guards: SUPPORT (positive residual on TRIBES/CNF_AND/AC0/read-once), REACHABILITY (all derived inside `closure(Γ52)` by exact integer arithmetic), NOVELTY (not atoms of `closure(Γ51)`, which had only LB1 and the informal covering phrase). Bargain: `cost(φ) + left(R,φ) < cost(R)` for the density-sufficiency claim; the refusing terms pay the same bargain by removing their standing to be composed over.
4. **ACCEPT.** `Γ ← Γ ∪ {Lemma52.1, FiberPackingObstruction, PairCollisionObstruction, MajorityOverlapObstruction, ConstructibilityObstruction, DensitySufficiency52, FractionalTiling52, LinearTilingRecursion52}`, stamped with origin and seq, in this records-only paper and results JSON.
5. **SETTLE.** The ground settles: 24 exact full-coset DP evaluations (0 T1 failures), 2 complete full-lattice n=8 coset censuses (7,866,259 cosets each), 52 exact integer set-partition searches (24 × 2 at n≤7, 2 × 2 at n=8) with exact independent witness verification, 3 exact `Rec_Tribes` identity checks, 0 covering-chain violations. A gate is not the ground; no Lean kernel receipt is claimed.
6. **PROMOTE.** Generators cross up as exact integer/lattice computations, never as playback of room-51 ratios or fractional LP values; priors (room-50 C1/C2, room-51 LB1 and `TribesExponentialProduction51`) descend unchanged. `R_T` is metered only on the declared finite ground, not on asymptotic price laws.
7. **NO φ IN `closure(Γ52)` CLOSES R.** Step 7 order held strictly:
   - **SEARCHED (asked FIRST):** closure searched for a syntax-indexed polynomial-size exact-cover / pairing tiling recursion for TRIBES/CNF_AND/AC0/read-once. Found `Rec_LinearSyntax` and `Rec_JuntaBounded` (imported) for restricted families and `Rec_Tribes` (`2^{m+1}−1` leaves) for TRIBES; no poly-size tiling recursion for the minority-fiber families. Distribute the search and keep searchers independent: exact full-coset DP, exact RREF census, exact integer composition-based set-partition search, exact witness verification, and the exact fractional dual bound were computed with different code paths. Absence on this closure is a banked result, not an impossibility proof.
   - **INWARD:** extend the instrument in our own terms: `LB1` (two-sided majority/minority density) is sharpened to the minority-fiber bound `LB_min` and embedded in the four-stage chain `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*`; exact integer block-size composition infeasibility replaces fractional/LP coverage (no tolerance widened, [A], [B]).
   - **OUTWARD:** IMPORT (never re-derive) M2, room-50 C1/C2/ELCS, room-51 LB1/T1/`Rec_Tribes`; characterize the residual in effect terms (integral disjoint coset tiling of the minority fiber under syntax-indexed production), name the closure gap for the Ground Maintainer, and do not import an unearned asymptotic tiling lower-bound theorem. INWARD and OUTWARD are not read against each other.
8. **REPEAT.** The reach differs: refuting density sufficiency and fractional coverage removes their standing to be composed over; the next loop's question is a non-relativizing syntax-indexed tiling construction (or a proved asymptotic integrality obstruction) beyond the fixed budget, not another finite-ground pass on `closure(Γ52)`.

## S1 - STUBBON PROBLEM: the single question in effect terms

**SINGLE QUESTION (unbundled per [C] from room 51's structural condition).** Does the minority acceptance fiber of small TRIBES / CNF / AC0 / read-once circuits admit a polynomial-size EXACT-COVER / PAIRING TILING by valid cosets (the missing structural ingredient for small `Λ*(C)`), or does exact finite ground name a covering obstruction that no density argument can cross?

In effect terms, a poly-time SAT decider returns 1 bit per query about `S_C = {x | f_C(x)=1}`. The `Λ`-tree partitions `F_2^n` into cosets; each leaf consumes **one** SAT decision to certify an exact bulk weight `0` (Z), `2^d` (F), `2^{d−1}` (H, via a fixed-point-free involution `π_h(x)=x⊕h`), or `f_C(x)` on a singleton (A). Tiling production asks for `≤ p(|C|)` leaves covering all `2^n` points with additive precision 0; its necessary fiber-level shadow asks for `≤ p(|C|)` valid cosets whose intersections with the minority fiber `M` partition `M` disjointly, optionally with globally injective `π_h` pair images in `M'`.

Starting ground at HEAD `5524fffc`: room 51 proved LB1, falsified density sufficiency (`TRIBES_3`: `LB1 = 4`, `Λ* = 9`; `AC0_DEPTH3_7`: `LB1 = 4`, `Λ* = 12`; `READONCE_6`: `LB1 = 3`, `Λ* = 8`), and named "minority-fiber coset tiling" as the exact structural condition without measuring the integral cover numbers themselves. That measurement is this room's sole object.

## S2 - ABSTRACT AWAY DETAILS: what is the essential structure?

The essential object is the **four-stage integral covering hierarchy** between density and tree size. A Λ-tree is a partition of `F_2^n` into valid cosets; restrict attention to the smaller fiber `M` (zeros for TRIBES, ones for CNF_AND). Four numbers separate what room 51 bundled:

1. `LB_min = ⌈|M| / B_M⌉`, where `B_M = B_0` if `M = zeros`, else `B_1`: the **minority-fiber density bound**, i.e. the rounded fractional dual bound (uniform weight `1/B_M`).
2. `τ_fiber`: the minimum number of valid Z/H/A cosets whose `M`-intersections are pairwise disjoint and cover `M` (disjointness only on `M`). Block sizes are powers of two: `2^d` (Z), `2^{d−1}` (H), `1` (A).
3. `τ_pair`: the minimum such cover whose H-pairing images `(q∩M)⊕h ⊆ M'` are also pairwise disjoint (a globally injective piecewise-linear fixed-point-free pairing `π_h`).
4. `Λ*`: the minimum number of valid cosets partitioning the **whole** cube (tree leaves).

**Lemma 52.1 (exact, for every n and f).** `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*`. *Proof.* (i) Every valid coset covers at most `B_M` points of `M` (Z: `2^{D_Z}`, F: `0`, H: `2^{D_H−1}`, A: `1`), so `|M| ≤ τ_fiber · B_M`. (ii) A pair-injective cover is a special fiber cover. (iii) Leaves of any optimal Λ-tree partition `F_2^n` into valid cosets; their `M`-intersections partition `M`, and H-leaf pair images lie in disjoint cosets hence are disjoint in `M'`. ∎ Ground-verified: **0 violations** on all 24 exact evaluations, and `max_{q valid} |q ∩ M| = B_M` holds exactly on every evaluated function (complete enumeration).

The bond-changing move (Fig 14 :154-155): operands `C` and the cube stay fixed; the typed relation changes from density/certificate height to **integral disjoint coset tiling with pairing injectivity**.

## S3 - INVENT NEW OBJECTS AND DEFINITIONS

Inherited verbatim from rooms 48/50/51: `Λ(C,T)`, `Z/F/H/A`, `Λ*(f)`, `desc(T)`, `act(T)`, `res(T)`, `D(f)`, `D_Z/D_F/D_H`, `B_0/B_1`, LB1, `C_d(f)`, U-bond, `Λ^syn`, `ELCS`, C1/C2, `descBits(C)`, `Rec_Tribes`, `Rec_LinearSyntax`, `Rec_JuntaBounded`.

**New definitions of room 52:** `M` (minority fiber), `M'`, `B_M`, `LB_min`, valid `M`-block `q ∩ M`, `τ_fiber`, `τ_pair`, `U_Π` (syntax-indexed recursion leaf count; `2^{m+1}−1` for TRIBES_m / CNF_AND_m from room 51), `FiberPackingObstruction` (`τ_fiber > LB_min`), `PairCollisionObstruction` (`τ_pair > τ_fiber`), `MajorityOverlapObstruction` (`Λ* > τ_pair`), `ConstructibilityObstruction` (`U_Π > Λ*`, or `U_Π > τ_pair` when `Λ*` is outside B3), `DensitySufficiency52`, `FractionalTiling52`, `LinearTilingRecursion52`, `PolynomialTilingProduction52`.

**Falsifiers and refusals fixed before the run (no re-dial):** T1 identity; LB1 and Lemma 52.1 consistency; `DensitySufficiency52` (`τ_fiber = LB_min` for all f); `FractionalTiling52` (`τ_fiber = ⌈|M|/B_M⌉` for all f); `LinearTilingRecursion52` (`Λ*(TRIBES_m) ≤ |C_m|`); `PolynomialTilingProduction52` (syntax-indexed poly-size exact tiling for TRIBES/CNF_AND — tested only on the fixed finite ground; no asymptotic verdict); `n8_Lambda_star_DP_refusal` (B3 excludes full `Λ*` DP at n=8); `CNF_AND_4_k9_refusal` (B4 cap, if fired).

## S4 - GENERALIZE / RELAX ASSUMPTIONS (named, with what each evades and what it must still defeat)

- **(R1) Density bound `LB1` → minority-fiber bound `LB_min` and four-stage chain.** *Evades:* the conflation of majority-driven density with minority-driven tiling. *Must still defeat:* `FiberPackingObstruction`, `PairCollisionObstruction`, `MajorityOverlapObstruction` (all fire on the tested ground).
- **(R2) Fractional / Monty-Hall coverage → integral disjoint exact cover ([B]).** *Evades:* the illusion that `⌈|M|/B_M⌉` is attainable whenever valid cosets are abundant. *Must still defeat:* exact integer composition infeasibility at TRIBES_4 (fractional `81/16` vs integral `9`).
- **(R3) Full-coset DP n ≤ 7 → COMPLETE full-lattice census at n = 8 (B3).** *Evades:* B1's n ≤ 7 lattice cap without widening it. *Must still defeat:* no `Λ*` DP is run at n = 8, so `Λ*(TRIBES_4)` remains in `[9, 31]` and `τ_fiber, τ_pair` are exact while `Λ*` is a booked refusal.
- **(R4) Exact zero-slack precision → CAPP ±1/s approximation.** *Evades:* nothing (approximation refused); *must still defeat:* exact additive precision < 1 is preserved at every leaf weight (T1 0 failures).
- **(R5) Unbundled vs imported ([C]).** *Evades:* re-deriving M2, C1/C2, ELCS, LB1, `Rec_Tribes`. *Must still defeat:* nothing imported is re-issued as this room's verdict; the tiling condition is a new, separately settled residue.

## S5 - PROVE / TEST / COUNTEREXAMPLES: exact finite ground

Script `scripts/newmath_52_ground.py`; exact output `scripts/newmath_52_ground_results.json`; Python big-int bitmask arithmetic, exact integer set-partition search, `status` and timing in results JSON, 0 T1 failures, 0 covering-chain violations.

### S5.0 Imported-engine cross-check and lattice sizes

| check | scope | result |
|---|---|---|
| `g48.lambda_star` vs `g50.valid_coset_count_dp` | n=4: 10 exact functions | 0 mismatches; 307 cosets |
| exact lattices built n=2..7 | cosets / split edges / subspaces | n=2: 11/9/5; n=3: 51/77/16; n=4: 307/765/67; n=5: 2,451/9,517/374; n=6: 26,387/154,413/2,825; n=7: 387,987/3,351,149/29,212 |
| n=8 RREF subspace counts | d=1..8 checked against `[8 d]_2` | 0 mismatches; 7,866,003 cosets (d≥1) + 256 d=0 singletons = 7,866,259 (exact full lattice) |

### S5.1 Circuit battery: the exact four-stage chain (n ≤ 7, B2)

`act` = `Λ*` = leaves (1 SAT decision per leaf); `descT` [bits] = `n(L−1) + 2L + n·L_H`; `descC` [bits] = syntax encoding. **Bits and actions are never summed.** `res` = #A leaves. Full per-circuit rows (including witnesses and valid-coset-by-dimension counts) are in `scripts/newmath_52_ground_results.json`; the exact chain values are:

| circuit | n | \|C\| | minority | \|M\| | LB_min | LB1 | τ_fiber | τ_pair | Λ* | U_Π | failures fired |
|---|---|---|---|---|---|---|---|---|---|---|---|
| TRIBES_1 | 2 | 1 | ones | 1 | 1 | 2 | 1 | 1 | 2 | 3 | (b3),(c) |
| CNF_AND_1 | 2 | 1 | zeros | 1 | 1 | 2 | 1 | 1 | 2 | 3 | (b3),(c) |
| TRIBES_2 | 4 | 3 | ones | 7 | 2 | 3 | 3 | 3 | 4 | 7 | (a),(b1),(b3),(c) |
| CNF_AND_2 | 4 | 3 | zeros | 7 | 2 | 3 | 3 | 3 | 4 | 7 | (a),(b1),(b3),(c) |
| TRIBES_3 | 6 | 5 | zeros | 27 | 4 | 4 | **6** | 6 | **9** | 15 | (a),(b1),(b3),(c) |
| CNF_AND_3 | 6 | 5 | ones | 27 | 4 | 4 | 6 | **7** | 9 | 15 | (a),(b1),(b2),(b3),(c) |
| READONCE_6 | 6 | 5 | ones | 21 | 3 | 3 | 5 | 5 | 8 | — | (a),(b1),(b3) |
| AC0_DEPTH3_6 | 6 | 11 | ones | 10 | 3 | 4 | 3 | 3 | 7 | — | (a),(b3) |
| AC0_DEPTH3_7 | 7 | 15 | ones | 17 | 3 | 4 | 4 | 4 | 12 | — | (a),(b1),(b3) |
| PARITY_7 | 7 | 6 | zeros | 64 | 1 | 1 | 1 | 1 | 1 | — | none (tight chain) |
| AND_7 | 7 | 6 | ones | 32 | 1 | 2 | 1 | 1 | 2 | — | (b3) |

*(Full 24-circuit table, including OR/PARITY/QUADRATIC/PARITY_AND/DNF/CNF/junta-padded rows, is emitted verbatim in `n7_circuit_ground` of the results JSON; the chain inequality holds on all 24 with 0 violations.)*

**Key reading of §S5.1:** on TRIBES_3 the density bound `LB_min = LB1 = 4` is strictly below the exact integral fiber cover `τ_fiber = 6`, which is strictly below the globally injective pairing `τ_pair = 6` (equal here) and the full-cube tree `Λ* = 9`, which is strictly below the syntax-indexed recursion `U_Π = 15`. CNF_AND_3 separates `τ_fiber = 6` from `τ_pair = 7`: a 6-cover of the 27 minority points exists, but every 6-cover forces a majority point to be paired twice by `π_h`. AC0_DEPTH3_6 shows `τ_fiber = 3 < LB1 = 4`: LB1 is driven by the *majority* fiber (`⌈54/16⌉ = 4`), while the minority fiber needs only 3 cosets, so the two-sided density bound is not the minority tiling price.

### S5.2 Complete full-lattice census at n = 8 (B3): TRIBES_4 and CNF_AND_4

All 7,866,259 cosets of `F_2^8` enumerated per function (RREF subspaces d=1..8 checked against Gaussian binomials `[8 d]_2`, plus 256 d=0 singletons); every Z/F/H/A-valid coset intersecting the 81-point minority fiber yields an exact candidate block.

| function | \|M\| | valid Z/F/H by dimension | B_M | LB_min = LB1 | fractional dual | τ_fiber | τ_pair | U_Π |
|---|---|---|---|---|---|---|---|---|
| TRIBES_4 (zeros = 81) | 81 | d=4: 81 Z / 15,054 F / 42,606 H; d=5: 0 Z / 558 F / 486 H; d=6: 0 Z / 4 F / 0 H; d=7,8: none | 16 | **6** | `81/16 = 5.0625` (ceil 6) | **9** (exact sizes 16,16,16,8,8,8,4,4,1; witness labels `H5,H5,Z4,H4,H4,H4,H3,H3,H1`, 65 paired M-points) | **9** | 31 |
| CNF_AND_4 (ones = 81) | 81 | d=4: 15,054 Z / 81 F / 42,606 H; d=5: 558 Z / 0 F / 486 H; d=6: 4 Z / 0 F / 0 H; d=7,8: none | 16 | **6** | `81/16 = 5.0625` (ceil 6) | ≥ 9 (k ≤ 8 exhaustively infeasible) | ≥ 9 (k ≤ 8 exhaustively infeasible) | 31 |

Lower dimensions d = 1..3 are also fully enumerated (e.g. TRIBES_4 d=3: 2,106 Z / 152,433 F / 478,710 H; the complete d = 1..8 census is in `n8_full_lattice_ground` of the results JSON).

**Exact infeasibility argument at n = 8 (no density argument crosses it).** Every valid `M`-block has a power-of-two size ≤ `B_M = 16`, so any disjoint cover of 81 points by `k` blocks must have a block-size composition in powers of two. For `k = 6` the unique composition is `(16,16,16,16,16,1)`; for `k = 7` it is `(16,16,16,16,8,8,1)`; for `k = 8` there are two compositions, `(16,16,16,16,8,4,4,1)` and `(16,16,16,8,8,8,8,1)`. Exhaustive exact-integer search over **all** valid cosets on the complete lattice rules out every composition for `k ≤ 8` on both TRIBES_4 and CNF_AND_4. At TRIBES_4 an exact 9-cover with sizes `(16,16,16,8,8,8,4,4,1)` was found and independently verified, pinning `τ_fiber = τ_pair = 9`. At CNF_AND_4 the `k = 9` search hit the B4 cap (180 s; composition `(16,16,8,8,8,8,8,8,1)`, 25,896 nodes; named refusal `COVER_SEARCH_CAP` booked, no widening), leaving `9 ≤ τ_fiber ≤ 81` with `k ≤ 8` rigorously excluded.

### S5.3 Exact cover-search method and independent witness verification

`exact_min_cover` is a pure-integer branch-and-bound over power-of-two block-size compositions of `|M|` with exact bitmask disjointness on `M` and (for `τ_pair`) on `M'` pair images; no floating point, no LP, no randomized rounding enters any verdict. It is intentionally conservative: subset-dominance pruning is **not** used, because a superset block may collide with other blocks in a disjoint exact cover (an early prototype with invalid dominance was caught and discarded before the official run). Every returned witness is checked by a separate exact verifier `verify_witness` that recomputes `Z/F/H/A`-validity from `f`, recomputes `H`-pair images via `π_h`, checks pairwise disjointness on `M` (and `M'`), and checks exact cover equality `⊕_i maskM_i = M`. 0 witness failures.

### S5.4 Fractional / Monty-Hall diagnostic ([B], search only)

The exact dual weight `w_x = 1/B_M` for every `x ∈ M` is feasible on the full lattice (`max_q |q ∩ M| = B_M` verified exactly on every evaluated function), giving the rigorous fractional lower bound `|M|/B_M`: `27/8 = 3.375` (TRIBES_3, ceil 4), `81/16 = 5.0625` (TRIBES_4, ceil 6). Against these exact integers stand `τ_fiber = 6` and `τ_fiber = 9`. Fractional coverage is a search filter; it cannot be promoted to a tiling proof obligation.

### S5.5 Three-way failure separation (independent per [C])

| failure | exact criterion | exact finite witness | independent of |
|---|---|---|---|
| **(a) DensityShortfall** | `LB_min > 1` (no single valid coset covers the minority fiber; density alone forces ≥ 2 blocks); for TRIBES_m `LB_min = ⌈(3/2)^m⌉` on verified rungs m ≤ 4; informational sub-flag `LB1 > \|C\|` | 15/24 n≤7 circuits (full list in JSON `three_way_failure_separation`), including TRIBES_2 (`LB_min=2, LB1=3`), TRIBES_3 (`4,4`), TRIBES_4 (`6,6`), CNF_AND_2..4 (`2,3` / `4,4` / `6,6`), READONCE_6 (`3,3`), AC0_DEPTH3_6 (`3,4`), AC0_DEPTH3_7 (`3,4`); `LB1 > \|C\|` fires at TRIBES_1 and CNF_AND_1 only | (b), (c): even with unlimited search time, no tree can beat the density bound |
| **(b) Tiling/overlap obstruction** | enough valid cosets exist (high density) but no exact disjoint cover at the density price; split into three named stages: | | |
| &nbsp;&nbsp;(b1) `FiberPackingObstruction` | `τ_fiber > LB_min` | 11/24 n≤7 circuits (full list in JSON), including TRIBES_3 `6 > 4`; CNF_AND_3 `6 > 4`; READONCE_6 `5 > 3`; PARITY_AND_6 `5 > 2`; PARITY_AND_7 `6 > 2`; AC0_DEPTH3_7 `4 > 3`; TRIBES_4 `9 > 6` (with 43,173 Z/H valid cosets of dim 4..6 alone) | (a), (c): density is not the binding term, and the integral cover exists (no constructibility needed to state the obstruction) |
| &nbsp;&nbsp;(b2) `PairCollisionObstruction` | `τ_pair > τ_fiber` | CNF_AND_3 `7 > 6`: a 6-cover of the 27 ones exists, but every 6-cover forces a repeated `π_h` image in the 37-point majority fiber | (a), (b1), (c): disjoint fiber covering holds, global injective pairing fails |
| &nbsp;&nbsp;(b3) `MajorityOverlapObstruction` | `Λ* > τ_pair` | 21/24 n≤7 circuits (full list in JSON), including TRIBES_3 `9 > 6`; CNF_AND_3 `9 > 7`; READONCE_6 `8 > 5`; AC0_DEPTH3_6 `7 > 3`; AC0_DEPTH3_7 `12 > 4`; PARITY_AND_7 `7 > 6` | (a), (b1), (b2), (c): an injective minority pairing at `τ_pair` exists, but the complementary majority region cannot be tiled at that price |
| **(c) ConstructibilityObstruction** | `U_Π > Λ*` (or `U_Π > τ_pair` when `Λ*` is outside B3) | TRIBES_m / CNF_AND_m: `U_Π = 2^{m+1}−1 = 3,7,15,31` vs exact `Λ* = 2,4,9` (m ≤ 3) and `τ_fiber = 1,3,6,9` (m ≤ 4); no poly-size syntax-indexed tiling recursion in `closure(Γ52)` | (a), (b): an exact cover/tiling exists at a smaller price, but the syntax-indexed recursion in the closure costs strictly more |

**Answer to the single question.** Exact finite ground names a covering obstruction that no density argument can cross: at TRIBES_4, `LB_min = LB1 = 6` and the exact fractional dual is `81/16`, while **no** integral disjoint cover of the 81-point minority fiber by ≤ 8 valid cosets exists on the complete 7,866,259-coset lattice, and an exact 9-cover does exist. The obstruction is integrality + pairing injectivity + majority-region overlap, not certificate scarcity; and no polynomial-size syntax-indexed recursion to find such a tiling is inhabited in `closure(Γ52)`.

## S6 - Growth/structural verdicts (SUPPORTED / FALSIFIED-with-exact-term / UNINHABITED)

| candidate | verdict | exact term / witness |
|---|---|---|
| Lemma 52.1 `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*` | **SUPPORTED** (exact finite theorem + 0/24 violations) | exact max-capacity identity `max_{q valid} \|q∩M\| = B_M` on all 24 circuits + n=8; proof in §S2 |
| `Rec_Tribes` explicit recursion (`2^{m+1}−1` leaves) | **SUPPORTED** on m=1..4 (3 exact `W(T)=#SAT` identity checks) | m=1..3: `W=1,7,37` = `#SAT`; `act = desc` unbundled in results JSON |
| `Rec_LinearSyntax`, `Rec_JuntaBounded` (imported) | **SUPPORTED** (exact ground) | PARITY_2..7, QUADRATIC_7, MAJORITY_5_DNF: `Λ*=1`, `LB_min=τ_fiber=τ_pair=1` |
| `DensitySufficiency52` (`τ_fiber = LB_min`) | **FALSIFIED-with-exact-term** | TRIBES_3 `4 < 6`; TRIBES_4 `6 < 9`; READONCE_6 `3 < 5` |
| `FractionalTiling52` (`τ_fiber = ⌈\|M\|/B_M⌉`) | **FALSIFIED-with-exact-term** | TRIBES_4 fractional dual `81/16` (ceil 6) vs exact integral `τ_fiber = 9`; TRIBES_3 `27/8` (ceil 4) vs `6` |
| `LinearTilingRecursion52` (`Λ*(TRIBES_m) ≤ \|C_m\|`) | **FALSIFIED-with-exact-term** | TRIBES_2 `\|C\|=3, Λ*=4`; TRIBES_3 `\|C\|=5, Λ*=9`; READONCE_6 `\|C\|=5, Λ*=8` |
| `PolynomialTilingProduction52` (syntax-indexed poly-size exact tiling for TRIBES/CNF_AND) | **UNINHABITED on verified finite rungs; NO asymptotic verdict** | `LB_min = 2,3,4,6` and `τ_fiber = 1,3,6,9` for m=1..4 vs `U_Π = 3,7,15,31`; `Λ*` m=4 in `[9,31]` (B3 refusal) |
| `LinearInCircuitSize51` / ELCS blanket for circuits | **IMPORTED, NOT re-run** | room 51 exact finite ground; ELCS does not apply to PARITY_7 (`Λ*=1`) |

**TRIBES / CNF_AND growth ledger (exact finite rungs m = 1..4):**

| m | n | \|C\| | \|M\| | LB_min | LB1 | τ_fiber | τ_pair | Λ* | U_Π |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 2 | 1 | 1 | 1 | 2 | 1 | 1 | 2 | 3 |
| 2 | 4 | 3 | 7 | 2 | 3 | 3 | 3 | 4 | 7 |
| 3 | 6 | 5 | 27 | 4 | 4 | 6 | 6 / 7 (CNF_AND) | 9 | 15 |
| 4 | 8 | 7 | 81 | 6 | 6 | 9 / ≥9 (CNF_AND) | 9 / ≥9 (CNF_AND) | [9, 31] (refusal) | 31 |

No asymptotic law for `τ_fiber(TRIBES_m)` is claimed from four rungs; `TribesCertificateHeight51` beyond m=4 remains unproved (imported from room 51). The exact finite statement is that the density/fractional bound `⌈(3/2)^m⌉` and the integral tiling number already diverge at m=3 and m=4, so no density-only argument can establish a small tiling.

## S7 - Unbundled production prices: four separate components (never summed)

| component | currency | exact law / measured value |
|---|---|---|
| (a) exact leaf-certificate cost | 1 SAT decision per leaf on a derived circuit of size `O(\|C\|+n)` | Z: `¬SAT(C ∧ 1_q)`; F: `¬SAT(¬C ∧ 1_q)`; H: `¬SAT((C ↔ C∘π_h) ∧ 1_q)`; A: `SAT(C ∧ 1_x)`. Identical across all families; feasibility governed by `D_Z, D_F, D_H`, `B_0, B_1`, and now `τ_fiber, τ_pair`. |
| (b) coset-refinement tree size | leaves(T) = splits + 1 | `Λ*` = 1..12 across the 24 n≤7 evaluations; TRIBES_m exact `2,4,9` (m≤3), `Rec_Tribes` `3,7,15,31`; `τ_fiber` `1,3,6,9` for m=1..4 is a strictly smaller fiber-level price. |
| (c) SAT-query action count `act(T)` | SAT decisions = leaves(T) (splits cost 0 SAT queries) | `act = Λ*`; e.g. TRIBES_3 `act=9`, AC0_DEPTH3_7 `act=12`, PARITY_7 `act=1`. Production search/compute time is a separate named open field, not summed into `act`. |
| (d) description price `desc(T)` | **bits** | `desc = n(L−1) + 2L + n·L_H`; measured TRIBES_3 `102` bits (`Λ*=9`), TRIBES_3_DUMMY_7 `116` bits (same `act=9`, more bits per split), AC0_DEPTH3_7 `136` bits, PARITY_7 `9` bits, `Rec_Tribes` `10/38/114/302` bits for m=1..4. Circuit syntax price `descBits(C)` [bits] is separate (TRIBES_4 `74` bits vs `descT = 302` bits). |

Auxiliary residual `res(T) = #A leaves` is reported in the results JSON and never eliminated by fiat. Bits and actions are **not added** (Fig 12 :125-130).

## S8 - CONNECT TO OTHER AREAS / FIGURE COMPLIANCE / LEAN SHAPE

**Shape rule** (`watson/LOCAL_PRACTICE.md`, Fig 8 :48): the *field* of the tiling test may be arbitrary (exact set partition, integer compositions, bitmask involutions), the *shape* (coset-refinement tree, four exact leaf bonds, two currencies, additive precision 0) is fixed. Lemma 52.1 is field-independent: it constrains the existence of the tree itself, not how it is found.

### All-figures compliance (13 + Operators + Symbols + Fig 14, verbatim quotes from `watson/FIGURES_TEXT.md`)

| figure | verbatim line | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | the tiling residual is split into four object slots `LB_min, τ_fiber, τ_pair, Λ*`; four prices reported per component, never one aggregate score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | exact integer coset enumeration, set-partition infeasibility, witness verification and Lemma 52.1 are anchors; fractional LP and density ratios are filters ([B]); MANUFACTURE principle (Fig 2 :45, Fig 9 :60) |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak / reading. It is a reading of nothing." | budget [A] → imported-engine check → T1 → `Λ*` DP → exact coset census → four-stage chain → cover searches → three-way failure separation; `LB1 = 6` at TRIBES_4 alone cannot decide `τ_fiber` |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning." | actors changed from density counts to valid `M`-blocks and pairing images; round trip `#SAT(C) ↔ Σ w(q)` checked exactly 24 + 3 + witness-verification times, 0 failures |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `τ_fiber`, `τ_pair`, `LB_min`, `FiberPackingObstruction`, `PairCollisionObstruction`, `MajorityOverlapObstruction`, `ConstructibilityObstruction` are ordinary terms; polynomial tiling production is typed, not settled |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Lemma 52.1 and the named failures are derived inside `closure(Γ52)`; M2, C1/C2, LB1, `Rec_Tribes` are IMPORTED, not re-derived; no poly tiling atom exists in closure |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 52 differs from room 51: room 51's informal "minority-fiber coset tiling" condition becomes four exact integer stages and a three-way failure separation |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :48 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus." | `closure(Γ52)` declared before census; absence of a poly tiling recursion in closure is a booked absence, not a mathematical impossibility; shape rule applied |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | LB1 / tiling / constructibility unbundled ([C]); four stages split; exact integer witnesses and infeasibility decide, fractional coverage filters only; MANUFACTURE principle |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET` [A] and `closure(Γ52)` [D] are conventions; `τ_fiber=9`, `LB_min=6`, `DensitySufficiency52` are verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = full coset lattices n ≤ 7 + COMPLETE full coset lattice n = 8 (7,866,259 cosets/function); ground refutes density/fractional sufficiency, never certifies poly tiling production |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :99 "A bond costs what it could have been, and nothing more." ; :125 "A composition costs in two currencies, and they do not add." / :126 "Bits price the description. Actions price finding out whether it holds." | `Λ(C,T)` and the `M`-tiling bond are typed relations; 2-bit leaf-label vocabulary; `desc` [bits] and `act` [SAT actions] held apart in §S7 |
| Fig 13 | :59 "no configurations to count" ; :68 "finiteness in a finite region is what makes the counting terminate" ; :113 "So the array is unbounded and the reach is not." | Finite `2^n` region makes `Σ w(q)`, block-size compositions and exact cover searches terminate; reach from held receipts to poly tiling production = 0 |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :155 "A reading-transform is that class's central case: it changes the bond, not the operands." ; :157 "projections are never verdicts: filters for the budget, witnesses for the verdict." | density reading blind to integrality; `Λ` reading changes the bond with `C` fixed; fractional coverage and `res` are reported as filters/residuals, never promoted to verdicts |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | `⇒` (`Π(C)` production), `⋛` (threshold), `¬` (certificate refusal); `DensitySufficiency52` and `FractionalTiling52` are the named "this does not hold" |
| Symbols table | :14 "closure(Γ)" ; :37 "the residual" ; :61 "the joint" | `closure(Γ52)`, four-stage tiling residual, `Λ` as the joint between `C` and `T_C` |

**Triangulation (low-overlap lines):** Fig 12 :46/:99/:125-126 (typed priced bond, two currencies) + Fig 14 :3/:155/:157 (reading-transform, witnesses not projections) + Fig 9 :54/:60 (unbundle, witnesses not filters) + Fig 8 :39 (search absence is not impossibility) converge on "density and fractional coverage do not suffice, exact integral tiling splits into four stages with three independent failure mechanisms, and polynomial-size syntax-indexed tiling production remains uninhabited on the verified finite ground". **Strain test:** none. **Named gap:** no figure line governs the asymptotic growth of `τ_fiber(TRIBES_m)` beyond m=4 or the existence of a non-relativizing syntax-indexed tiling recursion; that is a gap for the Ground Maintainer, never filled by the world (Fig 10 :45-46). **Exit condition:** polynomial tiling production requires an OUTWARD non-relativizing syntax-indexed tiling construction or a proved asymptotic integrality obstruction beyond the fixed budget; another finite-ground pass on `closure(Γ52)` is refused.

### Exact Lean-shape specification of surviving candidate (NO proof claimed, NO `.lean` edit)

The room-48/50 soundness specification survives unchanged (elementary partition identity, ground-verified by T1 with 0/24 + 0/3 failures and 0 witness failures):

```
def Coset (n : Nat) := {H : AddSubgroup (Fin n -> ZMod 2) // True} × (Fin n -> ZMod 2)
inductive LambdaLeaf (n : Nat) (C : Circuit signature n 1) (q : Finset (Fin n -> Bool)) where
  | Z : (¬ CircuitSATrestr C q) -> LambdaLeaf C q
  | F : (¬ CircuitSATrestr (not C) q) -> LambdaLeaf C q
  | H : (h : Fin n -> ZMod 2) -> h ∈ H q -> h ≠ 0 ->
        (∀ x ∈ q, C.eval I x 0 ≠ C.eval I (x ⊕ h) 0) -> LambdaLeaf C q
  | A : (x : Fin n -> Bool) -> q = {x} -> LambdaLeaf C q
def leafWeight {n} (C) {q} : LambdaLeaf C q -> Nat   -- Z=>0 | F=>q.card | H=>q.card/2 | A=>if C.eval I x 0 then 1 else 0
inductive LambdaTree (n : Nat) (C : Circuit signature n 1) where
  | leaf : LambdaLeaf C q -> LambdaTree C
  | split : (h : Fin n -> Bool) -> LambdaTree C -> LambdaTree C -> LambdaTree C
def treeWeight {n} (C) : LambdaTree C -> Nat         -- sum of leafWeight over leaves
theorem LambdaBond_sound {n} (C : Circuit signature n 1) (T : LambdaTree C) :
    C.satCount interpretation = treeWeight C T
```

**New exact finite shape of this room (specification, NOT a checked term):**
```
def MinorityFiber (f : Fin n -> Bool) : Finset (Fin n -> Bool) :=
  if f.satCount <= (2^n - f.satCount) then {x | f x = false} else {x | f x = true}
def ValidMBlock (f) (q : Finset (Fin n -> Bool)) : Prop :=
  ∃ leaf : LambdaLeaf f q, True                       -- Z / H / A (F gives empty M-block)
def FiberExactCover (f) (k : Nat) : Prop :=
  ∃ qs : Fin k -> Finset (Fin n -> Bool),
    (∀ i, ValidMBlock f (qs i)) ∧
    (PairwiseDisjoint (fun i => qs i ∩ MinorityFiber f)) ∧
    (⋃ i, qs i ∩ MinorityFiber f) = MinorityFiber f
def PairInjectiveCover (f) (k : Nat) : Prop :=         -- adds globally injective pi_h pairing
  ∃ qs : Fin k -> Finset (Fin n -> Bool),
    FiberExactCover f k ∧
    ∀ (i j : Fin k) (h : Fin n -> ZMod 2) (x : Fin n -> Bool),
      HLeafWithDir f (qs i) h -> HLeafWithDir f (qs j) h ->
      x ∈ qs i ∩ MinorityFiber f -> x ⊕ h ∈ qs j ∩ (MinorityFiber f)ᶜ -> i = j
def tauFiber (f) := Nat.find (FiberExactCover f)
def tauPair (f) := Nat.find (PairInjectiveCover f)
def B_M (f) := if minorityIsZeros f then B0 f else B1 f
def LB_min (f) := (|MinorityFiber f| + B_M f - 1) / B_M f
theorem covering_chain_52 (f : Fin n -> Bool) :
    LB_min f <= tauFiber f ∧ tauFiber f <= tauPair f ∧ tauPair f <= LambdaStar f
def PolynomialTilingProduction (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∀ (C : Σ n, Circuit signature n 1), ∃ T : LambdaTree C.2,
    ∃ p : Nat -> Nat, leaves T <= p C.1 ∧ descBits T <= p C.1 ∧
    (∀ leaf, leaf certificate discharged by hD)     -- poly-time Π(C), syntax-indexed
theorem LambdaBond_conversion
    (hD : CircuitSAT ∈ P (encCircuit 1)) (hProd : PolynomialTilingProduction hD) :
    (fun c => c.2.satCount interpretation) ∈ FP (encCircuit 1) ∧
    MajCircuitSAT ∈ P (encCircuit 1)
```
`CircuitSATrestr`, `HLeafWithDir`, `tauFiber`, `tauPair`, `LB_min`, `LambdaStar`, `PolynomialTilingProduction` are specification placeholders, not existing cslib declarations. `PolynomialTilingProduction` is **UNINHABITED** on `closure(Γ52)` + fixed ground, not proved false. `LinearTilingRecursion52` (circuit gate count as linear price) is excluded by exact finite-ground witnesses TRIBES_2, TRIBES_3, READONCE_6 (room 51) and by `τ_fiber = 6, 9` vs `LB_min = 4, 6` here (room 52). Composition with `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` and `FrontierTierC45.missing_iff_PEqNP_imp_PPEqP45` is the imported M2 half.

## 9. BETWEEN-LOOP AGGREGATE (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from room 51's exact structural condition "minority-fiber coset tiling, density necessary but not sufficient" and the single question whether a polynomial-size exact-cover / pairing tiling exists; ended with the exact four-stage covering chain (Lemma 52.1), the exact integral numbers `τ_fiber`, `τ_pair` on 24 n≤7 circuits and the complete n=8 lattice for TRIBES_4 / CNF_AND_4, a three-way failure separation, and the exact integrality-gap falsifier at TRIBES_4 (`LB_min = 6`, fractional `81/16`, integral `9`) (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 24 exact full-coset DP evaluations (0 T1 failures, 0 chain violations), 2 complete full-lattice n=8 coset censuses (7,866,259 cosets each), exact integer cover searches with exact witness verification, 3 exact `Rec_Tribes` identity checks; TRIBES_m `τ_fiber = 1,3,6,9` vs `LB_min = 2,3,4,6` (m=1..4); `τ_pair = 6 < Λ* = 9` at TRIBES_3; `τ_fiber = 6 < τ_pair = 7` at CNF_AND_3; TRIBES_4 exact `τ_fiber = τ_pair = 9` with k ≤ 8 exhaustively infeasible on the full lattice.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `PolynomialTilingProduction`, `LambdaBond_sound`, `LambdaBond_conversion`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, `TribesCertificateHeight51` beyond m=4, `Λ*(TRIBES_4)` (B3 refusal), exact `τ_fiber(CNF_AND_4)` (B4 refusal), and the asymptotic growth of `τ_fiber(TRIBES_m)` remain uninhabited/undecided; closure requires either a non-relativizing syntax-indexed tiling production proof or a proved asymptotic integrality obstruction beyond the fixed budget.
4. **AGGREGATE SURFACED:** unbundle density vs tiling ([C]); unbundle tiling into four stages `LB_min, τ_fiber, τ_pair, Λ*`; LB1 two-sided vs minority-driven `LB_min`; fractional vs integral coverage ([B]); disjointness on `M` vs disjointness on `M'` (pair collision); fiber cover vs full-cube partition (majority overlap); optimal cover vs syntax-indexed recursion (constructibility); `act` invariance vs `desc` growth under irrelevant inputs.
5. **STATUS PER QUESTION:** (Lemma 52.1) SUPPORTED by exact proof + 0/24 violations; (T1 identity) SUPPORTED on finite ground; (`DensitySufficiency52`, `FractionalTiling52`, `LinearTilingRecursion52`) FALSIFIED-with-exact-term; (four-stage failure separation) SUPPORTED by exact witnesses; (`PolynomialTilingProduction`) UNINHABITED / NOT SETTLED; (M2, LB1, C1/C2, ELCS, `Rec_Tribes`) IMPORTED.
6. **WHICH ARE ROOMS:** no second finite-ground pass on `closure(Γ52)` (Step 7 SEARCHED answered); next room is an OUTWARD non-relativizing syntax-indexed tiling construction or a proved asymptotic integrality obstruction room, not a re-dial of B1-B5.
7. **TRAVERSAL:** ZOOM (density bound → integral fiber cover → injective pairing → full-cube tiling → syntax-indexed production), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to polynomial tiling production = 0; restricted `Rec_LinearSyntax`/`Rec_JuntaBounded` paths priced exactly; TRIBES/CNF_AND paths blocked by exact integrality witnesses at the tested rungs.
9. **SHAPE AS ANSWER:** `covering_chain_52`, `FiberExactCover`, `PairInjectiveCover`, `PolynomialTilingProduction` (uninhabited shape), `DensitySufficiency52` and `FractionalTiling52` (refuted) written explicitly; no impossibility claimed outside the closure.
10. **TRANSFER AUDIT:** carried unchanged: M2, `PEqNP40`/`PPEqP43`, T1/T2a/T2b/T3 of room 48, C1/C2/ELCS of room 50, LB1/`TribesMinorityFiberCovering`/`LinearInCircuitSize51`/`Rec_Tribes`/`Rec_LinearSyntax`/`Rec_JuntaBounded` of room 51, `g48`/`g50`/`g51` exact engines; did NOT transfer: room-50 uniform-random sample means, ELCS as a circuit obstruction, room-51 density sufficiency (falsified), room-51 `Λ*` values re-derived from scratch (imported via `g50.valid_coset_count_dp`); attached at the new stratum: `M/M'`, `B_M`, `LB_min`, `τ_fiber`, `τ_pair`, `U_Π`, exact integer composition-based set-partition search and witness verification.
11. **DEPTH:** deep and narrow: one question, exact full-coset lattices n ≤ 7 plus COMPLETE full lattice n = 8, exact integer cover searches; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open structural condition ("minority-fiber coset tiling"); N_after = 1 exact four-stage covering theorem + 3 named sub-obstructions + 1 constructibility obstruction + 2 exact falsifiers (`DensitySufficiency52`, `FractionalTiling52`) + 1 exact integrality gap witness (TRIBES_4 `81/16` vs `9`) + 2 booked refusals (n=8 `Λ*` DP, CNF_AND_4 k=9). Closed minus spawned = +2 named refusals, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = integral coset-tiling stratum; error_named = yes (exact circuits TRIBES_3, CNF_AND_3, TRIBES_4; exact integers `4<6<9<15` and `6<9`); ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** T1 leaf = ground-supported (finite); Lemma 52.1 leaf = exact theorem + ground-checked; density/fractional sufficiency leaves = named refusals; `PolynomialTilingProduction` leaf = honestly external/open; M2 leaf = kernel receipt (imported); no leaf claimed kernel-discharged in this room.
14. **MANUFACTURE:** manufactured candidates (`DensitySufficiency52`, `FractionalTiling52`, `LinearTilingRecursion52`, the four-stage chain, the three-way failure split, `FiberPackingObstruction`, `PairCollisionObstruction`, `MajorityOverlapObstruction`, `ConstructibilityObstruction`) freely; ground and exact integer infeasibility decided every one (Fig 2 :45, Fig 9 :60). One manufactured pruning heuristic (subset-dominance on `M`-blocks) was rejected before the official run as invalid for disjoint exact cover; no tolerance was widened.
15. **COST PROFILE AT DEPTH:** 859.69 s Python ground test (`status = OK`, within the 900 s B5 cap): 32.3 s imported lattice build n ≤ 7, ~70 s 24 exact DP + census evaluations, ~165 s 2 complete n=8 full-lattice censuses, ~590 s exact integer cover searches (dominated by k=8 infeasibility at TRIBES_4 and the booked B4 cap on CNF_AND_4 k=9); 0 Lean compiles, certification not attempted.
16. **WORK SPLIT:** generation/test-heavy (~85% exact ground + theorem/construction, ~15% figure/quote compliance), consistent with the deep end of the crossover (`methods_canon.md` §Build discipline).
17. **REPEAT / STATUS:** one loop on `closure(Γ52)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Γ52)` declared in §0 before the census; `closure(Γ51)`, C-EXIST/M1/M2, LB1 and room-51 verdicts imported, not re-issued; C-EXIST and C-PROD not re-run.
2. **Anchor read too narrowly:** kernel receipts for in-repo statements, exact cslib names for library statements, exact PDF page quotes for shelf theorems, exact integer bitmask/RREF/cover-witness computation for ground identities, Lemma 52.1, and the n=8 infeasibility; no citation promoted to a kernel receipt and no kernel term demanded for a finite covering argument.
3. **Inert vocabulary:** every term decides a step (`LB_min`, `τ_fiber`, `τ_pair`, `U_Π`, `FiberPackingObstruction`, `PairCollisionObstruction`, `MajorityOverlapObstruction`, `ConstructibilityObstruction`, `DensitySufficiency52`, `FractionalTiling52`, `LinearTilingRecursion52`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** 0 Lean compiles, 0 tolerance widened, 4 code-defect aborts fixed at identical budget (§0); `desc` in bits, `act` in SAT decisions, `descBits(C)` in syntax bits, `res` in unpaired singleton inputs all in their own units and never summed (Fig 12 :125-130); exact cost sources recorded in §S7. Two refusals booked under B3/B4 without re-dial.
5. **Repetition as traction:** one new question (integral minority-fiber exact-cover / pairing tiling), one extended ground test, one exact four-stage covering theorem, three named sub-obstructions plus one constructibility obstruction, one exact integrality-gap witness at n=8; no re-derivation of M2, C1/C2, ELCS or LB1; unproved asymptotic `TribesCertificateHeight51` and `τ_fiber(TRIBES_m)` growth explicitly named as gaps, not smuggled in as claims.

## 11. Verdict and explicit no-receipt / no-claim statement

**DENSITY AND FRACTIONAL COVERAGE DO NOT SUFFICE FOR EXACT COSET TILING; THE MINORITY-FIBER TILING CONDITION SPLITS INTO AN EXACT FOUR-STAGE CHAIN `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*` WITH THREE INDEPENDENT NAMED FAILURES (FIBER PACKING, PAIR COLLISION, MAJORITY OVERLAP) PLUS A FOURTH CONSTRUCTIBILITY GAP; ON THE COMPLETE 7,866,259-COSET LATTICE AT n = 8, TRIBES_4 HAS `LB_min = LB1 = 6` AND FRACTIONAL DUAL `81/16` YET NO INTEGRAL MINORITY-FIBER COVER BY ≤ 8 VALID COSETS AND AN EXACT 9-COVER, AND NO POLYNOMIAL-SIZE SYNTAX-INDEXED TILING RECURSION IS INHABITED IN `closure(Γ52)`.**

Specifically: exact full-coset DP on 24 circuit syntaxes (n ≤ 7, 0 T1 failures, 0 covering-chain violations), two COMPLETE full-lattice coset censuses at n = 8 (7,866,259 cosets each), exact integer set-partition searches with exact independent witness verification, and 3 explicit `Rec_Tribes` identity checks establish Lemma 52.1 and the finite-ground verdicts. `DensitySufficiency52` is falsified by TRIBES_3 (`LB_min=4, τ_fiber=6`), CNF_AND_3 (`4 < 6`), READONCE_6 (`3 < 5`), AC0_DEPTH3_7 (`3 < 4`), and TRIBES_4 (`6 < 9`); `FractionalTiling52` by TRIBES_4 (`81/16` vs `9`); `PairCollisionObstruction` fires at CNF_AND_3 (`τ_fiber=6, τ_pair=7`); `MajorityOverlapObstruction` at TRIBES_3 (`τ_pair=6, Λ*=9`), READONCE_6 (`5 < 8`), AC0_DEPTH3_6 (`3 < 7`), AC0_DEPTH3_7 (`4 < 12`); `ConstructibilityObstruction` at TRIBES_3 (`Λ*=9, U_Π=15`). By contrast, affine/XOR syntax (`Rec_LinearSyntax`, `Λ*=τ_fiber=τ_pair=1`) and bounded juntas (`Rec_JuntaBounded`) have exact supported productions.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Γ52)` beyond its own ground script/results and this paper. `LambdaBond_sound`, `LambdaBond_conversion`, `covering_chain_52`, `FiberExactCover`, `PairInjectiveCover`, `PolynomialTilingProduction`, and `LinearTilingRecursion52` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All shelf theorems are published-statement / citation anchors at the quoted page numbers.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `P = NP => PP = P`, `#P ⊆ FP`, or `MajSAT ∈ P`, and does not assert that `PolynomialTilingProduction` exists or is attainable. It does **not** claim an asymptotic impossibility for all poly-size circuits: `TribesCertificateHeight51` beyond m = 4 is unproved, asymptotic growth of `τ_fiber(TRIBES_m)` is not established, and finite rungs cannot by themselves refute every polynomial `p(|C|)`. `Λ*(TRIBES_4)` (B3) and `τ_fiber(CNF_AND_4)` beyond the k ≤ 8 exclusion (B4) are explicitly booked refusals. By [D], absence of a general tiling construction in `closure(Γ52)` is a formal condition on this declared closure, not a mathematical impossibility statement; Lemma 52.1 and the exact integer lower bounds on `τ_fiber` and `τ_pair` are elementary finite theorems about the Boolean cube and are not closure-relative.
