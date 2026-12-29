# WATSON ROOM 51: exact finite ground test of circuit-restricted Lambda-bond production (C-PROD)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced. Deliverables: this file plus `scripts/newmath_51_ground.py` and its exact output `scripts/newmath_51_ground_results.json`. `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `scripts/newmath_48_ground.py` and `scripts/newmath_50_ground.py` are imported/extended, never modified. No P = NP claim and no P != NP claim.

```
DECIDES:     if exact finite ground on poly-size circuit syntax admits a
             uniform recursive coset-refinement construction with
             Lambda*(C) <= poly(|C|) -> name the recursion and its priced
             shape; if a named small-circuit family forces superpolynomial
             growth on the exact ground -> book the named circuit-family
             falsifier and its exact failing term, leaving C-PROD as an
             uninhabited syntax-indexed shape (A != B: different acts, so
             the ground test was run).
HOURS:       one records-only derivation + one exact Python ground test
             (119.08 s wall clock; 48 exact full-coset Lambda* evaluations
             over circuit syntax at n <= 7 on lattices up to 387,987 cosets /
             3,351,149 split edges, 3 exact construction identity checks,
             2 exhaustive high-dimensional certificate censuses at n = 8 over
             820,931 cosets each, 0 identity failures, 0 LB1 violations).
             0 Lean compiles, 0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  PvNP-Lean/papers/newmath_48.md + scripts/newmath_48_ground.py
             (HEAD 3b82ad14: Lambda-bond invented, T1 0/68,563, U-bond and
             linear-price falsified); PvNP-Lean/papers/watson_lambda_production_50.md
             + scripts/newmath_50_ground.py (HEAD a3a1e034: C-EXIST refuted
             by ELCS / C1-C2; C-PROD explicitly isolated, NOT imported and
             NOT refuted).
ANALOGUE:    exact warehouse slotting with a fixed pallet vocabulary
             (actors: small item batches / standard container sizes / a
             written packing recursion; currency: exact item counts and
             written container labels, additive precision 1; anchor: the
             shipped count). A rich catalogue of container shapes does not
             by itself mean a small packing exists: what binds is how the
             *scarce* items (the minority of the load) can be covered by
             allowed containers. Bulk pairing is structural, not automatic.
LIMIT:       at n = 10^6 / one year of lifetime, the production question is
             Lambda*(C) <= poly(|C|) with additive precision < 1 and
             desc(T_C) <= poly(|C|) [bits], act(T_C) <= poly(|C|) [SAT
             actions], held apart. A family with Lambda* = 2^(Omega(|C|))
             is not the conversion, however cheap its circuit description.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed finite-ground budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_51_ground.py` and emitted verbatim into `scripts/newmath_51_ground_results.json`:

| item | fixed value | outcome |
|---|---|---|
| B1 max n for exact full-coset `Λ*` DP | n = 7; cosets ≤ 388,000; split edges ≤ 3,600,000 | reached exactly (387,987 cosets; 3,351,149 edges at n=7) |
| B2 max exact `Λ*` evaluations on circuit syntax | 48 functions (named families + ≤ 12 seeded random circuits, seed 51) | 48 used (37 named + 11 seeded random) |
| B3 max n for exhaustive high-dim certificate census | n = 8; dims ≥ 5 only; ≤ 900,000 cosets per function; 2 functions | 820,931 cosets per function, 2 functions (TRIBES_4, CNF_AND_4); **no full DP and no `Λ*` DP at n=8** |
| B4 max circuit gate count / description bits | 60 gates / 1,000 bits | max observed 30 gates / 423 bits |
| B5 wall-clock cap | 600 s, hard abort → `BUDGET_ABORTED` + refusal booked | 119.08 s, `status = OK` |
| B6(i) T1 identity tolerance | **0** failures allowed, exact integer arithmetic | 0 failures on 48 exact DP checks + 3 explicit construction checks |
| B6(ii) LB1 lower-bound consistency | 0 violations allowed | 0 violations on 48 exact evaluations |
| B6(iii) price-law tolerance | exact stated bound only; witness books named failing term, no re-widening | `LinearInCircuitSize51` booked; `QuadraticInCircuitSize51` NOT fired at tested rungs (refusal recorded) |
| B6(iv) two currencies | `desc` [bits] and `act` [SAT actions] reported separately, **never summed** | held apart |
| B6(v) claim boundary | no P = NP / P != NP claim | held |

**Code-defect aborts (no tolerance widened, no verdict written):** two defects were caught before any results JSON was emitted: (1) `zero_count` initially used `2^(2^n)` instead of `2^n` in the LB1 numerator (assertion fired on `AND_2`); (2) `c_pad_dummy` omitted the wire-index shift when adding an irrelevant input, and the explicit tribes weight checker omitted the path mask (assertion fired on `verify_constructed_tribes_weight`). Both were fixed at **identical budget and identical seeds**; no sample size, n bound, gate bound, time cap, or price law was widened. A third, reporting-only defect (a live dict reference duplicated the 11 seeded random rows into `named_circuit_ground` in the JSON) was fixed by snapshotting the dict before the random loop and re-running at identical budget; all numerical verdicts were unchanged. No post-hoc re-scoping occurred.

- **[B] Monty-Hall fractional coverage.** Keyword/phrase coverage and the certificate-density diagnostics of §S5.4 are **search/diagnosis only**, never a proof obligation and never a receipt. Every verdict below is discharged by exact integer full-coset DP (n ≤ 7), exhaustive high-dimensional certificate enumeration (n = 8), exact construction identity checks, or the exact integer proof of LB1.

- **[C] Two independent moves: unbundle vs import, when a compound residue is actually two named errors.** Room 50 unbundled C-EXIST (truth-table existence, refuted by ELCS/C1-C2) from C-PROD (syntax-indexed production, explicitly left uninhabited). This room takes **only C-PROD** as its single question and does **not** re-run, re-import, or re-refute C-EXIST. Inside C-PROD a second unbundling is applied to four separately priced components (a)-(d) in §S7, never summing bits and actions (Fig 12 :125-130). M2 (`PP = P <=> #P = FP`, Arora-Barak Lemma 17.7 / `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43`) is **IMPORTED**, never re-derived; M1 remains open and is not claimed.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Γ51)` = `closure(Γ50)` (`a3a1e034`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `circuit_angle_relativization.md`, `downloads_reference_scan.md`, `banked_new_math_derivation.md`, `watson_new_math_T.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, room-48 and room-50 ground scripts/results and papers) + this room's `scripts/newmath_51_ground.py`, `scripts/newmath_51_ground_results.json`, and `papers/watson_lambda_circuit_51.md`. Outside `closure(Γ51)` the universe is **unclosed and a compound of infinity**: all poly-size circuit families, all asymptotic price laws, all m beyond the verified finite rungs, and the evolving literature are not closed by this declaration. LB1 is an elementary finite theorem about the Boolean cube (valid for every n); every "no construction found" or "law falsified at rung m" is a formal condition on this declared closure and on the stated finite ground, never a mathematical impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook theorems anchor to published statement plus exact PDF page; ground identities and lower bounds anchor to exact integer/bitmask computation in `scripts/newmath_51_ground_results.json`. No citation is promoted to a kernel receipt and no kernel term is demanded for a finite counting or covering argument.

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** one circuit syntax `C`, one coset-refinement tree `T_C`, and one poly-time production map `Π : C ↦ T_C`. Symmetry: `C` and `T_C` are not interchangeable (the tree is a typed certificate about `C`'s truth table, not a recomputation of `C`); scale: uniform `poly(|C|)` budget over circuit families, additive precision 0.
- **Circuit-syntax / truth-table domain:** actors = circuits `C = (n, gates)` over `{AND,OR,XOR,NOT}`, gate count `|C|`, syntax bits `descBits(C)`, truth table `f_C`; currency = exact bitmask truth tables and syntax bits; anchor = exact circuit evaluation in `newmath_51_ground.py`.
- **Coset-lattice / certificate domain:** actors = cosets `q = a+H ≤ F_2^n`, linear involutions `π_h`, leaf certificates `Z/F/H/A`, max dimensions `D_Z, D_F, D_H`, cover capacities `B_0, B_1`; currency = cosets and exact integer weights; anchor = exhaustive exact bitmask lattice DP (n ≤ 7) and exhaustive high-dim census (n = 8).
- **Production / price domain:** actors = recursive construction `Π`, tree `T_C`, SAT decisions; currency = SAT-decision actions `act(T)` and description bits `desc(T)`, held apart, plus `res(T)` singleton inputs; anchor = exact T1 identity and exact price formulas.
- **Counting / ELCS domain:** actors = uniform random truth tables, local certificate probabilities `p_d`, C1/C2 of room 50; currency = exact rational probabilities and exponents; anchor = room-50 exact counting theorem C1, imported.
- **Barrier domain:** actors = `P^A, NP^A, PP^A`; currency = oracle queries + time; anchor = folklore separation `P^A = NP^A, PP^A != P^A` (corrected attribution in `circuit_angle_relativization.md` §6.1) and Beigel 1994.
- **Partition or union:** UNION with a named compound, per [C] (C-EXIST settled/refuted in room 50, C-PROD tested here, M2 imported). Dependency order (Fig 3 :20-23): fixed budget [A] → imported-engine cross-check → exact circuit truth tables → T1 identity → exact LB1 → exact `Λ*` DP (n ≤ 7) → exhaustive high-dim census (n = 8) → construction price ledger → ELCS applicability → growth verdicts → Lean-shape specification. A reading taken below the break (e.g. treating n ≤ 7 sample ratios as an asymptotic proof for all poly-size circuits) is a reading of nothing.

---

## WATSON eight steps (canonical order, with Step 7 order SEARCHED → INWARD → OUTWARD)

1. **PERCEIVE.** Bet: a uniform recursive coset-refinement construction with `Λ*(C) ≤ poly(|C|)` exists for small circuits. Act: exact full-coset DP on 48 circuit syntaxes plus exhaustive high-dim certificate census at n=8. Observe: `R` persists and does not trend down on the TRIBES / CNF_AND / read-once / AC0 families (e.g. `|C| = 3,5` with `Λ* = 4,9`), while it collapses to `Λ* = 1..3` on linear/junta/bounded-DNF gadgets.
2. **ROUTE.** `REFUTED` on the candidate law `Λ*(C) ≤ |C|` (`LinearInCircuitSize51`), and `BROKEN · mechanism` on "high-dimensional certificate density suffices for poly-size production" (the exact failing term is minority-fiber coset covering, LB1). The sought-for production shape is not refuted as a universal impossibility; it is `NOVEL`/uninhabited on the tested families.
3. **MINT.** Offer `LB1` (exact coset-cover lower bound), `TribesMinorityFiberCovering` (the named failing term), `TribesExponentialProduction51` (named circuit-family falsifier on the verified finite rungs), and `Rec_LinearSyntax` / `Rec_JuntaBounded` (supported recursive constructions). Guards: SUPPORT (positive residual on TRIBES/CNF_AND/AC0), REACHABILITY (all derived inside `closure(Γ51)` by exact bitmask arithmetic), NOVELTY (not atoms of `closure(Γ50)`). Bargain: `cost(φ) + left(R,φ) < cost(R)` for the density-sufficiency claim; the refusing term pays the same bargain by removing its standing to be composed over.
4. **ACCEPT.** `Γ ← Γ ∪ {LB1, TribesMinorityFiberCovering, TribesExponentialProduction51, Rec_LinearSyntax, Rec_JuntaBounded}`, stamped with origin and seq, in this records-only paper and results JSON.
5. **SETTLE.** The ground settles: 48 exact DP evaluations, 0 T1 failures, 0 LB1 violations, 3 explicit construction identity checks, 2 × 820,931 exhaustive high-dim certificate scans at n=8. A gate is not the ground; no Lean kernel receipt is claimed.
6. **PROMOTE.** Generators cross up as exact integer/lattice computations, never as playback of room-50 sample means; priors (room-50 C1/C2) descend unchanged. `R_T` is metered only on the declared finite ground, not on asymptotic price laws.
7. **NO φ IN `closure(Γ51)` CLOSES R.** Step 7 order held strictly:
   - **SEARCHED (asked FIRST):** closure searched for a uniform poly-size recursive coset-refinement construction covering all tested circuit families. Found `Rec_LinearSyntax` and `Rec_JuntaBounded` only for restricted families; absent for TRIBES/CNF_AND/read-once/AC0. Distribute the search and keep searchers independent: exact DP, explicit construction recursion, high-dim certificate census, and ELCS density diagnostic were computed independently with different code paths. Absence on this closure is a banked result, not an impossibility proof.
   - **INWARD:** extend the instrument in our own terms: `LB1` sharpens room-50's `D(f)` height bound (`Λ* ≥ 2^{n-D}`) to a two-sided minority-fiber covering bound using `D_Z, D_F, D_H`; exact high-dim RREF subspace enumeration extends the n ≤ 7 lattice to n = 8 without widening B1.
   - **OUTWARD:** IMPORT (never re-derive) M2 and the room-50 ELCS/C1-C2 theorems; characterize the residual in effect terms (coset tiling of the minority fiber under syntax-indexed production), name the closure gap for the Ground Maintainer, and do not import an unearned asymptotic lower-bound theorem. INWARD and OUTWARD are not read against each other.
8. **REPEAT.** The reach differs: refuting "density suffices" removes its standing to be composed over; the next loop's question is the syntax-indexed production of `T_C` for the surviving restricted shapes, not another finite-ground pass on C-PROD at the same closure.

## S1 - STUBBORN PROBLEM: the single question in effect terms

**SINGLE QUESTION (unbundled per [C] from settled C-EXIST).** Does the Lambda-bond admit **polynomial-size production on the only structure relevant to `P = NP ⇒ PP = P`**, namely Boolean functions computed by small circuits/formulas/CNF/DNF/bounded-depth families — i.e. is there a circuit-indexed construction with `Λ*(C) ≤ poly(|C|)` producible in poly time from `C`'s syntax, or is even the circuit-restricted form blocked by an exact finite-ground falsifier?

In effect terms, a poly-time SAT decider returns 1 bit per query about `S_C = {x | f_C(x)=1}`. The `Λ`-tree covers `2^n` points by cosets; each leaf consumes **one** SAT decision to certify an exact bulk weight `0` (Z), `2^d` (F), `2^{d-1}` (H), or `f_C(x)` on a singleton (A). Production asks for `≤ p(|C|)` leaves covering all `2^n` points for poly-size `C`, with additive precision 0.

Starting ground at HEAD `a3a1e034`: C-EXIST (uniform arbitrary `f`) is **settled/refuted** by exact counting C1/C2 (`Pr[Λ*(f) ≤ S] ≤ 2^((3n+5)S − 2^(n−1))`; `Λ*(f) = Ω(2^n/n)` w.p. ≥ `1 − 2^(−2^(n−2))`) and ELCS; room 50 explicitly states C1 does **not** exclude poly-size `Λ`-trees for poly-size circuits. C-PROD survives as an uninhabited shape and is the sole object of this room.

## S2 - ABSTRACT AWAY DETAILS: what is the essential structure?

The essential object is **how the minority acceptance fiber of `f_C` can be tiled by cosets of `F_2^n` that are Z/F/H-valid**. A `Λ`-tree is a partition of `F_2^n` into cosets; F leaves and H leaves contribute accepting points, Z leaves and H leaves contribute rejecting points, A leaves contribute ≤ 1 of either. If the smaller fiber (zeros or ones) cannot be covered efficiently by valid cosets, the tree must be large — even when the *larger* fiber has plenty of high-dimensional certificates. This is the bond-changing move (Fig 14 :154-155): operands `C` and the cube stay fixed; the typed relation changes from syntax-driven evaluation to exact coset-pairing certificates.

## S3 - INVENT NEW OBJECTS AND DEFINITIONS

Inherited verbatim from rooms 48/50: `Λ(C,T)`, `Z/F/H/A`, `Λ*(f)`, `desc(T)`, `act(T)`, `res(T)`, `D(f)`, `C_d(f)`, U-bond, `Λ^syn`, `ELCS`, C1/C2.

**New definitions of room 51:**

- **Circuit syntax and price.** `C = (n, gates)`, `gates ∈ {AND,OR,XOR,NOT}^{m}` over wire indices `0..n-1` (inputs) and `n+k` (gate `k` output); output = last gate. `|C| = m` gates. `descBits(C) = bits(n) + m·(2 + 2·bits(n+m))` [bits], where `bits(x)=max(1,x.bit_length())`; exact syntax-encoding bits, separate from SAT actions.
- **Certificate-type dimensions.** `D_Z(f)` = max dim of a Z-valid coset; `D_F(f)` = max dim of an F-valid coset; `D_H(f)` = max dim of an H-valid coset (H-validity: ∃ `h ∈ H\{0}` with `D_h f|_q ≡ 1`). `D(f) = max(D_Z, D_F, D_H)`, cross-checked on all 48 exact evaluations.
- **Theorem LB1 (exact coset-cover lower bound; finite, for every n and f).** Define
  `B_0 = max(2^{D_Z}, 2^{D_H−1} (if D_H ≥ 1 else 1), 1)` and `B_1 = max(2^{D_F}, 2^{D_H−1} (if D_H ≥ 1 else 1), 1)`. Then
  `Λ*(f) ≥ max( ⌈(2^n − #SAT(f))/B_0⌉ , ⌈#SAT(f)/B_1⌉ )`.
  *Proof (exact).* Leaves of any `Λ`-tree partition `F_2^n`. Rejecting points are covered only by Z, H, A leaves: a Z leaf `q ⊆ f^{-1}(0)` has `|q| ≤ 2^{D_Z}`; an H leaf has `|q ∩ f^{-1}(0)| = 2^{d−1} ≤ 2^{D_H−1}`; an A leaf covers ≤ 1 rejecting point; F leaves cover 0. Since `B_0 ≥ 1`, every leaf covers ≤ `B_0` rejecting points, so `2^n − #SAT(f) ≤ L·B_0`. Dually, accepting points are covered only by F, H, A leaves with capacity `B_1`, so `#SAT(f) ≤ L·B_1`. ∎
  Ground-verified: **0 violations on all 48 exact DP evaluations**; LB1 equals exact `Λ*` on 18/48 evaluated circuits and is strictly tighter than room 50's height bound `Λ* ≥ 2^{n−D(f)}` on 5/48 (exact counts in results JSON).
- **TRIBES_m / CNF_AND_m.** `TRIBES_m = OR_{j<m}(x_{2j} ∧ x_{2j+1})` on `n = 2m`, `|C| = 2m−1` gates (unbounded-fan-in OR of fan-in-2 ANDs, AC0 depth 2; with fan-in-2 OR tree, depth `1 + ⌈log₂ m⌉`). `CNF_AND_m` is its De Morgan dual `AND_{j<m}(x_{2j} ∨ x_{2j+1})`.
- **Named failing term `TribesMinorityFiberCovering`:** for `TRIBES_m`, `#ZEROS = 3^m` while `D_Z = m` and `D_H ≤ m+1` (exact ground m ≤ 4), hence `B_0 ≤ 2^m` and `LB1 ≥ ⌈(3/2)^m⌉`; dually for `CNF_AND_m` on its minority fiber of `3^m` ones.
- **Named circuit-family falsifier `TribesExponentialProduction51`:** on the verified finite rungs `m = 1..4`, `Λ*(TRIBES_m) ≥ ⌈(3/2)^m⌉ = 2^{Ω(|C|)}` while an explicit recursion gives `Λ* ≤ 2^{m+1}−1 = 2^{Ω(|C|)}` (exact `Λ*` = 2, 4, 9 for m = 1, 2, 3; LB1 = 6 and upper = 31 for m = 4).
- **Unproved general lemma named, NOT claimed:** `TribesCertificateHeight51` = "`D_Z(TRIBES_m) = m`, `D_H(TRIBES_m) ≤ m+1` for all m". Verified exhaustively at m = 1..4 (full lattice m ≤ 3, exhaustive high-dim census m = 4); no asymptotic proof is supplied, so no asymptotic impossibility is claimed.
- **Falsifiers fixed before the run (no re-dial):** T1 identity; LB1 consistency; `LinearInCircuitSize51` (`∀C, Λ*(C) ≤ |C|`); `QuadraticInCircuitSize51` (`∀C, Λ*(C) ≤ |C|²`); `TribesExponentialProduction51`; ELCS-applicability check.

## S4 - GENERALIZE / RELAX ASSUMPTIONS (named, with what each evades and what it must still defeat)

- **(R1) Arbitrary `f` → circuit syntax `C` (the [C] unbundle).** *Evades:* room-50 C1/C2 and ELCS (which quantify over uniform random truth tables). *Must still defeat:* T3 oracle separation and the minority-fiber covering term; no receipt exists.
- **(R2) Certificate height `D(f)` → fiber-specific capacities `B_0, B_1` (LB1).** *Evades:* the weakness of `Λ* ≥ 2^{n−D(f)}` when the majority fiber creates high-dim certificates. *Must still defeat:* the density-vs-tiling gap (TRIBES_3 has `LB1 = 4` but `Λ* = 9`; READONCE_6 `LB1 = 3`, `Λ* = 8`; AC0_DEPTH3_7 `LB1 = 4`, `Λ* = 12`).
- **(R3) Full coset lattice at n ≤ 7 → exhaustive high-dim RREF subspace census at n = 8.** *Evades:* B1's lattice cap. *Must still defeat:* no `Λ*` DP is performed at n=8, so only the exact lower bound LB1 and explicit upper construction are available at m=4.
- **(R4) Exact zero-slack precision → CAPP ±1/s approximation.** *Evades:* nothing (approximation refused); *must still defeat:* exact additive precision < 1 is preserved at every leaf weight (T1 0 failures).

## S5 - PROVE / TEST / COUNTEREXAMPLES: exact finite ground

Script `scripts/newmath_51_ground.py`; exact output `scripts/newmath_51_ground_results.json`; Python big-int bitmask arithmetic, 119.08 s, `status = OK`, `budget_aborted = false`, 0 T1 failures, 0 LB1 violations.

### S5.0 Imported-engine cross-check and lattice sizes

| check | scope | result |
|---|---|---|
| `g48.lambda_star` vs `g50.valid_coset_count_dp` | n=4: 23 exact functions (3 named + 20 seeded) | 0 mismatches; 307 cosets |
| exact lattices built n=2..7 | cosets / split edges / subspaces | n=2: 11/9/5; n=3: 51/77/16; n=4: 307/765/67; n=5: 2,451/9,517/374; n=6: 26,387/154,413/2,825; n=7: 387,987/3,351,149/29,212 |

### S5.1 Circuit battery: exact `Λ*` against `n`, `|C|`, `descBits(C)` (n ≤ 7)

`act` = `Λ*` = leaves (1 SAT decision per leaf); `descT` [bits] = `n(L−1) + 2L + n·L_H`; `descC` [bits] = syntax encoding. **Bits and actions are never summed.** `res` = #A leaves = 0 on every row.

| circuit | n | |C| gates | descC [bits] | #SAT | Λ* = act | descT [bits] | D_Z/D_F/D_H | B_0/B_1 | LB1 |
|---|---|---|---|---|---|---|---|---|---|
| AND_2 | 2 | 1 | 8 | 1 | 2 | 8 | 1/0/1 | 2/1 | 2 |
| OR_2 | 2 | 1 | 8 | 3 | 2 | 8 | 0/1/1 | 1/2 | 2 |
| PARITY_2 | 2 | 1 | 8 | 2 | 1 | 4 | 1/1/2 | 2/2 | 1 |
| TRIBES_1 | 2 | 1 | 8 | 1 | 2 | 8 | 1/0/1 | 2/1 | 2 |
| CNF_AND_1 | 2 | 1 | 8 | 3 | 2 | 8 | 0/1/1 | 1/2 | 2 |
| ZERO_3 | 3 | 2 | 18 | 0 | 1 | 2 | 3/0/0 | 8/1 | 1 |
| ONE_3 | 3 | 4 | 34 | 8 | 1 | 2 | 0/3/0 | 1/8 | 1 |
| TRIBES_2 | 4 | 3 | 27 | 7 | 4 | 32 | 2/2/3 | 4/4 | 3 |
| CNF_AND_2 | 4 | 3 | 27 | 9 | 4 | 32 | 2/2/3 | 4/4 | 3 |
| READONCE_4 | 4 | 3 | 27 | 7 | 4 | 32 | 2/2/3 | 4/4 | 3 |
| AND_5 | 5 | 4 | 43 | 8 | 2 | 14 | 4/3/4 | 16/8 | 2 |
| OR_5 | 5 | 4 | 43 | 24 | 2 | 14 | 3/4/4 | 8/16 | 2 |
| PARITY_5 | 5 | 4 | 43 | 16 | 1 | 7 | 4/4/5 | 16/16 | 1 |
| MAJORITY_5_DNF | 5 | 29 | 409 | 16 | 1 | 7 | 2/2/5 | 16/16 | 1 |
| TRIBES_3 | 6 | 5 | 53 | 37 | **9** | 102 | 3/4/4 | 8/16 | 4 |
| CNF_AND_3 | 6 | 5 | 53 | 27 | **9** | 102 | 4/3/4 | 16/8 | 4 |
| AND_6 | 6 | 5 | 53 | 16 | 2 | 16 | 5/4/5 | 32/16 | 2 |
| OR_6 | 6 | 5 | 53 | 48 | 2 | 16 | 4/5/5 | 16/32 | 2 |
| PARITY_6 | 6 | 5 | 53 | 32 | 1 | 8 | 5/5/6 | 32/32 | 1 |
| QUADRATIC_6 | 6 | 5 | 53 | 28 | 4 | 44 | 3/2/5 | 16/16 | 3 |
| READONCE_6 | 6 | 5 | 53 | 21 | **8** | 88 | 4/3/4 | 16/8 | 3 |
| AC0_DEPTH3_6 | 6 | 11 | 135 | 10 | 7 | 68 | 4/2/3 | 16/4 | 4 |
| JUNTA3_ON_6 | 6 | 2 | 23 | 40 | 3 | 30 | 4/5/5 | 16/32 | 2 |
| DNF_6_M2_W3_S61 | 6 | 10 | 123 | 16 | 4 | 38 | 4/3/4 | 16/8 | 3 |
| CNF_6_M2_W3_S62 | 6 | 7 | 73 | 48 | 4 | 38 | 3/4/4 | 8/16 | 3 |
| PARITY_AND_6 | 6 | 11 | 135 | 33 | 6 | 72 | 4/5/5 | 16/32 | 2 |
| AND_7 | 7 | 6 | 63 | 32 | 2 | 18 | 6/5/6 | 64/32 | 2 |
| OR_7 | 7 | 6 | 63 | 96 | 2 | 18 | 5/6/6 | 32/64 | 2 |
| PARITY_7 | 7 | 6 | 63 | 64 | 1 | 9 | 6/6/7 | 64/64 | 1 |
| TRIBES_3_DUMMY_7 | 7 | 8 | 83 | 74 | **9** | 116 | 4/5/5 | 16/32 | 4 |
| CNF_AND_3_DUMMY_7 | 7 | 8 | 83 | 54 | **9** | 116 | 5/4/5 | 32/16 | 4 |
| QUADRATIC_7 | 7 | 6 | 63 | 64 | 1 | 9 | 3/3/7 | 64/64 | 1 |
| AC0_DEPTH3_7 | 7 | 15 | 183 | 17 | **12** | 136 | 5/3/4 | 32/8 | 4 |
| PARITY_AND_7 | 7 | 13 | 159 | 63 | 7 | 98 | 6/5/6 | 64/32 | 2 |
| DNF_7_M3_W2_S63 | 7 | 8 | 83 | 88 | 4 | 43 | 4/5/6 | 32/32 | 3 |
| CNF_7_M3_W2_S64 | 7 | 7 | 73 | 48 | 3 | 34 | 6/5/6 | 64/32 | 2 |
| DNF_7_M2_W3_S65 | 7 | 9 | 111 | 32 | 4 | 43 | 5/4/5 | 32/16 | 3 |

**Irrelevant-variable invariance verified exactly:** `TRIBES_3` (n=6, `|C|=5`) has `Λ* = 9`; `TRIBES_3_DUMMY_7` (n=7, `|C|=8`, syntactically mentions the irrelevant 7th input via `x_6 ∧ ¬x_6`) has `Λ* = 9` — same SAT-action price, only the per-split description bits rise (`102 → 116` bits). Dual holds for `CNF_AND_3` vs `CNF_AND_3_DUMMY_7`.

### S5.2 Seeded random small circuits (n = 7, seed 51, search/diagnosis only [B])

| `|C|` gates | 4 | 8 | 20 | 30 |
|---|---|---|---|---|
| circuits evaluated | 2 | 3 | 3 | 3 |
| exact `Λ*` values | 2, 2 | 1, 2, 2 | 3, 1, 1 | 1, 1, 1 |
| `descC` [bits] | 43 | 83 | 243 | 423 |

Bounded random gate count alone does **not** force large `Λ*`: most random small circuits collapse to constant, affine, or low-junta functions with `Λ* ∈ {1,2,3}` despite up to 30 gates and 423 syntax bits. The structural trigger is the minority-fiber covering term, not `|C|` by itself.

### S5.3 TRIBES / CNF_AND growth ledger and explicit recursion

| m | n=2m | `|C|`=2m−1 | `descC` [bits] | `#ZEROS` (TRIBES) | `D_Z/D_F/D_H` | `B_0` | exact `LB1` | exact `Λ*` | explicit recursion leaves / `act` / `descT` [bits] |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 2 | 1 | 8 | 3 | 1/0/1 | 2 | 2 | 2 | 3 / 3 / 10 |
| 2 | 4 | 3 | 27 | 9 | 2/2/3 | 4 | 3 | 4 | 7 / 7 / 38 |
| 3 | 6 | 5 | 53 | 27 | 3/4/4 | 8 | 4 | 9 | 15 / 15 / 114 |
| 4 | 8 | 7 | 74 | 81 | ≤4 / ≤6 / ≤5 | ≤16 | **6** | not computed (B3) | 31 / 31 / 302 |

`Rec_Tribes`: `T_0` = 1 Z leaf; `T_m` = split `x_{2m}`, 0 → `T_{m−1}`, 1 → split `x_{2m+1}`, 1 → F leaf, 0 → `T_{m−1}`. Leaves `L_m = 2^{m+1}−1`, `act = L_m`, `desc = 2m(L_m−1) + 2L_m` bits (single-variable splits, Z/F labels, 0 H leaves). Exact identity `W(T_m) = #SAT(TRIBES_m)` verified at m = 1, 2, 3 (`1=1`, `7=7`, `37=37`), 0 failures.

`CNF_AND_m` is the exact De Morgan dual: `LB1 = 2,3,4,6` for m = 1..4 (minority fiber = accepting points), `Λ* = 2,4,9` for m = 1..3.

### S5.4 Exhaustive high-dimensional certificate census at n = 8 (dims ≥ 5; B3)

Canonical RREF subspace enumeration (`rref_bases`, checked against exact Gaussian binomials `[8 d]_2`), all `2^{8−d}` cosets per subspace, 820,931 cosets per function:

| function | d=5 subspaces/cosets | Z / F / H | d=6 subspaces/cosets | Z / F / H | d=7 | d=8 | `B_0`/`B_1` upper cap | exact `LB1` |
|---|---|---|---|---|---|---|---|---|
| TRIBES_4 (`#SAT=175`, `#ZEROS=81`) | 97,155 / 777,240 | 0 / 558 / 486 | 10,795 / 43,180 | 0 / 4 / 0 | 255 / 510: 0/0/0 | 1 / 1: 0/0/0 | 16 / 64 | **6** |
| CNF_AND_4 (`#SAT=81`, `#ZEROS=175`) | 97,155 / 777,240 | 558 / 0 / 486 | 10,795 / 43,180 | 4 / 0 / 0 | 255 / 510: 0/0/0 | 1 / 1: 0/0/0 | 64 / 16 | **6** |

For d < 5 the trivial capacities are `2^4 = 16` (Z/F) and `2^3 = 8` (H), both ≤ `B_0 = 16` for TRIBES_4, so `LB1 ≥ ⌈81/16⌉ = 6` is **rigorous on the full lattice** without any full n=8 DP. The pattern `D_Z = m`, `D_F = n−2`, `D_H = m+1` observed exactly at m ≤ 3 continues to hold as upper bounds at m = 4.

### S5.5 Does ELCS apply to circuit-structured functions? (search/diagnosis [B]; exact census values)

Room-50 exact local law for uniform random `f`: `p_1 = 4/4`, `p_2 = 8/16`, `p_3 = 72/256`, `p_4 = 2792/65536`. Exact high-dim certificate counts on circuit-structured families:

| circuit | n | `|C|` | valid dim-(n−1) cosets / total | `D_Z/D_F/D_H` | `Λ*` | `LB1` |
|---|---|---|---|---|---|---|
| TRIBES_1 | 2 | 1 | 6 / 6 (all valid) | 1/0/1 | 2 | 2 |
| TRIBES_2 | 4 | 3 | 9 / 30 | 2/2/3 | 4 | 3 |
| TRIBES_3 | 6 | 5 | 0 / 126 (but 3 F + 81 H valid at d=4) | 3/4/4 | 9 | 4 |
| CNF_AND_3 | 6 | 5 | 0 / 126 (3 Z + 81 H at d=4) | 4/3/4 | 9 | 4 |
| AND_7 | 7 | 6 | 6 / 254 | 6/5/6 | 2 | 2 |
| PARITY_7 | 7 | 6 | 254 / 254 (all valid) | 6/6/7 | 1 | 1 |
| PARITY_AND_7 | 7 | 13 | 127 / 254 | 6/5/6 | 7 | 2 |

**Verdict:** ELCS (the doubly-exponential scarcity of high-dim certificates over *uniform random* truth tables) does **not** apply as a blanket obstruction to circuit-structured functions: PARITY_7 has `Λ*=1`, MAJORITY_5_DNF has `D_H=5, Λ*=1`, AND_7 has 6 valid dim-6 cosets and `Λ*=2`, and TRIBES_3 has 84 valid dim-4 cosets. Yet high-dimensional certificate density is **not sufficient** for small `Λ*`: TRIBES_3 and CNF_AND_3 have 0 valid dim-5 cosets, and their minority fibers force `LB1 = 4` with exact `Λ* = 9`. The obstruction inside circuit-structured families is **minority-fiber coset tiling**, not ELCS.

## S6 - Growth/structural verdicts (SUPPORTED / FALSIFIED-with-exact-term / UNINHABITED)

| candidate | verdict | exact term / witness |
|---|---|---|
| `Λ*(C) ≤ |C|` (`LinearInCircuitSize51`) | **FALSIFIED** (exact finite ground) | TRIBES_2 `|C|=3, Λ*=4`; TRIBES_3 `|C|=5, Λ*=9`; READONCE_6 `|C|=5, Λ*=8` |
| `Λ*(C) ≤ |C|²` (`QuadraticInCircuitSize51`) | **UNINHABITED / NOT FIRED at tested rungs** | TRIBES_4 `|C|=7, |C|²=49`, exact `LB1=6 ≤ Λ* ≤ 31`; refusal booked per [A]: no re-widening, no asymptotic claim |
| `Λ*(C) ≤ poly(|C|)` for all poly-size circuits (C-PROD) | **UNINHABITED on verified finite rungs; NO asymptotic verdict** | TRIBES_m / CNF_AND_m exhibit `Λ*` between `⌈(3/2)^m⌉` and `2^{m+1}−1` (m=1..4), both `2^{Ω(|C|)}`, subject to unproved `TribesCertificateHeight51` beyond m=4 |
| `Λ*(C) ≤ poly(|C|)` for affine/XOR syntax (`Rec_LinearSyntax`) | **SUPPORTED** (exact ground) | PARITY_2..7, QUADRATIC_7, MAJORITY_5_DNF: `Λ*=1`, `act=1`, `descT = n+2` bits |
| `Λ*(C) ≤ 2^k` for k-juntas with `k ≤ 2 log₂|C|` (`Rec_JuntaBounded`) | **SUPPORTED** (exact ground) | JUNTA3_ON_6 `|C|=2, Λ*=3`; irrelevant-variable invariance TRIBES_3 vs TRIBES_3_DUMMY_7 both `Λ*=9` |
| "high-dim certificate density suffices for poly-size production" | **FALSIFIED-with-exact-term** | `TribesMinorityFiberCovering` (LB1): TRIBES_3 84 valid dim-4 cosets yet `LB1=4, Λ*=9`; AC0_DEPTH3_7 `LB1=4, Λ*=12` |
| ELCS as obstruction to C-PROD | **FALSIFIED as blanket obstruction** (does not apply) | exact structured counts §S5.5 (PARITY_7 254/254 valid dim-6, `Λ*=1`) |
| `TribesExponentialProduction51` | **SUPPORTED on exact finite rungs m=1..4** | exact `Λ* = 2,4,9`, `LB1 = 2,3,4,6`, upper `3,7,15,31`; named failing term `TribesMinorityFiberCovering` |

**Exact structural condition extracted.** Let `p` be a polynomial. A syntax-indexed poly-size `Λ`-production exists for circuit family `{C_m}` only if `LB1(C_m) ≤ p(|C_m|)` **and** the minority acceptance fiber of `f_{C_m}` admits a coset tiling by ≤ `p(|C_m|)` Z/F/H-valid cosets. The necessary condition LB1 is **not sufficient** (density-vs-tiling gap: TRIBES_3 `LB1=4` vs `Λ*=9`; READONCE_6 `3` vs `8`; AC0_DEPTH3_7 `4` vs `12`; PARITY_AND_7 `2` vs `7`). This separates the production question from both room-50 ELCS and the height bound `Λ* ≥ 2^{n−D(f)}`.

## S7 - Unbundled production prices: four separate components (never summed)

| component | currency | exact law / measured value |
|---|---|---|
| (a) exact leaf-certificate cost | 1 SAT decision per leaf on a derived circuit of size `O(|C|+n)` | Z: `¬SAT(C ∧ 1_q)`; F: `¬SAT(¬C ∧ 1_q)`; H: `¬SAT((C ↔ C∘π_h) ∧ 1_q)`; A: `SAT(C ∧ 1_{x})`. Identical across all circuit families; local feasibility governed by `D_Z, D_F, D_H` and `B_0, B_1`. |
| (b) coset-refinement tree size | leaves(T) = splits + 1 | `Λ*` = 1..12 across the 48 circuit evaluations; TRIBES_m exact 2, 4, 9 (m=1..3), explicit recursion `2^{m+1}−1`; AC0_DEPTH3_7 = 12; PARITY_AND_7 = 7. |
| (c) SAT-query action count `act(T)` | SAT decisions = leaves(T) (splits cost 0 SAT queries) | `act = Λ*`; e.g. TRIBES_3 `act=9`, AC0_DEPTH3_7 `act=12`, PARITY_7 `act=1`. Production search/compute time is a separate named open field, not summed into `act`. |
| (d) description price `desc(T)` | **bits** | `desc = n(L−1) + 2L + n·L_H`; measured TRIBES_3 `102` bits (`Λ*=9`, `L_H=6`), TRIBES_3_DUMMY_7 `116` bits (same `act=9`, more bits per split), AC0_DEPTH3_7 `136` bits, PARITY_7 `9` bits, `Rec_Tribes` `10/38/114/302` bits for m=1..4. Circuit syntax price `descBits(C)` [bits] is likewise separate (e.g. TRIBES_4 `74` bits vs `descT = 302` bits). |

Auxiliary residual `res(T) = #A leaves` = **0 on all 48 exact evaluations**; unpaired singleton inputs are reported as `res`, never eliminated by fiat. Bits and actions are **not added** (Fig 12 :125-130).

## S8 - CONNECT TO OTHER AREAS / FIGURE COMPLIANCE / LEAN SHAPE

**Shape rule** (`watson/LOCAL_PRACTICE.md`, Fig 8 :48): the *field* of the production map may be arbitrary (circuit syntax, SAT oracle, syntactic recursion), the *shape* (coset-refinement tree, four exact leaf bonds, two currencies, additive precision 0) is fixed. LB1 is field-independent: it constrains the existence of the tree itself, not how it is found.

### All-figures compliance (13 + Operators + Symbols + Fig 14, verbatim quotes from `watson/FIGURES_TEXT.md`)

| figure | verbatim line | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | C-PROD in its own slot ([C]); four prices reported per component, never one aggregate score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Exact integer DP, exact RREF census, and LB1 are anchors; density diagnostics and circuit-syntax size fits are filters ([B]); MANUFACTURE principle (Fig 2 :45, Fig 9 :60) |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak / reading. It is a reading of nothing." | Budget [A] → imported-engine check → T1 → LB1 → exact DP → n=8 high-dim census → verdicts; n ≤ 7 ratios alone cannot decide asymptotic C-PROD |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning." | Actors changed to circuit syntax `C`; round trip `#SAT(C) ↔ Σ w(q)` checked exactly 48 + 3 times, 0 failures |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `LB1`, `D_Z/D_F/D_H`, `TribesMinorityFiberCovering`, `Rec_LinearSyntax` are ordinary terms; C-PROD is typed, not settled |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | LB1 and the named falsifier are derived inside `closure(Γ51)`; M2 and C1/C2 are IMPORTED, not re-derived; no C-PROD atom exists in closure |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 51 differs from room 50: syntax-indexed circuit families replace arbitrary truth tables, and minority-fiber tiling replaces ELCS |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :48 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus." | `closure(Γ51)` declared before census; no poly production in closure is a booked absence, not a mathematical impossibility; shape rule applied |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | C-EXIST/C-PROD and M1/M2 unbundled ([C]); four prices separate; exact witnesses and LB1 decide, density fits filter only; MANUFACTURE principle |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET` [A] and `closure(Γ51)` [D] are conventions; `Λ*=9`, `LB1=6`, `LinearInCircuitSize51` are verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = full coset lattices n ≤ 7 + exhaustive high-dim RREF subspaces n=8; ground refutes linear price and density sufficiency, never certifies C-PROD |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :99 "A bond costs what it could have been, and nothing more." ; :125 "A composition costs in two currencies, and they do not add." / :126 "Bits price the description. Actions price finding out whether it holds." | `Λ(C,T)` is the typed relation; 2-bit leaf-label vocabulary; `desc` [bits] and `act` [SAT actions] held apart in §S7 |
| Fig 13 | :59 "no configurations to count" ; :68 "finiteness in a finite region is what makes the counting terminate" ; :113 "So the array is unbounded and the reach is not." | Finite `2^n` region makes `Σ w(q)`, LB1, and the RREF census terminate; C-PROD reach from held receipts = 0 |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :155 "A reading-transform is that class's central case: it changes the bond, not the operands." ; :157 "projections are never verdicts: filters for the budget, witnesses for the verdict." | Decision reading (SAT) blind to cardinality; `Λ` reading changes the bond with `C` fixed; unpaired residual measured as `res`, never eliminated by fiat |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | `⇒` (`Π(C)` production), `⋛` (threshold), `¬` (certificate refusal); `TribesMinorityFiberCovering` is the named "this does not hold" for density sufficiency |
| Symbols table | :14 "closure(Γ)" ; :37 "the residual" ; :61 "the joint" | `closure(Γ51)`, C-PROD residual, `Λ` as the joint between `C` and `T_C` |

**Triangulation (low-overlap lines):** Fig 12 :46/:99/:125-126 (typed priced bond, two currencies) + Fig 14 :3/:155 (reading-transform) + Fig 9 :54/:60 (unbundle, witnesses not filters) + Fig 8 :39 (search absence is not impossibility) converge on "ELCS does not apply to circuit structure, high-dim density does not suffice, minority-fiber coset tiling is the exact structural condition, and C-PROD remains uninhabited on the verified finite ground". **Strain test:** none. **Named gap:** no figure line governs the asymptotic cost of producing `T_C` from poly-size circuit syntax or the truth of `TribesCertificateHeight51` for all m; that is a gap for the Ground Maintainer, never filled by the world (Fig 10 :45-46). **Exit condition:** C-PROD requires an OUTWARD non-relativizing syntax-indexed production atom or a proved circuit-family impossibility beyond the fixed budget; another finite-ground pass on `closure(Γ51)` is refused.

### Exact Lean-shape specification of surviving candidate (NO proof claimed, NO `.lean` edit)

The room-48/50 soundness specification survives unchanged (elementary partition identity, ground-verified by T1 with 0/48 + 0/3 failures):

```
def Coset (n : Nat) := {H : AddSubgroup (Fin n → ZMod 2) // True} × (Fin n → ZMod 2)
inductive LambdaLeaf (n : Nat) (C : Circuit signature n 1) (q : Finset (Fin n → Bool)) where
  | Z : (¬ CircuitSATrestr C q) -> LambdaLeaf C q
  | F : (¬ CircuitSATrestr (not C) q) -> LambdaLeaf C q
  | H : (h : Fin n → ZMod 2) -> h ∈ H q -> h ≠ 0 ->
        (∀ x ∈ q, C.eval I x 0 ≠ C.eval I (x ⊕ h) 0) -> LambdaLeaf C q
  | A : (x : Fin n → Bool) -> q = {x} -> LambdaLeaf C q
def leafWeight {n} (C) {q} : LambdaLeaf C q -> Nat   -- Z=>0 | F=>q.card | H=>q.card/2 | A=>if C.eval I x 0 then 1 else 0
inductive LambdaTree (n : Nat) (C : Circuit signature n 1) where
  | leaf : LambdaLeaf C q -> LambdaTree C
  | split : (h : Fin n → Bool) -> LambdaTree C -> LambdaTree C -> LambdaTree C
def treeWeight {n} (C) : LambdaTree C -> Nat         -- sum of leafWeight over leaves
theorem LambdaBond_sound {n} (C : Circuit signature n 1) (T : LambdaTree C) :
    C.satCount interpretation = treeWeight C T
```

**Refuted in this room (not a Lean theorem):** `def LinearCircuitLambdaProduction : Prop := ∀ (C : Σ n, Circuit signature n 1), ∃ T : LambdaTree C.2, leaves T ≤ C.1` (circuit gate count as the linear price) is excluded by exact finite-ground witnesses TRIBES_2 (`|C|=3, Λ*=4`), TRIBES_3 (`|C|=5, Λ*=9`), READONCE_6 (`|C|=5, Λ*=8`). The exact LB1 statement and `TribesExponentialProduction51` are exact finite-ground results, not Lean declarations.

**Surviving candidate (syntax-indexed shape, uninhabited, unchanged from room 50, plus its restricted supported recursions):**
```
def LambdaProduction (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∀ (C : Σ n, Circuit signature n 1), ∃ T : LambdaTree C.2,
    ∃ p : Nat -> Nat, leaves T ≤ p C.1 ∧ descBits T ≤ p C.1 ∧
    (∀ leaf, leaf certificate discharged by hD)     -- poly-time Π(C), syntax-indexed
theorem LambdaBond_conversion
    (hD : CircuitSAT ∈ P (encCircuit 1)) (hProd : LambdaProduction hD) :
    (fun c => c.2.satCount interpretation) ∈ FP (encCircuit 1) ∧
    MajCircuitSAT ∈ P (encCircuit 1)
```
Supported restricted recursions (finite-ground SUPPORTED, not general theorems): `Rec_LinearSyntax` (`Λ*=1`, `descT = n+2` bits for affine/XOR syntax) and `Rec_JuntaBounded` (`Λ* ≤ 2^k` for k-juntas with `k ≤ 2 log₂ |C|`). Names `CircuitSATrestr`, `LambdaLeaf`, `LambdaTree`, `leafWeight`, `LambdaProduction` are specification placeholders, not existing cslib declarations. Composition with `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` and `FrontierTierC45.missing_iff_PEqNP_imp_PPEqP45` is the imported M2 half.

## 9. BETWEEN-LOOP AGGREGATE (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from room 50's isolated open C-PROD and the single question "does a circuit-indexed `Λ*(C) ≤ poly(|C|)` construction exist?"; ended with exact LB1, the named failing term `TribesMinorityFiberCovering`, the finite-ground circuit-family falsifier `TribesExponentialProduction51`, two supported restricted recursions, and the exact structural condition "minority-fiber coset tiling" (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 48 exact full-coset DP evaluations (0 T1 failures, 0 LB1 violations), 3 exact construction identity checks, 2 × 820,931 exhaustive high-dim RREF certificate scans at n=8; TRIBES exact `Λ* = 2,4,9`, `LB1 = 2,3,4,6`, explicit recursion `3,7,15,31`; `LinearInCircuitSize51` falsified; ELCS shown not to apply to circuit structure; density sufficiency falsified by exact term.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `LambdaProduction`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `TribesCertificateHeight51` beyond m=4 remain uninhabited; closure requires either a non-relativizing poly-time syntax-indexed production proof for the surviving restricted shapes or a proved circuit-family impossibility beyond the fixed budget; `LambdaBond_sound` still has no kernel receipt.
4. **AGGREGATE SURFACED:** unbundle C-EXIST vs C-PROD ([C]); unbundle M1 vs M2 (import); four prices separate; `D_Z/D_F/D_H` vs single `D(f)`; `B_0/B_1` vs height bound; density vs tiling; irrelevant-variable invariance in `act` but not in `desc`; random small circuits collapse to small `Λ*`; `res=0` on all 48 evaluations.
5. **STATUS PER QUESTION:** (T1 identity) SUPPORTED on finite ground; (LB1) SUPPORTED by exact proof + 0/48 violations; (`Λ* ≤ |C|`) FALSIFIED by exact witnesses; (ELCS blanket for circuits) FALSIFIED; (density sufficiency) FALSIFIED-with-exact-term `TribesMinorityFiberCovering`; (`Rec_LinearSyntax`, `Rec_JuntaBounded`) SUPPORTED on verified families; (C-PROD general) UNINHABITED / NOT SETTLED; (M2) IMPORTED.
6. **WHICH ARE ROOMS:** no second finite-ground pass on C-PROD within `closure(Γ51)` (Step 7 SEARCHED answered; linear law falsified); next room is an OUTWARD syntax-indexed production or proved circuit-family impossibility room, not a re-dial of B1-B5.
7. **TRAVERSAL:** ZOOM (truth table → circuit syntax → minority-fiber coset tiling), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to general C-PROD = 0; restricted `Rec_LinearSyntax`/`Rec_JuntaBounded` paths priced exactly.
9. **SHAPE AS ANSWER:** `LambdaProduction` (surviving uninhabited shape), `LinearCircuitLambdaProduction` (refuted), `LB1` and `TribesMinorityFiberCovering` (ordinary terms) written explicitly; C-PROD typed, not proved impossible.
10. **TRANSFER AUDIT:** carried unchanged: M2, `PEqNP40`/`PPEqP43`, oracle attribution correction, T1/T2a/T2b/T3 of room 48, C1/C2 and ELCS of room 50, `g48`/`g50` exact engines; did NOT transfer: room-50 uniform-random sample means as circuit evidence, ELCS as a circuit obstruction, room-50 `D(f)` height bound alone; attached at the new stratum: `D_Z/D_F/D_H`, `B_0/B_1`, LB1, RREF high-dim census, explicit recursion price ledger.
11. **DEPTH:** deep and narrow: one question, exact full-coset DP at n ≤ 7 plus exhaustive high-dim RREF census at n=8; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open C-PROD field; N_after = 1 refuted linear circuit law + 1 exact covering theorem (LB1) + 1 named failing term + 1 named finite-ground circuit-family falsifier + 2 supported restricted recursions + 1 exact structural condition. Closed minus spawned = +1 named refusal, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = minority-fiber coset-tiling stratum; error_named = yes (exact circuits TRIBES_2, TRIBES_3, READONCE_6, exact LB1 values 4/6, RREF zeros at d=5..8). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** T1 leaf = ground-supported (finite); LB1 leaf = exact theorem + ground-checked; linear circuit law leaf = named refusal; general C-PROD leaf = honestly external/open; M2 leaf = kernel receipt (imported); no leaf claimed kernel-discharged in this room.
14. **MANUFACTURE:** manufactured candidates (`Rec_LinearSyntax`, `Rec_JuntaBounded`, `Rec_Tribes`, density sufficiency, linear/quadratic circuit laws) freely; ground and exact LB1 decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 119.08 s Python ground test: 32.4 s lattice build n ≤ 7, ~30 s exact DP battery, ~47 s n=8 RREF census; certification not attempted (records-only).
16. **WORK SPLIT:** generation/test-heavy (~85% exact ground + theorem construction, ~15% figure/quote compliance), consistent with the deep end of the crossover (`methods_canon.md` §Build discipline).
17. **REPEAT / STATUS:** one loop on `closure(Γ51)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Γ51)` declared in §0 before the census; `closure(Γ50)`, C-EXIST/M1/M2, and room-50 verdicts imported, not re-issued; C-EXIST not re-run.
2. **Anchor read too narrowly:** kernel receipts for in-repo statements, exact cslib names for library statements, exact PDF page quotes for shelf theorems, exact integer bitmask/RREF computation for ground identities, LB1, and the high-dim census; no citation promoted to a kernel receipt and no kernel term demanded for a finite covering argument.
3. **Inert vocabulary:** every term decides a step (`LB1`, `D_Z/D_F/D_H`, `B_0/B_1`, `TribesMinorityFiberCovering`, `TribesExponentialProduction51`, `TribesCertificateHeight51`, `Rec_LinearSyntax`, `Rec_JuntaBounded`, `LinearInCircuitSize51`, `QuadraticInCircuitSize51`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** 0 Lean compiles, 0 tolerance widened, 0 refusal booked by post-hoc re-dial ([A]); `desc` in bits, `act` in SAT decisions, `descBits(C)` in syntax bits, `res` in unpaired singleton inputs all in their own units and never summed (Fig 12 :125-130); exact cost sources recorded in §S7. Two code-defect aborts fixed at identical budget and seeds, explicitly named above.
5. **Repetition as traction:** one new question (syntax-indexed C-PROD), one extended ground test, one exact covering theorem LB1, one named circuit-family falsifier; no re-derivation of M2 or C1/C2; unproved asymptotic `TribesCertificateHeight51` explicitly named as a gap, not smuggled in as a claim.

## 11. Verdict and explicit no-receipt / no-claim statement

**ELCS DOES NOT APPLY TO CIRCUIT-STRUCTURED FUNCTIONS AS A BLANKET OBSTRUCTION; HIGH-DIMENSIONAL CERTIFICATE DENSITY DOES NOT SUFFICE; THE EXACT STRUCTURAL CONDITION IS MINORITY-FIBER COSET TILING; ON THE VERIFIED FINITE GROUND, A NAMED SMALL-CIRCUIT FAMILY FALSIFIES LINEAR POLYNOMIAL-SIZE PRODUCTION AND EXHIBITS EXPONENTIAL GROWTH IN `|C|`, WHILE GENERAL C-PROD REMAINS UNINHABITED.**

Specifically: exact full-coset DP on 48 circuit syntaxes (n ≤ 7, 0 T1 failures, 0 LB1 violations), 3 exact explicit-tree identity checks, and 2 exhaustive high-dimensional certificate censuses at n = 8 (820,931 cosets each) establish LB1 (`Λ*(f) ≥ max(⌈(2^n − #SAT)/B_0⌉, ⌈#SAT/B_1⌉)`) and the exact finite-ground verdicts. `Λ*(C) ≤ |C|` is falsified by TRIBES_2 (`|C|=3, Λ*=4`), TRIBES_3 (`|C|=5, Λ*=9`), and READONCE_6 (`|C|=5, Λ*=8`). TRIBES_m / CNF_AND_m (depth-2 AC0 circuits of `|C| = 2m−1` gates) satisfy `⌈(3/2)^m⌉ ≤ Λ* ≤ 2^{m+1}−1` on the exact finite rungs m = 1..4 (exact `Λ* = 2,4,9`; `LB1 = 2,3,4,6`; explicit recursion `3,7,15,31`), with the named failing term `TribesMinorityFiberCovering`. By contrast, affine/XOR syntax (`Rec_LinearSyntax`, `Λ*=1`) and bounded juntas (`Rec_JuntaBounded`, `Λ* ≤ 2^k`) have exact supported poly-size productions; irrelevant input variables cost 0 SAT actions (`TRIBES_3` and `TRIBES_3_DUMMY_7` both `Λ*=9`).

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Γ51)` beyond its own ground script/results and this paper. `LambdaBond_sound`, `LambdaBond_conversion`, `LinearCircuitLambdaProduction`, and `LambdaProduction` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All shelf theorems are published-statement / citation anchors at the quoted page numbers.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `P = NP => PP = P`, `#P ⊆ FP`, or `MajSAT ∈ P`, and does not assert that `LambdaProduction` exists or is attainable. It does **not** claim an asymptotic impossibility for all poly-size circuits: `TribesCertificateHeight51` beyond m = 4 is unproved, and finite rungs cannot by themselves refute every polynomial `p(|C|)`; `QuadraticInCircuitSize51` is explicitly recorded as NOT fired at the tested rungs. By [D], absence of a general C-PROD construction in `closure(Γ51)` is a formal condition on this declared closure, not a mathematical impossibility statement; LB1 is an exact finite theorem about the Boolean cube and is not closure-relative.
