# NEW-MATH ROOM 48: the Lambda-bond (coset-pairing counting bond) for decision-to-majority conversion

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced. Deliverable: this file plus the exact finite ground test `scripts/newmath_48_ground.py` and its exact output `scripts/newmath_48_ground_results.json`. No P = NP claim and no P != NP claim.

```
DECIDES:     if a polynomial-size coset-pairing tree T_C with exact leaf
             certificates exists for every poly-size circuit C and is
             producible from C's syntax in poly time -> bank the Lambda-bond
             as the priced-or-open conversion shape for SAT in P => MajSAT in P
             and hand its production field to a future receipt room;
             if the exact finite ground test fires a price falsifier or the
             uniform/truth-table-blind specialization fails -> bank the named
             failing term and sharpen the bond to the syntax-indexed form only
             (A != B: different acts, so the ground test was run).
HOURS:       one records-only derivation + one exact Python ground test
             (113.35 s wall clock; exhaustive over 65,808 Boolean functions
             at n <= 4, exact coset DP on named families and 2,720 seeded
             random functions at n = 5,6, exhaustive subspace scan at n <= 6).
             0 Lean compiles, 0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  PvNP-Lean/papers/banked_new_math_derivation.md (Baker 8-step
             method), watson_new_math_T.md (slots/bonds/falsifiers/prices),
             PvNP-Lean/papers/circuit_angle_relativization.md (CROSSES = 0
             across 9 candidates; required non-relativizing upper-bound
             decision-to-counting bond), PvNP-Lean/papers/downloads_reference_scan.md
             (HEAD 57cfc274; M1/M2 unbundling and ranked shortlist),
             loop_frontierb3b_mint_150.md (refuted AW15 sampled-window degree
             bond; genuinely-absence booking), read_arxiv_2603_22211.md.
ANALOGUE:    exact clearing-house netting (actors: ledger entries / offsetting
             pairs / residual unbalanced accounts; currency: exact integer
             units of balance, additive precision 1; anchor: the settled
             balance = the exact count). Paired entries cancel in bulk; only
             the unpaired residual is tallied one by one. Approximate netting
             is rejected by the strain test: zero approximation slack.
LIMIT:       at n = 10^6 / one year of lifetime, the bond's action price
             leaves(T_C) and description price must both stay poly(|C|),
             with additive precision < 1 (exact integer count). A bond with
             Theta(2^{n/2}) or Theta(2^{n-1}) price is not the conversion,
             however cheap to state (Fig 12 :125-130).
```

## 0. Before-room declaration: fixed tolerance [A], coverage [B], unbundling [C], closure [D], anchor currency

- **[A] Sliderule / tolerance fixed in advance, refusal booked, never re-widened.** Records-only: 0 Lean compile attempts, 0 tolerance widened, 0 refusal booked. The Python ground test's acceptance rules are fixed before the run: (i) T1 identity passes only with **0** count-reconstruction failures on every tested function; (ii) a price law is tested at its exact stated bound, and any counterexample books a named failing term, never a re-widened bound (moving from `Λ*(f) <= n` to `Λ*(f) <= n + O(1)`, redefining HALF to allow approximate balance, or dropping exact additive precision < 1 is forbidden); (iii) the uniform-subspace specialization is refused at `poly` price on the needle family and not re-scoped by widening the subspace family after the fact. All rules held.
- **[B] Monty-Hall fractional coverage.** Keyword/phrase coverage across the shelf (for example "coset", "pairing", "isolation", "counting") was used as **search only** to locate candidate theorem pages. Fractional coverage is not a proof obligation and is not reported as a receipt; only exact quoted passages with page numbers and exact finite ground numbers discharge the room.
- **[C] Two independent moves: unbundle vs import, when a compound residue is actually two named errors.** The compound residue "SAT in P => majority / exact count" is two named errors with different currencies, already unbundled in `downloads_reference_scan.md` §0 [C]:
  1. **M1 (non-relativizing, open):** `SAT in P => MajSAT in P`, equivalently `PEqNP40 -> PPEqP43` (`FrontierTierC45.PEqNP_imp_PPEqP45`). This room invents the Lambda-bond for M1.
  2. **M2 (relativizing, settled):** `PP = P <=> #P = FP`, Arora-Barak Lemma 17.7 (PDF p.371 / book p.345), Goldreich Prop 6.15 (PDF p.229), Du-Ko Thm 9.6 proof (PDF p.346), kernel-checked as `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` (`50d8329c`) and `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` (`e6417d03`). M2 is IMPORTED, never re-derived; unbundling M1 does not supply M2 and importing M2 does not discharge M1.
  A second unbundling applies inside M1: (i) the **exact count identity** (`#SAT(C) = W(C,T_C)`) and (ii) the **poly-time production of T_C from C's syntax** are independent. The finite ground test settles (i) and refutes candidate price laws for (ii) in specializations; it does not settle (ii) in general.
- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-infinity caveat.** `closure(Γ48)` = `closure(Γ45)` (in-repo TierC up to `FrontierTierC45`, `fe993b22`, plus TierB CLOSED at `3a4d9136`) + `PvNP-Lean/papers/circuit_angle_relativization.md` (`c32d8bc5`) + `PvNP-Lean/papers/downloads_reference_scan.md` (`57cfc274`) + `PvNP-Lean/papers/banked_new_math_derivation.md` + `PvNP-Lean/papers/watson_new_math_T.md` + pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0` + the finite 135-PDF downloaded shelf as scanned in `downloads_reference_scan.md` + this room's ground script/results. Outside `closure(Γ48)` the universe is **unclosed and a compound of infinity**: the class of all polynomial-size circuit families, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "no hit" or "price falsified" below is a formal condition on this declared finite closure and on the stated finite ground, never a mathematical impossibility proof.
- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook theorems anchor to published statement plus exact PDF page; ground identities anchor to exact integer computation in `scripts/newmath_48_ground_results.json`. No citation is promoted to a kernel receipt and no kernel term is demanded for an informal barrier statement.

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** one decision algorithm `D` for `CircuitSAT`, one majority/count target `MajSAT` / `sharpCircuitSat`, and one typed bond converting the first into the second. Symmetry: the two are not interchangeable (a nonempty-set bit vs a threshold of an exact cardinality); scale: uniform polynomial time over arbitrary poly-size `Circuit signature n 1`, exact additive precision < 1.
- **Decision domain:** actors = `PEqNP40`, `CircuitSAT ∈ P (encCircuit 1)`, `p_vs_NP_conditional45`; currency = polynomial-time actions (decision queries); anchor = kernel receipts `fe993b22`, `c445c46b`.
- **Counting domain:** actors = `PPEqP43`, `MajCircuitSAT`, `CircuitThreshold`, `satCount`; currency = exact additive integer precision and polynomial-time actions; anchor = Arora-Barak Lemma 17.7 and `50d8329c` / `e6417d03`.
- **Arithmetic / cancellation domain:** actors = cosets `a + H` of `F_2^n`, linear involutions `π_h(x) = x ⊕ h`, leaf certificates; currency = description bits (subspace functionals, labels) separate from SAT-decision actions (leaves); anchor = exact ground enumeration over `2^n` points.
- **Barrier domain:** actors = oracle machines `P^A, NP^A, PP^A`; currency = oracle queries + time; anchor = published folklore `P^A = NP^A, PP^A != P^A` separation (corrected attribution in `circuit_angle_relativization.md` §6.1) and Beigel 1994.
- **Partition or union:** UNION with a named compound, per [C]. Dependency order (Fig 3 :20-23): exact residual and M1/M2 unbundling -> new bond type -> finite ground test -> bridge judgements -> Lean-shape specification. A reading taken below the break (for example testing ACC^0 lower bounds as if they were an upper-bound decision-to-counting bond) is a reading of nothing.

---

## S1 - STUBBORN PROBLEM: state the residual in effect terms before any figure line

The residual is not "we lack an approximate counter". In effect terms:

- A polynomial-time SAT decider returns **1 bit** about a witness set `S_C = {x ∈ {0,1}^n | C(x) = 1}`: nonempty or empty. `MajSAT` needs 1 bit about `|S_C|` at the threshold `2^{n-1}` with **additive precision < 1** (distinguishing `2^{n-1} - 1` from `2^{n-1} + 1`).
- SAT self-reducibility (Goldreich Prop 2.15, PDF p.229) turns decision into *one witness*, not a cardinality. The exact model-counting DPLL of Handbook Algorithm 20.1 (PDF p.652) still sums `2^{n-t}` over **every satisfying branch**, even with a polynomial-time SAT decision oracle pruning unsatisfiable subtrees.
- Stockmeyer's deterministic approximate counting under `P = NP` gives multiplicative `1 + 1/q(n)` error (`downloads_reference_scan.md` §3 item C6); at `|S_C| ≈ 2^{n-1}` the absolute error `|S_C|/q(n)` is exponentially larger than 1, so the threshold bit is not decidable. Arora-Barak PDF p.371 notes the gap between `>= 1/2` and `<= 1/2 - exp(-n)` (no gap for random sampling), and Ex 17.5 (PDF p.386) states verbatim: "Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time."
- The oracle world with `P^A = NP^A` and `PP^A != P^A` relativizes the circuit phrasing (`circuit_angle_relativization.md` §6.2); hence the bond must inspect the **circuit representation**, not merely make decision queries to restrictions of the same black-box function.
- **Exact starting residual at HEAD `57cfc274`:** `p_vs_NP_conditional45 (hAbs) (hPP : PEqNP40 -> PPEqP43)` (`FrontierTierC45.lean` :183-185) is conditional; `hPP` and `MissingSharpCountToPNeNP40` are uninhabited; Lemma 17.7 `PP = P <=> #P = FP` is kernel-checked (`50d8329c`, `e6417d03`); `circuit_angle_relativization.md` CROSSES = 0 over 9 candidates, with required ingredient a **non-relativizing upper-bound decision-to-counting bond for arbitrary poly-size circuits at exact additive precision < 1**.

## S2 - ABSTRACT AWAY DETAILS: "what is the essential structure here?"

The essential structure is not the SAT decider and not the count. It is the **acceptance-fiber of `C` under the additive group `F_2^n`**: which parts of the `2^n`-point cube can be *certified in bulk* by decision queries alone, and which points remain unpaired.

Decision can certify a whole coset `q = a + H` of `2^d` points at three exact weights without enumerating a single point of `q`: 0 (no accepting point), `2^d` (all accepting), or `2^{d-1}` (every point paired with exactly one opposite-valued point by a fixed-point-free involution `π_h`). What decision cannot certify in bulk is an *unpaired imbalance* inside `q`; that imbalance must be passed down to a finer coset, recursively. Therefore the count is a **sum of bulk-certified coset weights plus an unpaired residual**, and the conversion's whole content is the price of that residual.

This is the bond-changing move (Fig 14 :154-155): operands `C` and the cube stay fixed; what changes is the typed relation between `C` and a coset-refinement tree `T_C`, replacing the flat "one satisfying witness" relation with four exact bulk-certificate relations. It is a *composed* bond type over the existing seven bonds (`⇒` production of `T_C` from `C`, `−` subtraction of paired orbits, `⋛` final threshold), not a new primitive eighth bond of the grammar (Fig 12 :90, :134-136).

## S3 - INVENT NEW OBJECTS AND DEFINITIONS (a new bond type, not a renamed class)

### Object 1: the **Lambda-bond** (`Λ(C, T)`, coset-pairing counting bond)

Let `C` be a single-output Boolean circuit on `n` inputs, `f_C : {0,1}^n -> {0,1}`, and identify inputs with `V = F_2^n`. A **coset** `q = a + H` has direction subspace `H <= V`, dimension `d = dim H`, size `2^d`, and acceptance count `a_q = |{x ∈ q | f_C(x) = 1}|`.

**Slots (operands held fixed):** (i) the circuit description `C`; (ii) a coset `q ⊆ V`; (iii) a direction `h ∈ V`; (iv) a binary coset-refinement tree `T` rooted at `V` whose every internal node `q` splits into `q_0 = {x ∈ q | <h, x> = 0}` and `q_1 = q \ q_0` for some linear functional `h` nonconstant on `q`.

**Four typed leaf bonds** (each decided by **one** SAT query on a poly-size circuit derived from `C`, `q`, `h`, written with `1_q` the poly-size circuit for membership in `q`):

| leaf bond | typed condition | derived SAT certificate | exact weight `w(q)` |
|---|---|---|---|
| `Z(C,q)` | `a_q = 0` | `¬SAT(C ∧ 1_q)` | `0` |
| `F(C,q)` | `a_q = 2^d` | `¬SAT(¬C ∧ 1_q)` | `2^d` |
| `H(C,q,h)` | `h ∈ H \ {0}`, `∀x∈q, f_C(x ⊕ h) = 1 - f_C(x)`; `π_h(x) = x ⊕ h` is a fixed-point-free involution pairing `q` into `2^{d-1}` mixed pairs | `¬SAT((C ↔ C∘π_h) ∧ 1_q)` (`C∘π_h` is `C` with input `x_i` replaced by `x_i ⊕ h_i`) | `2^{d-1}` |
| `A(C,{x})` | `d = 0`, singleton `q = {x}` | `SAT(C ∧ 1_{ {x} })` (direct evaluation) | `f_C(x) ∈ {0,1}` |

**Exact counting identity (the bond's reading):** `#SAT(C) = W(C,T) = Σ_{q leaf of T} w(q)`; hence `MajSAT(C) <=> W(C,T) > 2^{n-1}`. Every input in `V` is accounted for exactly once by the leaf partition, and each leaf contributes its exact integer weight; additive precision is **0** (hence `< 1`).

**Prices (two currencies, never summed; Fig 12 :125-130):**
- **Description price** `desc(T)`: bits to specify the tree (splitting functionals and leaf labels). Under Fig 12 :42 / Operators :77 with a 4-label leaf bond vocabulary, `log₂ 4 = 2` bits per leaf label plus `<= n` bits per functional; required `desc(T_C) <= poly(|C|)`.
- **Action price** `act(T)`: number of SAT-decision queries = `leaves(T)` (each leaf certificate is one `¬SAT`/`SAT` query on a poly-size circuit constructed in poly time from `C` and the local labels); required `leaves(T_C) <= poly(|C|)`.
- **Residual** `res(T)`: number of `A` (singleton) leaves; residual *mass* = `res(T)` inputs not absorbed by bulk `Z/F/H` certificates. The negation `¬` used in `Z`, `F`, `H` certificates is the unary operator whose cost is open (Fig 12 :134-140, Fig 14 :154-155); no cost for it is claimed.

### Object 2: the **U-bond** (uniform / truth-table-blind specialization, falsified)

`U(H, C)` fixes **one** subspace `H <= V` for the entire cube (no refinement tree) and allows only `Z/F/H` certificates on its `2^{n-d}` cosets; every unresolved coset contributes its full `2^d` points to the residual mass. Price `price_U(H,C) = 2^{n-d} + residual_mass`. This is the truth-table-blind (relativizing-friendly) specialization and is the object falsified in S5.

### Object 3: the **Lambda^syn-bond** (syntax-indexed production, the sharpened surviving shape)

`Lambda^syn` adds the typed **production field** `T_C = Π(C)`: a poly-time map from the *circuit description* `C` to a Lambda-tree with `desc(T_C), leaves(T_C) <= poly(|C|)`. Its falsifier is the oracle world (S5 T3): no truth-table-only or relativizing construction can supply `Π(C)` uniformly over arbitrary poly-size circuits. Its description/action prices are those of `Λ`; the **production cost** is a named open action field, not a third currency to sum with bits.

### Falsifiers (named, fixed before the test)

1. **T1 (identity falsifier):** any function `f` and Lambda-tree `T` with `W(C,T) != #SAT(C)`. Fires on a wrong weight rule or a certificate that over-claims.
2. **T2a (uniform price falsifier, `UniformCosetPrice48`):** existence of a circuit family on which `min_H price_U(H,C) = ω(poly(|C|))`. Falsified on the needle family with exact exponential price.
3. **T2b (linear-price falsifier, `LinearLambdaPrice48`):** conjectured `Λ*(f) <= n` for all `f`, where `Λ*(f) = min_T leaves(T)` over all Lambda-trees. Falsified at n = 5 and n = 6 by exact witnesses.
4. **T3 (non-relativization falsifier):** in the oracle world `P^A = NP^A, PP^A != P^A`, the relativized circuit implication fails; any candidate `Π` that treats the SAT algorithm as a black box is refused.

## S4 - GENERALIZE / RELAX ASSUMPTIONS (each relaxation named, with what it evades and what it must still defeat)

- **(R1) Syntax-indexed tree production instead of truth-table-blind uniform subspace.** *Evades:* `UniformCosetPrice48` (Theta(2^{n/2}) on the needle). The AND/OR/needle family has `Λ* = n` (linear) when the refinement tree may depend on `C`, because `C`'s syntax supplies the coordinate directions that isolate the single witness. *Must still defeat:* the exponential worst case for unstructured functions (`Λ* <= 2^{n-1}` always, but no poly upper bound is proved), and the oracle barrier T3; no receipt exists.
- **(R2) Exact zero-slack additive precision instead of CAPP ±1/s or multiplicative `1 + 1/q(n)`.** *Evades:* Stockmeyer relative error and Dhayal-Impagliazzo CAPP additive `1/s` (both miss the `2^{n-1} ± 1` majority bit). *Must still defeat:* the fact that deciding `Z/F/H` exactly requires exact `¬SAT` on derived circuits, which under `SAT in P` is polynomial time only for poly-size `C`; no approximation is smuggled in.
- **(R3) Deterministic linear involution `π_h(x) = x ⊕ h` instead of randomized VV/MVV isolation.** *Evades:* one-sided failure probability `1/(8n)` or `1/2` and the need to derandomize. *Must still defeat:* the restricted symmetry class (only linear fixed-point-free involutions are allowed in the ground test); a general non-linear pairing circuit `π` could shrink `Λ*` further but is not needed for the finite ground test and is priced separately.
- **(R4) Coset refinement (hierarchical) instead of one fixed subspace.** *Evades:* the AM-GM product invariant `#cosets × residual = 2^n` for the uniform U-bond (S5). *Must still defeat:* the search cost of finding the right refinement from `C`; the ground DP uses exhaustive coset enumeration (307 cosets at n = 4, 26,387 at n = 6), which is itself exponential, so `Π(C)` cannot be the brute-force DP.

## S5 - PROVE / TEST / COUNTEREXAMPLES: exact finite ground test

Script: `PvNP-Lean/scripts/newmath_48_ground.py`, exact output: `PvNP-Lean/scripts/newmath_48_ground_results.json` (Python big-int bitmask arithmetic; no floating-point in any identity or price check; 113.35 s total). Every function is encoded by its `2^n`-bit truth table (bit `x = f(x)`); every coset over every subspace of `F_2^n` is enumerated (11 / 51 / 307 / 2,451 / 26,387 cosets for n = 2..6), and `Λ*(f)` is computed by exact dynamic programming over all linear hyperplane splits and all four leaf bonds.

### T1: exact counting identity (SUPPORTED, 0 failures)

| n | functions tested | cosets in DP | T1 identity failures | `Λ*` distribution | max `Λ*` (# at max) |
|---|---|---|---|---|---|
| 2 | 16 (exhaustive) | 11 | 0 | `1:8, 2:8` | 2 (8) |
| 3 | 256 (exhaustive) | 51 | 0 | `1:72, 2:56, 3:128` | 3 (128) |
| 4 | 65,536 (exhaustive) | 307 | 0 | `1:2792, 2:13720, 3:16256, 4:32768` | 4 (32,768) |
| 5 | 14 named + 2,720 seeded random (seed 48) | 2,451 | 0 | random 1,024: min 2, max 6, mean 4.4228515625, 137 above n | 6 (witness below) |
| 6 | 14 named + 2,720 seeded random (seed 48) | 26,387 | 0 | random 1,024: min 3, max 8, mean 6.4150390625, 555 above n | 8 (max sampled) |

Total exact identity checks: **65,808 exhaustive functions + 2,720 random functions + 35 named family instances = 68,563 checks, 0 failures**. The identity `#SAT(C) = Σ w(q)` holds on every tested tree; it is a finite ground verification of the bond's *reading*, not a proof of the asymptotic theorem.

Named family exact values (`Λ*` / uniform `U_price`):

| family | n=2 | n=3 | n=4 | n=5 | n=6 |
|---|---|---|---|---|---|
| AND / OR / NEEDLE_0 | 2 / 2 | 3 / 4 | 4 / 8 | 5 / 12 | 6 / 16 |
| PARITY | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 |
| MAJORITY | 2 / 2 | 1 / 1 | 4 / 8 | 1 / 1 | 6 / 32 |
| ZERO / ONE | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 |

Sample optimal leaf traces (label, coset dimension, `a_q`): AND_4 = `[Z(3,0), Z(2,0), Z(1,0), H(1,1)]` summing to 1; PARITY_4 = `[H(4,8)]` summing to 8 (one HALF leaf over the whole cube); MAJ_4 = `[Z(2,0), Z(1,0), H(1,1), H(3,4)]` summing to 5. The HALF check uses exact pairwise anti-invariance `(f_q & shift(f_q,h)) = 0` with `a_q * 2 = 2^d`, with no orientation assumption on pairs.

### T2a: uniform U-bond FALSIFIED (`UniformCosetPrice48` named failing term)

For the needle `f(x) = 1` iff `x = 1^n`, every subspace of dimension `d >= 2` leaves its needle coset unresolved with residual mass `2^d`, while `d = 1` resolves it as a HALF pair and `d = 0` as a FULL singleton. Therefore, for every `d >= 2`, `#cosets(H) × residual_mass(H) = 2^{n-d} × 2^d = 2^n` **exactly**, verified exhaustively over all subspaces for n = 4 (67 subspaces, product set `{16}`), n = 5 (374, `{32}`), n = 6 (2,825, `{64}`). By AM-GM, `min_H price_U(H, needle) >= 2·2^{n/2}`, achieved at `d = ceil(n/2)`. Exact exhaustive/computed minima for n = 2..10: `2, 4, 8, 12, 16, 24, 32, 48, 64` (n = 2..6 exhaustive over all subspaces; n = 7..10 by the dimension formula verified at n <= 6). **Failing term:** `UniformCosetPrice48`: truth-table-blind single-subspace price is `Theta(2^{n/2})` on the needle, so no polynomial-price U-bond exists for that family. This is the priced form of the known fact that decision queries to restrictions alone cannot count.

### T2b: linear Lambda-price conjecture FALSIFIED (`LinearLambdaPrice48` named failing term)

Conjecture tested: `∀ f : {0,1}^n -> {0,1}, Λ*(f) <= n`. It holds exhaustively at n = 2,3,4 (max `Λ*` = 2,3,4 respectively; at n = 4 exactly 32,768 = 2^{15} of 65,536 functions attain 4), but **fails on exact ground witnesses**:
- **n = 5, truth table `88E7E802`** (count 13): `Λ* = 6 > 5`, optimal leaves `[Z(3,0), H(3,4), H(3,4), H(2,2), H(1,1), F(1,2)]`, weight sum `0+4+4+2+1+2 = 13`; 137/1,024 random n = 5 functions exceed n.
- **n = 6, truth table `C7AC768AC92E8973`** (count 33): `Λ* = 7 > 6`, optimal leaves `[H(4,8), H(4,8), H(1,1), F(1,2), H(2,2), H(3,4), H(4,8)]`, weight sum `8+8+1+2+2+4+8 = 33`; 555/1,024 random n = 6 functions exceed n, max sampled 8.

**Failing term:** `LinearLambdaPrice48(n) := ∀f, Λ*(f) <= n`. Supported upper bound (constructive, exact): `Λ*(f) <= 2^{n-1}` for all `f` (pair every `x` with `x ⊕ e_0`; each pair is Z, F, or H). No polynomial upper bound is claimed or proved.

### T3: non-relativization boundary (published statement, not a ground computation)

In the oracle world `P^A = NP^A, PP^A != P^A` (folklore AC^0-based construction, **not** BGS 1975's PSPACE collapse oracle, per `circuit_angle_relativization.md` §6.1), `CircuitSAT^A ∈ P^A` holds while `CircuitThreshold^A ∉ P^A`. Any Lambda-bond whose tree `T_C` is produced without inspecting `C`'s representation is refused. **Failing term:** `RelativizingProduction48`.

### Five-failure audit inside S5 (named failing terms, no re-dial)

1. `UniformCosetPrice48` (falsified, exponential `Theta(2^{n/2})`).
2. `LinearLambdaPrice48` (falsified at n = 5,6).
3. `RelativizingProduction48` (refused by published oracle separation).
4. `StockmeyerMultiplicative48` (imported from `circuit_angle_relativization.md` C6: `f/q(n)` absolute error cannot resolve `2^{n-1} ± 1`).
5. `SampledWindowDegreeBond` (inherited refusal from `loop_frontierb3b_mint_150.md`, Mint140/Mint149: low-degree sampled-window interpolation at `(68, 1/8)` refuted by full-cube dual certificate; not reused here).

## S6 - NOTATION AND LANGUAGE: write the sought shape as an ordinary term

```
ΛBond(C, T)      := T is a coset-refinement tree of F_2^n with leaves in
                    {Z, F, H, A} satisfying #SAT(C) = Σ_{q leaf of T} w(q)
ΛTreePrice(T)    := (desc(T), act(T), res(T))
                    desc = bits for functionals + 2 bits per leaf label
                    act  = leaves(T)  [SAT-decision actions]
                    res  = #A leaves  [unpaired singleton inputs]
Λ*(f)            := min { act(T) | ΛBond(C_f, T) }
ΛProduction      := poly-time map C ↦ T_C from the syntax of C (not its truth table)
ΛConversion      := [ SAT ∈ P (encCircuit 1) ] ∧
                    [ ∀ poly-size C, ∃ T_C, ΛBond(C, T_C) ∧
                      desc(T_C) ≤ poly(|C|) ∧ act(T_C) ≤ poly(|C|) ∧
                      Π(C) = T_C in poly time ]
                    ⇒ #CircuitSAT ∈ FP ⇒ MajSAT ∈ P
```

Typed variables: `C : Circuit signature n 1`; `H <= F_2^n` subspace; `q = a + H` coset; `h ∈ H \ {0}`; `π_h(x) = x ⊕ h`; `a_q ∈ Nat`; `w(q) ∈ Nat`; `T : ΛTree n`; `W(C,T) ∈ Nat`. Units: **bits price the description, actions price finding out whether a leaf bond holds; they do not add** (Fig 12 :125-130). Additive precision is exact integer equality, hence `< 1` at every threshold. A community reader can state the open lemma in one line: *every polynomial-size Boolean circuit admits a polynomial-size coset-pairing certificate producible from its description by a polynomial-time SAT decider.*

## S7 - CONNECT TO OTHER AREAS (bridges from the downloaded shelf, read/quoted/judged)

All page quotes are verified in `downloads_reference_scan.md` §3; shape rule applied: **the field is free, the shape is not** (`watson/LOCAL_PRACTICE.md`, Fig 8 :48).

**B1. Yates/FFT all-points multilinear evaluation (Arora-Barak, `accnexp.pdf` Appendix B, Lemma B.4, PDF p.2 / book p.460; Exercise B.1, PDF p.7).** Quote (read): "Lemma B.4 There is an algorithm that given an integer multilinear polynomial `P(x1, ..., x_n') = sum_{y in {0,1}^{n'}} P-hat(y) prod x_i^{y_i}` in the form of the array `P-hat : {0,1}^{n'} -> Z`, outputs the evaluations of `P` on all inputs in `{0,1}^{n'}` in time `2^{n'} poly(n', log s)`" and "Lemma B.4 is proven via a simple but clever dynamic programming algorithm, somewhat reminiscent of the Fast Fourier Transform". Prediction here: an exact counting-shaped evaluation engine already exists once a `2^n` coefficient array is in hand; the Lambda-bond attacks the *other* half, replacing the `2^n`-entry array with a poly-leaf tree of decision-certified coset weights. Verdict: **CORROBORATES the exact evaluation half and prices the missing coefficient/leaf half; silent on poly-size `T_C` for arbitrary `C`** (Thm B.3 supplies such arrays only for ACC^0, not for general CNF under `SAT in P`).

**B2. Dhayal-Impagliazzo GAP-SAT/CAPP (ECCC TR19-167 rev 2, `Revision2OfTR19-167.pdf`, PDF p.8, Thm 1.18).** Quote (read): "GAP-SAT is the promise problem, where the positive inputs are tautology circuits, and negative inputs are s-size circuits that have at most `2^{n(1 - 1/s)}` satisfying assignments. Note that, a tautology or a CAPP algorithm also imply a GAP-SAT algorithm. CAPP is the problem of computing the acceptance probability of s-size circuits within an additive error of +/- 1/s." and "Theorem 1.18. An NTIME(2^n/sp(n)) GAP-SAT algorithm for n-input polynomial-size (NP intersect Co-NP)-oracle circuits, for any super-polynomial function sp(n), implies NEXP not subset (NP intersect Co-NP)/poly." Prediction here: approximate acceptance probability at `±1/s` is a coarser currency than the exact additive `< 1` bit needed at `2^{n-1} ± 1`; our `Z/F/H/A` leaf weights have zero slack. Verdict: **CORROBORATES the precision boundary; CONFLICTS with treating CAPP/GAP-SAT speedups as M1** (direction is fast SAT -> lower bound, not decision -> exact counting).

**B3. VV/MVV isolation and XOR-streamlining (Arora-Barak Thm 17.18 / Lemma 17.19, PDF pp.380-381; Goldreich Thm 6.29, PDF pp.243-245; Du-Ko Lemma 6.48 / Thm 9.24, PDF pp.256, 360; Jukna Lemma 15.4 / Thm 15.5, PDF pp.456-457; Handbook §20.3, PDF p.663).** Quotes (read): "Theorem 17.18 (Valiant-Vazirani Theorem [VV86]) There exists a probabilistic polynomial-time algorithm f such that for every n-variable Boolean formula phi: phi in SAT => Pr[f(phi) in USAT] >= 1/(8n); phi not in SAT => Pr[f(phi) in SAT] = 0"; "Lemma 17.19 (Valiant-Vazirani Lemma) ... Then Pr_{h in R H_{n,k}}[there is a unique x in S satisfying h(x) = 0^k] >= 1/8"; "Lemma 6.48 (Isolation Lemma) ... Then, with probability at least 1/2, there is a unique minimum-weight set T in F"; "A surprising feature of this approach is that it does not depend at all on how the solutions are distributed throughout the search space. It relies on the very special properties of random parity constraints, which in effect provide a good hash function, randomly dividing the solutions into two near-equal sets." Prediction here: random parity hashing splits a witness set into near-equal halves (same *shape* as `HALF`), but isolates one witness with one-sided probability; the Lambda-bond replaces random isolation with deterministic, exact `π_h`-pairing certified by `¬SAT`. Verdict: **CORROBORATES the pairing/hashing shape (field free, shape not); CONFLICTS with using probabilistic isolation alone as a deterministic exact count** (no derandomization is supplied by the shelf).

**B4. Williams algorithmic method (Arora-Barak `accnexp.pdf` Thm B.1/B.2/B.3 and Remark B.6, PDF pp.1-5; Dhayal-Impagliazzo Thm 1.7, PDF p.5).** Quotes (read): "Theorem B.1 (Williams, 2010) NEXP not subseteq ACC0"; "Williams's proof gives a fairly general way to translate a different meta-algorithm for C (a slightly non-trivial circuit satisfiability algorithm) into a lower bound showing that NEXP not subset C"; "The proof above does not really require a full-fledged satisfiability algorithm for ACC0. It's enough to come up with an approximate satisfiability algorithm that distinguishes between circuits that are unsatisfiable and those that have, say, at least 1/10 fraction of satisfying assignments." Prediction here: non-black-box inspection of the circuit representation is the only known route past relativization, matching `Λ^syn`'s production field. Verdict: **CORROBORATES non-black-box stance; CONFLICTS with direction** (faster restricted SAT -> lower bound, not general decision -> exact counting).

**B5. Living-system analogue: exact clearing-house netting (non-CS, farther field per Fig 8 :48).** Actors = ledger entries, offsetting debit/credit pairs, residual unbalanced accounts; currency = exact integer units of balance (additive precision 1); anchor = the settled balance. Prediction: matching pairs cancel in bulk (`HALF`), zero-sum accounts drop out (`Z`), all-credit accounts have known weight (`F`), and only the unmatched residual is tallied singleton by singleton (`A`). Verdict: **CORROBORATES the bond shape** (same actors/currency/anchor relation). Strain test: commercial clearing permits write-offs and rounding; our bond permits none (`Z/F/H/A` weights are exact integers), so only exact netting transfers, not approximate settlement.

**Unbundle/import ledger [C]:** M2 is imported (Arora-Barak Lemma 17.7 / kernel `50d8329c`), not re-derived. M1 is not imported; no shelf item supplies it (`downloads_reference_scan.md` §4: "No ingredient in the shelf closes M1"). Fig 6 :21-22 and Fig 8 :32: composition inside `closure(Γ48)` cannot add the missing production atom; absence here is booked, never promoted to impossibility outside the declared closure.

## S8 - RIGOROUS AND TEACHABLE: exact Lean-shape specification and all-figures compliance

### Exact Lean-shape specification (what would have to be proved; NO proof claimed, NO `sorry`)

Target module shape (in-repo vocabulary; no `.lean` file edited in this room):

```
def Coset (n : Nat) := {H : AddSubgroup (Fin n → ZMod 2) // True} × (Fin n → ZMod 2)
-- q = a + H as a Finset of points; dim q = Nat.log2 q.card

inductive LambdaLeaf (n : Nat) (C : Circuit signature n 1) (q : Finset (Fin n → Bool)) where
  | Z : (¬ CircuitSATrestr C q)              -> LambdaLeaf C q
  | F : (¬ CircuitSATrestr (not C) q)        -> LambdaLeaf C q
  | H : (h : Fin n → ZMod 2) -> h ∈ H q -> h ≠ 0 ->
        (∀ x ∈ q, C.eval I x 0 ≠ C.eval I (x ⊕ h) 0) -> LambdaLeaf C q
  | A : (x : Fin n → Bool) -> q = {x} -> LambdaLeaf C q

def leafWeight {n} (C) {q} : LambdaLeaf C q -> Nat
  | Z _ => 0
  | F _ => q.card
  | H _ _ _ _ => q.card / 2
  | A _ _ => if C.eval I x 0 then 1 else 0

inductive LambdaTree (n : Nat) (C : Circuit signature n 1) where
  | leaf : LambdaLeaf C q -> LambdaTree C
  | split : (h : Fin n → Bool) -> LambdaTree C -> LambdaTree C -> LambdaTree C
    -- children partition q by ⟨h,x⟩ = 0 / 1; root is univ

def treeWeight {n} (C) : LambdaTree C -> Nat   -- sum of leafWeight over leaves

theorem LambdaBond_sound {n} (C : Circuit signature n 1) (T : LambdaTree C) :
    C.satCount interpretation = treeWeight C T          -- exact identity, elementary
```

Names such as `CircuitSATrestr`, `LambdaLeaf`, `LambdaTree`, and `leafWeight` are specification placeholders of this room, not existing cslib declarations. The sound theorem is a finite partition identity over `2^n` points and is the exact shape verified by T1 on the ground; it needs no hypothesis and would be discharged by a kernel receipt in a future room. The **open production field**, uninhabited here, is:

```
def LambdaProduction (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∀ (C : Σ n, Circuit signature n 1), ∃ T : LambdaTree C.2,
    ∃ p : Nat -> Nat, leaves T ≤ p C.1 ∧ descBits T ≤ p C.1 ∧
    (∀ leaf, leaf certificate discharged by hD)     -- poly-time Π(C), syntax-indexed

theorem LambdaBond_conversion
    (hD : CircuitSAT ∈ P (encCircuit 1))
    (hProd : LambdaProduction hD) :
    (fun c => c.2.satCount interpretation) ∈ FP (encCircuit 1) ∧
    MajCircuitSAT ∈ P (encCircuit 1)
```

Composition with `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` and `FrontierTierC45.missing_iff_PEqNP_imp_PPEqP45` is the M2 half. The statement `LambdaProduction` is a **shape**, not an inhabitant: it is not derivable inside `closure(Γ48)` (oracle T3), and no receipt, `sorry`, `admit`, or `axiom` is produced by this room.

### All-figures compliance (13 + Operators + Symbols + Fig 14, all upheld simultaneously)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | M1 and M2 kept in separate slots ([C]); T1/T2/T3 exact ground numbers, not an aggregate "progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Exact integer enumeration + kernel receipts are the anchors; shelf bridges (B1-B4) share the circuit-algorithm evidence pool and count once as corroboration, never as a proof of M1 |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak / reading. It is a reading of nothing." | Residual stated before any figure line; identity T1 checked before price T2; restricted-class lower bounds are readings below the break and are not used to judge M1 |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning." | Domain census changes actors/currency/anchor with relations fixed; round trip from `#SAT(C)` to `W(C,T)` and back is measured exactly (0 failures on 65,808 exhaustive functions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :42 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." ; :70 "A term is settled when the ground pays for it." | `ΛConversion` and `LambdaProduction` written as ordinary terms (S6, S8); T1 settled, T2a/T2b refused by named failing terms; M1 remains unexplained and is not claimed settled |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Lambda-bond is composed from in-closure atoms (cosets, linear involutions, SAT certificates), not an eighth primitive bond; the missing production atom is an IMPORT request, not a rearrangement |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 48 differs from `downloads_reference_scan.md` (census) and `circuit_angle_relativization.md` (relativization audit): it manufactures a priced new bond and falsifies its specializations on exact ground |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :48 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus." | `closure(Γ48)` declared before census; no M1 theorem in closure is a booked absence, not an impossibility proof; B5 clearing-house analogue admitted by shape at low overlap with circuit algebra |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | M1/M2 unbundled ([C]), identity vs production unbundled; shelf bridges are filters, exact ground and kernel receipts are witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `closure(Γ48)`, `Λ*` notation, and the fixed [A] sliderule are conventions; T2a/T2b failures and T1 identity are verdicts backed by exact ground |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = declared closure + pinned shelf + exact ground DP (all cosets enumerated, 307 at n=4, 26,387 at n=6); finite ground verifies wiring of the bond identity and refutes price laws, never proves asymptotic capability |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :99-100 "A bond costs what it could have been, and nothing more." ; :125-127 "A composition costs in two currencies, and they do not add." / "Bits price the description. Actions price finding out whether it holds." | `Λ(C,T)` is the typed relation between circuit `C` and refinement tree `T` (not recoverable from `C` alone); 2-bit leaf-label vocabulary priced logarithmically; `desc(T)` and `act(T)` held apart, never summed |
| Fig 13 | :59 "no configurations to count" ; :68 "finiteness in a finite region is what makes the counting terminate" ; :113 "So the array is unbounded and the reach is not." | Network/counting is load-bearing: finite `2^n` region makes `Σ w(q)` terminate; six member terms and seven bonds are unbounded in arrangement, while reach to M1 inside `closure(Γ48)` is 0 |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :155 "A reading-transform is that class's central case: it changes the bond, not the operands." ; :157 "projections are never verdicts: filters for the budget, witnesses for the verdict." | Decision reading (`SAT`) is blind to cardinality; Lambda reading changes the bond from witness-finding to coset-pairing with operands fixed; unpaired residual re-enters as `A` leaves, measured exactly, never eliminated by fiat |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing operators: `⇒` (`LambdaProduction`: `C` produces `T_C`, which did not exist before), `⋛` (majority threshold), `¬` (`Z/F/H` certificates refuse an orbit), and the logarithmic price law |
| Symbols table | :14 "closure(Γ)" ; :37 "the residual" ; :61 "the joint" | `closure(Γ48)` is the declared formal condition; `R` = M1 with exact failing terms T2a/T2b/T3, never averaged; `bond` = the Lambda joint between `C` and `T_C` |

**Triangulation (low-overlap lines):** Fig 12 :46/:99-100/:125-127 (bond type and two currencies) + Fig 14 :3/:155 (reading-transform changing the bond) + Fig 9 :60 (filters vs witnesses) converge on "the new object is a priced bond type, verified by exact ground, with an uninhabited production field". **Strain test:** none. **Named gap:** no figure line governs the asymptotic cost of producing `T_C` from `C`'s syntax; this is the open `LambdaProduction` field and a gap for the Ground Maintainer, never filled by the world (Fig 10 :45-46, Fig 13 :134-135). **Exit condition:** a kernel receipt for `LambdaBond_sound` plus either an inhabited `LambdaProduction` (which would move M1) or a proof of its impossibility outside `closure(Γ48)` (not available here) ends the search; repeating this ground test on the same closure is a rename and is refused (five named failures #5).

## 9. BETWEEN-LOOP AGGREGATE (canonical order)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the single residual `PEqNP_imp_PPEqP45` and the required non-relativizing exact decision-to-counting bond; ended with one named new bond type (`Lambda-bond`), its falsified uniform and linear-price specializations, and exact finite ground numbers (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** T1 identity verified with 0 failures on 65,808 exhaustive functions + 2,720 random + 28 family instances; T2a falsified `UniformCosetPrice48` with exact `2^n` product invariant and `Theta(2^{n/2})` price; T2b falsified `LinearLambdaPrice48` with two explicit truth-table witnesses; T3 booked the relativization refusal; 5 bridges read, quoted, and judged; exact Lean-shape specification written.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `LambdaProduction`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40` remain uninhabited; closure requires a non-relativizing poly-time syntax-indexed tree production proof (or an impossibility proof outside this closure). No kernel receipt for `LambdaBond_sound` yet.
4. **AGGREGATE SURFACED:** unbundle M1 vs M2; unbundle identity vs production; separate `desc(T)` from `act(T)`; separate uniform U-bond from hierarchical Lambda-bond; separate exact additive precision from CAPP ±1/s and multiplicative approximation; separate deterministic linear pairing from randomized VV/MVV isolation.
5. **STATUS PER QUESTION:** (T1) exact bond identity SUPPORTED on finite ground (MUST hold as a partition identity); (T2a) uniform polynomial price EXCLUDED on the needle; (T2b) linear `Λ* <= n` EXCLUDED on n=5,6 witnesses; (T3) relativizing production EXCLUDED by published oracle; (M2) MUST and imported; (M1) POSSIBLY, NOT SUPPLIED, shape written.
6. **WHICH ARE ROOMS:** no second room on `closure(Γ48)` as declared (five named failures #1 and #5); the next room is a future kernel room on `LambdaBond_sound` plus an OUTWARD import request for syntax-indexed tree production.
7. **TRAVERSAL:** ZOOM (new bond stratum: truth table -> coset-refinement tree), not a dial turn on sampled-window degree or tolerance; [A] tolerance never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to M1 = 0; the Lambda-bond's production field is exactly the named missing atom, now typed and priced instead of described only negatively.
9. **SHAPE AS ANSWER:** `ΛConversion` written as an ordinary term in S6/S8 with slots, bonds, falsifiers, and two prices; the M1 bond is typed as `CircuitSAT ∈ P ⇒ (∀C ∃ poly-price T_C producible from C) ⇒ #CircuitSAT ∈ FP ⇒ MajSAT ∈ P`.
10. **TRANSFER AUDIT:** carried unchanged: M2, `PEqNP40`/`PPEqP43`, `p_vs_NP_conditional45`, oracle attribution correction, CROSSES = 0; did NOT transfer: ACC^0/THR o THR approximations, Williams lower-bound direction, randomized VV isolation into deterministic exact counting, Lemma B.4's ACC^0 coefficient arrays into general CNF; attached at the new stratum: exact coset-pairing leaf bonds and their two-currency price.
11. **DEPTH:** deep and narrow: one bond type, exhaustive finite ground at n <= 4, exact coset DP at n = 5,6; broad shelf search was already paid by `downloads_reference_scan.md` and was imported, not repeated.
12. **DISTANCE (Doppler):** N_before = 1 named missing ingredient type; N_after = 1 named new bond + 3 named failing terms (`UniformCosetPrice48`, `LinearLambdaPrice48`, `RelativizingProduction48`) + 1 settled finite identity + 1 open production field. Closed minus spawned = +3 named refusals, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = truth-table -> coset-fiber stratum; error_named = yes (exact truth tables `88E7E802`, `C7AC768AC92E8973`, product invariant `2^n`). ETA not computable (no closure rate from a records-only room); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** T1 leaf = ground-supported (finite); T2a/T2b/T3 leaves = named refusals; M2 leaf = kernel receipt; `LambdaProduction` leaf = honestly external/open; no leaf claimed kernel-discharged.
14. **MANUFACTURE:** manufactured one genuinely new bond type with falsifiers and prices; surviving ground verdicts (identity yes, price specializations no) are the ground's ruling, not manufacture.
15. **COST PROFILE AT DEPTH:** 113.35 s Python ground test dominated by exact coset DP at n = 6 (26,387 cosets, 94.0 s); derivation and bridge verification cheap; certification not attempted (records-only).
16. **WORK SPLIT:** generation/test-heavy (~80% design + exact ground, ~20% shelf quote verification), consistent with the deep end of the crossover (`methods_canon.md` §Build discipline).
17. **REPEAT / STATUS:** one loop on `closure(Γ48)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Γ48)` declared in §0 before the census; `closure(Γ45)`, M1/M2, and the 9 candidate verdicts imported, not re-issued; no second loop on a spent closure.
2. **Anchor read too narrowly:** kernel receipts for in-repo statements, exact cslib declarations for library statements, exact PDF page quotes for shelf theorems, exact integer bitmask computation for ground identities; no citation promoted to a kernel receipt and no kernel term demanded for an informal barrier argument; BGS attribution correction carried verbatim.
3. **Inert vocabulary:** every named term decides a step (`ΛBond`, `U-bond`, `Lambda^syn`, `Z/F/H/A`, `UniformCosetPrice48`, `LinearLambdaPrice48`, `RelativizingProduction48`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** 0 compiles, 0 tolerance widened, 0 refusal booked ([A]); `desc(T)` in bits, `act(T)` in SAT decisions, `res(T)` in unpaired inputs, and additive precision `< 1` all measured in their own units and never summed (Fig 12 :125-130).
5. **Repetition as traction:** one bond type, one exact ground test, one closure; the refuted sampled-window degree bond is named and refused, not re-dialed; M2 imported, not re-derived; one pass over the shelf shortlist, not a second search.

## 11. Verdict and explicit no-receipt / no-claim statement

**NEW BOND DELIVERED; ITS UNIFORM AND LINEAR-PRICE SPECIALIZATIONS FALSIFIED ON EXACT FINITE GROUND.** The new object is the **Lambda-bond** `Λ(C,T)`: a typed coset-pairing counting bond between a circuit `C` and a coset-refinement tree `T` of `F_2^n`, whose four exact leaf certificates (`Z`, `F`, `H` via a linear fixed-point-free involution `π_h`, `A` singleton) are each decided by one SAT query on a poly-size derived circuit and whose weights sum to `#SAT(C)` exactly. T1: 0 identity failures across 65,808 exhaustive Boolean functions (n <= 4), 2,720 seeded random functions and 35 named family instances at n = 5,6. T2a: the truth-table-blind U-bond is falsified by the needle family's exact product invariant `#cosets × residual = 2^n`, giving `Theta(2^{n/2})` price. T2b: the conjectured linear bound `Λ*(f) <= n` is falsified by explicit n = 5 (`88E7E802`, `Λ* = 6`) and n = 6 (`C7AC768AC92E8973`, `Λ* = 7`) witnesses. The surviving shape is `Lambda^syn`: a syntax-indexed poly-time production `C ↦ T_C` with polynomial description and action prices, which is exactly the required non-relativizing upper-bound decision-to-counting bond, stated as an ordinary term and **not inhabited**.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Γ48)`. `LambdaBond_sound` and `LambdaBond_conversion` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All shelf theorems are published-statement / citation anchors at the page numbers quoted.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `P = NP => PP = P`, `#P ⊆ FP`, or `MajSAT ∈ P`, and does not assert that `LambdaProduction` exists or is attainable. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 -> PPEqP43` remains uninhabited. By [D], the absence of a crossing ingredient and the finite ground failures are formal conditions on `closure(Γ48)` and on n <= 6, not mathematical impossibility statements.
