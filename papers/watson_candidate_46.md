# ROOM 46: eight-step candidate invention + exact ground test, Tier C (`PEqNP_imp_PPEqP45`)

MODE: grounded. RECORDS-ONLY ROOM. No `.lean` file edited, no Lean build launched, no sibling paper touched, no kernel receipt produced. LOCAL COMMIT ONLY (no push; main session pushes sequentially).

```
DECIDES:     if at least one of three manufactured decision-to-majority candidate
             objects survives the exact finite ground (correct majority bit AND
             cost <= fixed q(d) on every instance of the declared circuit family)
             -> promote that object as SURVIVES-FINITE and name the exact residual
             that a general proof would still owe; if all three are killed by an
             exact failing term -> book the named absence/refusal
             ABSENCE-46: NO-FINITE-GROUND-SURVIVOR-IN-THREE-NAMED-CANDIDATES and
             extract the exact constraint list a surviving proof must satisfy.
             A = B here: both outcomes produce this ledger; survival is the
             ground's ruling, never manufacture (Fig 2 :45, Fig 9 :60).
HOURS:       one records-only ground pass: 1 self-contained pure-Python script,
             0 compile attempts, 0 Lean wrapper calls, exact truth tables over
             2^n inputs for n <= 16, exhaustive linear-hash enumeration for
             n*k <= 18 plus two pigeonhole cases at n*k = 20. No sliderule
             widened; no tolerance re-widened after the first run ([A]).
PRIOR CASE:  tierc_45 (57cfc274, `p_vs_NP_conditional45 (hAbs) (hPP)`, Lemma 17.7
             PP = P <=> #P = FP), `papers/circuit_angle_relativization.md`
             (CROSSES = 0 across 9 named receipts; exact circuit phrasing),
             `papers/downloads_reference_scan.md` (135 PDFs; M1 open, M2 settled;
             Yates/FFT Lemma B.4 + VV/MVV isolation + GAP-SAT/CAPP shortlist;
             arXiv:2603.22211 audit refuted), `papers/banked_new_math_derivation.md`
             and `papers/watson_new_math_T.md` (manufacture/certification split).
ANALOGUE:    a key that opens a lock is not a scale that weighs the contents of
             the lock (carried from `circuit_angle_relativization.md`: actors =
             decider / counter / verifier; currency = actions for the decider,
             description bits for the circuit, additive precision for the count;
             anchor = exact finite enumeration). Monty-Hall fractional keyword
             or seed coverage is search only, never a verdict ([B]).
LIMIT:       closure(Gamma) is declared as a formal condition per room ([D]):
             in-repo TierC up to FrontierTierC45 (kernel-checked at 57cfc274) +
             TierB CLOSED at 3a4d9136 + cslib-frontier pinned at
             4e3058677529fddd9cbef66184387b976c00e4b0 + the exact finite circuit
             ground of Appendix A for n <= 16. The universe outside this closure
             is UNCLOSED (compound of infinity); no finite failure is a proof of
             mathematical impossibility. `PEqNP_imp_PPEqP45` and
             `hAbs : ValiantReceiptAbsence36` remain formal conditions, NEVER
             inhabited. No P=NP / P!=NP claim.
```

## 0. Before-room booking ([A], [B], [C], [D]) and anchor currency

- **[D] Closure declared before any candidate is scored; unclosed-universe / compound-of-infinity caveat.** `closure(Gamma46)` is the conjunction of `TierC45.ClosureGamma45`, the `mint_153` TierB transfer, the pinned cslib revision, and the finite ground family of Appendix A (`n <= 16`, exhaustive linear hashes for `n*k <= 18` plus two `k=n-1` pigeonhole checks). Declared as a **formal condition per room**, never as an assertion about the unclosed universe outside it. The asymptotic class implication `PEqNP40 → PPEqP43` lives in an open-ended, compound-of-infinity universe of circuits and encodings; a finite failure is a named ground receipt on this closure, not an unprovability theorem, and no absence is promoted to a kernel receipt.
- **[A] Sliderule / how tolerance is fixed in advance, and refusal booked, never re-widened.** Fixed BEFORE the first run:
  1. **Description bits** `d(C) = ceil(log2(n+1)) + sum_{k=0}^{s-1}(3 + 2*ceil(log2(n+k+1)))` (input-count field, 3-bit opcode, two operand indices into `n+s` wires).
  2. **Fixed action budget** `q(d) = 8*d + 32` (linear in description bits, hence polynomial; one fixed tolerance for all three candidates and all four families, never re-widened after seeing any number).
  3. **Verdict rule:** a candidate is `SURVIVES-FINITE` only if it outputs the exact ground majority bit on every instance of all four declared families at every `n in {4,6,8,10,12,14,16}` AND its stated action count (SAT-decider calls, coefficient slots, hash buckets) is `<= q(d)` on every one of those instances. Any violation is `REFUTED-with-exact-failing-term`, recorded with the exact instance, exact count, exact cost, exact `q(d)`.
  4. **Refusals booked in advance, never re-widened:** (i) multiplicative approximation is NOT accepted as additive precision `< 1`; (ii) success on a restricted circuit class (e.g. constant / low-degree circuits) is NOT accepted as success on arbitrary polynomial-size circuits; (iii) a finite ground pass is NOT accepted as an asymptotic proof or a kernel receipt; (iv) fractional coverage of hash maps or seed samples is NOT accepted as a witness; (v) a pre-existing kernel receipt is NOT re-derived as new traction.
- **[B] Monty-Hall fractional coverage.** Keyword/seed/hash-map counts across the shelf and across hash families were used as **search only** to locate discriminating instances. Fractional coverage (e.g. `1344/4096` injective maps on `half`, `0/1048576` on `plus`) is a search diagnostic, not a proof obligation; only exact failing terms and exact ground bits discharge the room.
- **[C] Two independent moves: unbundle-vs-import.** The compound residue is actually two named errors with different currencies, and they are separated before any candidate is minted:
  1. **M1 (open, non-relativizing):** `SAT ∈ P ⇒ MajSAT ∈ P` (`PEqNP40 → PPEqP43`, decision to majority). This room manufactures candidates for M1 only.
  2. **M2 (settled, relativizing):** `PP = P ⇒ #P = FP` (majority to exact count via binary search, Arora-Barak Lemma 17.7, kernel `pp_eq_p_imp_sharpP_eq_FP42` + `sharpPEqFP43_imp_pPEqP43`). Imported verbatim; NOT re-derived, NOT counted as traction on M1.
  A second unbundling inside M1 separates three distinct named errors, one per manufactured candidate: **decision-tree branch explosion** (C1), **exponential coefficient-array description** (C2), and **hash collision / pigeonhole multiplicity** (C3). UNBUNDLE does not supply M1; IMPORT-OR-ABSENCE imports M2 and books the absence of a crossing atom for M1 in `closure(Gamma46)`.
- **Anchor currency (five named failures, rule 2).** Formal class statements are anchored to kernel receipts at `57cfc274` (EXIT=0, trio axioms, 0 `sorryAx`); finite algorithmic claims are anchored to exact brute-force truth-table enumeration in pure Python (Appendix A); barrier statements are anchored to published theorem statements (`circuit_angle_relativization.md` §6, Arora-Barak Ex 17.5 PDF p.386). No citation is promoted to a kernel receipt and no finite computation is promoted to an asymptotic proof.

## 1. PERCEIVE (step 1): exact shape of the residual R

**R by arity / symmetry / scale (Fig 9 :22, :27-28).** Arity 3: (a) a polynomial-time decision algorithm for `CircuitSAT` under `P = NP`, (b) a polynomial-time decision algorithm for `MajCircuitSAT` (`2^n < 2 * satCount(c)`) or `CircuitThreshold` (`k <= satCount(c)`), (c) a typed bond converting (a) into (b). Symmetry: (a) and (b) are NOT interchangeable; one is a filter over satisfiability, the other a verdict over a count threshold (Fig 9 :60). Scale: uniform polynomial-time computation over arbitrary polynomial-size boolean circuits, not a fixed-depth class and not an exponential-time counting class.

**One line per domain (actors / currency / anchor):**

| domain | actors | currency | anchor |
|---|---|---|---|
| decision class | `P enc`, `NP enc`, `PP enc` | polynomial evaluation actions | `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45` |
| exact boolean-circuit ground | `Circuit (n, gates)`, `satCount`, `desc_bits`, `q(d)` | description bits separate from decision-oracle actions | exact truth table over `{0,1}^n`, `2^n < 2 * count` |
| arithmetic / polynomial representation | ANF coefficient array `a : {0,1}^n -> Z`, Yates zeta-transform | nonzero coefficient slots, array entries | exact Mobius/Yates reconstruction of the truth table |
| randomized isolation | pairwise-independent linear hashes `A : GF(2)^n -> GF(2)^k`, buckets | hash dimension `k`, bucket count `2^k`, collision multiplicity | exhaustive distribution over all `2^(n*k)` linear maps |
| oracle / barrier | `P^A`, `NP^A`, `PP^A`, black-box SAT queries | oracle queries + actions | published oracle statements + finite all-NO adversary receipt |

**Partition or union (Fig 9 :54-58).** UNION with named compounds: `M1 = (decision class ∩ exact circuit ground)`, and each candidate occupies a separate intersection of the exact circuit ground with one of the three representation domains. The decision-tree, ANF, and isolation readings are kept in separate slots; their failures are never averaged.

**Dependency order (Fig 3 :20-21).** Exact circuit phrasing and precision condition -> fixed description/budget convention -> candidate manufacture -> exact finite ground -> settlement -> constraint extraction. Any claim about the asymptotic implication read below the finite-ground break is a reading of nothing.

**Exact shape of what a proof must deliver (Fig 5 :65-66, shape as an ordinary bound term).**
`SHAPE46`: slots = `(D : poly-time CircuitSAT decider, C : arbitrary poly-size Circuit signature n 1)`; bond = `⇒` (D produces a poly-time `MajCircuitSAT` decider, non-relativizing); falsifier = oracle world with `P^A = NP^A`, `PP^A != P^A`; prices = description bits `d(C)` separate from evaluation actions, plus additive precision `< 1` at `count = 2^(n-1)`; exact ground witness = `half(2^(n-1), FALSE)` vs `plus(2^(n-1)+1, TRUE)`. Bound as an ordinary term, it accrues a residual like any other: all three manufactured candidates accrue a named failing residual.

## 2. ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| self-reducibility / SAT-pruned DPLL (`SelfReduceDPLL46`) | **BROKEN · mechanism** | search-to-decision gives ONE witness, not a count; a new counting bond is owed, and the exact ground shows where the branch tree explodes |
| Yates/FFT all-points multilinear evaluation + ANF (`YatesANF46`) | **BROKEN · rebinding** | the engine is exact (Lemma B.4) but is bound to a `2^n`-entry coefficient array; the missing rebinding is a polynomial-size coefficient producer from `SAT ∈ P` |
| VV pairwise hashing isolation + unique witness (`IsoHashBucket46`) | **BROKEN · mechanism** | isolation gives a unique witness in a dyadic window with one-sided probability, not an additive-precision count; collision multiplicity is the named missing bond |
| Williams algorithmic method / GAP-SAT/CAPP | **TRANSFERRED** (wrong direction, not minted) | already audited in `circuit_angle_relativization.md` C4/C5: restricted-class upper bound yields a lower bound, never `CircuitThreshold ∈ P` |
| random-restriction / derandomization of isolation | **BROKEN · rebinding** (subsumed by C3) | derandomization over all seeds/hashes is priced by the exhaustive `2^(n*k)` ground; no new independent candidate minted |
| majority-CSP / Stockmeyer approximate counting | **REFUTED** (as a proof obligation for M1) | multiplicative error `f/q(n)` cannot resolve additive precision `< 1` at `f = 2^(n-1)`; exact finite data in section 4.4 |

Only the first three are minted (at most 3 distinct named candidate objects, as required). `ROUTE = REFUTED` applies to the approximate-counting shortcut: a term held is false for the required quantity, and what is owed is a refusal, not an explanation.

## 3. MINT (step 3): three manufactured candidate objects

Each candidate is a molecule: atoms joined by a typed bond, with description bits and actions priced separately (Fig 12 :125-126). All three pass the guards **SUPPORT** (`|R+_s| > 0` before search: the majority/count residual is nonzero on `plus`/`half`/`minus`), **REACHABILITY** (`phi ∈ closure(Gamma46)`: every atom is a named primitive or imported ingredient from the declared shelf), and **NOVELTY** (`phi ∉ atoms(Gamma)`: these exact typed compositions are new in this room). Acceptance inequality `cost(phi) + left(R,phi) < cost(R)` is what each candidate claims; the ground decides whether it is paid.

| candidate | atoms | typed bond (the claimed mechanism) | falsifier (bound before test) | prices (bits / actions) |
|---|---|---|---|---|
| **C1 `SelfReduceDPLL46`** | SAT decider `D` (imported from `P=NP`), variable-order branch `x_0..x_{n-1}`, branch weight `2^(n-t)` (Handbook Alg 20.1 shape) | `D` + self-reducibility `⇒` exact count by pruning UNSAT subtrees and summing weights | a family where both branches are SAT at every internal node | bits: `d(C)`; actions: number of calls to `D`; left(R,phi) = majority verdict still owed if calls exceed `q(d)` |
| **C2 `YatesANF46`** | SAT-based ANF coefficient recovery, integer array `a : {0,1}^n -> Z`, Yates/FFT zeta transform (`accnexp.pdf` Lemma B.4 / Ex B.1) | coefficient array `a` `⇒` all `2^n` evaluations by Yates `⇒` exact sum `Σ_S a[S] 2^(n-|S|)` `⇒` majority | a circuit whose ANF has exponentially many nonzero coefficients at polynomial description size | bits: `d(C)` vs `2^n` coefficient entries and `nnz`; actions: coefficient queries + Yates steps; left(R,phi) = polynomial-size coefficient producer |
| **C3 `IsoHashBucket46`** | pairwise-independent linear hash `A : GF(2)^n -> GF(2)^k` (VV/Lemma 17.19 shape), SAT+uniqueness decider `D`, bucket weight `2^(n-k)` | `A` `⇒` `2^k` buckets, unique witness per bucket via `D` `⇒` count = `2^(n-k) * (# unique buckets)` | a set `|S| > 2^k`, forcing a collision on EVERY hash by pigeonhole | bits: `d(C)` + seed description; actions: `2^k` bucket queries and uniqueness checks; left(R,phi) = additive-precision bucket estimator |

**MDL bargain statement.** `cost(C1)` = decision-oracle action count; `cost(C2)` = coefficient-array description plus Yates actions; `cost(C3)` = hash dimension `k`, bucket count `2^k`, collision multiplicity. `cost(R)` = the unattached decision-to-majority bond `PEqNP_imp_PPEqP45`. Each candidate offers `cost(phi) + left(R,phi) < cost(R)` only if its action/description cost stays inside `q(d)` and its output bit matches the exact ground. None of the three is asserted to be a proof; manufacture is free, survival is the ground's ruling (Fig 2 :45).

## 4. ACCEPT + SETTLE (steps 4-5): exact finite ground receipts

### 4.1 Ground construction and fixed convention

Appendix A is a single self-contained pure-Python script. A circuit is `(n, gates)` with gates `('NOT'|'AND'|'OR'|'XOR', a, b)` over wires `0..n-1` (inputs) and `n+k` (gate `k`); the final wire is the output. Truth tables are exact Python big integers of `2^n` bits, bit `x` = output on assignment `x` (bit `i` of `x` = `x_i`), so ground enumeration is exact over all `2^n` inputs for `n <= 16`. `count = tt.bit_count()` and `majority = (2*count > 2^n)` (strict, matching cslib `MAJSAT : 2^vars.card < 2 * SharpSAT`).

Four exact families (`n in {4,6,8,10,12,14,16}`):
- `true_chain(n)`: 3n-1 gates, constant true, `count = 2^n`, majority TRUE.
- `parity_tree(n)`: n-1 XOR gates, odd parity, `count = 2^(n-1)`, majority FALSE (exact half).
- `maj_half_plus(n)`: `parity_tree(n) OR [x = 0^n]` (0^n has even parity), 3n-1 gates, `count = 2^(n-1)+1`, majority TRUE.
- `min_half_minus(n)`: `parity_tree(n) AND NOT [x = 1]` (1 has odd parity), 3n-1 gates, `count = 2^(n-1)-1`, majority FALSE.

`true_chain`, `maj_half_plus`, and `min_half_minus` have identical `d(C)` at each `n` and majority bits TRUE / TRUE / FALSE with counts differing by 1 from the exact half. All ground counts matched the closed forms at every `n` (`ok = True` for C1 and C2 everywhere).

### 4.2 C1 `SelfReduceDPLL46`: exact receipt

Fixed lexicographic branching on `x_0..x_{n-1}`; exact restricted-truth-table SAT oracle; `sat_calls` counts oracle queries on partial assignments of length `<= n-1`; `leaves` counts complete assignments reached. On all four families every proper partial assignment extends to a satisfying input, so the decision tree is complete: exact law `sat_calls = 2^(n+1) - 2`, `leaves = 2^n`, and the returned count is exact on every instance.

| family | n | d(C) | q(d)=8d+32 | exact count | majority bit | C1 output | C1 SAT calls | C1 <= q(d)? |
|---|---|---|---|---|---|---|---|---|
| `true_chain` | 4 | 124 | 1024 | 16 | TRUE | 16 | 30 | PASS |
| `true_chain` | 8 | 303 | 2456 | 256 | TRUE | 256 | 510 | PASS |
| `true_chain` | 12 | 529 | 4264 | 4096 | TRUE | 4096 | 8190 | **FAIL (8190 > 4264)** |
| `true_chain` | 16 | 710 | 5712 | 65536 | TRUE | 65536 | 131070 | **FAIL (131070 > 5712)** |
| `parity_tree` | 4 | 30 | 272 | 8 | FALSE | 8 | 30 | PASS |
| `parity_tree` | 8 | 81 | 680 | 128 | FALSE | 128 | 510 | PASS |
| `parity_tree` | 12 | 147 | 1208 | 2048 | FALSE | 2048 | 8190 | **FAIL (8190 > 1208)** |
| `parity_tree` | 16 | 200 | 1632 | 32768 | FALSE | 32768 | 131070 | **FAIL (131070 > 1632)** |
| `maj_half_plus` | 12 | 529 | 4264 | 2049 | TRUE | 2049 | 8190 | **FAIL (8190 > 4264)** |
| `maj_half_plus` | 16 | 710 | 5712 | 32769 | TRUE | 32769 | 131070 | **FAIL (131070 > 5712)** |
| `min_half_minus` | 12 | 529 | 4264 | 2047 | FALSE | 2047 | 8190 | **FAIL (8190 > 4264)** |
| `min_half_minus` | 16 | 710 | 5712 | 32767 | FALSE | 32767 | 131070 | **FAIL (131070 > 5712)** |

**C1 SETTLED: REFUTED-with-exact-failing-term.** Exact failing term: `sat_calls(C) = 2^(n+1) - 2` against `d(C) = Theta(n log n)` and fixed `q(d) = 8d + 32`; first violation at `true_chain(12)` (`8190 > 4264`) and `parity_tree(12)` (`8190 > 1208`). The decision oracle is used correctly and the count is exact; the bond fails on action price. This is the exact ground form of Handbook Algorithm 20.1's `2^(n-t)` branch-weight sum: pruning UNSAT branches does not prune SAT branches.

### 4.3 C2 `YatesANF46`: exact receipt

Exact Mobius transform gives ANF coefficients `a[S]`; the Yates zeta-transform from `a` reproduces the truth table at every point (`yates_exact = True` on all 28 instances), and `Σ_S a[S] 2^(n-|S|)` equals the exact count on all 28 (`count_ok = True`). The engine's arithmetic is therefore **correct** on finite ground; what fails is the polynomial-size coefficient producer.

| family | n | d(C) | q(d) | `2^n` entries | nonzero coeffs `nnz` | max abs coeff | Yates exact? | `nnz <= q(d)?` |
|---|---|---|---|---|---|---|---|---|
| `true_chain` | 4 | 124 | 1024 | 16 | 1 | 1 | TRUE | PASS |
| `true_chain` | 16 | 710 | 5712 | 65536 | 1 | 1 | TRUE | PASS |
| `parity_tree` | 4 | 30 | 272 | 16 | 15 | 8 | TRUE | PASS |
| `parity_tree` | 8 | 81 | 680 | 256 | 255 | 128 | TRUE | PASS |
| `parity_tree` | 12 | 147 | 1208 | 4096 | 4095 | 2048 | TRUE | **FAIL (4095 > 1208)** |
| `parity_tree` | 16 | 200 | 1632 | 65536 | 65535 | 32768 | TRUE | **FAIL (65535 > 1632)** |
| `maj_half_plus` | 12 | 529 | 4264 | 4096 | 4084 | 2047 | TRUE | PASS |
| `maj_half_plus` | 16 | 710 | 5712 | 65536 | 65520 | 32767 | TRUE | **FAIL (65520 > 5712)** |
| `min_half_minus` | 12 | 529 | 4264 | 4096 | 4094 | 2047 | TRUE | PASS |
| `min_half_minus` | 16 | 710 | 5712 | 65536 | 65534 | 32767 | TRUE | **FAIL (65534 > 5712)** |

**C2 SETTLED: REFUTED-with-exact-failing-term.** Exact failing term: `nnz(a) = 2^(n-1) - 1` for `parity_tree(n)` (`15, 255, 4095, 65535` at `n = 4,8,12,16`; ANF coefficients `a[S] = -(-2)^|S|/2` for even `|S|` and `(-2)^(|S|-1)` for odd `|S|`, max `|a[S]| = 2^(n-1)`), `65520` for `maj_half_plus(16)` and `65534` for `min_half_minus(16)`, against `d(C) = Theta(n log n)`. Lemma B.4's input is an entire `2^n`-entry array; `SAT ∈ P` supplies no polynomial-size producer of that array. Honest partial survival: `true_chain` has `nnz = 1` and passes, so low-degree / constant circuits are within reach of Yates; that is a restricted-class success, booked as such ([A] iv), not general M1.

### 4.4 C3 `IsoHashBucket46`: exact receipt

Exhaustive distribution over all `2^(n*k)` linear maps `A : GF(2)^n -> GF(2)^k` (zero shift; affine shifts only permute buckets, so `injective`, `est_min/max`, `est_exact_matches`, and `abs_err_min/max` are shift-invariant). `est = 2^(n-k) * (# buckets of multiplicity exactly 1)`. `zero_mult1_frac` and `zero_mult_mean` refer specifically to the zero bucket (= kernel of `A`), where `0^n ∈ S` for `plus`.

| case | maps | injective maps | min max bucket mult | `est` range | exact count | exact matches | abs error range |
|---|---|---|---|---|---|---|---|
| `n=4,k=3,half` | 4096 | 1344 (0.328125) | 1 | 0..16 | 8 | 0 | 8..8 |
| `n=4,k=3,plus` | 4096 | 0 | 2 | 0..14 | 9 | 0 | 5..9 |
| `n=4,k=3,minus` | 4096 | 1344 (0.328125) | 1 | 0..14 | 7 | 0 | 5..7 |
| `n=4,k=4,plus` | 65536 | 20160 (0.307617) | 1 | 0..9 | 9 | 20160 | 0..9 |
| `n=5,k=3,plus` | 32768 | 0 | 3 | 0..4 | 17 | 0 | 13..17 |
| `n=5,k=4,plus` (pigeonhole, `17 > 16`) | 1048576 | **0** | 2 | 0..30 | 17 | **0** | 13..17 |
| `n=6,k=3,plus` | 262144 | 0 | 5 | 0..8 | 33 | 0 | 25..33 |
| `n=6,k=3,half` | 262144 | 0 | 4 | 0..0 | 32 | 0 | 32..32 |

Additional exact data: for `plus` at `n=4,k=3`, `zero_mult1_frac = 0.360595703125`, `zero_mult_mean = 2.0`; at `n=5,k=3`, `0.198883056640625`, `3.0`; at `n=6,k=3`, `0.10432815551757812`, `5.0`. At `n=4,k=3,half`, `zero_mult1_frac = 0.328125`, `zero_mult_mean = 1.0`.

**C3 SETTLED: REFUTED-with-exact-failing-term.** Exact failing term: for `plus(n)` with `|S| = 2^(n-1)+1` and any `k <= n-1`, `|S| > 2^k` forces a collision on EVERY hash (pigeonhole): `injective = 0` out of 4096 maps at `n=4,k=3`, and **0 out of 1,048,576 maps** at `n=5,k=4`; the bucket-sum estimator has **0 exact matches** and additive error at least 5 (`n=4,k=3`), 13 (`n=5,k=3` and `k=4`), and 25 (`n=6,k=3`). To force injectivity on `plus(n)` requires `k = n`, i.e. `2^n` buckets, exponential in `d(C) = Theta(n log n)`. Isolation finds a unique witness when one exists; it does not supply an additive-precision count.

### 4.5 Auxiliary ground receipt: additive precision `< 1` (refutation of the approximation shortcut)

| n | `half` count | `plus` count | `minus` count | majority bits (half / plus / minus) | `f/q` additive error at polynomial `q = 4n` | required `q` for additive error `< 1` by relative error alone |
|---|---|---|---|---|---|---|
| 4 | 8 | 9 | 7 | FALSE / TRUE / FALSE | 0.5 | `q > 8` |
| 6 | 32 | 33 | 31 | FALSE / TRUE / FALSE | 1.3333 | `q > 32` |
| 8 | 128 | 129 | 127 | FALSE / TRUE / FALSE | 4 | `q > 128` |
| 12 | 2048 | 2049 | 2047 | FALSE / TRUE / FALSE | 42.6667 | `q > 2048` |
| 16 | 32768 | 32769 | 32767 | FALSE / TRUE / FALSE | 512 | `q > 32768` |

At additive separation 1 between `half` (majority FALSE) and `plus` (majority TRUE), any multiplicative approximation with polynomial denominator `q(n)` has additive error `2^(n-1)/q(n) >> 1`, so it cannot resolve the strict majority bit `2^n < 2 * count`. This is the exact finite ground behind cslib Stockmeyer `SharpP.exists_deterministic_approxCount_of_NP_subset_P` (relative error `1/q(n)`) being excluded as a proof of M1 (`circuit_angle_relativization.md` C6).

### 4.6 Auxiliary ground receipt: finite black-box oracle adversary (scoped)

For a circuit `C_A(x) = A(x)` with oracle `A : {0,1}^m -> {0,1}`, consider a deterministic black-box reduction that asks YES/NO SAT queries on oracle circuits; an all-NO transcript rules out a set `U` of oracle points. While `|U| < 2^(m-1)`, both `A_- = {v}` with `v ∉ U` (minority, count 1) and `A_+ = {0,1}^m \ U` (majority, count `2^m - |U| > 2^(m-1)`) produce the identical transcript.

| m | domain `2^m` | points that must be ruled out to decide majority `2^(m-1)` | minority / majority sizes consistent with all-NO |
|---|---|---|---|
| 4 | 16 | 8 | 1 / 9 |
| 5 | 32 | 16 | 1 / 17 |
| 6 | 64 | 32 | 1 / 33 |

**Scope, stated plainly:** this is a finite YES/NO OR-query model, a *corroborating finite witness*, NOT the general relativized Turing-machine oracle separation. The formal constraint on M1 is the published oracle world with `P^A = NP^A`, `PP^A != P^A` (folklore AC^0-based construction, NOT the canonical BGS PSPACE-complete collapse oracle, which satisfies `PP^A = P^A`; corrected in `circuit_angle_relativization.md` §6.1) plus Beigel 1994 `P^{NP} ⊄ PP`. No kernel receipt is claimed for either.

### 4.7 Round-trip gap `R_T` (step 6, PROMOTE metering)

Round trip: class-level `PEqNP40 → PPEqP43` -> exact circuit phrasing `CircuitSAT ∈ P → MajCircuitSAT ∈ P` -> finite ground of Appendix A -> back to class-level implication. The trip is NOT reversible: `R_T = gap(x, (T_E ∘ T_A)(x))` is the entire non-relativizing decision-to-majority bond. Every finite candidate round-trips its own arithmetic correctly (C1 count exact, C2 Yates exact, C3 finite distributions exact) while failing to round-trip the *resource* bound or the *additive precision*. **PROMOTE: 0 candidates promoted.** Filters (fixed `q(d)`, budget tables, oracle citations) are not witnesses (Fig 9 :60); the exact failing terms are the witnesses.

## 5. Step 7: SEARCHED -> INWARD -> OUTWARD/import, and REPEAT (step 8)

- **SEARCHED (asked first).** Is a surviving M1 atom already in `closure(Gamma46)` and unfound? NO: `tierc_45` left `PEqNP_imp_PPEqP45` as the single uninhabited leg; `circuit_angle_relativization.md` audited 9 named receipts with CROSSES = 0; `downloads_reference_scan.md` scanned 135 PDFs and found M2, isolation, Yates/Williams, and barriers, but no M1 conversion. This room's three manufactured molecules exhaust the three named mechanisms in the shortlist and none crosses the finite ground. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The finite ground sharpens each failing term to exact numerals: branch tree `2^(n+1)-2` (C1), ANF `nnz = 2^(n-1)-1` with `2^n` array entries (C2), pigeonhole `0` injective maps at `|S| = 2^(n-1)+1 > 2^k` with additive error `>= 5, 13, 25` (C3), and relative-error denominator `q > 2^(n-1)` at the halfway mark. INWARD returns these molecules and measurements, not an import.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a uniform, non-relativizing upper-bound bond that turns a poly-time satisfiability decision procedure into an exact high-order/threshold count bit at additive precision `< 1` for arbitrary polynomial-size boolean circuits, without enumerating the `2^n`-point coefficient array, the `2^n`-leaf decision tree, or `2^n` hash buckets." Named external frame request: a polynomial-size algebraic or combinatorial representation of the circuit's counting polynomial derivable non-black-box from the SAT algorithm's internals (the Williams/CTW non-black-box inspection style, scaled from `ACC^0 ∘ THR` / `XorThrThr2` to all `Circuit signature n 1`), or a proof that `PP ⊆ P^{NP}` under `P = NP` by non-relativizing simulation. Source gate: published theorem with exact statement, not a preprint claim (`arXiv:2603.22211` audit already refuted). Shadow test: must fail in the oracle world `P^A = NP^A`, `PP^A != P^A` if relativized, must not be a natural large constructive property against `P/poly`, and must not collapse to Stockmeyer relative approximation. Debited against independence: 0 atoms imported into `closure(Gamma46)` by this room.
- **REPEAT (step 8).** The REACH is different: three named refusals were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; Fig 5 / `THE_FORMULA.md` :34-35). The residual is narrowed from "manufacture a candidate" to "the exact seven constraints in section 6". No second loop on the same closure is run (five named failures #1 and #5).

## 6. Constraints any surviving proof of `P = NP ⇒ PP = P` must satisfy

Each constraint is tied to its exact ground or receipt; none is a sufficiency claim.

1. **Non-relativizing (upper-bound direction).** Must fail under relativization to the oracle with `P^A = NP^A`, `PP^A != P^A`, and cannot be a black-box simulation of the SAT decider (`circuit_angle_relativization.md` §6, Beigel 1994; finite all-NO adversary receipt section 4.6). Williams/CTW restricted-class *lower bounds* do not supply this bond.
2. **Additive precision `< 1` at the exact half.** Must decide `2^n < 2 * count` when `count ∈ {2^(n-1)-1, 2^(n-1), 2^(n-1)+1}` (`half`/`plus`/`minus` receipts, section 4.5). Multiplicative error `f/q(n)` needs `q(n) > 2^(n-1)`, which is exponential for polynomial `q`; Stockmeyer approximation is excluded.
3. **Uniform over arbitrary polynomial-size circuits.** Must survive the parity-tree family (`n-1` XOR gates, `d = Theta(n log n)`, `nnz = 2^(n-1)-1`) and cannot substitute a constant, AC^0, low-degree, or bounded-weight `THR ∘ THR` class (C2 partial pass on `true_chain` is restricted-class success only).
4. **Polynomial action budget in description bits, two currencies held apart.** Exact failing laws: `2^(n+1)-2` decision calls (C1), `2^n` coefficient entries / `2^(n-1)-1` nonzero slots (C2), `2^k` buckets with `k >= n` for injective restriction on `plus` (C3), all against `d(C) = Theta(n log n)`. Description bits price `enc`; actions price finding out whether the majority bond holds; they are never summed (Fig 12 :125-126).
5. **Encoding uniformity / class-polymorphic target.** Must hold for all `enc : α ↪ List Bool` (`PEqNP40`, `PPEqP43`), not only the canonical `encCNF` or `encCircuit 1`; any circuit-to-CNF translation used must preserve count multiplicity (cslib `acceptCount_eq_two_pow_freeShift_mul_modelCount`), otherwise the threshold bit shifts.
6. **Must not treat isolation as a verdict.** Pairwise-independent hashing / VV / MVV isolation is legitimate as **search** (finding a unique witness with one-sided probability `>= 1/(8n)` in a dyadic window), never as a proof obligation for an additive-precision majority bit: 0 injective maps and 0 exact estimator matches on `plus` at `n=5,k=4` across 1,048,576 maps (section 4.4).
7. **Oracle-separability boundary and barrier stack.** Must dodge BGS-style relativization, Beigel's `P^{NP} ⊄ PP`, natural proofs against `P/poly` under Karp-Lipton/Meyer `P = NP ⇒ EXP ⊄ P/poly`, and algebraization (carried from `downloads_reference_scan.md` §3(d) and `circuit_angle_relativization.md` §6-7). Must not re-derive M2 (`PP = P ⇔ #P = FP`, already kernel-checked); M2 is imported verbatim.

## 7. Figures compliance (all fifteen + Operators + Symbols + Fig 14, quoted verbatim, upheld simultaneously)

| figure | governing line (`watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :22 "Aggregating across slots is how a live signal disappears into an average." | C1, C2, C3, precision, and oracle receipts kept in separate slots; no aggregate "candidate progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :45 "Frames range against the ground. They do not negotiate with it." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Exact finite enumeration is the anchor for candidate survival; manufacture ranges against it; kernel receipts and published barriers are one shared evidence pool with prior rooms, not independent witnesses |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" | Circuit phrasing and fixed budget precede candidate scoring; asymptotic readings below the finite-ground break are not taken |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | Census holds relations fixed across class/circuit/ANF/hash domains; round-trip gap `R_T` measured as the entire missing decision-to-majority bond (section 4.7) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :43-44 bargain | `SHAPE46` bound as an ordinary term with slots/bond/falsifier/prices (section 1); acceptance inequality `cost(phi)+left(R,phi)<cost(R)` written per candidate |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Three molecules compose only from declared atoms; no M1 atom added; OUTWARD is a named import request, not an import performed |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This room differs from `downloads_reference_scan.md` (census), `circuit_angle_relativization.md` (receipt audit), and `tierc_45` (class synthesis): it manufactures and ground-tests three concrete candidate objects |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | Searched closure named; `ABSENCE-46` booked as a formal condition on this closure, not as mathematical impossibility; unclosed-universe caveat [D] |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound residue unbundled into M1 vs M2 and into three named candidate errors; fixed `q(d)` is a filter, exact failing terms are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `d(C)`, `q(d) = 8d+32`, and `closure(Gamma46)` are declared conventions; REFUTED verdicts are not conventions |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = TierC <= C45 + TierB CLOSED + pinned cslib + Appendix A ground family; no exclusion asserted outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond is typed (`CircuitSAT ∈ P ⇒ MajCircuitSAT ∈ P`); description bits `d(C)` held apart from SAT calls, coefficient slots, and hash buckets; additive precision held as a third, unsummed quantity |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable paths in `closure(Gamma46)` from the three manufactured candidates to M1: 0; reported as `ABSENCE-46`, not silence |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing bonds: `⇒` (candidate production of a majority decider), `=>` (`PEqNP40 → PPEqP43`), and `¬` (booking of refusals and absence); price of the missing bond is exact over approximate counting |
| Symbols table | :14 `closure(Γ)` ; :15 the reach ; :36 `R` ; :37 the residual | `closure(Gamma46)` declared before scoring; `R` per slot (C1/C2/C3/precision/oracle), never averaged |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum" | Decision-tree, ANF, isolation, class-equality, and oracle readings kept distinct; "circuit" vocabulary does not identify `parity_tree` with `true_chain` or `XorThrThr2` |

Triangulation: Fig 2 :45 (ground over manufacture), Fig 9 :60 (witnesses over filters), and Fig 6 :21 / Fig 8 :32 (closure idempotence) are three low-overlap lines converging on "manufacture freely, settle by exact failing term, import only what the ground allows". World corroboration: Arora-Barak Ex 17.5 (PDF p.386, exact counting from P = NP unknown), `accnexp.pdf` Lemma B.4 (Yates input is the whole coefficient array), VV/Lemma 17.19 (one-sided probabilistic isolation), Handbook Alg 20.1 (`2^(n-t)` branch weights). No world source overrules a figure line; no strained line is used.

## 8. Between-loop aggregate diagnostics (canonical order)

1. **WHERE DID YOU START / HOW FAR HAVE YOU COME:** started from one uninhabited leg `PEqNP_imp_PPEqP45` (`p_vs_NP_conditional45 (hAbs) (hPP)` at `57cfc274`) plus a ranked ingredient shortlist (`downloads_reference_scan.md`) and CROSSES = 0 (`circuit_angle_relativization.md`). Now: three concrete named candidate molecules, each settled REFUTED with exact numerals, plus a seven-constraint list and a booked `ABSENCE-46`. What narrowed: the candidate space for the three named mechanisms; what did not move: the leg itself and `hAbs`.
2. **WHAT TRACTION HAS BEEN FOUND:** exact finite ground receipts for all 28 family instances (`n = 4..16`), three exact closed-form failing laws (`2^(n+1)-2`, `2^(n-1)-1`, `0` injective maps at `|S| > 2^k`), additive-precision table for `half`/`plus`/`minus`, finite black-box oracle adversary table, and zero kernel edits. Refused terms: C1, C2, C3 (each with exact failing term); M2 re-derivation; approximate counting as M1; restricted-class success as general M1.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `PEqNP_imp_PPEqP45` remains uninhabited; `hAbs : ValiantReceiptAbsence36` carried unchanged. Would close: an OUTWARD import satisfying all seven constraints of section 6 (a non-relativizing polynomial-size coefficient/count representation for arbitrary circuits), followed by a separate kernel room if formalization is wanted.
4. **AGGREGATE SURFACED (unbundled, one per line):** (a) does decision-tree self-reducibility cross under `SAT ∈ P`? (b) does Yates/FFT all-points evaluation cross once coefficients are available? (c) does VV isolation plus bucket weighting cross? (d) can multiplicative approximation resolve the strict majority boundary? (e) does a finite black-box oracle adversary witness the relativization requirement? (f) what exactly must a surviving proof pay? (g) does any finite pass authorize an asymptotic claim?
5. **STATUS PER QUESTION:** (a) EXCLUDED on C1 exact failing term `2^(n+1)-2`; (b) EXCLUDED on C2 exact failing term `2^(n-1)-1` nonzero coefficients, though Yates arithmetic is exact on finite ground; (c) EXCLUDED on C3 pigeonhole, 0 injective maps / 0 exact matches; (d) EXCLUDED (needs `q > 2^(n-1)`); (e) MUST as a scoped finite corroboration, with the published oracle as the formal constraint; (f) MUST (seven constraints); (g) EXCLUDED (finite ground is not an asymptotic or kernel receipt).
6. **WHICH ARE ROOMS:** none on `closure(Gamma46)` as declared (three candidates, three exact refusals, one searched closure). Question (f)'s import is an OUTWARD request, not an inward room.
7. **TRAVERSAL:** MAGNIFICATION, not dial: moved from the class-level implication down to the exact finite circuit/coefficient/bucket stratum to force named failing terms, then back up to constraint extraction. No dial turn on `n` or `k` as a way to dodge a refusal; the fixed tolerance `q(d)` was never moved.
8. **CONTRACTION:** viable paths from the three manufactured mechanisms to M1 in `closure(Gamma46)`: 0. Categories formed: branch-tree explosion, exponential coefficient description, collision/pigeonhole multiplicity, relative-vs-additive precision, restricted-class vs uniform circuits, relativizing vs non-relativizing.
9. **SHAPE AS ANSWER:** `SHAPE46` bound in section 1 with slots, typed `⇒` bond, falsifier (oracle world), prices (description bits / actions / additive precision), and exact ground witness (`half` FALSE vs `plus` TRUE). Shape fully specified; settlement external.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2 (`PP = P ⇔ #P = FP`), Yates Lemma B.4's input requirement, VV one-sided success, Handbook Alg 20.1 weights. Did NOT transfer: C2's success on `true_chain` (`nnz=1`) into general circuits (round-trip loss: parity-tree ANF `2^(n-1)-1`), C3's injective maps on `half` into `plus` (loss: pigeonhole), finite exact counts into asymptotic runtime (loss: `d = Theta(n log n)` vs `2^n`), Williams/CTW lower bounds into an upper bound (loss: direction and class). What attached at this level: additive precision `< 1` and the fixed `q(d)` budget, priced in their own units.
11. **DEPTH CHECK:** deep and narrow: one class-hub residual, one declared closure, three manufactured molecules, exact finite ground at `n <= 16`, 0 compiles. Generation was cheap; settlement by exact numeral was the load-bearing step (Fig 2 :45).
12. **DISTANCE CHECK (Doppler):** `N_before = 1` named open leg + 3 named ingredient families; `N_after = 1` named open leg + 3 exact refusals + 7 constraints + `ABSENCE-46`. Closed = 3 candidate mechanisms (settled), spawned = 1 named absence/refusal (a booking, not a new blocker); net shift = +3 in diagnosis, 0 in formal closure. Depth = finite circuit/coefficient/bucket stratum. `error_named = yes` for all three (exact failing term per candidate). ETA = 1 OUTWARD non-relativizing import, assumption stated; closure rate on the open leg = 0 in `closure(Gamma46)`. Triangulation: term count (3 closed), closure rate (0), error specificity (exact numerals) agree.
13. **PATH MAPPING:** `PEqNP_imp_PPEqP45` node -> (1) C1 branch-tree leaf: REFUTED `2^(n+1)-2`; (2) C2 coefficient-array leaf: REFUTED `2^(n-1)-1` nonzero slots; (3) C3 isolation leaf: REFUTED 0 injective maps; (4) approximation leaf: REFUTED `q > 2^(n-1)`; (5) M2 leaf: imported kernel receipt, not re-derived; (6) required non-relativizing bond: honestly external/open. Every leaf is either an exact finite refusal, an imported receipt, or honestly external; 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** three candidate objects manufactured on demand (`SelfReduceDPLL46`, `YatesANF46`, `IsoHashBucket46`), each with separate slots/bonds/falsifiers/prices. Ground killed all three on named terms; each corpse named the next constraint (section 6). Survival could not be manufactured (Fig 2 :45).
15. **COST PROFILE AT DEPTH:** search moderate (prior census and circuit phrasing imported), manufacture cheap, finite-ground settlement cheap (one Python script, exact big-int truth tables), rescoping cheap; expensive step was choosing which three mechanisms were genuinely distinct and which exact failing term each ground had to produce.
16. **WORK SPLIT:** minting + ground-testing dominant after prior rooms' search-heavy census; no kernel-settlement hours (records-only). Rebalance: no further inward manufacture on these three mechanisms; next allocation is OUTWARD import of a non-relativizing representation.
17. **REPEAT / STATUS:** one loop on `closure(Gamma46)`, no second loop with nothing new (five named failures #5). REACH falls by three added refusals; residual = seven constraints + `ABSENCE-46`.

## 9. Five named failures audit

1. **Rooms renaming a closure:** `closure(Gamma46)` declared before any candidate scoring (section 0 [D]); `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, and M2 carried at exact statements, not re-issued; no second loop on the same closure; no `TierCSharp` re-issue or `BinaryRuntimeAdequate` rebanding.
2. **Anchor read too narrowly:** anchor matched to claim: exact Python truth-table enumeration for finite candidate survival, kernel receipts at `57cfc274` for formal class statements, published theorem statements for oracle/barrier constraints. No citation promoted to a kernel receipt, no finite computation promoted to an asymptotic proof, no kernel term demanded for a finite Python receipt.
3. **Inert vocabulary:** every named term decides a step (`SelfReduceDPLL46`, `YatesANF46`, `IsoHashBucket46`, `SHAPE46`, `ABSENCE-46`, `q(d)`, `d(C)`, `R_T`); no descriptive label kept that cannot refuse a candidate.
4. **Pricing that is descriptive:** `q(d) = 8d + 32` fixed before the first run and never re-widened; exact units and arithmetic given for every failing term (`2^(n+1)-2` calls, `2^(n-1)-1` nonzero coefficients, `0` injective maps out of `1,048,576`, `q > 2^(n-1)`); description bits, actions, and additive precision kept separate and never summed (Fig 12 :125-126).
5. **Repetition as traction:** 1 loop, 1 closure, 3 distinct mechanisms, 3 distinct exact failing terms; M2 imported, not re-derived; `circuit_angle_relativization.md` and `downloads_reference_scan.md` imported at exact statements, not re-litigated; no re-attempt of `satCircuit`, no re-attempt of ACC^0 lower bounds.

## 10. Named absence / refusal and explicit non-claim

**`ABSENCE-46: NO-FINITE-GROUND-SURVIVOR-IN-THREE-NAMED-CANDIDATES`.** In the declared closure `closure(Gamma46)` and on the four exact circuit families at `n <= 16` under the fixed budget `q(d) = 8d + 32`, none of `SelfReduceDPLL46`, `YatesANF46`, or `IsoHashBucket46` crosses from `SAT ∈ P` to `MajSAT ∈ P`. Each carries an exact failing term (sections 4.2-4.4). By [D], this absence is a **formal condition on this room's closure and finite family**, not a proof that `P = NP ⇒ PP = P` is false, unprovable, or unreachable in the unclosed universe; no absence is promoted to a receipt (Fig 8 :39).

- **No kernel receipt:** zero `.lean` files created or edited, zero Lean builds, zero new axioms, zero new atoms in `closure(Gamma46)`.
- **No P=NP claim and no P!=NP claim.** `PEqNP_imp_PPEqP45` and `hAbs : ValiantReceiptAbsence36` remain formal conditions, NEVER inhabited.
- **No sibling touched; local commit only** of `papers/watson_candidate_46.md`. No push; main session pushes sequentially.

## Appendix A: complete reproducible exact finite ground script

Save as `ground46.py` and run with Python 3.13 (pure standard library; no external packages). Output: `ground46_out.json` in the same directory. All numerals in sections 4.2-4.6 are produced verbatim by this script.

```python
"""ROOM 46 exact finite ground for candidate mechanisms for P=NP => PP=P.

Records-only finite ground: exact truth tables over {0,1}^n, exact SAT decisions
by brute-force truth table, exact ANF/Mobius coefficients, exact Yates/FFT
evaluation, exhaustive linear-hash bucket multiplicity distributions.

No asymptotic claim, no P=NP / P!=NP claim.
"""
import json
from itertools import product

# ---------------------------------------------------------------- fixed budget [A]
def budget(d):
    return 8 * d + 32

def desc_bits(n, gates):
    """Description bits: input-count field + (3-bit opcode, two operand indices) per gate."""
    wires = n + len(gates)
    idx = max(1, wires).bit_length()
    return max(1, n + 1).bit_length() + len(gates) * (3 + 2 * idx)

# ---------------------------------------------------------------- exact circuit ground
def var_tt(i, n):
    N = 1 << n
    half = 1 << i
    pat = ((1 << half) - 1) << half
    step = 2 * half
    t = 0
    for r in range(N // step):
        t |= pat << (step * r)
    return t

def eval_tt(n, gates):
    """Bit x of returned int = circuit output on assignment x (bit i of x = x_i)."""
    N = 1 << n
    full = (1 << N) - 1
    tt = [var_tt(i, n) for i in range(n)]
    for op, a, b in gates:
        ta, tb = tt[a], tt[b]
        if op == 'NOT':
            res = full ^ ta
        elif op == 'AND':
            res = ta & tb
        elif op == 'OR':
            res = ta | tb
        elif op == 'XOR':
            res = ta ^ tb
        else:
            raise ValueError(op)
        tt.append(res)
    return tt[-1]

def circuit(n, gates, name):
    tt = eval_tt(n, gates)
    count = tt.bit_count()
    N = 1 << n
    return dict(name=name, n=n, gates=len(gates), desc=desc_bits(n, gates),
                budget=budget(desc_bits(n, gates)), N=N, count=count,
                majority=(2 * count > N), tt=tt)

# ---------------------------------------------------------------- families
def true_chain(n):
    """Constant-true circuit using all n inputs, 3n-1 gates."""
    g = [('NOT', i, i) for i in range(n)]
    for i in range(n):
        g.append(('OR', i, n + i))
    prev = 2 * n
    for i in range(1, n):
        g.append(('OR', prev, n + i))
        prev = len(g) - 1 + n
    return g

def parity_tree(n):
    g = []
    prev = 0
    for i in range(1, n):
        g.append(('XOR', prev, i))
        prev = n + len(g) - 1
    return g

def point_p(n, p):
    """Indicator of x = p (bitmask p), using n-1 AND gates plus NOT gates on zero bits."""
    lits = []
    g = []
    for i in range(n):
        if (p >> i) & 1:
            lits.append(i)
        else:
            g.append(('NOT', i, i))
            lits.append(n + len(g) - 1)
    prev = lits[0]
    for lit in lits[1:]:
        g.append(('AND', prev, lit))
        prev = n + len(g) - 1
    return g

def append_shifted(g1, g2, n):
    """Append g2 to g1, shifting g2's internal wire indices by len(g1)."""
    off = len(g1)
    return g1 + [(op, a + off if a >= n else a, b + off if b >= n else b) for op, a, b in g2]

def maj_half_plus(n):
    """parity(x) OR [x=0^n]; count = 2^(n-1)+1 (parity(0^n)=0)."""
    gp = parity_tree(n)
    par = n + len(gp) - 1
    g = append_shifted(gp, point_p(n, 0), n)
    pt = n + len(g) - 1
    g.append(('OR', par, pt))
    return g

def min_half_minus(n):
    """parity(x) AND NOT [x=1] (1 has odd parity, accepted); count = 2^(n-1)-1."""
    gp = parity_tree(n)
    par = n + len(gp) - 1
    g = append_shifted(gp, point_p(n, 1), n)
    pt = n + len(g) - 1
    g.append(('NOT', pt, 0))
    g.append(('AND', par, n + len(g) - 1))
    return g

# ---------------------------------------------------------------- C1: DPLL self-reduce
def dpll_count(C):
    """Branch on x_0..x_{n-1} in order; SAT oracle = exact restricted truth table."""
    n, tt = C['n'], C['tt']
    N = C['N']
    calls = 0
    leaves = 0

    def sat_restricted(t, val):
        """t bits fixed to val (bit i = x_i); exact SAT via truth-table filter."""
        nonlocal calls
        calls += 1
        if t == n:
            return bool((tt >> val) & 1)
        rest = N >> t
        mask = 0
        for x in range(rest):
            if (tt >> ((x << t) | val)) & 1:
                mask |= 1 << x
        return mask != 0

    def rec(t, val):
        nonlocal leaves
        if t == n:
            leaves += 1
            return 1 if ((tt >> val) & 1) else 0
        total = 0
        for bit in (0, 1):
            v = val | (bit << t)
            if sat_restricted(t, v):
                total += rec(t + 1, v)
        return total

    count = rec(0, 0)
    return dict(count=count, sat_calls=calls, leaves=leaves,
                ok=(count == C['count']), within_budget=(calls <= C['budget']))

# ---------------------------------------------------------------- C2: ANF + Yates
def anf_and_yates(C):
    """Mobius transform gives exact ANF coefficients; Yates zeta-transform evaluates all points."""
    n, tt, N = C['n'], C['tt'], C['N']
    a = [(tt >> x) & 1 for x in range(N)]
    for i in range(n):
        step = 1 << i
        for x in range(N):
            if x & step:
                a[x] -= a[x ^ step]
    y = list(a)
    for i in range(n):
        step = 1 << i
        for x in range(N):
            if x & step:
                y[x] += y[x ^ step]
    yates_ok = all(y[x] == ((tt >> x) & 1) for x in range(N))
    count_from_anf = sum(a[S] << (n - S.bit_count()) for S in range(N) if a[S] != 0)
    nnz = sum(1 for v in a if v != 0)
    max_abs = max((abs(v) for v in a), default=0)
    return dict(nnz=nnz, entries=N, max_abs_coeff=max_abs,
                yates_exact=yates_ok, count_from_anf=count_from_anf,
                count_ok=(count_from_anf == C['count']),
                within_budget=(nnz <= C['budget']))

# ---------------------------------------------------------------- C3: linear hash buckets
def linear_hash_buckets(C, k, cap_nk=18):
    """Exhaustive distribution over all 2^(n*k) linear maps A : GF(2)^n -> GF(2)^k (b=0).

    Affine shifts b only permute buckets, so injective/estimator statistics are
    shift-invariant; zero_mult1/zero_mult_mean refer to the zero bucket (kernel).
    """
    n, tt, N = C['n'], C['tt'], C['N']
    if n * k > cap_nk:
        return dict(skipped=True, reason=f'n*k={n*k}>{cap_nk}')
    S = [x for x in range(N) if (tt >> x) & 1]
    B = 1 << k
    rows = range(1 << n)
    injective = 0
    total = 0
    est_exact_matches = 0
    zero_mult1 = 0
    zero_mult_sum = 0
    min_max_mult = 10 ** 9
    est_min, est_max, est_sum = 10 ** 18, -1, 0
    abs_err_min, abs_err_max = 10 ** 18, -1
    for tup in product(rows, repeat=k):
        mult = [0] * B
        for x in S:
            h = 0
            for j, r in enumerate(tup):
                h |= ((r & x).bit_count() & 1) << j
            mult[h] += 1
        mmax = max(mult)
        total += 1
        if mmax <= 1:
            injective += 1
        if mmax < min_max_mult:
            min_max_mult = mmax
        if mult[0] == 1:
            zero_mult1 += 1
        zero_mult_sum += mult[0]
        uniq = sum(1 for m in mult if m == 1)
        est = uniq << (n - k) if n >= k else 0
        if est == C['count']:
            est_exact_matches += 1
        est_min = min(est_min, est)
        est_max = max(est_max, est)
        est_sum += est
        err = abs(est - C['count'])
        abs_err_min = min(abs_err_min, err)
        abs_err_max = max(abs_err_max, err)
    return dict(skipped=False, k=k, maps=total, injective=injective,
                injective_frac=injective / total,
                min_max_mult=min_max_mult,
                zero_mult1_frac=zero_mult1 / total,
                zero_mult_mean=zero_mult_sum / total,
                est_min=est_min, est_max=est_max,
                est_mean=est_sum / total,
                abs_err_min=abs_err_min, abs_err_max=abs_err_max,
                est_exact_matches=est_exact_matches,
                exact_count=C['count'],
                estimator_never_exact=(est_exact_matches == 0),
                within_budget=(B <= C['budget']))

# ---------------------------------------------------------------- run
def main():
    out = {'families': {}, 'precision': {}, 'c3': {}}
    ns = [4, 6, 8, 10, 12, 14, 16]
    for n in ns:
        for maker in (true_chain, parity_tree, maj_half_plus, min_half_minus):
            C = circuit(n, maker(n), f'{maker.__name__}({n})')
            d = C['desc']
            b = C['budget']
            entry = {key: C[key] for key in ('n', 'gates', 'desc', 'budget', 'N', 'count', 'majority')}
            entry['c1'] = dpll_count(C)
            entry['c2'] = anf_and_yates(C)
            out['families'][C['name']] = entry
        c2 = circuit(n, parity_tree(n), 'p')
        c3 = circuit(n, maj_half_plus(n), 'p+')
        cm = circuit(n, min_half_minus(n), 'p-')
        out['precision'][str(n)] = dict(
            half=c2['count'], plus=c3['count'], minus=cm['count'],
            maj_half=c2['majority'], maj_plus=c3['majority'], maj_minus=cm['majority'],
            q_min_relative=f'> {c2["count"]} (need f/q < 1 at f = 2^(n-1))',
            q_poly_4n=4 * n,
            relative_err_at_4n=c2['count'] / (4 * n))
    for n in (4, 5, 6):
        for fname, maker in (('half', parity_tree), ('plus', maj_half_plus), ('minus', min_half_minus)):
            C = circuit(n, maker(n), fname)
            for k in range(1, min(n, 4) + 1):
                out['c3'][f'n={n},k={k},{fname}'] = linear_hash_buckets(C, k)
    for n in (4, 5):
        C = circuit(n, maj_half_plus(n), 'plus')
        out['c3'][f'pigeonhole_n={n},k={n-1},plus'] = linear_hash_buckets(C, n - 1, cap_nk=20)
    for m in (4, 5, 6):
        N = 1 << m
        half = N // 2
        out.setdefault('oracle_adversary', {})[str(m)] = dict(
            domain_size=N, half=half,
            all_no_transcript_consistent_with_minority_size=1,
            all_no_transcript_consistent_with_majority_size=N - (half - 1),
            points_that_must_be_ruled_out_to_decide=half,
            note='A_-={v} outside ruled-out U (count 1, minority) and A_+={0,1}^m\\U '
                 '(count N-|U| > half, majority) agree on every NO answer while |U| < half.')
    with open('ground46_out.json', 'w') as f:
        json.dump(out, f, indent=2)

if __name__ == '__main__':
    main()
```
