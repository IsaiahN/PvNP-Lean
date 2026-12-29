# WATSON ROOM 50: exact finite ground test of polynomial-size production for the Lambda-bond

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced. Deliverables: this file plus `scripts/newmath_50_ground.py` and its exact output `scripts/newmath_50_ground_results.json`. `scripts/newmath_48_ground.py` and `papers/newmath_48.md` are imported/extended, never modified. No P = NP claim and no P != NP claim.

```
DECIDES:     if exact finite ground + exact counting admit poly(n) Lambda* for
             arbitrary f -> bank the uniform production candidate; if exact
             ground + exact counting expose superpolynomial growth / a named
             structural obstruction -> name the obstruction, refute uniform
             poly-size production on arbitrary Boolean functions, and retain
             only the syntax-indexed circuit form as an uninhabited shape
             (A != B: different acts, so the ground test was run).
HOURS:       one records-only derivation + one exact Python ground test
             (175.20 s wall clock; 65,601 exact identity checks including
             65,536 exhaustive n=4 functions, 20 n=6 cross-checks, 21 named
             n=7 families and 24 seeded n=7 random functions over 387,987
             cosets / 3,351,149 split edges; 3,600 n=8 sampled cosets; exact
             rational counting theorem C1 for n<=30). 0 Lean compiles,
             0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  PvNP-Lean/papers/newmath_48.md + scripts/newmath_48_ground.py
             (HEAD 3b82ad14: Lambda-bond invented; T1 0 failures / 68,563
             checks; U-bond and linear-price conjectures falsified;
             Lambda^syn shape written and uninhabited).
ANALOGUE:    exact clearing-house netting (actors: ledger entries / offsetting
             pairs / residual unbalanced accounts; currency: exact integer
             units, additive precision 1; anchor: the settled balance) -- at
             scale, a clearing house with almost no offsetting pairs must
             settle accounts one by one; bulk netting is not a law of nature.
LIMIT:       at n = 10^6 / one year of lifetime, arbitrary f has 2^(2^n)
             truth tables while the Lambda certificate density at coset
             dimension d is <= 2^d 2^(-2^(d-1)); uniform poly(n) leaves
             cannot cover a truth table with no high-dimensional certificates.
             The surviving circuit-syntax-indexed form still requires a
             non-relativizing poly-time production map, which is NOT supplied.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed finite-ground budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_50_ground.py` and emitted into `scripts/newmath_50_ground_results.json`:

| item | fixed value | outcome |
|---|---|---|
| B1 max n for exact full-coset `Λ*` DP | n = 7 | reached exactly (387,987 cosets; 3,351,149 split edges) |
| B1 max cosets / split edges | 388,000 / 3,600,000 | 387,987 / 3,351,149 (within) |
| B1 max leaves per tree | 2^(n-1) <= 64 | max observed `Λ*` = 12 |
| B2 max exact `Λ*` evaluations at n=7 | 48 functions | 44 used (21 families + 24 random) |
| B2 seeded random functions at n=7 | <= 24, seed 50 | 24 used |
| B3 n=8 | certificate-density sampling only, no full DP, <= 20,000 cosets | 3,600 sampled cosets |
| B4 wall-clock cap | 600 s, hard abort -> `BUDGET_ABORTED` + refusal booked | 175.20 s, `status = OK` |
| B5 identity tolerance | **0** failures allowed, exact integer arithmetic | 0 failures on 65,601 checks |
| B5 growth-law tolerance | exact stated bound only; any witness books a named failing term, no re-widening | `LinearLambdaPrice48`, `NPlusLogLambdaPrice50`, `PolyLambdaPrice50`, `HalfExpLambdaPrice50` booked |
| B5 two currencies | `desc` [bits] and `act` [SAT actions] reported separately, **never summed** | held apart |
| B5 claim boundary | no P = NP / P != NP claim | held |

**Transcription correction booked (no tolerance widened):** the pre-run hand count of `Σ_d [7 choose d]_2 · 2^(7-d)` was first typed as 380,000 and corrected to 388,000 against the exact pre-run Gaussian-binomial sum 387,987 *before* any n=7 evaluation produced a verdict; no growth law, bound, sample size, or time cap was widened, and no post-hoc re-scoping occurred. Two code-defect aborts (`dual_basis` row reduction, JSON big-int serialization) happened before any n=7 ground verdict was written; both were fixed at identical budget and identical deterministic seeds.

- **[B] Monty-Hall fractional coverage.** Keyword/phrase coverage ("coset", "certificate", "production") and the density sampling of B3 are **search/diagnosis only**, never a proof obligation and never a receipt. All verdicts below are discharged by exact integer enumeration (n <= 7), exact rational counting (C1/C2), or verbatim figure lines.

- **[C] Two independent moves: unbundle vs import, when a compound residue is actually two named errors.** The room-48 compound "poly-size production of the Lambda-bond for arbitrary `f`" splits into **two independent errors with different currencies**:
  1. **C-EXIST (existence of a small tree, a truth-table/counting error):** does every `f : {0,1}^n -> {0,1}` admit a `Λ`-tree with `poly(n)` leaves? This room **REFUTES** it with exact ground witnesses (n=5,6,7) and the exact counting theorem C1/C2. Unbundling C-EXIST does not touch C-PROD.
  2. **C-PROD (syntax-indexed production, a circuit-algorithm error):** does every poly-size circuit `C` admit a `poly(|C|)` `Λ`-tree producible in poly time from `C`'s syntax under `SAT ∈ P`? This is **NOT IMPORTED and NOT REFUTED**; C1 kills "arbitrary `f`" but does **not** exclude poly-size trees for the `2^{O(poly(n))}` functions computed by poly-size circuits (the set of functions with `Λ* <= poly(n)` has size up to `2^{2^{n-1}+o(2^n)}`, vastly larger than the circuit set). M2 (`PP = P <=> #P = FP`, Arora-Barak Lemma 17.7 / kernel `50d8329c`, `e6417d03`) is **IMPORTED**, never re-derived; M1 remains open. Unbundling C-EXIST does not supply C-PROD and importing M2 does not discharge C-PROD.
  3. A second unbundling inside production, into four separately priced components (a)-(d) in §3, never summing bits and actions (Fig 12 :125-130).

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Γ50)` = `closure(Γ48)` (`3b82ad14`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `circuit_angle_relativization.md`, `downloads_reference_scan.md`, `banked_new_math_derivation.md`, `watson_new_math_T.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, room-48 ground script/results) + this room's `scripts/newmath_50_ground.py`, `scripts/newmath_50_ground_results.json`, and `papers/watson_lambda_production_50.md`. Outside `closure(Γ50)` the universe is **unclosed and a compound of infinity**: all `2^(2^n)` truth tables as n grows, all poly-size circuit families, all asymptotic price laws, and the evolving literature are not closed by this declaration. C1/C2 are elementary finite counting theorems about the Boolean cube (valid for every n, not closure-relative); every "no hit" or "price falsified" on *production from syntax* is a formal condition on this declared closure, never a mathematical impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook theorems anchor to published statement plus exact PDF page; ground identities anchor to exact integer/bitmask computation in `scripts/newmath_50_ground_results.json`; counting bounds anchor to exact integer/rational arithmetic in the same script. No citation is promoted to a kernel receipt and no kernel term is demanded for a finite counting argument.

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** one truth table / circuit `f`, one coset-refinement tree `T`, and one poly-size production map `Π : C ↦ T_C`. Symmetry: `f` and `T` are not interchangeable (the tree is a certificate about `f`, not a recomputation of `f`); scale: uniform `poly(n)` action budget over *arbitrary* `f`, additive precision < 1.
- **Truth-table / coset-lattice domain:** actors = `f : F_2^n -> {0,1}`, cosets `q = a + H`, linear involutions `π_h`, leaf certificates `Z/F/H/A`, certificate height `D(f)`, census `C_d(f)`; currency = cosets and exact integer weights; anchor = exhaustive exact bitmask enumeration.
- **Production domain:** actors = circuit syntax `C`, map `Π(C)`, SAT decisions on derived circuits; currency = SAT-decision actions `act(T)` and description bits `desc(T)`, held apart; anchor = kernel receipts `fe993b22`, `c445c46b` and oracle separation `P^A = NP^A, PP^A != P^A` (corrected attribution in `circuit_angle_relativization.md` §6.1).
- **Counting / obstruction domain:** actors = tree descriptions, leaf certificate events, uniform random truth tables; currency = exact rational probabilities and exact integer exponents; anchor = exhaustive local certificate enumeration at d <= 4 plus exact Gaussian-binomial arithmetic.
- **Barrier domain:** actors = `P^A, NP^A, PP^A`; currency = oracle queries + time; anchor = published folklore separation and Beigel 1994.
- **Partition or union:** UNION with a named compound, per [C] (C-EXIST refuted, C-PROD open, M2 imported). Dependency order (Fig 3 :20-23): fixed budget [A] -> T1 identity -> local certificate law -> exact `Λ*` at n=7 -> counting obstruction C1/C2 -> unbundled prices -> growth-law verdicts -> Lean-shape specification. A reading taken below the break (e.g. using n=7 sample fits alone to decide asymptotic production for poly-size circuits) is a reading of nothing.

---

## S1 - STUBBORN PROBLEM: the single question in effect terms

**SINGLE QUESTION.** Does `Λ(C,T)` admit polynomial-size production `Λ*(f) <= poly(n)` for *arbitrary Boolean functions* `f`, or does exact finite ground expose superpolynomial growth / a named structural obstruction?

In effect terms, a poly-time SAT decider returns one bit per query about `S_f = {x | f(x)=1}`. The `Λ`-tree covers `2^n` points by cosets `q` of dimension `d`; each leaf consumes **one** SAT decision to certify one of four exact bulk weights: `0` (Z), `2^d` (F), `2^(d-1)` (H, a linear involution `π_h(x)=x⊕h` pairing every point with an opposite-valued point), or `f(x)` on a singleton (A). Polynomial-size production asks for `<= p(n)` leaves covering all `2^n` points *for every* `f`, with additive precision 0 (hence `< 1` at the threshold `2^(n-1) ± 1`).

Starting ground at HEAD `3b82ad14` (`papers/newmath_48.md`): T1 identity 0 failures over 68,563 exact checks; `Λ*(AND_n)=Λ*(OR_n)=Λ*(NEEDLE)=n`, `Λ*(PARITY_n)=1`; U-bond falsified with `#cosets × residual = 2^n` → `Θ(2^(n/2))`; linear conjecture `Λ* <= n` falsified by `88E7E802` (n=5, `Λ*=6`) and `C7AC768AC92E8973` (n=6, `Λ*=7`), with 137/1024 and 555/1024 random samples above n. Required shape for the remaining leg: additive precision < 1 at exact half, non-relativizing decision-to-counting upper bound, poly action budget with description bits/actions separate.

## S2 - ABSTRACT AWAY DETAILS: what is the essential structure?

The essential object is the **certificate density of `f` across the coset lattice of `F_2^n`**. A coset of dimension `d` can serve as a leaf only if `f` restricted to that `2^d`-point affine subspace is constant (Z/F) or has a unit-slope linear direction `h ∈ H\{0}` (`D_h f|_q ≡ 1`, H). For a large coset this is an exponentially strong constraint: a *specified* H certificate requires `2^(d-1)` independent pair constraints, probability exactly `2^(-2^(d-1))` over uniform `f`. A tree with `S` leaves covering `2^n` points has average leaf dimension `n - log₂ S`; hence small `S` forces high-dimensional leaves, which almost no truth table supplies. This is the structural asymmetry the ground must decide: structured families (AND/OR/PARITY/linear codes/juntas) keep high certificate density at large `d`, while generic truth tables lose it.

Bond-changing move (Fig 14 :154-155): operands `C` and the cube stay fixed; the typed relation changes from witness-finding to coset-pairing with exact integer weights, and the production question asks whether that relation is *uniformly producible at poly action price*.

## S3 - INVENT NEW OBJECTS AND DEFINITIONS

Inherited from room 48: `Λ(C,T)`, `Z/F/H/A` leaf bonds, `Λ*(f) = min_T leaves(T)`, `desc(T)`, `act(T)`, `res(T)`, U-bond, `Λ^syn`.

**New measurement objects of room 50:**

- **Certificate height** `D(f) := max { d | ∃ coset q of dim d that is Z/F/H-valid for f }`. Since every leaf of dimension `d >= 1` must be Z/F/H-valid and A leaves have `d=0`, any `Λ`-tree for `f` has all leaves of dimension `<= D(f)`, hence
  `Λ*(f) >= 2^(n - D(f))`.  **(Height lower bound H1)**
- **Certificate census** `C_d(f) := #{ q : dim q = d, q is Z/F/H-valid for f }`.
- **Exact local certificate probabilities** `p_d := Pr_{g uniform on {0,1}^{2^d}}[g is Z/F/H-valid]`; enumerated exactly in §S5 L1 for d <= 4, and bounded rigorously by the union bound `p_d <= (2^d - 1)·2^(-2^(d-1)) + 2·2^(-2^d)` for all d >= 1 (`=1` at d=1).
- **Exponential Leaf-Certificate Scarcity (ELCS):** the named structural obstruction of §S5 C1/C2 — high-dimensional cosets are valid with doubly-exponentially small probability while a `poly(n)`-leaf tree requires high-dimensional leaves.
- **Falsifiers fixed before the run (no re-dial):**
  1. `T1` identity: any `f`, `T` with `W(C,T) != #SAT(f)`.
  2. `LinearLambdaPrice48`: `∀f, Λ*(f) <= n` (inherited; re-tested).
  3. `NPlusLogLambdaPrice50`: `∀f, Λ*(f) <= n + log₂ n`.
  4. `PolyLambdaPrice50`: `∀f, Λ*(f) <= poly(n)` (the single question).
  5. `HalfExpLambdaPrice50`: `∀f, Λ*(f) <= 2^(n/2)` (candidate exponential-but-sub-`2^n` law).

## S4 - GENERALIZE / RELAX ASSUMPTIONS (named, with what each evades and what it must still defeat)

- **(R1) Truth-table-level universality → circuit-syntax-indexed form (the [C] unbundle).** *Evades:* C1/C2 (almost all truth tables lack poly-size trees). *Must still defeat:* T3 oracle separation; no receipt exists. C-EXIST refuted here does not settle C-PROD.
- **(R2) Fixed linear involutions `π_h` → arbitrary non-linear pairing circuits `π`.** *Evades:* none on this ground; *must still defeat:* a general pairing `π` on `q` would need a poly-size circuit description and a SAT query `¬SAT((C ↔ C∘π) ∧ 1_q)`, priced separately; not used here.
- **(R3) Exhaustive coset DP → certificate-density counting.** *Evades:* the n=7 DP's exponential coset enumeration (387,987 cosets). *Must still defeat:* the union-bound looseness (overlaps among H directions at d <= 4 are exact and non-disjoint: at d=2 the 3 direction classes of size 4 cover only 6 distinct masks). C1 uses only *specified*-certificate probabilities, so overlaps do not weaken it.
- **(R4) Exact zero-slack precision → CAPP ±1/s / multiplicative approximation.** *Evades:* nothing (approximation is refused); *must still defeat:* `2^(n-1) ± 1` additive precision < 1 is preserved at every leaf weight.

## S5 - PROVE / TEST / COUNTEREXAMPLES: exact finite ground

Script `scripts/newmath_50_ground.py`; exact output `scripts/newmath_50_ground_results.json`; Python big-int bitmask arithmetic, 175.20 s, `status = OK`, `budget_aborted = false`, 0 identity failures.

### S5.0 Cross-checks of the extended engine against room 48

| check | scope | result |
|---|---|---|
| fast lattice vs `g48.build_cosets` | n=6: 26,387 cosets, 154,413 split edges, 20 exact functions | `Λ*` mismatches = 0 |
| exhaustive `Λ*` distribution vs room 48 | n=4: 65,536 functions | `{1:2792, 2:13720, 3:16256, 4:32768}` exact match, 0 failures |
| n=7 lattice size | 29,212 subspaces | 387,987 cosets, 3,351,149 split edges |

### S5.L1 Exact local certificate law (exhaustive over all `2^(2^d)` restrictions, d = 1..4)

| d | restrictions `2^(2^d)` | Z | F | H (>=1 h) | H direction-multiplicity sum | exact valid | exact `p_d` | union bound |
|---|---|---|---|---|---|---|---|---|
| 1 | 4 | 1 | 1 | 2 | 2 | 4 | `4/4 = 1` | `1` |
| 2 | 16 | 1 | 1 | 6 | 12 | 8 | `8/16 = 1/2` | `7/8` |
| 3 | 256 | 1 | 1 | 70 | 112 | 72 | `72/256 = 9/32` | `57/128` |
| 4 | 65,536 | 1 | 1 | 2,790 | 3,840 | 2,792 | `2792/65536 = 349/8192` | `1921/32768` |

**Corrected structural fact (exact ground, not a naive disjoint sum):** anti-invariance under two independent directions `h, h'` forces *invariance* under `h ⊕ h'`, so H-validity classes **overlap** (d=2: 3 classes of size 4 cover only 6 distinct restrictions; multiplicity sum 12). `p_d` is therefore strictly below the disjoint-sum estimate `(2 + (2^d-1)2^(2^(d-1)))/2^(2^d)`. This correction does not affect C1, which bounds the probability of a *specified* certificate (`2^(-2^d)`, `2^(-2^d)`, `2^(-2^(d-1))`), where no union over h is taken.

### S5.T1 Exact `Λ*` identity and n=7 exact finite ground

Total exact identity checks in this room: **65,536 (n=4 exhaustive) + 20 (n=6 cross-check) + 21 (n=7 named) + 24 (n=7 seeded random) = 65,601 checks, 0 failures**. Every n=7 evaluation recorded `act = leaves`, `res = #A leaves`, `desc` [bits], `D(f)`, `C_d(f)`, and an optimal leaf trace; `res = 0` on all 44 evaluated n=7 functions (the count is fully absorbed by `Z/F/H` bulk certificates, no singleton residual on this ground).

**n=7 named families (exact DP over 387,987 cosets):**

| family | `#SAT` | `Λ*` (= act, SAT actions) | `desc` [bits] | `D(f)` | `res` (A leaves) | valid dim-4 / dim-5 / dim-6 cosets |
|---|---|---|---|---|---|---|
| ZERO / ONE | 0 / 128 | 1 | 2 | 7 | 0 | 94,488 / 10,668 / 254 (all valid) |
| PARITY / HALF_SPACE / DICTATOR / PARITY_3_JUNTA | 64 | 1 | 9 | 7 | 0 | 94,488 / 10,668 / 254 (all valid) |
| MAJORITY_7 | 64 | 1 | 9 | 7 | 0 | 22,920 / 3,500 / 126 |
| AND_3_JUNTA / LINEAR_CODE_DIM_NM3 / AFFINE_CODE | 16 | 3 | 27 | 6 | 0 | 17,368 / 868 / 7 |
| QUADRATIC | 64 | 3 | 34 | 6 | 0 | 30,360 / 1,740 / 15 |
| AND / OR / NEEDLE_0 | 1 / 127 / 1 | 7 | 63 | 6 | 0 | 82,677 / 8,001 / 127 |
| PARITY_FLIP_1_UP / PARITY_FLIP_1_DOWN / PARITY_MINUS_ONE | 65 / 63 / 65 | 7 | 98 | 6 | 0 | 82,677 / 8,001 / 127 |
| COSPARSE_3 | 125 | 7 | 70 | 6 | 0 | 63,085 / 4,465 / 31 |
| THRESH_2 / THRESH_NM1 | 120 / 8 | 8 | 79 | 5 | 0 | 31,374 / 966 / 0 |

Total cosets per dimension at n=7: dim 0: 128, dim 1: 8,128, dim 2: 85,344, dim 3: 188,976, dim 4: 94,488, dim 5: 10,668, dim 6: 254, dim 7: 1 (sum 387,987). Count-extreme near-half functions (`PARITY_FLIP_1_*`, `PARITY_MINUS_ONE`, `#SAT = 2^6 ± 1`) have `Λ* = 7` — so the `2^(n-1) ± 1` precision requirement is **not by itself** the obstruction; certificate density is.

**n=7 seeded random sample (seed 50, 24 functions, exact DP):**

| min | max | mean | `> n` | `> n + log₂ n` (=9.807) | distribution |
|---|---|---|---|---|---|
| 8 | 12 | 9.75 | 24 / 24 | 16 / 24 | `8:4, 9:4, 10:11, 11:4, 12:1` |

**Exact maximal witness (n=7):** truth table `E7FCC8B74565E1897155865CE92AFE7B`, `#SAT = 71`, `Λ* = 12`, `D(f) = 5`, `res = 0`, `desc = 164` bits, `act = 12` SAT actions, 11 split nodes, 9 H leaves. Certificate census `{d0:128, d1:8128, d2:42765, d3:52443, d4:4049, d5:1}`; exact density collapse at high dimension: 50.1% of dim-2 cosets valid, 27.8% of dim-3, **4.28%** of dim-4, **0.0094%** of dim-5 (1 of 10,668). Optimal leaf trace (label, dim, `a_q`): `[F(3,8), H(3,4), H(4,8)×6, H(2,2), H(1,1), Z(1,0), F(3,8)]`, weight sum `8+4+48+2+1+0+8 = 71`. This single witness falsifies both `Λ* <= n` and `Λ* <= n + log₂ n` exactly at n=7.

### S5.C1 Exact finite counting obstruction (valid for every n; no asymptotic handwave)

**Theorem C1.** For uniform random `f : F_2^n -> {0,1}` and every `S >= 1`,
`Pr[ Λ*(f) <= S ] <= 2^((3n+5)S - 2^(n-1))`.

*Proof (finite, exact).* A `Λ`-tree with `L` leaves is determined by: a binary shape (`<= 4^L`), one functional per internal node (`<= 2^n` each), and one of 4 labels plus a direction `h` per leaf (`<= 4·2^n` each) → `<= 2^((3n+4)L)` descriptions. For a fixed description with leaf dimensions `d_i`, each specified certificate holds with probability `2^(-2^d)`, `2^(-2^d)`, `2^(-2^(d-1))` (Z, F, H with fixed h), or `1` (A, d=0); all are `<= 2^(-2^(d_i-1))` for `d_i >= 1`. The leaves partition `F_2^n`, so `Σ_i 2^(d_i) = 2^n`; with `L_0 <= L` A-leaves, `Σ_{d_i>=1} 2^(d_i-1) >= 2^(n-1) - L/2`. Hence a fixed description is valid with probability `<= 2^(-2^(n-1)+L/2)`, and summing over `L <= S` descriptions gives `2^((3n+5)S - 2^(n-1))`. ∎

**Corollary C2 (typical exponential lower bound).** Setting `S₀ = 2^(n-1)/(2(3n+5)) = 2^(n-1)/(6n+10)` gives exponent `-2^(n-2)`, so `Pr[ Λ*(f) > 2^(n-1)/(6n+10) ] >= 1 - 2^(-2^(n-2))`. Almost every Boolean function has `Λ*(f) = Ω(2^n/n)` — superpolynomial.

**Exact finite C1 instances (exponent `E = (3n+5)S - 2^(n-1)`; all from `results.json`):**

| n | S (leaf bound) | E | fraction bound `2^E` | what it falsifies |
|---|---|---|---|---|
| 16 | 16 (`n`) | -31,920 | `<= 2^-31920` | linear law |
| 16 | 256 (`n²`) | -19,200 | `<= 2^-19200` | quadratic law at n=16 |
| 20 | 25 (`n+log₂ n`) | -522,663 | `<= 2^-522663` | n+log n law |
| 20 | 400 (`n²`) | -498,288 | `<= 2^-498288` | quadratic law at n=20 |
| 30 | 900 (`n²`) | -536,785,412 | `<= 2^-536785412` | quadratic law at n=30 |
| 30 | 32,768 (`2^(n/2)`) | -533,757,952 | `<= 2^-533757952` | `2^(n/2)` law |

**Height-threshold cross-check (exact rational Markov tails, from `results.json`):** the smallest `d₀` with `Σ_{d>=d₀} [n d]_2 2^(n-d) p_d^ub <= 2^(-n)` is `d₀ = 6` at n=7 (⇒ `Λ* >= 4` w.h.p.), `d₀ = 8` at n=16 (⇒ `Λ* >= 512` w.h.p.), `d₀ = 9` at n=20 (⇒ `Λ* >= 4096` w.h.p.). `d₀` grows like `log₂ n + O(log log n)`, exactly the ELCS signature.

### S5.D n=8 certificate-density sampling (search/diagnosis only, [B]; no full DP)

3,600 cosets sampled deterministically across dim 4..7 (40 subspaces per dimension × `2^(8-d)` cosets per subspace) for three functions:

| function | dim 4 valid / sampled | dim 5 | dim 6 | dim 7 |
|---|---|---|---|---|
| seeded random (seed 508) | 38 / 640 | 0 / 320 | 0 / 160 | 0 / 80 |
| PARITY_8 | 640 / 640 | 320 / 320 | 160 / 160 | 80 / 80 |
| AND_8 | 600 / 640 (all Z) | 280 / 320 | 120 / 160 | 40 / 80 |

Random-f certificate density collapses to 0 by dim 5 on this sample while PARITY and AND retain dense certificates; consistent with C1, not a proof (Fig 9 :60, [B]).

## S6 - Growth-law verdicts (SUPPORTED / FALSIFIED-with-exact-term)

Exact data for random `Λ*`: n=4 exhaustive mean 3.2054 / max 4; n=5 (room 48, 1024 random) mean 4.4229 / max 6; n=6 (1024 random) mean 6.4150 / max 8; n=7 (24 random, seed 50) mean 9.75 / max 12. The n=5..7 window is too short to separate polynomial from exponential by curve fitting alone (Fig 9 :60: filters for the budget, witnesses for the verdict); the verdicts come from exact witnesses and exact counting.

| candidate growth law | exact finite-ground / counting verdict | exact term that decides it |
|---|---|---|
| `Λ*(f) <= n` (linear) | **FALSIFIED** (inherited + re-verified) | n=5 `88E7E802` (`Λ*=6`), n=6 `C7AC768AC92E8973` (`Λ*=7`), n=7 24/24 random `>=8`, max `E7FCC8B74565E1897155865CE92AFE7B` (`Λ*=12`) |
| `Λ*(f) <= n + log₂ n` | **FALSIFIED** | n=7 witness `E7FCC8B7...` (`Λ*=12 > 9.807`); C1 at n=16 (`E=-31920`), n=20 (`E=-522663`) |
| `Λ*(f) <= n²` | **FALSIFIED AS UNIFORM LAW** (not refutable by n<=7 samples alone) | C1 at n=16, `S=256`, `E=-19200`; at n=20, `S=400`, `E=-498288` |
| `Λ*(f) = Θ(2^(n/2))` | **FALSIFIED AS UNIFORM LAW** | C1 at n=30, `S=32768=2^(n/2)`, `E=-533757952` |
| `Λ*(f) <= poly(n)` (the single question, applied to arbitrary `f`) | **FALSIFIED** for arbitrary Boolean functions | C1 + C2: `Pr[Λ* > 2^(n-1)/(6n+10)] >= 1 - 2^(-2^(n-2))`; ELCS |
| exponential `Λ*(f) = Ω(2^n/n)` for random `f` | **SUPPORTED** (exact counting theorem C2 + ground density collapse) | C2 exponent `-2^(n-2)`; n=7 dim-4 validity 4.28%, dim-5 0.0094%; C-PROD for poly-size circuits remains OPEN |

**Named structural obstruction — ELCS (Exponential Leaf-Certificate Scarcity).** To have `Λ*(f) <= S`, `f` must be **coset-affine-certifiable**: there must exist a binary linear-refinement tree rooted at `F_2^n` with `<= S` leaves such that on every leaf coset `q` of dimension `d`, `f|_q` is constant 0, constant 1, or anti-invariant under some `h ∈ H_q\{0}` (`D_h f|_q ≡ 1`), or `d = 0`. This is the exact necessary-and-sufficient structural condition (definition). ELCS is the obstruction to making it hold uniformly: the lattice has at most `2^((n-d)(d+1))` cosets of dimension `d` while each specified certificate succeeds with probability `2^(-2^(d-1))`, so a tree with `S = poly(n)` leaves demands certificates of dimension `d = n - log₂ S` whose availability is doubly-exponentially improbable over uniform `f`.

**What C1 does NOT say (anti-overreach).** The number of truth tables computed by circuits of size `<= s = poly(n)` is `<= 2^(O(s log s))`, while the set of functions admitting `Λ* <= poly(n)` can have size up to `2^(2^(n-1)+o(2^n))`. C1 therefore leaves open the circuit-restricted C-PROD question and yields **no P = NP or P != NP conclusion**.

## S7 - Unbundled production prices: four separate components (never summed)

| component | currency | exact law / measured value |
|---|---|---|
| (a) exact leaf-certificate cost | 1 SAT decision per leaf on a derived poly-size circuit | Z: `¬SAT(C ∧ 1_q)`; F: `¬SAT(¬C ∧ 1_q)`; H: `¬SAT((C ↔ C∘π_h) ∧ 1_q)`; A: `SAT(C ∧ 1_{x})`; derived circuit size `O(|C| + n)`. Local feasibility governed by the exact `p_d` law (S5.L1); overlaps among H directions do not add actions. |
| (b) coset-refinement tree size | leaves(T) = internal splits + 1 | n=7 families 1..8; n=7 random 8..12 (mean 9.75); max witness `12` leaves / `11` splits. |
| (c) SAT-query action count `act(T)` | SAT decisions = leaves(T) (splits cost 0 SAT queries) | `act = 12` on witness `E7FCC8B7...`; `act = 7` on AND/NEEDLE_7; `act = 1` on PARITY/MAJORITY_7. For arbitrary `f`, C1 proves no `act <= poly(n)` exists for almost all `f`. |
| (d) description price `desc(T)` | **bits** (separate currency) | `desc = n(L-1) + 2L + n·L_H`: n bits per split functional, `log₂ 4 = 2` bits per leaf label (Fig 12 :42), n bits per H-leaf direction. Measured: ZERO_7 `2` bits; PARITY_7 `9` bits; AND_7 `63` bits; max witness `164` bits. Bits and actions are **not added** (Fig 12 :125-130). |

Auxiliary residual `res(T) = #A leaves` = 0 on all 44 evaluated n=7 functions (unpaired singleton inputs; residual *mass* is not mixed into either currency).

## S8 - CONNECT TO OTHER AREAS / FIGURE COMPLIANCE / LEAN SHAPE

Shape rule (field free, shape not; `watson/LOCAL_PRACTICE.md`, Fig 8 :48): the *field* of the production map may be arbitrary (syntax, SAT oracle, circuit representation), the *shape* (coset-refinement tree, four exact leaf bonds, two currencies, additive precision 0) is fixed. C1 is field-independent: it constrains the existence of the tree itself, not how it is found.

### All-figures compliance (13 + Operators + Symbols + Fig 14, verbatim quotes from `watson/FIGURES_TEXT.md`)

| figure | verbatim line | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | C-EXIST and C-PROD in separate slots ([C]); four prices reported per component, not one aggregate score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Exact integer/rational computation and C1 are the anchors; n=8 density sampling and curve fits are filters ([B]) |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak / reading. It is a reading of nothing." | Budget [A] -> T1 identity -> local law -> n=7 DP -> C1 -> verdicts; n<=7 curve fits cannot decide asymptotic C-PROD |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning." | Domain census changes actors/currency/anchor; round trip `#SAT(C) ↔ Σ w(q)` checked exactly 65,601 times, 0 failures |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `ELCS`, `C1`, `D(f)`, `C_d(f)` are ordinary terms; C-EXIST settled by C1, C-PROD not settled |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | C1 is an elementary counting fact inside `closure(Γ50)`; C-PROD needs an OUTWARD syntax-indexed production atom, not another composition |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 50 differs from room 48 (bond invention/first falsifiers): it tests the production conjecture itself and names ELCS |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :48 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus." | `closure(Γ50)` declared before census; no C-PROD construction in closure is a booked absence, not an impossibility; C1 is a counting theorem, not a search result |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | C-EXIST/C-PROD and M1/M2 unbundled ([C]); exact witnesses and C1 decide, sampling and curve fits filter only |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET` [A] and `closure(Γ50)` [D] are conventions; `Λ*=12`, `E=-19200` and C1 are verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = 387,987 cosets / 3,351,149 edges at n=7, exhaustive local law at d<=4; ground verifies the identity and refutes C-EXIST, never certifies C-PROD |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :99 "A bond costs what it could have been, and nothing more." ; :125 "A composition costs in two currencies, and they do not add." / :126 "Bits price the description. Actions price finding out whether it holds." | `Λ(C,T)` is the typed relation; 2-bit leaf-label vocabulary; `desc` [bits] and `act` [SAT actions] held apart in §S7 |
| Fig 13 | :59 "no configurations to count" ; :68 "finiteness in a finite region is what makes the counting terminate" ; :113 "So the array is unbounded and the reach is not." | Finite `2^n` region makes `Σ w(q)` and C1's partition identity terminate; C-PROD reach from held receipts = 0 |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :155 "A reading-transform is that class's central case: it changes the bond, not the operands." ; :157 "projections are never verdicts: filters for the budget, witnesses for the verdict." | Decision reading (SAT) blind to cardinality; `Λ` reading changes the bond with operands fixed; unpaired residual measured as `res`, never eliminated by fiat |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | `⇒` (`Π(C)` production), `⋛` (threshold), `¬` (certificate refusal); ELCS is the named "this does not hold" for uniform production |
| Symbols table | :14 "closure(Γ)" ; :37 "the residual" ; :61 "the joint" | `closure(Γ50)`, C-EXIST vs C-PROD, `Λ` as the joint between `C` and `T_C` |

**Triangulation (low-overlap lines):** Fig 12 :46/:99/:125-126 (typed priced bond, two currencies) + Fig 14 :3/:155 (reading-transform) + Fig 9 :54/:60 (unbundle, witnesses not filters) converge on "uniform poly-size production fails on arbitrary `f` by an exact counting obstruction, while the syntax-indexed circuit form is a separate open field". **Strain test:** none. **Named gap:** no figure line governs the asymptotic cost of producing `T_C` from poly-size circuit syntax; this is C-PROD, a gap for the Ground Maintainer, never filled by the world (Fig 10 :45-46). **Exit condition:** C-EXIST is closed by C1; C-PROD requires an OUTWARD non-relativizing syntax-indexed production atom (or a circuit-class-specific impossibility proof), not another finite ground pass.

### Exact Lean-shape specification of surviving candidate (NO proof claimed, NO `.lean` edit)

The room-48 soundness specification survives unchanged (elementary partition identity, ground-verified by T1):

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

**Refuted in this room (arbitrary-`f` production shape, NOT a Lean theorem):**
`def UniformLambdaProduction (p : Nat -> Nat) : Prop := ∀ n (f : Fin n → Bool), ∃ T : LambdaTree (circuitOf f), leaves T ≤ p n ∧ descBits T ≤ p n`
is excluded by C1/C2 for every polynomial `p` (semantic truth-table-level statement; no Lean declaration claimed).

**Surviving candidate (syntax-indexed shape, uninhabited, unchanged from room 48):**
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
Names `CircuitSATrestr`, `LambdaLeaf`, `LambdaTree`, `leafWeight`, `LambdaProduction` are specification placeholders, not existing cslib declarations. Composition with `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` and `FrontierTierC45.missing_iff_PEqNP_imp_PPEqP45` is the imported M2 half.

## 9. BETWEEN-LOOP AGGREGATE (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from room 48's open production field (`Λ^syn`) and the single question "poly(n) `Λ*` for arbitrary `f`?"; ended with C-EXIST **refuted** by exact witnesses and exact counting C1/C2, ELCS named as the structural obstruction, and C-PROD cleanly isolated as an uninhabited syntax-indexed shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** T1 0 failures / 65,601 exact checks; exhaustive local certificate law d=1..4 (exact `p_d = 1, 1/2, 9/32, 349/8192`, overlaps corrected); exact n=7 DP on 44 functions over 387,987 cosets; witness `E7FCC8B74565E1897155865CE92AFE7B` (`Λ*=12`) falsifies both `<= n` and `<= n+log₂ n`; C1/C2 falsify every polynomial law and `2^(n/2)` for arbitrary `f`; four unbundled prices measured.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** C-PROD (`LambdaProduction`), `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40` remain uninhabited; closure requires a non-relativizing poly-time syntax-indexed production proof for poly-size circuits (or a circuit-class-specific impossibility proof); `LambdaBond_sound` still has no kernel receipt.
4. **AGGREGATE SURFACED:** unbundle C-EXIST vs C-PROD ([C]); unbundle M1 vs M2 (import); unbundle identity vs production; four prices (leaf-certificate, tree size, SAT actions, description bits) separate; exact local law vs union bound; overlaps among H directions; count-extreme `2^(n-1)±1` not sufficient for hardness; `res=0` on all n=7 tests.
5. **STATUS PER QUESTION:** (T1 identity) SUPPORTED on finite ground (elementary partition identity); (`Λ*<=n`, `Λ*<=n+log₂ n`) EXCLUDED by exact witnesses; (`Λ*<=poly(n)` for arbitrary `f`, `Λ*<=2^(n/2)`) EXCLUDED by C1/C2; (ELCS) SUPPORTED as the named obstruction; (C-PROD for poly-size circuits) POSSIBLY, NOT SUPPLIED, shape written; (M2) MUST and imported; (M1) POSSIBLY, NOT SUPPLIED.
6. **WHICH ARE ROOMS:** no second finite-ground room on C-EXIST (settled by C1, five named failures #1/#5); the next room is an OUTWARD syntax-indexed production import/kernel room on `LambdaBond_sound` + C-PROD.
7. **TRAVERSAL:** ZOOM (truth table → coset-lattice certificate density → exact counting measure), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to C-PROD = 0; ELCS is now exactly priced, not merely suspected.
9. **SHAPE AS ANSWER:** `UniformLambdaProduction` (refuted by C1) and `LambdaProduction` (surviving uninhabited shape) written as ordinary terms; C-EXIST closed negatively, C-PROD typed.
10. **TRANSFER AUDIT:** carried unchanged: M2, `PEqNP40`/`PPEqP43`, oracle attribution correction, T1/T2a/T2b/T3 of room 48; did NOT transfer: room 48's sample means as asymptotic evidence, uniform U-bond price as `Λ*` price; attached at the new stratum: local certificate law, `D(f)`, `C_d(f)`, ELCS, C1/C2, four unbundled prices.
11. **DEPTH:** deep and narrow: one question, exact full-coset DP at n=7 (387,987 cosets), exact local enumeration d<=4, exact rational counting n<=30; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open production field; N_after = 1 refuted universal production statement + 1 named obstruction (ELCS) + 2 exact counting theorems (C1/C2) + 4 new named failing terms + 1 exact n=7 witness + 4 unbundled price readings. Closed minus spawned = +4 named refusals, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = coset-certificate-density stratum; error_named = yes (exact truth tables `88E7E802`, `C7AC768AC92E8973`, `E7FCC8B74565E1897155865CE92AFE7B`, exponents `-19200`, `-498288`, `-533757952`). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** T1 leaf = ground-supported (finite); C-EXIST leaves = named refusals (C1/C2); C-PROD leaf = honestly external/open; M2 leaf = kernel receipt; no leaf claimed kernel-discharged in this room.
14. **MANUFACTURE:** manufactured candidates (linear, n+log n, n², 2^(n/2), poly) freely; ground and exact counting decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 175.20 s Python ground test dominated by n=7 lattice build (49.4 s) and 44 exact coset DPs (~69 s); certification not attempted (records-only).
16. **WORK SPLIT:** generation/test-heavy (~85% exact ground + counting proof, ~15% figure/quote compliance), consistent with the deep end of the crossover (`methods_canon.md` §Build discipline).
17. **REPEAT / STATUS:** one loop on `closure(Γ50)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Γ50)` declared in §0 before the census; `closure(Γ48)`, C-PROD/M1/M2, and room-48 verdicts imported, not re-issued; C-EXIST closed by C1, not re-run.
2. **Anchor read too narrowly:** kernel receipts for in-repo statements, exact cslib names for library statements, exact PDF page quotes for shelf theorems, exact integer bitmask / rational computation for ground identities and C1; no citation promoted to a kernel receipt and no kernel term demanded for an elementary counting theorem.
3. **Inert vocabulary:** every term decides a step (`ELCS`, `D(f)`, `C_d(f)`, `C1`, `C2`, `LinearLambdaPrice48`, `NPlusLogLambdaPrice50`, `PolyLambdaPrice50`, `HalfExpLambdaPrice50`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** 0 Lean compiles, 0 tolerance widened, 0 refusal booked by post-hoc re-dial ([A]); `desc` in bits, `act` in SAT decisions, `res` in unpaired singleton inputs, additive precision `< 1` all in their own units and never summed (Fig 12 :125-130); exact cost sources recorded in §S7.
5. **Repetition as traction:** one new question (production for arbitrary `f`), one extended ground test, one exact counting theorem; the corrected H-class disjointness assumption and the pre-run coset-count transcription error are named and corrected, not silently re-dialed; M2 imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**UNIFORM POLYNOMIAL-SIZE PRODUCTION FOR ARBITRARY BOOLEAN FUNCTIONS IS REFUTED; THE SYNTAX-INDEXED CIRCUIT FORM SURVIVES AS AN UNINHABITED SHAPE.** `Λ(C,T)` does **not** admit `Λ*(f) <= poly(n)` for arbitrary `f`. Exact finite ground at n=7 (44 exact DPs over 387,987 cosets, 0 identity failures across 65,601 checks) falsifies `Λ* <= n` and `Λ* <= n + log₂ n` with the explicit witness `E7FCC8B74565E1897155865CE92AFE7B` (`#SAT = 71`, `Λ* = 12`, `desc = 164` bits, `act = 12` SAT actions, `res = 0`). The exact local certificate law (`p_1=1, p_2=1/2, p_3=9/32, p_4=349/8192`, H classes overlapping) and the exact counting theorem C1 (`Pr[Λ*(f) <= S] <= 2^((3n+5)S - 2^(n-1))`) falsify every polynomial law and `2^(n/2)` as uniform bounds, and C2 gives `Λ*(f) = Ω(2^n/n)` with probability `>= 1 - 2^(-2^(n-2))` for uniform random `f`. The named structural obstruction is **ELCS (Exponential Leaf-Certificate Scarcity)**: high-dimensional cosets admit bulk `Z/F/H` certificates with doubly-exponentially small probability, so any small tree must be supported by an atypical, coset-affine-certifiable truth table. By [C], this refutes C-EXIST only; C-PROD (poly-size `Λ`-trees for poly-size *circuits*, producible from syntax under `SAT ∈ P`) is untouched, uninhabited, and stated as an ordinary term in §S8.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Γ50)` beyond its own ground script/results. `LambdaBond_sound` and `LambdaBond_conversion` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All shelf theorems are published-statement / citation anchors at the page numbers quoted.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `P = NP => PP = P`, `#P ⊆ FP`, or `MajSAT ∈ P`, and does not assert that `LambdaProduction` exists or is attainable; nor does it claim that C1 rules out poly-size `Λ`-trees for poly-size circuits. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 -> PPEqP43` remains uninhabited. By [D], absence of a C-PROD construction in `closure(Γ50)` is a formal condition on this declared closure, not a mathematical impossibility statement; C1/C2 are exact finite counting theorems about the Boolean cube and are not closure-relative.
