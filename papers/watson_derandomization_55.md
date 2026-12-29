# WATSON ROOM 55: hitting-set / PRG derandomization of `PP` (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file, `scripts/newmath_55_ground.py`, and its exact output `scripts/newmath_55_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     if at least one polynomial-time hitting-set / pseudorandom-generator
             mechanism converts PEqNP40 (CircuitSAT in P) into MajCircuitSAT in P
             (PPEqP43) at additive precision < 1 at the exact half, as certified
             by the decisive shadow test and exact finite ground, then name the
             surviving mechanism and its exact unpaid residual; if every
             relativizing derandomization is REFUTED by the shadow test, every
             hardness-premise instantiation has SUPPORT = 0, and every concrete
             small-image hitting set or generator fails additive precision < 1
             at half/plus/minus or on its exact MajLaw falsifier, then book the
             named REFUTED / OUT-OF-REACH / INERTNESS settlements and leave
             PEqNP_imp_PPEqP45 uninhabited (A != B: different acts, so the
             ground test was run). SUPPORT x REACHABILITY x NOVELTY is evaluated
             BEFORE minting; any zero factor forces INERTNESS-<name>55 and mints
             NO candidate for that item.
HOURS:       one records-only derivation + one exact Python ground test
             (0.441 s wall clock; 65,805 exhaustive proper hitting sets over
             m in {2,3,4} with 65,805 constructive MajLaw falsifiers and 0 law
             violations; 65,808 full-cube subset sweeps and 26,431 minimal-hitter
             TRUE-S checks; 35 exact circuit
             instances over n in 4..8; 25 generator runs / 175 generator-instance
             evaluations; 116 additive-precision failures, 19 majority-sign
             failures, 19 adversarial falsifiers, 10 exact GF(2) linear parity
             discriminators, 0 identity failures). 0 Lean compiles, 0 wrapper
             calls, 0 kernel receipts.
PRIOR CASE:  HEAD b51b6249: p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF !=
             NP encCNF; Lemma 17.7 PP = P <=> #P = FP kernel-checked
             (50d8329c, e6417d03); papers/circuit_angle_relativization.md
             (CROSSES = 0 across 9 named candidates; exact circuit phrasing;
             §6.1-6.2 BGS attribution disagreement); papers/watson_candidate_46.md
             (3 candidates REFUTED; standing falsifier q > 2^(n-1) for
             relative-error approximation at count 2^(n-1));
             papers/watson_algorithmic_method_53.md (CROSSES = 0, 4 code-
             inspection candidates settled); papers/watson_short_proofs_54.md
             (CROSSES = 0, 4 proof-system candidates settled, q1/q2 bars,
             desc_C convention); papers/newmath_49.md (priced spec U49 = (A49, B49));
             cslib-frontier pinned rev 4e3058677529fddd9cbef66184387b976c00e4b0
             (seedDecider, BPP.Derandomization, HardnessTradeoffs,
             TargetedHSGRefutation, CircuitHardnessToHittingSet);
             direction (4) PP subseteq P^NP shadow-refused.
ANALOGUE:    a key that opens one lock (a poly-time CircuitSAT decider) is not a
             seed that deterministically weighs every majority vote (actors =
             SAT decider / hitting set or generator seed / PP verifier's exact
             half; currency = hitting-set size [strings], seed length [bits],
             evaluation actions [actions], additive precision [count units], all
             four separate and never summed; anchor = exhaustive 2^m hitting-set
             law and exact 2^n truth tables). Monty-Hall fractional coverage is
             search only ([B]).
LIMIT:       closure(Gamma55) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every finite-ground settlement below is a formal condition on this
             declared closure and fixed budget, never an impossibility proof for
             arbitrary polynomial-size circuits, generators, or verifiers. No
             crossing atom is supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_55_ground.py` and emitted verbatim into `scripts/newmath_55_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 exhaustive hitting-set law | `m ∈ {2,3,4}`; every `H ⊆ {0,1}^m` (`2^(2^m)` subsets: 16, 256, 65536), constructive `MajLaw`/`HitLaw` falsifier per proper `H`, complete `2^m`-subset sweep for `H = U` and for a minimal `HitLaw` `H` | 65,805 proper `H` checked, 65,805 MajLaw witnesses verified, 26,431 HitLaw witnesses verified, 65,808 complete `S`-sweeps for `H = U` + 26,431 TRUE-`S` checks for the minimal hitter, **0 law violations** |
| B2 exact circuit ground | `n ≤ 8`; `n ∈ {4,5,6,7,8}`; 3 named families (`half`, `plus`, `minus`) + 4 fixed single-flip positions `x* ∈ {0, 1, 2^(n-2), 2^n-1}`; ≤ 7 per n | 7 used at every n; 35 total; `2^n = 16..256`; 0 count-identity failures |
| B3 fixed linear action/size bars | `q1(d) = 8*d + 32` (carried bar, rooms 46/53/54) and `q2(d) = 2*d + 8` (tighter a-priori bar, room 54); `d = desc_C` in the room-46/53/54 convention `3 + Σ_gates(3 + 2⌈log₂(n+g+1)⌉)` | both reported; never re-widened, neither coefficient tuned after any number |
| B4 fixed generator/hitting-set families | 5 declared before the run: `H_full` (seed `n`), `H_half` (seed `n−1`), `H_lin` (seed `⌈log₂ n⌉+1`, `M[i][j] =` bit `j` of `i`), `H_aff_parity` and `H_aff_quad` (seed `2u`, `u = ⌈log₂(n+1)⌉`, GF(2^u) affine design with irreducible polynomials `x³+x+1` / `x⁴+x+1`, `g(z) = parity(z)` resp. `parity(z) XOR bit0(z)·bit1(z)`) | 5 × 5 = 25 generator runs, 175 generator-instance evaluations; no family added or seed length re-dialed |
| B5 adversarial falsifier policy | for every generator image `H`, construct the exact `MajLaw` falsifier (`|H| ≤ 2^(n−1)−1`: `S ⊆ U\H` of size `2^(n−1)+1`; `2^(n−1) ≤ |H| ≤ 2^n−1`: `T ⊆ H` of size `2^(n−1)`); `H = U` unique survivor | 19 adversarial falsifiers constructed and verified; 10 exact GF(2) linear parity discriminators |
| B6 wall-clock cap | 300 s, hard abort → `BUDGET_ABORTED` + refusal booked | 0.441 s, `status = OK`, `budget_aborted = false` |
| B7(i) identity tolerance | **0** failures allowed, exact integer and rational arithmetic | 0 failures on 35 count identities, 65,805 MajLaw witnesses, 65,808 full-cube subset sweeps + 26,431 minimal-hitter TRUE-S checks, 175 generator-instance evaluations |
| B7(ii) precision | strict majority `2^n < 2 * count` at `count ∈ {2^(n-1)-1, 2^(n-1), 2^(n-1)+1}`; additive precision `< 1` | held |
| B7(iii) refusals booked before the run | (i) relative-error / multiplicative approximation (Stockmeyer, `q > 2^(n−1)`) is not additive precision `< 1`; (ii) a bounded-error `BPP`/`PromiseBPP` seed-decider or targeted-HSG theorem is not an unbounded-error `PP` decider; (iii) an `FP^NP` hitting-set search that only simulates oracle access is REFUTED by S1/S2; (iv) `E`-hardness for NW/IW PRGs is not supplied by `P = NP`; (v) finite ground is not an asymptotic proof or kernel receipt; (vi) restricted-generator / small-n success is not a uniform construction; (vii) an adversarially chosen accepting set `S` is a truth-table certificate, not a small-circuit lower bound outside this closure; (viii) no sliderule re-widening after any number | all enforced |
| B7(iv) four separate prices | `(a) hitting_set_size` [strings], `(b) seed_length` [bits], `(c) evaluation_actions` [actions], `(d) additive_precision` [count units / majority sign] reported in separate columns, **never summed** (Fig 12 :125-130) | held apart |
| B7(v) claim boundary | no P = NP / no P != NP claim | held |

**Code-defect disclosure at identical budget ([A]).** Two defects in the finite-ground script were corrected before the first results JSON was emitted, at **identical budget, identical families, identical generators, identical bars, identical tolerances**: (1) `H_lin` initially formed the output string over `2^n` coordinates instead of `n`, producing out-of-range bit indices; corrected to `range(n)`; (2) `exhaustive_hitting_set_law` initially swept `N+1` subset masks over a universe of `N = 2^m` elements instead of `2^N` masks, undercounting the complete `S`-sweeps; corrected to `range(1 << N)`. No `m`, `n`, `q1`, `q2`, wall cap, seed length, generator polynomial, or tolerance was widened or re-dialed.

- **[B] Monty-Hall fractional coverage.** The 4 single-flip positions per n and the adversarial-falsifier search are fixed search/selection diagnostics used to locate discriminating instances, not proof obligations and not receipts. All settlements below are discharged by exact exhaustive subset laws, exact integer/rational count identities, exact GF(2) linear-algebra witnesses, exact bar comparisons, or verbatim published theorem statements.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "derandomize `PP` with a hitting set / PRG from `P = NP`" splits into two named errors with different currencies, separated before minting:
  1. **M1 (open, non-relativizing upper-bound bond):** `PEqNP40 → PPEqP43`, i.e. `CircuitSAT ∈ P (encCircuit 1) ⇒ MajCircuitSAT ∈ P (encCircuit 1)` at additive precision `< 1` at exact half over arbitrary polynomial-size circuits. This room manufactures hitting-set / PRG candidates for M1 only.
  2. **M2 (settled, relativizing hub):** `PP = P ⇔ #P = FP` (Arora–Barak Lemma 17.7; kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). **IMPORTED**, never re-derived, never counted as traction on M1.
  3. A second unbundling inside M1 separates four prices that are never summed: **(a)** `hitting_set_size` [strings], **(b)** `seed_length` [bits], **(c)** `evaluation_actions` [actions], **(d)** `additive_precision` [count units] / strict-majority sign. It also separates **bounded-error `BPP` seed enumeration** (cslib `seedDecider`, gap `1/6`) from **unbounded-error `PP` majority** (gap `2^(−m)`, additive precision `< 1` in count), and **existence of a hitter** (`HitLaw`: `h ≥ 2^(m−1)`) from **majority-decision by a hitter** (`MajLaw`: `H = U`, `h = 2^m`). UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE imports M2 and books the absence of a crossing atom in `closure(Gamma55)`.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma55)` = `closure(Gamma54)` (`b51b6249`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/newmath_49.md`, `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, `papers/room_ao_proof_complexity.md`, `banks/watson_route_proof_complexity.md`, `banks/watson_resk_ledger.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50/51/53/54 ground scripts and results) + this room's `scripts/newmath_55_ground.py`, `scripts/newmath_55_ground_results.json`, `papers/watson_derandomization_55.md`, and the published statements cited in §0. Outside `closure(Gamma55)` the universe is **unclosed and a compound of infinity**: all polynomial-size circuit families, all generators and hitting sets, all PP verifiers, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", or "CROSSES = 0" below is a formal condition on this declared closure and fixed finite ground, never an impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact venue/page/URL; finite-ground identities anchor to exact bitmask, exhaustive-subset, rational-count, and GF(2) computations in `scripts/newmath_55_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged, per `circuit_angle_relativization.md` §6.1-6.2) | **REFUTES** every relativizing hitting-set / PRG derandomization: an `FP^NP` or oracle-simulating construction of a hitter for `CircuitThreshold^A` / `MAJSAT^A` would put `CircuitThreshold^A ∈ P^A`, contradicting `PP^A != P^A`. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count and any hitting-set search treating the `P = NP` decider as an oracle. Published theorem statement. |
| **S3 necessity of non-relativization** | `PP` is not known to be in `PH` or `P^NP`; `P = NP` does not place `PP` in `NP` by any known argument; Arora–Barak Exercise 17.5 (PDF p.386): "Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time." | **CONFIRMS** that any derandomization from `P = NP` must be non-relativizing; the target is unbounded-error `PP`, not bounded-error `BPP`. Published textbook statement. |
| **S4 NW / IW hardness-to-randomness** | cslib `Cslib.Complexity.BPP_subset_P_of_isAverageCaseHard` / `P_eq_BPP_of_isAverageCaseHard` (Nisan–Wigderson 1994; Arora–Barak Ch.20) require `∃ L ∈ E` average-case hard for size `2^(n/c)`; `BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity` / `BPP_subset_subexp_of_forall_poly_le_complexity` (Impagliazzo–Wigderson 1997 / Sudan–Trevisan–Vadhan 2001) require worst-case `E` circuit lower bounds; `Cslib.Circuits.Arithmetic.isHittingSet_generatorHittingSet_of_not_hasCircuit` (Kabanets–Impagliazzo 2004) requires arithmetic circuit hardness | **SUPPORTS** the hardness→PRG→hitting-set mechanism in general, **BUT** its premise is NOT supplied by `P = NP`. SUPPORT = 0 for deriving the hardness premise from the collapse. Exact cslib declarations at pinned rev. |
| **S5 bounded-error vs unbounded-error price** | cslib `Cslib.Complexity.seedDecider` / `seedDecider_eq_true_iff` (`BPP.Derandomization.SeedEnumeration`; Arora–Barak Lemma 16.4; Goldreich Prop 8.15): strict majority over generator seeds is correct within fraction `1/6` (bounded-error gap `≥ 1/3`); cslib `PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation` (Chen–Tell–Williams 2023; Andreev–Clementi–Rolim 1998; Lautemann 1983) targets density `≥ 1/2` with amplifiable bounded error | **EXACT CONTRAST:** `seedDecider`'s fraction gap `1/6` is a count gap `Θ(2^m)`; `PP` at exact half has count gap `1` (`2^(m-1)` vs `2^(m-1)+1`). Bounded-error targeted HSG does not transfer to `PP`. Exact cslib declarations at pinned rev. |
| **S6 standing relative-error falsifier** | `watson_candidate_46.md` §4.5: multiplicative approximation with denominator `q` at `count = 2^(n−1)` needs `q > 2^(n−1)` for error `< 1`; cslib `SharpP.exists_deterministic_approxCount_of_NP_subset_P` gives relative factor `1 + 1/q(n)` | **EXCLUDES** Stockmeyer relative-error derandomization as additive precision `< 1` at exact half. In-repo receipt + exact cslib declaration. |

**Shadow-test consequence.** A construction that uses the `P = NP` decider only as an oracle, including an `FP^NP` hitting-set generator, is REFUTED by S1/S2 and booked inert (NOVELTY = 0) below. A hardness-based NW/IW/Kabanets–Impagliazzo generator has SUPPORT = 0 for its premise under `P = NP`. Only a non-relativizing upper-bound bond that produces a generator whose image resolves the exact `1/2` threshold for arbitrary `PP` verifiers could cross M1; no such atom is in `closure(Gamma55)`.

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) a polynomial-time `CircuitSAT` decider under `P = NP`, (b) a polynomial-time seed/hitting-set generator for the random-string space of a `PP` verifier, (c) a strict-majority decision rule over the generator's image, (d) a typed bond converting (a)+(b)+(c) into `MajCircuitSAT ∈ P` at additive precision `< 1` at exact half. Symmetry: decision, generation, majority aggregation, and exact threshold counting are NOT interchangeable (Fig 9 :60); scale: uniform `poly(|C|)` over arbitrary polynomial-size circuits, not a finite family and not an oracle transcript.
- **Hitting-set / seed-enumeration domain:** actors = `U = {0,1}^m`, hitting set `H ⊆ U`, seed length `s`, generator `G : {0,1}^s → {0,1}^m`, strict-majority vote `2|H ∩ S| > |H|`; currency = `hitting_set_size` [strings], `seed_length` [bits], `evaluation_actions` [actions], `additive_precision` [count units], never summed; anchor = exhaustive `2^(2^m)` subset law at `m ≤ 4` and cslib `seedDecider` / `seedDecider_eq_true_iff`.
- **Circuit-count domain:** actors = `half`, `plus`, `minus`, `flip(x*)` bitmask truth tables; currency = exact integer `count`, `desc_C` [bits], additive count error; anchor = exact `2^n`-bit truth tables and `2^n < 2 * count` (cslib `MAJSAT`).
- **Hardness-to-PRG domain:** actors = `L ∈ E`, `IsAverageCaseHard`, NW design, affine/linear generator; currency = hardness exponent [gates], seed length [bits], generator evaluations [actions]; anchor = cslib `BPP.Derandomization`, `HardnessTradeoffs`, `CircuitHardnessToHittingSet`, `TargetedHSGRefutation`.
- **Barrier domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}`; currency = oracle queries + time; anchor = published statements S1-S3 (no kernel receipt).
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] (M1 open vs M2 imported; four separate prices; bounded-error vs unbounded-error; `HitLaw` vs `MajLaw`). Dependency order (Fig 3 :20-23): shadow test → fixed budget → exhaustive hitting-set law → exact circuit/generator ground → settlement → Lean-shape specification. A claim about asymptotic M1 read below the finite-ground break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION.** Can `P = NP` be converted into a polynomial-time hitting-set / pseudorandom generator that makes unbounded-error randomized computation (`PP`, majority vote) deterministic, i.e. a non-relativizing derandomization bond for `PEqNP_imp_PPEqP45 : PEqNP40 → PPEqP43` at additive precision `< 1` at the exact half?

In effect terms, a `PP` verifier `V(x, r)` on `m = poly(|x|)` random bits accepts with strict majority iff `2 · |{r : V(x,r)=1}| > 2^m`. A deterministic generator `G : {0,1}^s → {0,1}^m` with `s = O(log |x|)` and majority vote over all `2^s` seeds would put `PP ⊆ P` **provided** the generator's image preserves the sign of `|S| − 2^(m−1)` for every polynomial-time verifier set `S ⊆ {0,1}^m`. Under `P = NP`, the `CircuitSAT` decider supplies search/prefix-density information, but `S` itself is a `PP`-complete threshold set, not an `NP` set. The exact obstruction is two-fold and unbundled:

1. **Set-theoretic (M55-A, exact finite law):** for an arbitrary hitting set `H ⊆ U`, `|U| = 2^m`, hitting every majority-TRUE set `S` (`2|S| > 2^m`) requires only `|H| ≥ 2^(m−1)` (`HitLaw`), but agreeing with strict majority on **every** `S` under majority vote over `H` forces `H = U`, i.e. `|H| = 2^m` (`MajLaw`). The finite ground verifies both laws exhaustively for `m ∈ {2,3,4}` (65,805 proper `H`, 0 violations).
2. **Algorithmic (M55-B/C/D):** every concrete small-image generator fails additive precision `< 1` at `half`/`plus`/`minus` or on its exact `MajLaw` adversarial falsifier; linear/affine generators additionally admit exact GF(2) parity discriminators at exact half. Avoiding the adversarial set requires exploiting the verifier's structure, which S1/S2 show must be non-relativizing.

**Shape as an ordinary bound term (`SHAPE55`, Fig 5 :65-66):** slots = `(hD : CircuitSAT ∈ P (encCircuit 1), G : {0,1}^s → {0,1}^m, s = O(log |C|), MajVote_G)`; bond = `⇒` (non-relativizing production of `MajCircuitSAT ∈ P`, `⇒` not `→`); falsifiers = S1 (`P^A = NP^A, PP^A != P^A`), S2 (Beigel 1994), exact `MajLaw` `h = 2^m`, exact linear parity discriminators `Δ = 2^(n−1)`, and room-46 `q > 2^(n−1)`; prices = `(a) hitting_set_size` [strings], `(b) seed_length` [bits], `(c) evaluation_actions` [actions], `(d) additive_precision < 1` [count], kept separate; exact ground witness = `half` (`2^(n−1)`, FALSE) vs `plus` (`2^(n−1)+1`, TRUE) vs `minus` (`2^(n−1)−1`, FALSE). Bound before the run; it accrues a residual like any other term.

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| Nisan–Wigderson / Impagliazzo–Wigderson hardness→PRG (`BPP_subset_P_of_isAverageCaseHard`, `HardnessTradeoffs`, `CircuitHardnessToHittingSet`) | **BROKEN · rebinding** (premise not supplied) | SUPPORT = 0 for the premise `∃ L ∈ E` average-case/worst-case hard from `P = NP`; booked `INERTNESS-EHardnessPRGFromPeqNP55`, no candidate minted |
| `FP^NP` targeted hitting-set generator / Stockmeyer-style oracle simulation (CTW `TargetedHSGExists`, `seedDecider` with `P=NP` oracle) | **REFUTED** (inert, not minted) | S1/S2 refute any relativizing derandomization; NOVELTY = 0 relative to `circuit_angle_relativization.md` C6 and rooms 46/53/54; booked `INERTNESS-RelativizingFPNPHSG55` |
| `H_full` full-cube seed decider (`M55-E`) | **BROKEN · mechanism** | exact on finite ground (`Δ = 0` on 35/35), but `evaluation_actions = 2^n`, first `q2` violation at `half(8)` (`256 > 168`), and `2^n` exponential in `desc_C = Θ(n log n)` |
| `H_half` lexicographic half-cube hitting set (`M55-B`) | **BROKEN · mechanism** | `evaluation_actions = 2^(n−1)` inside both bars, but scaled additive error `Δ = 1` on `plus`/`minus` at every n and wrong majority bit on its exact `MajLaw` falsifier |
| `H_lin` linear-subspace PRG (`M55-C`) | **BROKEN · mechanism** | `seed_length = ⌈log₂ n⌉+1`, `evaluation_actions = 2^s` polynomial, but exact GF(2) parity discriminator at exact half gives `Δ = 2^(n−1)` and wrong majority bit |
| `H_aff_parity` / `H_aff_quad` NW-flavoured affine GF(2^u) generators (`M55-D`) | **BROKEN · mechanism** | affine design with `seed = 2u = O(log n)`; `H_aff_parity` admits exact GF(2) parity discriminators (`Δ = 2^(n−1)`); `H_aff_quad` hits all 35 named instances only at n = 4 (where image = full cube) and fails from n = 5 (`plus(5)`: `Δ = 1`) |
| `UniformHittingSetMajority55` extremal law (`M55-A`) | **TRANSFERRED** (exact mathematical measurement, not a crossing mechanism) | proves what any hitting set must pay: `HitLaw` `h_min = 2^(m−1)`, `MajLaw` `H = U`, `h = 2^m`; SURVIVES-FINITE as exact law, REFUTED as a compression route |
| Williams algorithmic method / restricted-class circuit algorithms | **TRANSFERRED** (wrong direction, not minted) | `circuit_angle_relativization.md` C4/C5: restricted-class upper bound yields a lower bound, never `MajCircuitSAT ∈ P` |

Only M55-A/B/C/D/E are minted (5 distinct named candidate objects). `ROUTE = REFUTED` applies to the relativizing `FP^NP` hitting-set construction: a term held is false for the required quantity, and what is owed is a refusal, not an explanation.

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>55` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `(a) hitting_set_size`, `(b) seed_length`, `(c) evaluation_actions`, and `(d) additive_precision` in their own units, never summed; `cost(R)` is the unattached non-relativizing `PP` derandomization bond; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of C1-C9 or rooms 46/53/54) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-EHardnessPRGFromPeqNP55** | **0** — cslib `BPP_subset_P_of_isAverageCaseHard` (Nisan–Wigderson), `BPP_subset_quasiPoly_of_eventually_two_pow_rpow_le_complexity` (IW/STV), `isHittingSet_generatorHittingSet_of_not_hasCircuit` (Kabanets–Impagliazzo) all require an `E`/arithmetic hardness premise; no in-repo atom or published receipt derives that premise from `P = NP` (S4) | 1 — S1/S2/S4 shadow test + exact 25-run generator ground | 1 — distinct named premise-instantiation error | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT) |
| **INERTNESS-RelativizingFPNPHSG55** | 1 — cslib `PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation` (CTW), `seedDecider`, `SharpP.exists_deterministic_approxCount_of_NP_subset_P` | 1 — S1/S2 shadow test + exact 35-instance ground | **0** — verbatim relativizing relabeling of `circuit_angle_relativization.md` C6, room 46 `SelfReduceDPLL46`, room 53 `INERTNESS-BlackBoxCount53`, room 54 `INERTNESS-BlackBoxCountProof54` | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY); ROUTE = **REFUTED** by S1/S2 |
| **M55-A `UniformHittingSetMajority55`** | 1 — cslib `Cslib.Complexity.seedDecider` (seed-enumeration strict majority) and `Cslib.Complexity.IsTargetedHSG` (density ≥ 1/2 hitting); room-46 standing falsifier `q > 2^(n−1)` | 1 — 65,805 exhaustive proper `H` over `m ∈ {2,3,4}`, 65,805 constructive MajLaw witnesses, 65,808 complete `S`-sweeps for `H = U` + 26,431 minimal-hitter TRUE-`S` checks, plus 19 exact `MajLaw` falsifiers at `n ∈ 4..8` | 1 — C1-C9 and rooms 46/53/54 never audit the extremal hitting-set size for **unbounded-error majority-vote**; `HitLaw` (`h ≥ 2^(m−1)`) vs `MajLaw` (`H = U`) separation is new in `closure(Gamma55)` | **1** | MINT |
| **M55-B `HalfCubeHittingSet55`** | 1 — cslib `Cslib.Complexity.seedDecider` + cslib `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.HittingSet` (local-consistency hitting-set estimator shape) | 1 — 35 exact `half`/`plus`/`minus`/`flip` evaluations at `n = 4..8`, exact scaled additive errors, 5 exact `MajLaw` falsifiers | 1 — separates `evaluation_actions = 2^(n−1)` (inside both bars) from `additive_precision` (`Δ = 1`); room 46 C3 priced hash collisions, not a lexicographic hitter's count bias | **1** | MINT |
| **M55-C `LinearSubspacePRG55`** | 1 — cslib `Cslib.Complexity.computableInPolyTime_seedDecider`, `Cslib.Crypto.PRG.NisanWigderson.Design.greedy` (design/seed-enumeration shape) | 1 — 35 exact evaluations + 5 exact GF(2) difference-span ranks and nonzero annihilators (`Δ = 2^(n−1)` at exact half) | 1 — first linear-algebra parity-discriminator receipt in this closure; rooms 46/53/54 price SAT calls, decider traces and proof bits, never a generator's GF(2) annihilator | **1** | MINT |
| **M55-D `AffineHardGPRG55`** | 1 — cslib `BPP.Derandomization` (`nwGen`, `listGenerator g`), `Cslib.Crypto.PRG.NisanWigderson.Design.greedy`, `HardnessTradeoffs` | 1 — 35 exact evaluations of `H_aff_parity` and `H_aff_quad` at `n = 4..8`, 10 exact GF(2) parity discriminators, 10 `MajLaw` falsifiers | 1 — explicit GF(2^u) affine design with `g_parity` vs nonlinear `g_quad` compared in the same fixed budget; no affine generator was audited in rooms 46/53/54 | **1** | MINT |
| **M55-E `FullCubeSeedDecider55`** | 1 — cslib `Cslib.Complexity.seedDecider` / `seedDecider_eq_true_iff` (strict majority over all seeds) | 1 — 35 exact evaluations (`Δ = 0` on all 35), exact `evaluation_actions = 2^n` vs `q1`, `q2` | 1 — first exact separation of `seedDecider`'s bounded-error `1/6` fraction gap from `PP`'s unbounded-error `2^(−m)` count gap on the same 35 instances | **1** | MINT |

**Product verdict before minting:** 5 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1 × 1 × 1 = 1` and are minted below; the hardness-from-collapse item has product `0` (SUPPORT = 0) and the relativizing `FP^NP` hitting-set item has product `0` (NOVELTY = 0, ROUTE = REFUTED), booked as `INERTNESS-EHardnessPRGFromPeqNP55` and `INERTNESS-RelativizingFPNPHSG55` with NO candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_55_ground.py`; exact output `scripts/newmath_55_ground_results.json`; Python exact integer and `Fraction` arithmetic, 0.441 s, `status = OK`, `budget_aborted = false`, 0 identity failures.

### S5.0 Ground conventions (fixed before the run)

For `U = {0,1}^m`, `N = 2^m`, `H ⊆ U`, `h = |H|`, `S ⊆ U` the verifier's accepting set: `hit(H,S) := H ∩ S ≠ ∅`; `maj_H(H,S) := 2|H ∩ S| > h`; `maj_U(S) := 2|S| > N` (strict majority, matching cslib `MAJSAT : 2 ^ φ.vars.toFinset.card < 2 * SharpSAT φ`). The scaled count estimator is `ĉ(S) := (N / h) · |H ∩ S|` with additive error `Δ(H,S) := |ĉ(S) − |S||` [count units]; additive precision `< 1` at exact half is mandatory per room 46's standing falsifier `q > 2^(n−1)`.

Circuit truth tables `tt` are exact `2^n`-bit integers, bit `x` = `φ(x)`; `count = tt.bit_count()`; `majority = (2 * count > 2^n)`. Instances at each n: `half` = parity (count `2^(n−1)`, FALSE), `plus` = parity OR `[x=0]` (count `2^(n−1)+1`, TRUE), `minus` = parity AND NOT `[x=1]` (count `2^(n−1)−1`, FALSE), and 4 fixed single-flip circuits `flip(x*)` = parity XOR `[x=x*]` for `x* ∈ {0, 1, 2^(n−2), 2^n−1}`. `desc_C` uses the room-46/53/54 convention; `(a) hitting_set_size` [strings], `(b) seed_length` [bits], `(c) evaluation_actions` [actions], `(d) additive_precision` [count units] are reported separately, never summed.

| n | `2^(n-1)-1 / 2^(n-1) / 2^(n-1)+1` | `desc_C` (half / plus, minus, flip) | `q1(d_half)` / `q2(d_half)` | `2^n` |
|---|---|---|---|---|
| 4 | 7 / 8 / 9 | 30 / 61 | 272 / 68 | 16 |
| 5 | 15 / 16 / 17 | 41 / 74 | 360 / 90 | 32 |
| 6 | 31 / 32 / 33 | 54 / 87 | 464 / 116 | 64 |
| 7 | 63 / 64 / 65 | 67 / 100 | 568 / 142 | 128 |
| 8 | 127 / 128 / 129 | 80 / 117 | 672 / 168 | 256 |

35/35 exact count identities matched; 0 identity failures (B7(i)).

### S5.1 M55-A `UniformHittingSetMajority55`: exhaustive `HitLaw` and `MajLaw`

Exhaustive check over **every** subset `H ⊆ {0,1}^m` at `m ∈ {2,3,4}`, with a constructive falsifier for each proper `H` and a complete `2^m`-subset sweep for `H = U` and for one minimal `HitLaw` set:

| m | `N = 2^m` | proper `H` checked | MajLaw witnesses verified | HitLaw witnesses verified | complete `S`-sweeps (`H = U`, minimal hitter) | minimal `hit` size | unique `maj`-decision size | law violations |
|---|---|---|---|---|---|---|---|---|
| 2 | 4 | 15 | 15 | 5 | 16, 5 | 2 | 4 | 0 |
| 3 | 8 | 255 | 255 | 93 | 256, 93 | 4 | 8 | 0 |
| 4 | 16 | 65,535 | 65,535 | 26,333 | 65,536, 26,333 | 8 | 16 | 0 |

**Exact laws (finite-ground receipt, constructive for every proper `H`):**
- **`HitLaw`:** `∀ S, 2|S| > N → H ∩ S ≠ ∅` **iff** `h ≥ 2^(m−1)`. If `h ≤ 2^(m−1)−1`, `S ⊆ U \ H` of size `2^(m−1)+1` misses `H` entirely (`Δ = 2^(m−1)+1 ≥ 1`, wrong verdict); conversely `|U \ H| ≤ 2^(m−1)` forbids any majority-TRUE `S` inside the complement.
- **`MajLaw`:** `∀ S, (2|H ∩ S| > h ↔ 2|S| > N)` **iff** `H = U`, i.e. `h = 2^m`. If `h ≤ 2^(m−1)−1`, use `S ⊆ U \ H` of size `2^(m−1)+1` (TRUE, `H`-vote FALSE); if `2^(m−1) ≤ h ≤ N−1`, use `T ⊆ H` of size `2^(m−1)` (exact-half FALSE, `H`-vote TRUE since `2^(m−1) > h/2`).
- **Scaled-estimator corollary (analytic consequence of the verified witness at `h = N−1`):** on `T ⊆ H` with `|T| = 2^(m−1)`, `ĉ(T) = N · 2^(m−1)/(N−1)`, so `Δ = 2^(m−1)/(N−1) ≈ 1/2 < 1`, yet the majority vote still flips because the threshold sits at an integer (`2|T| = N`). Hence even `additive_precision < 1` for a non-integer scaled estimator is not sufficient: **strict-majority sign-exactness forces the full cube `H = U`**.

**Settlement M55-A.** **SURVIVES-FINITE** as exact extremal hitting-set laws (`HitLaw`, `MajLaw`, 65,805 proper `H`, 0 violations) / **REFUTED-with-exact-term** as a compression mechanism: `h_min = 2^m` [strings] and `evaluation_actions = 2^m` [actions], first `q2` violation at `half(8)` (`256 > 168`) / **OUT-OF-REACH** as a crossing (no smaller hitting set can decide strict majority for all verifier sets; no asymptotic claim outside the closure).

### S5.2 M55-B `HalfCubeHittingSet55`: action price inside budget, additive precision fails

`H_half = {x : top bit = 0}`, `seed_length = n−1` [bits], `hitting_set_size = 2^(n−1)` [strings], `evaluation_actions = 2^(n−1)` [actions], well inside both `q1` and `q2` at every n. Scaled estimator `ĉ = 2 · |H_half ∩ S|`. On `plus(n)` the unique added satisfying assignment `x = 0^n` lies in `H_half`, giving `ĉ = 2^(n−1)+2` against exact count `2^(n−1)+1` (`Δ = 1`); symmetrically `minus(n)` gives `ĉ = 2^(n−1)−2` against `2^(n−1)−1` (`Δ = 1`). On `half(n)` and all `flip(x*)` the count error is 0 or 1 (6/7 additive failures per n).

| n | `seed` [bits] | `actions` | `h` [strings] | `q2(d_half)` | `Δ(plus)` [count] | `Δ(minus)` [count] | additive failures / 7 | majority failures / 7 | exact `MajLaw` falsifier |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 3 | 8 | 8 | 68 | 1 | 1 | 6 | 1 | `T ⊆ H`, `|T| = 8`, FALSE exact half, `H`-vote TRUE |
| 5 | 4 | 16 | 16 | 90 | 1 | 1 | 6 | 0 | `T ⊆ H`, `|T| = 16`, FALSE, `H`-vote TRUE |
| 6 | 5 | 32 | 32 | 116 | 1 | 1 | 6 | 1 | `T ⊆ H`, `|T| = 32`, FALSE, `H`-vote TRUE |
| 7 | 6 | 64 | 64 | 142 | 1 | 1 | 6 | 0 | `T ⊆ H`, `|T| = 64`, FALSE, `H`-vote TRUE |
| 8 | 7 | 128 | 128 | 168 | 1 | 1 | 6 | 1 | `T ⊆ H`, `|T| = 128`, FALSE, `H`-vote TRUE |

**Settlement M55-B: REFUTED-with-exact-term** in the **additive-precision** currency: `Δ = 1` on `plus(n)`/`minus(n)` at every n (`1 ≮ 1`), plus wrong majority bit on its exact `MajLaw` falsifier (`|T| = 2^(n−1)`, explicit-list description `1024` bits at n = 8). `evaluation_actions = 2^(n−1)` is reported separately and never added to `seed_length` or `hitting_set_size`. This is distinct from room 46 C3's hash collisions and room 54's proof/query currencies.

### S5.3 M55-C `LinearSubspacePRG55`: short seed, exact GF(2) parity discriminator

`seed_length = s = ⌈log₂ n⌉+1` [bits] (`3, 4, 4, 4, 4`), generator matrix `M[i][j] =` bit `j` of `i` over GF(2), output `y_i = ⟨M[i], r⟩`; `hitting_set_size = 2^s` [strings], `evaluation_actions = 2^s` [actions] (`8, 16, 16, 16, 16`, inside both bars at every n). Exact GF(2) Gaussian elimination on the difference span of the image gives rank `< n` at every n and an exact nonzero annihilator `λ` (`λ = 1` at n = 4 and n = 8). Then `C_λ(x) = parity(λ · x)` has exact count `2^(n−1)` (exact half, FALSE) while `C_λ` accepts 0 of the `2^s` generated strings: `Δ = 2^(n−1)` and the majority vote flips.

| n | `seed` [bits] | `actions` | `h` [strings] | GF(2) rank | annihilator `λ` | exact half count | image accepts | `Δ` [count] | `maj` flip? | worst named instance `Δ` |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 3 | 8 | 4 | 2 | 1 | 8 | 0 | 8 | YES | `flip_15`: 9 |
| 5 | 4 | 16 | 8 | 3 | 1 | 16 | 0 | 16 | YES | `plus`: 3 |
| 6 | 4 | 16 | 8 | 3 | 1 | 32 | 0 | 32 | YES | `plus`: 7 |
| 7 | 4 | 16 | 8 | 3 | 1 | 64 | 0 | 64 | YES | `plus`: 15 |
| 8 | 4 | 16 | 8 | 3 | 1 | 128 | 0 | 128 | YES | `flip_255`: 129 |

**Settlement M55-C: REFUTED-with-exact-term** in the **additive-precision / majority-sign** currency: exact linear parity discriminator `λ` with `Δ = 2^(n−1)` at exact half and wrong majority bit at every n, despite `seed_length = ⌈log₂ n⌉+1` [bits] and `evaluation_actions = 2^s ≤ q2(d)` [actions]. Seed length and action price are cheap; additive precision is not.

### S5.4 M55-D `AffineHardGPRG55`: NW-flavoured affine GF(2^u) design, `g_parity` vs `g_quad`

`u = ⌈log₂(n+1)⌉`, `seed = 2u` [bits], `(A, B) ∈ GF(2^u)²`, output bit `c` (`c ∈ {0,...,n−1}`) is `g(A · c + B)` in GF(2^u) with fixed irreducible polynomials `x³+x+1` (u = 3) and `x⁴+x+1` (u = 4); `g_parity(z) = parity(z)`, `g_quad(z) = parity(z) XOR bit0(z)·bit1(z)`.

| generator | n | `seed` [bits] | `actions` | `h` [strings] | `q2(d_half)` | GF(2) rank / exact parity disc. `λ`, `Δ` | additive failures / 7 | majority failures / 7 | exact `MajLaw` falsifier |
|---|---|---|---|---|---|---|---|---|---|
| `H_aff_parity` | 4 | 6 | 64 | 8 | 68 | rank 3 / `λ=15`, `Δ=8` | 7 | 3 | `T ⊆ H`, `|T|=8`, FALSE, `H`-vote TRUE |
| `H_aff_parity` | 5 | 6 | 64 | 16 | 90 | rank 4 / `λ=15`, `Δ=16` | 6 | 0 | `T ⊆ H`, `|T|=16`, FALSE, `H`-vote TRUE |
| `H_aff_parity` | 6 | 6 | 64 | 16 | 116 | rank 4 / `λ=51`, `Δ=32` | 6 | 0 | `S ⊆ U\H`, `|S|=33`, TRUE, `H` misses |
| `H_aff_parity` | 7 | 6 | 64 | 16 | 142 | rank 4 / `λ=105`, `Δ=64` | 6 | 0 | `S ⊆ U\H`, `|S|=65`, TRUE, `H` misses |
| `H_aff_parity` | 8 | 8 | 256 | 16 | 168 | rank 4 / `λ=105`, `Δ=128` | 7 | 3 | `S ⊆ U\H`, `|S|=129`, TRUE, `H` misses |
| `H_aff_quad` | 4 | 6 | 64 | **16 = full cube** | 68 | none (image = `U`) | **0** | **0** | none (SURVIVES-FINITE at n = 4) |
| `H_aff_quad` | 5 | 6 | 64 | 30 | 90 | none (nonlinear image) | 3 (`plus`: `Δ=1`) | 0 | `T ⊆ H`, `|T|=16`, FALSE, `H`-vote TRUE |
| `H_aff_quad` | 6 | 6 | 64 | 46 | 116 | none | 6 (`plus`: `Δ=3`) | 0 | `T ⊆ H`, `|T|=32`, FALSE, `H`-vote TRUE |
| `H_aff_quad` | 7 | 6 | 64 | 58 | 142 | none | 6 (`plus`: `Δ=7`) | 0 | `S ⊆ U\H`, `|S|=65`, TRUE, `H` misses |
| `H_aff_quad` | 8 | 8 | 256 | 92 | 168 | none | 7 (`half`: `Δ=128`) | 3 | `S ⊆ U\H`, `|S|=129`, TRUE, `H` misses |

**Settlement M55-D.** `H_aff_parity`: **REFUTED-with-exact-term** on exact GF(2) parity discriminators (`λ = 15` at n = 4, `λ = 105` at n = 8, `Δ = 2^(n−1)`, wrong majority bit) plus `evaluation_actions = 256 > q2 = 168` at n = 8. `H_aff_quad`: **SURVIVES-FINITE** at n = 4 only (image = full cube, `Δ = 0` on all 7 instances at n = 4; small-n / restricted success booked per [A] vi), **REFUTED-with-exact-term** from n = 5 (`plus(5)`: `Δ = 1`, `ĉ = 18` vs count 17) and **REFUTED** on its exact `MajLaw` falsifier at every n = 5..8, plus `evaluation_actions = 256 > 168` at n = 8. Nonlinearity of `g` removes the *linear* discriminator but does not escape `MajLaw`.

### S5.5 M55-E `FullCubeSeedDecider55`: exact finite decider, exponential action price

`H_full = U`, `seed_length = n` [bits], `hitting_set_size = 2^n` [strings], `evaluation_actions = 2^n` [actions]. Exact `Δ = 0` and exact majority agreement on **35/35** named instances (this is `Cslib.Complexity.seedDecider` instantiated with the identity generator), with 0 adversarial falsifiers.

| n | `seed` [bits] | `actions = h` | `desc_C(half)` | `q1(d_half)` | `q2(d_half)` | `≤ q1`? | `≤ q2`? | additive failures / 7 |
|---|---|---|---|---|---|---|---|---|
| 4 | 4 | 16 | 30 | 272 | 68 | PASS | PASS | 0 |
| 5 | 5 | 32 | 41 | 360 | 90 | PASS | PASS | 0 |
| 6 | 6 | 64 | 54 | 464 | 116 | PASS | PASS | 0 |
| 7 | 7 | 128 | 67 | 568 | 142 | PASS | PASS | 0 |
| 8 | 8 | 256 | 80 | 672 | 168 | PASS | **FAIL (256 > 168)** | 0 |

**Settlement M55-E.** **SURVIVES-FINITE** as an exact `PP` majority decider on the declared 35 instances (`Δ = 0` on 35/35) / **REFUTED-with-exact-term** under the fixed tighter bar `q2(d) = 2d + 8`, first violation at `half(8)` (`256 > 168`) / **OUT-OF-REACH** as a crossing by [A] refusal (v) and Fig 9 :60: `evaluation_actions = 2^n` is exponential in `desc_C = Θ(n log n)`, and `MajLaw` proves no smaller hitting set decides strict majority uniformly. No `q1` violation occurs within the declared n ≤ 8 cap and none is manufactured outside it.

### S5.6 Unbundled price table and bounded-error vs unbounded-error verdicts

| candidate | (a) `hitting_set_size` [strings] | (b) `seed_length` [bits] | (c) `evaluation_actions` [actions] | (d) `additive_precision` [count] / sign | exact failing term |
|---|---|---|---|---|---|
| `M55-A UniformHittingSetMajority55` | `2^m` (unique majority-decision `H = U`); `2^(m−1)` (minimal one-sided hitter) | `m` for `H = U` | `2^m` | `MajLaw`: sign-exactness iff `H = U` | `h_min = 2^m`; `256 > 168` at `half(8)` (`q2`) |
| `M55-B HalfCubeHittingSet55` | `2^(n−1)` | `n−1` | `2^(n−1)` | `Δ = 1` on `plus`/`minus` at every n | `1 ≮ 1`; wrong bit on `T ⊆ H`, `|T| = 2^(n−1)` |
| `M55-C LinearSubspacePRG55` | `2^s`, `s = ⌈log₂ n⌉+1` | `s` | `2^s` | GF(2) annihilator `λ`: `Δ = 2^(n−1)` at exact half | `λ = 1` (all n), `Δ = 8/16/32/64/128`, majority flips |
| `M55-D H_aff_parity` | `2^(2u)` seeds → 8 distinct (n = 4..7), 16 (n = 8) | `2u` | `2^(2u)` | `λ = 15/15/51/105/105`, `Δ = 2^(n−1)` | `Δ = 8/16/32/64/128`, majority flips; `256 > 168` at n = 8 |
| `M55-D H_aff_quad` | `16, 30, 46, 58, 92` | `2u` (`6, 6, 6, 6, 8`) | `64, 64, 64, 64, 256` | `Δ = 0` at n = 4 only; `Δ = 1` at `plus(5)`, `128` at `half(8)` | first `Δ = 1` at `plus(5)`; `256 > 168` at n = 8 |
| `M55-E FullCubeSeedDecider55` | `2^n` | `n` | `2^n` | `Δ = 0` on 35/35 | `256 > 168` at `half(8)` (`q2`); exponential in `desc_C` |

| slot | exact statement | verdict in `closure(Gamma55)` |
|---|---|---|
| **BPP bounded-error seed enumeration** | cslib `seedDecider_eq_true_iff`: correct majority over seeds when acceptance fraction is within `1/6` (gap `≥ 1/3`, count gap `Θ(2^m)`) | **SURVIVES as published cslib receipt**; bounded error, NOT unbounded-error `PP` |
| **PP unbounded-error majority** | `2^n < 2·#sat(C)` at counts `2^(n−1)−1 / 2^(n−1) / 2^(n−1)+1`; count gap `1` | **NOT DELIVERED** by any minted generator; `MajLaw` forces `H = U`, and every small-image generator fails additive precision `< 1` on the exact ground |
| **CTW targeted HSG** | cslib `TargetedHSGExists`: hit density `≥ 1/2` with amplifiable bounded error | **REFUTED / INERTNESS** as a `PP` derandomization (NOVELTY = 0, S1/S2); `HitLaw` gives only one-sided hitting at `h ≥ 2^(m−1)`, not majority sign |
| **NW / IW / KI hardness→PRG** | require `∃ L ∈ E` hard against exponential-size circuits | **INERTNESS (SUPPORT = 0)** for premise instantiation from `P = NP` |
| **M2 `PP = P ⇔ #P = FP`** | Arora–Barak Lemma 17.7; kernel `50d8329c`, `e6417d03` | **IMPORTED**, not re-derived, not traction on M1 |

### S5.7 Candidate settlement ledger

| candidate | settlement | exact failing term / exact residual |
|---|---|---|
| `INERTNESS-EHardnessPRGFromPeqNP55` | **INERTNESS** (zero factor: SUPPORT = 0) | cslib NW/IW/KI hardness premises not derived from `P = NP` (S4); no candidate minted |
| `INERTNESS-RelativizingFPNPHSG55` | **INERTNESS** (zero factor: NOVELTY = 0) + **REFUTED** | S1/S2 refute relativizing `FP^NP` hitting-set search; relabeling of C6 and rooms 46/53/54; no candidate minted |
| M55-A `UniformHittingSetMajority55` | **SURVIVES-FINITE (exact laws) / REFUTED-with-exact-term (`q2`) / OUT-OF-REACH** | 65,805 proper `H`, 0 violations; `HitLaw` `h ≥ 2^(m−1)`, `MajLaw` `H = U` (`h = 2^m`); `256 > 168` at `half(8)` |
| M55-B `HalfCubeHittingSet55` | **REFUTED-with-exact-term** | `Δ = 1` on `plus`/`minus` at every n, 30/35 additive failures, 3/35 majority-sign failures; actions `2^(n−1)` inside both bars |
| M55-C `LinearSubspacePRG55` | **REFUTED-with-exact-term** | GF(2) annihilator `λ` at every n, `Δ = 2^(n−1)` at exact half (`8` at n = 4, `128` at n = 8), 32/35 additive failures, 7/35 majority-sign failures |
| M55-D `AffineHardGPRG55` | **SURVIVES-FINITE at n = 4 (`H_aff_quad` only) / REFUTED-with-exact-term from n = 5 / OUT-OF-REACH** | `H_aff_parity`: `λ = 15` (n = 4, 5), `λ = 51` (n = 6), `λ = 105` (n = 7, 8), `Δ = 2^(n−1)` (`8..128`), 32/35 additive and 6/35 majority-sign failures; `H_aff_quad`: `Δ = 1` at `plus(5)`, `Δ = 128` at `half(8)`, 22/35 additive and 3/35 majority-sign failures, `256 > 168` at n = 8 |
| M55-E `FullCubeSeedDecider55` | **SURVIVES-FINITE (exact decider) / REFUTED-with-exact-term (`q2`) / OUT-OF-REACH** | `Δ = 0` on 35/35, `actions = 2^n`, `256 > 168` at `half(8)` |
| M1 crossing (`PEqNP_imp_PPEqP45`) | **CROSSES = 0 in `closure(Gamma55)`** | no hitting-set / PRG atom converts `CircuitSAT ∈ P` into `MajCircuitSAT ∈ P` at additive precision `< 1` at exact half |

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

Round trip: class-level `PEqNP40 → PPEqP43` → `PP` seed/hitting-set derandomization → cslib `seedDecider` (bounded-error `1/6` gap) → exhaustive `HitLaw`/`MajLaw` → exact 35-instance / 25-generator ground → back to class level. The trip is **not reversible**: `R_T = gap(x, (T_E ∘ T_A)(x))` is the entire non-relativizing unbounded-error derandomization bond. Every finite candidate round-trips its own arithmetic correctly (65,805 MajLaw witnesses, 35 exact count identities, 175 generator-instance evaluations, 10 verified GF(2) annihilators) while failing to round-trip the *uniform polynomial evaluation-action law*, the *additive precision `< 1` threshold obligation*, or the *non-relativizing requirement*. **PROMOTE: 0 candidates promoted to a crossing; 0 kernel receipts.**

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a `PP` hitting-set/PRG derandomization atom already in `closure(Gamma55)` and unfound? NO: `tierc_45` left `PEqNP_imp_PPEqP45` uninhabited; `circuit_angle_relativization.md` audited 9 named receipts with CROSSES = 0 (C6 Stockmeyer relative error refused on the `q > 2^(n−1)` boundary); `watson_candidate_46.md` killed 3 decision-to-majority candidates; `watson_algorithmic_method_53.md` killed 4 code-inspection candidates; `watson_short_proofs_54.md` killed 4 proof-system candidates; `papers/watson_tier3_nonnatural.md` :196 records IW 1997 as the *converse* hardness→randomness frame, not a source of hardness from `P = NP`. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the derandomization residual to exact numerals: `HitLaw` `h ≥ 2^(m−1)` vs `MajLaw` `H = U`, `h = 2^m` (65,805 proper `H`, 0 violations); `Δ = 1` on `plus`/`minus` for `H_half` with actions `2^(n−1)` inside both bars; exact GF(2) annihilator `λ = 1` (`H_lin`, all n) and `λ = 15` / `51` / `105` (`H_aff_parity`) with `Δ = 2^(n−1)` at exact half; `H_aff_quad` `Δ = 0` at n = 4 and `Δ = 1` at `plus(5)`; `H_full` `Δ = 0` on 35/35 with `256 > 168` at `half(8)`. New named measurement: **HSD (Hitting-Set Derandomization gap)**: bounded-error `seedDecider` tolerates fraction error `1/6` (count gap `Θ(2^m)`), whereas unbounded-error `PP` requires majority-sign preservation at count gap `1`, which by `MajLaw` forbids every proper image `H ⊊ {0,1}^m`. This is an exact statement on the declared closure, not an impossibility theorem outside it.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a non-relativizing upper-bound generator that, from `CircuitSAT ∈ P`, outputs a polynomial-size image `H` whose strict-majority vote agrees with `2^m < 2·acceptCount(V)` for every polynomial-time `PP` verifier `V` at additive precision `< 1` at exact half, without using the whole `2^m`-cube." Source gate: published theorem with exact statement; must fail under S1/S2 if relativized; must not be a bounded-error `BPP`/`PromiseBPP` seed-decider or targeted HSG, a relative-error approximation, a hardness assumption unsupplied by `P = NP`, or a restricted-class PRG. **0 atoms imported into `closure(Gamma55)` by this room** (Nisan–Wigderson, Impagliazzo–Wigderson, Kabanets–Impagliazzo, Chen–Tell–Williams, Beigel 1994 and the folklore oracle are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: two zero-factor inertness bookings and five named settlements/refusals were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; `THE_FORMULA.md` :34-35). The residual narrows from "can a PRG/hitting set derandomize `PP` from `P = NP`?" to "the exact Lean-shape specification in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving finite legs and the uninhabited bond)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite leg (M55-A exact hitting-set laws and M55-E full-cube decider; finite ground only, no crossing):**
```
-- Exact finite hitting-set laws on U = Fin m -> Bool, N = 2^m, H : Finset U
def HitLaw (m : ℕ) (H : Finset (Fin m → Bool)) : Prop :=
  (∀ S : Finset (Fin m → Bool), N < 2 * S.card → (H ∩ S).Nonempty) ↔
    2^(m-1) ≤ H.card

def MajLaw (m : ℕ) (H : Finset (Fin m → Bool)) : Prop :=
  (∀ S : Finset (Fin m → Bool),
     (2 * (H ∩ S).card > H.card ↔ 2 * S.card > 2^m)) ↔
    H.card = 2^m
-- finite-ground receipt: exhaustive over all 2^(2^m) H at m in {2,3,4},
-- 65,805 constructive MajLaw witnesses, 65,808 complete S-sweeps for H = U + 26,431 minimal-hitter TRUE-S checks, 0 violations.

def FullCubeSeedDeciderCorrect (n : ℕ) (C : Circuit signature n 1) : Prop :=
  let N := 2 ^ n
  let S := {x : Fin n → Bool | C.eval interpretation x 0 = true}
  (2 * S.card > N ↔
    2 * ((Finset.univ.filter fun r : Fin n → Bool =>
      C.eval interpretation r 0 = true).card) > 2 ^ n)
-- finite-ground receipt: 35/35 exact count identities, additive error 0 on all 35
-- instances; evaluation_actions = 2^n, 256 > 168 at half(8) under q2(d) = 2d + 8.
```

**Required (uninhabited) unbounded-error derandomization bond, `SHAPE55` as an ordinary term:**
```
def PPDerandomizationBond (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded (fun n => 2 ^ s n) ∧
    ∃ G : (Σ n, Circuit signature n 1) → (Fin n → Bool) → (Fin n → Bool),
      PolyTime (fun p r => G p.1 r) ∧
      (∀ C : Σ n, Circuit signature n 1,
        let S := {x : Fin C.1 → Bool | C.2.eval interpretation x 0 = true}
        let H := (Finset.univ.image (G C) : Finset (Fin C.1 → Bool))
        (2 ^ C.1 < 2 * S.card ↔ 2 * (H ∩ S).card > H.card))

theorem ppDerandomizationBond_iff_missingBond
    (hD : CircuitSAT ∈ P (encCircuit 1)) :
    PPDerandomizationBond hD → MajCircuitSAT ∈ P (encCircuit 1)
```
`PPDerandomizationBond` demands a generator whose image `H` preserves strict-majority sign for **every** `PP` verifier `S`. By the finite `MajLaw` receipt, for arbitrary `S` the only image with that property is `H = {0,1}^n`, i.e. `s(n) = n` and `2^s = 2^n` evaluations; a polynomial `s = O(log n)` can work only by exploiting verifier structure, which S1/S2 force to be non-relativizing. `PPDerandomizationBond` is **equivalent** to the open bond `PEqNP_imp_PPEqP45` modulo M2, hence uninhabited in `closure(Gamma55)`. `s` prices `seed_length` [bits]; `2^s` prices `evaluation_actions` [actions]; `|H|` prices `hitting_set_size` [strings]; additive precision `< 1` at exact half prices the sign obligation. They are never summed. **No inhabitant exists in `closure(Gamma55)`, and none is claimed.**

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | M1, M2, M55-A/B/C/D/E and the two zero-factor inertness bookings kept in separate slots; no aggregate "derandomization progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Kernel receipts anchor formal statements, exhaustive subset/GF(2) arithmetic anchors finite verdicts, published theorem statements anchor barriers; NW/IW/KI/CTW share one hardness-vs-randomness evidence pool, counted as one witness, not four |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → exhaustive hitting-set law → circuit/generator ground → settlement → shape; any asymptotic claim read below the n ≤ 8 finite-ground break is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `SHAPE55`, `HitLaw`, `MajLaw`, `HSD`, `PPDerandomizationBond` bound before the run; `HSD` refusable, not inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Factor table applied before minting; no crossing composition found; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 55 differs from room 54 (proof-system counting) and room 53 (decider-code inspection): residual is hitting-set/PRG derandomization of unbounded-error `PP` and the `HitLaw`/`MajLaw` split |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma55)` declared [D]; CROSSES = 0 and the two INERTNESS bookings are formal conditions inside it, not impossibility proofs |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound unbundled per [C] into M1/M2, four separate prices, bounded-vs-unbounded error, `HitLaw` vs `MajLaw`; fixed `q1`, `q2` and Monty-Hall search are filters, exact subset laws, count identities and GF(2) annihilators are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET`, `desc_C`, `q1`/`q2`, GF(2^u) polynomials, and `closure(Gamma55)` are conventions; REFUTED/OUT-OF-REACH/INERTNESS verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma55)` with 65,805 exhaustive `H`, 35 exact instances and 25 generator runs; no claim that other generators cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond is typed (`hD ⇒ PPDerandomizationBond hD ⇒ MajCircuitSAT ∈ P`); `(a) hitting_set_size` [strings], `(b) seed_length` [bits], `(c) evaluation_actions` [actions], `(d) additive_precision` [count] held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `PPDerandomizationBond` = 0; reported as OUT-OF-REACH / INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Bounded-error `seedDecider` reading, one-sided hitting reading, majority-sign reading, linear-annihilator reading and affine-design reading kept distinct; "generator" vocabulary does not identify bounded-error `BPP` derandomization with unbounded-error `PP` |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (`hD ⇒ MajCircuitSAT ∈ P`, `⇒` not `→`), `¬` (booking of CROSSES = 0, 2 INERTNESS and 116 additive failures); price of the missing bond is `h = 2^m` / `Δ = 2^(n−1)` / `Δ = 1` vs additive precision `< 1` |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma55)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57 and Fig 9 :60 are three low-overlap lines converging on "no crossing atom in `closure(Gamma55)`, required import is a non-relativizing unbounded-error derandomization bond". World corroboration: Nisan–Wigderson 1994, Impagliazzo–Wigderson 1997, Kabanets–Impagliazzo 2004, Chen–Tell–Williams 2023, Beigel 1994, folklore oracle; none overrules the figures. Strain test: no strained line; the BGS attribution disagreement in §0 S1 is reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `b51b6249` with the single question "can `P = NP` be converted into a polynomial-time hitting-set / PRG that derandomizes `PP` at additive precision `< 1` at exact half?"; ended with a decisive shadow-test verdict (relativizing `FP^NP` derandomization REFUTED), a SUPPORT = 0 inertness booking for hardness-from-collapse, 5 minted hitting-set/PRG candidates settled by exact ground, 1 NOVELTY = 0 inertness booking, and the uninhabited `PPDerandomizationBond` shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 65,805 exhaustive proper `H` / 65,805 constructive MajLaw witnesses / 65,808 complete `S`-sweeps for `H = U` + 26,431 minimal-hitter TRUE-`S` checks / 0 law violations; 35 exact circuit instances; 25 generator runs / 175 generator-instance evaluations; exact laws `HitLaw` `h ≥ 2^(m−1)` and `MajLaw` `H = U`, `h = 2^m`; `Δ = 1` for `H_half` on `plus`/`minus`; exact GF(2) annihilators with `Δ = 2^(n−1)` at exact half for `H_lin` and `H_aff_parity`; `H_aff_quad` small-n survival at n = 4 and `Δ = 1` at `plus(5)`; `H_full` `Δ = 0` on 35/35 with `256 > 168` at `half(8)`; named measurement `HSD` (bounded-error `1/6` vs unbounded-error count gap `1`).
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `PPDerandomizationBond`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD non-relativizing upper-bound atom yielding a sub-exponential-image generator whose strict-majority vote preserves every polynomial-time `PP` verifier's exact-half bit (or a proof that no such atom exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting; zero factors SUPPORT = 0 and NOVELTY = 0; `HitLaw` vs `MajLaw` separation; four separate prices (strings / bits / actions / count); bounded-error vs unbounded-error; scaled-estimator subtlety (`Δ ≈ 1/2 < 1` yet sign flips at `h = N−1`); BGS attribution disagreement reported.
5. **STATUS PER QUESTION:** (M55-A) SURVIVES-FINITE exact laws / REFUTED `q2` / OUT-OF-REACH as compression; (M55-B, M55-C) REFUTED-with-exact-term in additive precision; (M55-D `H_aff_parity`) REFUTED-with-exact-term; (M55-D `H_aff_quad`) SURVIVES-FINITE at n = 4 only / REFUTED-with-exact-term from n = 5; (M55-E) SURVIVES-FINITE exact decider / REFUTED `q2` / OUT-OF-REACH; (M1 crossing) CROSSES = 0; (M2) imported kernel receipt, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on hitting-set/PRG derandomization (all 5 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on the non-relativizing unbounded-error derandomization bond, or a separate room on `hAbs` / the Lambda-bond C-PROD line (outside this room's single question).
7. **TRAVERSAL:** ZOOM (class-level derandomization question → hitting-set/seed-decider stratum → exact `HitLaw`/`MajLaw` and GF(2)-annihilator numerals), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `PPDerandomizationBond` = 0; cslib `seedDecider` raises SUPPORT for bounded-error `BPP` derandomization but has SUPPORT = 0 for unbounded-error `PP` at additive precision `< 1`.
9. **SHAPE AS ANSWER:** `SHAPE55`, `HitLaw`, `MajLaw`, `HSD`, `PPDerandomizationBond` written as ordinary terms with falsifiers (S1/S2/exact failing terms) and four separate prices; all 5 minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2, oracle attribution correction, room-46 `q > 2^(n−1)` and `q1(d)` action law, room-53 `CodeInspectCountBond` absence, room-54 `q2(d)` and `desc_C` convention, CROSSES = 0 ledger. Did NOT transfer: `seedDecider`'s `1/6` fraction gap from `BPP` to `PP` (round-trip loss: count gap `Θ(2^m)` vs `1`); CTW targeted HSG from density `≥ 1/2` hitting to majority-sign decision (loss: `HitLaw` `2^(m−1)` vs `MajLaw` `2^m`); NW/IW hardness premise from `E` to `P = NP` (loss: SUPPORT = 0); `H_aff_quad` n = 4 full-image success into a polynomial law (loss: `plus(5)` `Δ = 1`); Monty-Hall search diagnostics into lower bounds (loss: filter not witness). Attached at this stratum: `HitLaw`, `MajLaw`, `HSD`, exact GF(2) annihilators, 25-run generator ledger.
11. **DEPTH:** deep and narrow: one question, 65,805 exhaustive `H`, 35 exact instances, 25 generator runs, 0.441 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open derandomization question; N_after = 1 zero-factor SUPPORT inertness + 1 zero-factor NOVELTY inertness + 5 settled candidates + 3 named measurement objects (`HitLaw`, `MajLaw`, `HSD`) + 1 uninhabited Lean-shape bond. Closed minus spawned = +8 named refusals/out-of-reach bookings, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = hitting-set/seed-decider/GF(2)-annihilator stratum; error_named = yes (exact `Δ` numerals `1`, `8`, `128`, `129`, `256/168`, `65,805/0` witnesses). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `PEqNP_imp_PPEqP45` → (1) hardness→PRG leaf: INERTNESS (SUPPORT = 0); (2) relativizing `FP^NP` HSG leaf: INERTNESS (NOVELTY = 0) + S1/S2 REFUTED; (3) M55-A leaf: SURVIVES-FINITE laws, REFUTED `q2`, OUT-OF-REACH; (4) M55-B leaf: REFUTED `Δ = 1`; (5) M55-C leaf: REFUTED GF(2) annihilator `Δ = 2^(n−1)`; (6) M55-D leaf: SURVIVES-FINITE n = 4 (`g_quad`) / REFUTED from n = 5; (7) M55-E leaf: SURVIVES-FINITE exact decider, REFUTED `q2`, OUT-OF-REACH; (8) M2 leaf: imported kernel receipt, not re-derived; (9) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 5 hitting-set/PRG candidates freely; exact ground and shadow test decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 0.441 s Python exact ground, 0 Lean compiles, 0 wrapper calls, 0 tolerance widened.
16. **WORK SPLIT:** generation/test-heavy (~75% mechanism design, exhaustive hitting-set law and exact generator/GF(2) ground and published-receipt verification, ~25% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma55)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma55)` declared in §0 before the census; `closure(Gamma54)`, M1/M2, C1-C9, and rooms 46/53/54 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for formal in-repo statements, exact cslib names at pinned rev, exact published theorem statements plus venue/page/URL for Nisan–Wigderson, Impagliazzo–Wigderson, Kabanets–Impagliazzo, Chen–Tell–Williams, Beigel 1994 and the folklore/BGS oracle, exact exhaustive-subset/count/GF(2) arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE55`, `HitLaw`, `MajLaw`, `HSD`, `PPDerandomizationBond`, M55-A/B/C/D/E, the two `INERTNESS` bookings, `q1`, `q2`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; two code defects corrected at identical budget/instances/generators/bars before the final results JSON; `(a) hitting_set_size` [strings], `(b) seed_length` [bits], `(c) evaluation_actions` [actions], `(d) additive_precision` [count] all in their own units and never summed (Fig 12 :125-130); Monty-Hall search diagnostics booked as filters, never witnesses; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (hitting-set/PRG derandomization of `PP`), one new ground test with exhaustive `HitLaw`/`MajLaw` verification and 25 generator runs, 5 new named settlements and 2 zero-factor inertness bookings; M2, room-46 falsifiers and rooms 53/54 absences imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**`P = NP` DOES NOT SUPPLY A POLYNOMIAL-TIME HITTING-SET / PRG THAT DERANDOMIZES `PP` AT ADDITIVE PRECISION `< 1` AT EXACT HALF BY ANY RELATIVIZING OR EXPLICIT SMALL-IMAGE MECHANISM IN `closure(Gamma55)`.** Shadow test first: the folklore oracle with `P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged) plus Beigel 1994 `P^{NP} ⊄ PP` REFUTE every relativizing `FP^NP` hitting-set / PRG derandomization, so any bond for `PEqNP_imp_PPEqP45` must be non-relativizing by necessity; `PP` is not known to be in `PH` or `P^NP`. Nisan–Wigderson / Impagliazzo–Wigderson / Kabanets–Impagliazzo hardness-to-PRG receipts have SUPPORT = 0 for their hardness premise under `P = NP`, booked `INERTNESS-EHardnessPRGFromPeqNP55`; the relativizing `FP^NP` targeted-HSG construction has NOVELTY = 0, booked `INERTNESS-RelativizingFPNPHSG55`. Five genuinely novel hitting-set/PRG candidates passed SUPPORT × REACHABILITY × NOVELTY (= 1) and were settled by exact ground: `M55-A` proves the exhaustive `HitLaw` (`h ≥ 2^(m−1)`) and `MajLaw` (`H = U`, `h = 2^m`, 65,805 proper `H`, 0 violations), so hitting all majority-TRUE sets is exponentially cheaper than deciding strict majority; `M55-B` fails additive precision at `Δ = 1` on `plus`/`minus` while its `2^(n−1)` actions stay inside both bars; `M55-C` fails on exact GF(2) parity annihilators (`Δ = 2^(n−1)` at exact half) with seed `⌈log₂ n⌉+1` bits; `M55-D` survives only at n = 4 for `g_quad` (image = full cube) and fails from `plus(5)` (`Δ = 1`) plus exact parity discriminators for `g_parity`; `M55-E` is exact on 35/35 (`Δ = 0`) but needs `2^n` evaluation actions (`256 > 168` at `half(8)` under `q2`) and is exponential in `desc_C`. Bounded-error `seedDecider` tolerates fraction error `1/6` (count gap `Θ(2^m)`); unbounded-error `PP` requires sign-exactness at count gap `1`, which by `MajLaw` forbids every proper image. The required non-relativizing bond `PPDerandomizationBond` is typed in §8 and remains **uninhabited**; `CROSSES = 0` in `closure(Gamma55)`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma55)` beyond its own ground script/results and this paper. `HitLaw`, `MajLaw`, `FullCubeSeedDeciderCorrect`, `PPDerandomizationBond`, and `ppDerandomizationBond_iff_missingBond` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and hardness-vs-randomness statements are published-statement / cslib-declaration anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, `#P ⊆ FP`, `MajSAT ∈ P`, or `PP ⊆ P^{NP}`, and does not assert that no small-image derandomization exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0`, the two `INERTNESS` bookings, and the OUT-OF-REACH verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exhaustive subset, count, and GF(2) numerals are finite integer facts.
