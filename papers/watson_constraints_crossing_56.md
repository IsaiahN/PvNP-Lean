# WATSON ROOM 56: the joint necessary-constraint conjunction for a crossing ingredient (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file, `scripts/newmath_56_ground.py`, and its exact output `scripts/newmath_56_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     if the exact failing terms of ALL prior methods, taken as one joint
             constraint system, admit a manufactured object satisfying the
             whole conjunction C1..C9 (non-relativizing, additive precision < 1
             at exact half, sub-exponential uniform actions and description,
             multiplicity-faithful, sign-information-preserving through
             composition, integral constructibility, collapse-only premise,
             and A-side lower-bound non-relativization), then name the survivor
             and its exact Lean shape; if no object in closure(Gamma56)
             satisfies the conjunction, book ABSENCE-CROSSING-INGREDIENT-56
             and state the exact external import shape. SUPPORT x REACHABILITY
             x NOVELTY is evaluated BEFORE minting; any zero factor forces
             INERTNESS-<name>56 and mints NO candidate for that item.
HOURS:       one records-only derivation + one exact Python ground test
             (91.237 s wall clock, 300 s fixed cap; 40 exact truth-table
             instances over n in 4..8; 40 exhaustive Aut(f) <= S_n computations
             with up to 40,320 permutations per instance and 0 orbit-identity
             failures; 40 exact maximum hypercube-cut matchings with 0 law
             violations; 200 exact rational/integer quotient evaluations over
             5 named maps with 63 exact sign collisions and 0/5 satisfying TP;
             0 Lean compiles, 0 wrapper calls, 0 kernel receipts).
PRIOR CASE:  HEAD 18553a74 (Room 55, derandomization); papers/
             circuit_angle_relativization.md (C1-C9 audited receipts,
             CROSSES = 0, §6.1-6.2 BGS attribution disagreement);
             papers/watson_candidate_46.md (3 candidates REFUTED);
             papers/newmath_48.md, watson_lambda_production_50.md,
             watson_lambda_circuit_51.md, watson_lambda_tiling_52.md
             (Lambda-bond, LB_min <= tau_fiber <= tau_pair <= Lambda*);
             papers/watson_algorithmic_method_53.md (4 candidates);
             papers/watson_short_proofs_54.md (4 proof-system candidates);
             papers/watson_derandomization_55.md (5 hitting-set/PRG
             candidates, HitLaw/MajLaw, 2 INERTNESS bookings);
             papers/newmath_49.md (priced spec U49 = (A49, B49));
             kernel receipts FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42
             (50d8329c), FrontierTierC43.sharpPEqFP43_imp_pPEqP43
             (e6417d03), FrontierTierC45.missing_iff_PEqNP_imp_PPEqP45
             (fe993b22, imported statement only, outside declared closure);
             pinned cslib rev 4e3058677529fddd9cbef66184387b976c00e4b0.
ANALOGUE:    a locksmith who has tested twenty different picks and logged the
             exact broken tooth of each, then asks what a single key must
             satisfy to open all twenty at once (actors = the ledger's
             failing terms / the candidate ingredient / the exact half;
             currency = precision [count units], description [bits], actions
             [actions], certificate [bits], sign collisions [pairs], all five
             kept separate and never summed; anchor = the exact failing-term
             ledger and the 40-instance finite ground). Monty-Hall fractional
             coverage is search only ([B]).
LIMIT:       closure(Gamma56) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every finite-ground settlement below is a formal condition on
             this declared closure and fixed budget, never an impossibility
             proof for arbitrary polynomial-size circuits, automorphisms,
             involutions, or external imports. No crossing atom is supplied
             or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_56_ground.py` and emitted verbatim into `scripts/newmath_56_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 ledger policy | B1–B14, A1–A8, M2, EXT-V56 imported verbatim as **axioms** of the joint constraint system; **NOT re-derived** | 0 ledger re-derivations; the script computes only the three new candidate measurements and the TP audit |
| B2 exact circuit ground | `n ∈ {4,5,6,7,8}`; 7 carried families per n (`half`, `plus`, `minus`, `flip(x*)` for `x* ∈ {0, 1, 2^(n−2), 2^n−1}`) + 1 fixed new family `prng56(n)` (LCG seed `0x56`, multiplier `1103515245`, increment `12345`, modulus `2^31`, accepting count corrected to exact `2^(n−1)`) = 8 per n | 40 instances; `2^n = 16..256`; 0 ground-majority identity failures |
| B3 fixed action/description bars | `q1(d) = 8*d + 32` (carried, rooms 46/53/54/55) and `q2(d) = 2*d + 8` (tighter a-priori bar, room 54); `d = desc_C` in the room-46/53/54/55 convention `3 + Σ_gates(3 + 2⌈log₂(n+g+1)⌉)` | both reported; never re-widened, neither coefficient tuned after any number |
| B4 M56-1 automorphism law | exhaustive `Aut(f) = {π ∈ S_n : ∀x, f(x) = f(π(x))}` over all `n!` permutations; union-find orbit partition of `{0,1}^n`; exact orbit-weight count identity | 40 exact `Aut` computations (`n! ≤ 40,320`); 0 monochrome-orbit violations, 0 orbit-count identity failures |
| B5 M56-2 involution law | maximum bipartite matching in the hypercube cut `(S, U\S)` by augmenting paths; `fixed_points_adjacent = 2^n − 2ν` vs unrestricted optimum `|2|S| − 2^n|`; `AdjacentInvolutionDeficit = fixed_points_adjacent − |2|S| − 2^n|` | 40 exact matchings; 0 negative deficits; deficit fires on `prng56(5..8)` = `6, 2, 2, 4` |
| B6 M56-3 quotient maps | 5 declared before the run: `StockmeyerRel(q=4n)` (`1 + 1/q` deterministic relative factor), `UniqueWitness` (`SAT` iff `count > 0`), `TracePrefix` (first `2^(n−1)` truth-table bits scaled by 2), `LinearSubspace(H_lin image)` (`s = ⌈log₂ n⌉+1`), `MajorityVoteH_half` | 5 × 40 = 200 exact integer/Fraction evaluations; **63** sign collisions; **0/5** maps satisfy `TP` |
| B7 wall-clock cap | 300 s, hard abort → `BUDGET_ABORTED` + refusal booked | 91.237 s, `status = OK`, `budget_aborted = false` |
| B8(i) identity tolerance | **0** failures allowed, exact integer and rational arithmetic | 0 failures on 40 ground-majority checks, 40 orbit identities, 40 matching-deficit checks, 200 quotient evaluations |
| B8(ii) precision | strict majority `2^n < 2 * count` at `count ∈ {2^(n−1)−1, 2^(n−1), 2^(n−1)+1}`; additive precision `< 1` | held |
| B8(iii) refusals booked before the run | (i) relative-error / multiplicative approximation is not additive precision `< 1`; (ii) unique-witness isolation destroys multiplicity; (iii) fractional/Monty-Hall coverage is search, not a tiling proof obligation; (iv) a circuit-size **lower bound** for `PP` is SUBSTRATE, not a `PEqNP40 → PPEqP43` upper-bound bond; (v) `E`-hardness for PRGs is not supplied by `P = NP`; (vi) finite ground is not an asymptotic proof or kernel receipt; (vii) restricted-class / small-n success is not a uniform construction; (viii) no sliderule re-widening after any number | all enforced |
| B8(iv) five separate prices | `(a) description_bits` [bits], `(b) actions` [actions], `(c) certificate_bits` [bits], `(d) additive_precision` [count units] / majority sign, `(e) sign_collisions` [pairs], reported in separate columns, **never summed** (Fig 12 :125-130) | held apart |
| B8(v) claim boundary | no P = NP / no P != NP claim | held |

**Code-level speedup disclosure at identical budget ([A]).** `permute_mask` was replaced by an early-exit `permute_mask_fast` before the final results JSON was emitted: mathematically identical permutation-equality test, reducing wall clock from 130.801 s to 91.237 s with **bit-identical** outputs on all 40 instances, all 200 quotient evaluations, and all summary numerals (orbit summary, matching summary, and collision counts `20/27/6/4/6` verified equal before and after). No `n`, family, `q1`, `q2`, cap, seed, tolerance, or candidate was changed; no refusal was booked by post-hoc re-dial.

- **[B] Monty-Hall fractional coverage.** The `prng56` family, the 4 fixed single-flip positions, and the TP collision search are fixed search/selection diagnostics used to locate discriminating instances, not proof obligations and not receipts. All settlements are discharged by exact exhaustive `Aut`/orbit identities, exact augmenting-path matchings, exact integer/rational quotient sign-collision certificates, exact bar comparisons, or verbatim published theorem statements. B8's fractional dual `81/16` vs integral `τ_fiber = 9` is imported as a failing-term axiom, never re-used as a tolerance dial.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "find a crossing ingredient for `P = NP ⇒ PP = P`" splits before minting into three independently priced moves:
  1. **M-B (open, non-relativizing upper-bound bond):** `PEqNP40 → PPEqP43` (`CircuitSAT ∈ P ⇒ MajCircuitSAT ∈ P`) at additive precision `< 1` at exact half, uniformly over arbitrary polynomial-size circuits. This room manufactures candidates for the *joint conjunction* C₁…C₉ on M-B.
  2. **M-A (separate target, imported):** `#3SAT ∉ FP` (`#P ⊄ FP`). Its ledger A1–A8 constrains C9; no lower-bound proof is attempted here, and no conclusion about M-A is claimed.
  3. **M2 (settled, relativizing hub, IMPORTED):** `PP = P ⇔ #P = FP` (Arora–Barak Lemma 17.7; `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). Never re-derived, never counted as traction on M-B.
  4. A second unbundling inside M-B separates **five prices that are never summed** (description bits / actions / certificate bits / additive precision / sign collisions), **additive precision vs relative error**, **multiplicity vs support**, **upper-bound vs lower-bound direction**, and **information preservation vs information erasure** (C8). UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE books `ABSENCE-CROSSING-INGREDIENT-56` and states the external import shape in §8.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Γ56)` = `closure(Γ55)` (`18553a74`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/newmath_48.md`, `papers/newmath_49.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, `papers/watson_lambda_tiling_52.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/watson_derandomization_55.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50/51/52/53/54/55 ground scripts and results) + this room's `scripts/newmath_56_ground.py`, `scripts/newmath_56_ground_results.json`, `papers/watson_constraints_crossing_56.md`, and the published statements cited in §0 S1–S5. Outside `closure(Γ56)` the universe is **unclosed and a compound of infinity**: all polynomial-size circuit families, all automorphism groups, all involutions, all quotient maps, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", "INERTNESS", or "ABSENCE" below is a formal condition on this declared closure and fixed finite ground, never an impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact venue/page/URL; finite-ground identities anchor to exact permutation, union-find, augmenting-path, integer, and `Fraction` computations in `scripts/newmath_56_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged, per `circuit_angle_relativization.md` §6.1-6.2) | **REFUTES** every relativizing construction, including `Σ₂` automorphism search under `P^A = NP^A ⇒ PH^A = P^A`, augmenting-path cut matching in `FP^NP`, and all 5 audited quotient maps. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count and any oracle-simulating bond (B7). Published theorem statement. |
| **S3 necessity of non-relativization** | `PP` is not known to be in `PH` or `P^NP`; Arora–Barak Exercise 17.5 (PDF p.386): "Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time." | **CONFIRMS** C7; separates the crossing upper bound from bounded-error `BPP` derandomization. |
| **S4 composition-closure law** | `Rel` (relativizing constructions) is closed under composition; any crossing composite must contain a non-relativizing component whose sign-information survives every downstream map (§2.3, Lemma 56.1–56.3) | **DERIVES** C7 and C8 jointly; explains why no arrangement of ledger erasure maps can cross. Anchored to S1/S2; not a kernel receipt. |
| **S5 Vinodchandran 2005 / Aaronson (external addendum)** | N. V. Vinodchandran, "A note on the circuit complexity of PP", *Theoretical Computer Science* 2005: `PP ⊄ SIZE(n^k)` for every fixed integer k, proved by a non-relativizing argument (Karp–Lipton-style collapse + alternation); S. Aaronson, "Oracles Are Subtle But Not Malicious", **arXiv:cs/0504048** (NOT `cs/0504062`), ECCC TR05-040, on why this lower bound is not captured by ordinary relativization | **SUPPORT NONZERO** for "a published non-relativizing PP technique exists" — do NOT book `SUPPORT = 0` on that generic claim. Its direction is a **circuit-size lower bound for PP**, not the decision-to-counting upper bound `PEqNP40 → PPEqP43`, so it is classified **SUBSTRATE (does not cross B)** alongside C1/C4 of `circuit_angle_relativization.md`. **Disagreement reported with the earlier nine-candidate audit** (which listed no non-relativizing PP receipt), never averaged. No prior verdict changed. |

**Shadow-test consequence.** Non-relativization is *available* in the literature (S5), so the obstruction is not "no non-relativizing PP technique exists". The obstruction is the **direction × information-preservation × price** conjunction: the known non-relativizing PP receipt is a lower bound, and every upper-bound construction in `closure(Γ56)` is either relativizing (S1/S2), information-erasing (C8), or pays `2^n` (C2).

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** (a) the exact failing-term ledger of all prior methods, (b) the priced necessary-constraint conjunction C₁…C₉ that ANY crossing ingredient must satisfy simultaneously, (c) a manufactured candidate object tested against the *whole* conjunction rather than one method at a time. Symmetry: decision, counting, witness multiplicity, orbit symmetry, and threshold sign are NOT interchangeable (Fig 9 :60); scale = uniform `poly(|C|)` over arbitrary polynomial-size circuits, not a finite family, not an oracle transcript, not a restricted class.
- **Constraint-ledger domain:** actors = the named failing terms B1–B14 / A1–A8 / M2 / EXT-V56; currency = precision [count units], description [bits], actions [actions], certificate [bits], sign collisions [pairs], never summed; anchor = exact failing-term numerals imported as axioms, never re-derived.
- **Automorphism-orbit domain:** actors = `Aut(f) ≤ S_n`, its orbits on `{0,1}^n`, orbit weights, accepting orbits; currency = `|Aut|`, `orbits` [actions: orbit-representative acceptance queries], `description_bits` [bits]; anchor = exhaustive `n!` permutation equality and exact orbit-weight count identity (`Σ_{accepting orbits} |orbit| = |S|`).
- **Involution / cut-matching domain:** actors = accepting set `S`, rejecting set `U\S`, hypercube-adjacent sign-reversing pairs, unmatched fixed points; currency = `ν` [pairs / verification actions], `2^n` [cut-edge actions], `fixed_points_adjacent` [points], `AdjacentInvolutionDeficit` [points]; anchor = exact augmenting-path maximum matching and `SignInvolutionLaw` (`fixed_points_adjacent ≥ |2|S| − 2^n|`).
- **Quotient / information domain:** actors = truth tables `tt`, quotient maps `T`, sign-collision pairs; currency = `sign_collisions` [pairs], additive error [count units], never summed; anchor = exact integer/`Fraction` evaluation of 5 named maps on 40 instances and `TP(T)`.
- **Barrier domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}, SIZE(n^k)`; currency = oracle queries + time + circuit size; anchor = published statements S1–S5 (no kernel receipt).
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] (M-A vs M-B vs M2; upper-bound vs lower-bound direction; five separate prices; precision vs price vs multiplicity; information preservation vs erasure). Dependency order (Fig 3 :20-23): shadow test → fixed budget → constraint conjunction C₁…C₉ + composition-closure law → SUPPORT × REACHABILITY × NOVELTY guard → 3 candidates → exact ground → settlements → Lean-shape specification. A claim about a crossing ingredient read below the `n ≤ 8` finite-ground break or below the S1 shadow break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION.** Taking the exact failing terms of ALL previously tested methods as a JOINT constraint system, what is the minimal set of necessary conditions that ANY crossing ingredient must satisfy simultaneously — and can we manufacture a candidate object that satisfies the whole conjunction rather than one method at a time? If none exists in `closure(Γ56)`, book the named absence and state the exact external import shape.

In effect terms, a crossing ingredient `Φ` is a typed transform that, given `hD : CircuitSAT ∈ P (encCircuit 1)`, returns an algorithm deciding `2^n < 2·|{x : C(x)=1}|` for arbitrary polynomial-size circuits `C`, i.e. `MajCircuitSAT ∈ P` (and by M2, `#P = FP`). Every prior room attacked one method and obtained one exact failing term; this room treats the whole ledger as a **simultaneous** constraint system and asks whether any single object can satisfy all of them at once.

**Shape as an ordinary bound term (`SHAPE56`, Fig 5 :65-66):** slots = `(C1 SignExact, C2 SubExponentialActionLaw, C3 MultiplicityFaithful, C4 UniformCircuitDomain, C5 CollapseOnlyPremise, C6 IntegralConstructive, C7 NonRelativizing, C8 SignInformationPreserved, C9 LowerBoundNonRelativizing)`; bond = `⇒` (non-relativizing decision-to-counting upper bound, `⇒` not `→`); falsifiers = the exact failing-term ledger B1–B14/A1–A8, S1/S2/S4, and the 63 TP collisions of M56-3; prices = `(a) description_bits` [bits], `(b) actions` [actions], `(c) certificate_bits` [bits], `(d) additive_precision` [count], `(e) sign_collisions` [pairs], kept separate; exact ground witness = `half(8)` (`128`, FALSE) vs `plus(8)` (`129`, TRUE) vs `minus(8)` (`127`, FALSE), plus `prng56(8)` (`128`, FALSE, trivial automorphism group). Bound before the run; it accrues a residual like any other term.

## S2 - ROUTE (step 2) and the priced necessary-constraint specification C₁…C₉

ROUTE = **BROKEN · mechanism** on the *joint* residual (a mint is owed: the joint constraint system itself plus manufactured candidates tested against it), with one **TRANSFERRED / SUBSTRATE** item (S5 Vinodchandran, nonzero SUPPORT for non-relativizing PP, wrong direction) and one **REFUTED** item (relativizing `FP^NP` search, inert by S1/S2 + NOVELTY = 0).

### 2.1 The joint constraint conjunction (imported ledger as axioms)

Each condition below is **necessary** for any crossing ingredient `Φ` and is priced in its own units. Sources are cited to the starting constraint ledger; no failing term is re-derived here.

| id | side | necessary condition | exact ledger failing terms it excludes | price coordinate |
|---|---|---|---|---|
| **C1** | B | **SignExact.** `Φ(hD, C)` decides `2^n < 2·count(C)` with additive precision `< 1` at `count ∈ {2^(n−1)−1, 2^(n−1), 2^(n−1)+1}`; no multiplicative/relative approximation, no randomized advice approximation, no bounded-error gap | B2 (`f/q = 0.5, 1.3333, 4, 42.6667, 512` at `q=4n`, needs `q > 2^(n−1)`); B11 (`2^n` EQ queries vs `n+1` threshold queries); B12 (`MajLaw h = 2^m`); B14 (randomized `card/Rr` + advice); room-55 `MajLaw` | `(d) additive_precision` [count units] = 0 |
| **C2** | B | **SubExponentialActionLaw.** `(b) actions` ≤ `q1(d) = 8d+32` and `q2(d) = 2d+8`, and `(a) description_bits` = `poly(d)`, uniformly; no `2^n` truth-table, branch, coefficient, trace, proof, or full-cube enumeration | B3 (`2^{n+1}−2` SAT calls, `8190 > 1208`); B4 (`nnz = 2^{n−1}−1`, `4095 > 1208`, `65535 > 1632`); B8 (`Λ* = Ω(2^n/n)` whp, `Λ*=12` at n=7, `U_Π = 2^{m+1}−1`); B10 (`2^n` actions); B11 (`proof_bits = 2^n+(n+1) = 265 > 168` at `half(8)`); B12 (`H_full` `2^n` actions); B13 (`(68, 1/8, r68, 2)` degree-2 full-cube dual NO) | `(a) description_bits` [bits], `(b) actions` [actions], separate |
| **C3** | B | **MultiplicityFaithful.** `Φ` must preserve integer witness/path multiplicity up to the exact threshold, not factor through `support(f)`, a unique witness, a GF(2) annihilator, or a linear-subspace vote | B1 (`2^{n−t}` branches, witness ≠ count); B5 (`|S| = 2^{n−1}+1 > 2^k`, `0/1,048,576` injective maps at n=5,k=4); B6/B7 (VV/MVV uniqueness destroys multiplicity; `#P ⊆ FP^NP` fails relative to folklore oracle); B10 (20 trace-support + 20 diagonal collision groups with opposite majority, 165/220 mismatches); B12 (`H_lin` annihilator `λ=1`, `Δ=2^(n−1)`) | `(d) additive_precision` [count], `(e) sign_collisions` [pairs] |
| **C4** | B | **UniformCircuitDomain.** domain = arbitrary polynomial-size `Circuit signature n 1`; no restricted circuit class, bounded depth, bounded degree, advice, or special gate family | B13 (`Dfun89` degree-2 full cube); B14 (`XorThrThr2`); C1/C4 of `circuit_angle_relativization.md` (CTW, Razborov–Smolensky, Håstad, Williams); **EXT-V56** lower-bound substrate | `(a) description_bits` [bits] of the admitted domain |
| **C5** | B | **CollapseOnlyPremise.** only premise is `P = NP` (which implies `PH = P`); no `E`/average-case hardness premise, no unsupplied advice | B12 (hardness premises `SUPPORT = 0`); room-55 `INERTNESS-EHardnessPRGFromPeqNP55` | premise SUPPORT [0/1] |
| **C6** | B | **IntegralConstructive.** any block/decomposition/cover used by `Φ` must be integral and constructible in polynomial actions; fractional or Monty-Hall coverage is search only ([B]) | B8 (`LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*`; TRIBES_4 `LB_min = 6`, fractional dual `81/16`, `τ_fiber = τ_pair = 9`, `k ≤ 8` infeasible over `7,866,259` cosets); [B] | `(b) actions` [actions], integrality [exact] |
| **C7** | COMP | **NonRelativizing.** `Φ ∉ Rel`: there is an oracle `A` with `P^A = NP^A` and `PP^A != P^A` relative to which `Φ` fails, plus Beigel 1994 `P^{NP^A} ⊄ PP^A`; **nonzero SUPPORT for non-relativizing PP exists (S5), but its direction must be an upper bound** | A1 (diagonalization relativizes; PSPACE oracle gives `#P^A ⊆ FP^A`); B7 (`#P ⊆ FP^NP` fails relative to folklore oracle); S5 direction mismatch (SUBSTRATE) | oracle-refutation [S1/S2], direction [lower/upper] |
| **C8** | COMP | **SignInformationPreserved.** if `Φ = T_k ∘ … ∘ T_1 ∘ Φ_nr`, every downstream map `T_i` must satisfy `TP(T_i)` (§2.3): no two circuits of opposite exact majority sign may be identified by `T_i`; approximation, isolation, trace-summarization, coset aggregation, and majority-vote hashing are forbidden downstream | B2/B14 (approximation erases threshold bit); B5–B7 (isolation erases multiplicity); B10 (trace summarization); B8 (coset aggregation); B12 (hitting-set majority vote); M56-3 (63 exact sign collisions, 0/5 `TP`) | `(e) sign_collisions` [pairs] = 0 |
| **C9** | A | **LowerBoundNonRelativizing.** any proof of `#3SAT ∉ FP` (equivalently blocking `#P = FP`, linked to M-B by M2) must be non-relativizing, avoid natural-property and Boolean-input arithmetization transfers, and avoid delayed diagonalization; its non-relativizing content must be consistent with C7/C8 | A1 (relativizes); A3 (`k=15` unrealizable over `43,146` union masks); A4 (3-gate XOR circuit; Shannon bound `−64842.162` at `N=16, s=32`); A5–A8 (arithmetic/rank/mod-k/geometric transfers fail on Boolean inputs) | non-relativizing content [same as C7/C8], never summed |

**Minimality (irredundancy relative to the ledger).** C₁…C₉ is minimal in the sense that no condition follows from the other eight on the imported ledger, and dropping any one re-admits a named failing term: drop C1 → B2 Stockmeyer; drop C2 → B3/B4/B11/B12; drop C3 → B5/B6/B7; drop C4 → B14 CTW / EXT-V56 direction error; drop C5 → B12 hardness premise; drop C6 → B8 fractional coverage; drop C7 → A1/B7 relativizing search; drop C8 → any downstream erasure of the non-relativizing component; drop C9 → A1/A3/A4/A5–A8 lower-bound route. It is a **necessary** conjunction, not a sufficient one, and no claim is made that it is exhaustive outside `closure(Γ56)`.

### 2.2 Separation of A-side, B-side, and composition constraints

- **A-side (C9 only):** constraints on any proof of `#3SAT ∉ FP`. Imported; not attempted here.
- **B-side (C1–C6):** constraints on any ingredient for `PEqNP40 → PPEqP43`. Precision (C1), action/description price (C2), multiplicity (C3), uniformity/direction (C4), premise (C5), integrality (C6) are separate coordinates and **never summed** (Fig 12 :125-126).
- **Composition-side (C7–C8):** constraints on how a non-relativizing component may be composed with downstream maps. C7 says a non-relativizing component is necessary; C8 says its sign-information must survive the rest of the chain.

### 2.3 Derivation of the composition-closure law (exact form)

Let `Rel` be the class of constructions whose correctness statement is invariant under substitution of an arbitrary oracle `A`: `Φ ∈ Rel` iff `∀A, Correct_Φ(A)`. Let `I_Φ(A)` denote the information `Φ` uses beyond what `P^A = NP^A` supplies.

**Lemma 56.1 (closure of `Rel`).** If `Φ, Ψ ∈ Rel` then `Φ ∘ Ψ ∈ Rel`. *Proof.* By induction on the composition tree: `Correct_Ψ(A)` holds for every `A` and `Correct_Φ(A)` holds for every `A`, so feeding `Ψ`'s output to `Φ` preserves correctness uniformly in `A`; the composite correctness statement is `∀A, Correct_Φ(A) ∧ Correct_Ψ(A)`, hence relativizes. ∎

**Corollary 56.2 (necessity of a non-relativizing component).** Let `Φ` be a crossing ingredient in the sense that relative to any oracle `A` with `P^A = NP^A`, the composed construction would decide `PP^A`. By S1 there exists `A` with `P^A = NP^A` and `PP^A != P^A`, so `Correct_Φ(A)` fails for that `A`, hence `Φ ∉ Rel`. By Lemma 56.1, at least one component of `Φ` lies outside `Rel`, and `I_Φ(A)` is exactly the non-relativizing information it supplies. ∎

**Definition (Threshold-Preservation, `TP`).** A quotient map `T` on circuit truth tables satisfies `TP(T)` iff for all `C, C'` with `2^n < 2·count(C)` and `2^n ≥ 2·count(C')`, `T(C) ≠ T(C')`. Equivalently, the majority sign factorizes through `T`.

**Corollary 56.3 (information preservation through composition = C8).** Let `Φ = T_k ∘ … ∘ T_1 ∘ Φ_nr` with `Φ_nr ∉ Rel`. If `TP(T_i)` fails for some `i`, there exist `C, C'` of opposite exact majority sign with `T_i(…Φ_nr(C)) = T_i(…Φ_nr(C'))`, so no downstream component can recover the sign from `T_i`'s output; `Φ` violates C1. Hence every downstream map must satisfy `TP`. The ledger's erasure families are exactly maps with `TP` failing: approximation (B2/B14), isolation (B5–B7), trace-summarization (B10), coset aggregation (B8), and hitting-set majority vote (B12), confirmed by the exact sign-collision receipts in §S5.4. ∎

**Attribution / direction note (S5).** Vinodchandran 2005 (`PP ⊄ SIZE(n^k)`, non-relativizing; discussed in Aaronson, arXiv:cs/0504048, ECCC TR05-040) supplies a genuine `Φ_nr ∉ Rel` whose object is `PP`, so C7's SUPPORT is **not** zero in general. But its direction is a circuit-size **lower bound**, so it cannot appear as the upper-bound component of `Φ` (C4); it is SUBSTRATE, alongside C1/C4 of `circuit_angle_relativization.md`. The disagreement with that earlier nine-candidate audit, which listed no non-relativizing PP receipt, is reported here and never averaged.

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every item is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>56` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `(a) description_bits`, `(b) actions`, `(c) certificate_bits`, `(d) additive_precision`, `(e) sign_collisions` in their own units, never summed; `cost(R)` is the unattached non-relativizing upper-bound crossing ingredient satisfying C₁…C₉; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate / item | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not C1–C9 of `circuit_angle_relativization.md`, not rooms 46/53/54/55, not a B3+B4+B8+B10+B11+B12 recombination) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-RelativizingFPNPJoint56** | 1 — cslib `SharpP.exists_deterministic_approxCount_of_NP_subset_P`, `seedDecider`, `TargetedHSGExists`; B6/B7 | 1 — S1/S2 shadow test + 40-instance TP audit | **0** — verbatim relativizing relabeling of `circuit_angle_relativization.md` C6, room 46 `SelfReduceDPLL46`, room 53 `INERTNESS-BlackBoxCount53`, room 54 `INERTNESS-BlackBoxCountProof54`, room 55 `INERTNESS-RelativizingFPNPHSG55` | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY); ROUTE = **REFUTED** by S1/S2 |
| **SUBSTRATE-Vinodchandran56** (S5) | **1** — Vinodchandran 2005 *TCS* `PP ⊄ SIZE(n^k)` non-relativizing; Aaronson arXiv:cs/0504048 / ECCC TR05-040 (SUPPORT for non-relativizing PP is NONZERO; generic SUPPORT = 0 claim explicitly forbidden) | 1 — published statement + direction audit | 1 — genuinely absent from `circuit_angle_relativization.md` C1–C9 | n/a (not a crossing candidate) | **TRANSFERRED / SUBSTRATE**: does not target the conjunction (lower bound ≠ upper bound, C4); no candidate minted, no INERTNESS-SUPPORT=0 booking |
| **M56-1 `AutomorphismOrbitCount56`** | 1 — exact `Aut(f) ≤ S_n` orbit decomposition; under `P = NP` (`PH = P`) automorphism generators are `Σ₂`-searchable in polynomial time; orbit acceptance uses only `hD` | 1 — 40 exhaustive `Aut`/orbit computations (`n! ≤ 40,320`), 0 orbit-identity failures, exact `q1`/`q2` comparison | 1 — no symmetry/orbit-quotient counting bond appears in B1–B14, C1–C9 of `circuit_angle_relativization.md`, or rooms 46/53/54/55; B8 uses affine cosets of `F_2^n` for minority-fiber tiling, not `Aut(f)` orbits with exact orbit weights | **1** | MINT |
| **M56-2 `SignReversingInvolution56`** | 1 — hypercube-cut bipartite matching between `S` and `U\S`; `SignInvolutionLaw` and new `AdjacentInvolutionDeficit`; matching search in `FP^NP` | 1 — 40 exact augmenting-path maximum matchings, 0 negative deficits, exact `q1`/`q2` comparison on pair checks and cut-edge actions | 1 — sign-reversing involutions / fixed-point sign certificates do not appear in the ledger; B8's pair-injective coset tiling pairs minority-fiber cosets inside a Λ-tree, not global adjacent involutions on the full cube with `|2|S|−2^n|` fixed-point law | **1** | MINT |
| **M56-3 `ThresholdPreservingQuotient56`** | 1 — `TP` definition, Lemma 56.1–56.3 composition-closure law, 5 named quotient maps drawn from the ledger | 1 — 200 exact integer/`Fraction` sign-collision evaluations on 40 instances; 63 exact collisions; 0/5 `TP` | 1 — first joint information-preservation audit unifying approximation, isolation, trace-prefix, linear-subspace vote, and hitting-set majority under one threshold-quotient currency (`sign_collisions` [pairs]); no prior room priced C8 | **1** | MINT |

**Product verdict before minting:** 3 genuinely new candidates have `SUPPORT × REACHABILITY × NOVELTY = 1 × 1 × 1 = 1` and are minted below; the relativizing `FP^NP` item has product `0` (NOVELTY = 0, ROUTE = REFUTED), booked `INERTNESS-RelativizingFPNPJoint56` with NO candidate minted; the Vinodchandran receipt is TRANSFERRED/SUBSTRATE with SUPPORT = 1 and no crossing candidacy. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_56_ground.py`; exact output `scripts/newmath_56_ground_results.json`; Python exact `int` and `Fraction` arithmetic, 91.237 s, `status = OK`, `budget_aborted = false`, 0 identity failures.

### S5.0 Ground conventions (fixed before the run)

For `U = {0,1}^n`, `N = 2^n`, truth table `tt` with bit `x` = `C(x)`, `count = tt.bit_count()`, strict majority `2·count > N` (matching cslib `MAJSAT`). Instances per n: `half` = parity (count `2^(n−1)`, FALSE), `plus` = parity OR `[x=0]` (count `2^(n−1)+1`, TRUE), `minus` = parity AND NOT `[x=1]` (count `2^(n−1)−1`, FALSE), 4 fixed `flip(x*)` = parity XOR `[x=x*]` for `x* ∈ {0, 1, 2^(n−2), 2^n−1}`, and `prng56` = fixed LCG truth table corrected to exact `2^(n−1)` (FALSE). `desc_C` and `q1`/`q2` are the carried room-46/53/54/55 conventions.

| n | `2^(n-1)-1 / 2^(n-1) / 2^(n-1)+1` | `desc_C` (half / non-half) | `q1(d_half)` | `q2(d_half)` | `q2(d_non-half)` | `2^n` |
|---|---|---|---|---|---|---|
| 4 | 7 / 8 / 9 | 30 / 61 | 272 | 68 | 130 | 16 |
| 5 | 15 / 16 / 17 | 41 / 74 | 360 | 90 | 156 | 32 |
| 6 | 31 / 32 / 33 | 54 / 87 | 464 | 116 | 182 | 64 |
| 7 | 63 / 64 / 65 | 67 / 100 | 568 | 142 | 208 | 128 |
| 8 | 127 / 128 / 129 | 80 / 117 | 672 | 168 | 242 | 256 |

40/40 exact ground-majority identities matched; 0 identity failures (B8(i)).

### S5.1 M56-1 `AutomorphismOrbitCount56`: exact orbit law survives finite ground; relativization kills crossing

**Exact finite law (OrbitQuotientLaw).** For `Aut(f) = {π ∈ S_n : ∀x, f(x) = f(π(x))}`, the orbits of `{0,1}^n` under `Aut(f)` are monochromatic, and `|S| = Σ_{accepting orbits} |orbit|`. Hence an algorithm that computes `Aut(f)` generators and tests one representative per orbit recovers the exact count with `|U/Aut(f)|` acceptance actions, preserving multiplicity (C3) and sign (C1) with integral orbits (C6). Verified on all 40 instances: **0 monochrome-orbit violations, 0 orbit-count identity failures**.

| n | `q2(half)` | `q2(non-half)` | orbits `half` | orbits `plus` | orbits `minus` | orbits `prng56` | `|Aut|` `half` / `plus` / `minus` / `prng56` |
|---|---|---|---|---|---|---|---|
| 4 | 68 | 130 | 5 | 5 | 8 | 16 | `24 / 24 / 6 / 1` |
| 5 | 90 | 156 | 6 | 6 | 10 | 32 | `120 / 120 / 24 / 1` |
| 6 | 116 | 182 | 7 | 7 | 12 | 64 | `720 / 720 / 120 / 1` |
| 7 | 142 | 208 | 8 | 8 | 14 | 128 | `5040 / 5040 / 720 / 1` |
| 8 | 168 | 242 | 9 | 9 | 16 | 256 | `40320 / 40320 / 5040 / 1` |

- On the 35 carried instances (`half`, `plus`, `minus`, 4 flips at each n): max orbits = **16** (`minus(8)`), **0/35** `q2` violations, **0/35** `q1` violations. `half(8)` and `plus(8)` have `|Aut| = 8! = 40,320` and only 9 orbits (weight classes), well inside `q2 = 168` (`half`) / `242` (`plus`); `minus(8)` has `|Aut| = 7! = 5,040` and 16 orbits. This is the first candidate in this closure to satisfy **C1, C2, C3, C4, C5, C6, C8** on the entire carried finite ground, including `half`/`plus`/`minus` at n = 8.
- On the 5 fixed `prng56` instances: `|Aut| = 1` on all 5, so orbits = `2^n` = `16, 32, 64, 128, 256`; **1/5** `q2` violation at `prng56(8)` (`256 > 242` [actions]); `prng56(7)` (`128 ≤ 208`) stays inside `q2` only by the finite-bar slack. Exact `q2` failing term = **`256 > 242` at `prng56(8)`**.
- **Shadow test S1/S2 (decisive).** Under `P = NP`, `PH = P`, so finding `Aut(f)` generators (a `Σ₂^p` search whose verification `∃x, C(x) ≠ C(πx)` is in `NP`) is in `FP^NP = FP`, and orbit-representative acceptance uses `hD`. Relative to the folklore oracle `A` with `P^A = NP^A`, `PH^A = P^A` holds as well, so the entire construction is in `P^A`; it would put `PP^A ⊆ P^A`, contradicting `PP^A != P^A`. **ROUTE = REFUTED** as a crossing (C7 = 0); **SURVIVES-FINITE** as the exact `OrbitQuotientLaw`.

**Settlement M56-1.** **SURVIVES-FINITE / REFUTED-with-exact-term (`256 > 242` at `prng56(8)`) / OUT-OF-REACH as a crossing** (S1/S2 kill C7; orbit symmetry is not a non-relativizing resource).

### S5.2 M56-2 `SignReversingInvolution56`: exact fixed-point law and a new adjacent-involution deficit

**Exact finite law (SignInvolutionLaw + AdjacentInvolutionDeficit).** A sign-reversing involution pairs accepting with rejecting points; its unmatched fixed points all lie on the majority side and number `|2|S| − 2^n|` in the unrestricted optimum. Restricting to **hypercube-adjacent** pairs (each verifiable in `O(1)` actions plus 2 `hD` calls) gives a maximum cut matching of size `ν` and `fixed_points_adjacent = 2^n − 2ν ≥ |2|S| − 2^n|`. The exact surplus `AdjacentInvolutionDeficit := fixed_points_adjacent − |2|S| − 2^n|` is a **new named obstruction**: locality of the pairing can force unmatched points even at exact half.

| n | `q2(half)` | `q2(non-half)` | `ν` `half` | `ν` `plus` | `ν` `minus` | `ν` `prng56` | `fixed_points_adjacent` `prng56` | `AdjacentInvolutionDeficit` `prng56` | cut-edge actions `n·2^(n−1)` |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 68 | 130 | 8 | 7 | 7 | 8 | 0 | 0 | 32 |
| 5 | 90 | 156 | 16 | 15 | 15 | 13 | 6 | **6** | 80 |
| 6 | 116 | 182 | 32 | 31 | 31 | 31 | 2 | **2** | 192 |
| 7 | 142 | 208 | 64 | 63 | 63 | 63 | 2 | **2** | 448 |
| 8 | 168 | 242 | 128 | 127 | 127 | 126 | 4 | **4** | 1024 |

- Certificate verification price `(b) actions_pair_checks = ν` is inside `q2` on **40/40** instances (`max ν = 128 ≤ 168` at `half(8)`, `126 ≤ 242` at `prng56(8)`); 0 negative deficits, 0 law violations. `half(n)` achieves `ν = 2^(n−1)` and `0` fixed points (perfect pairing); `plus(n)`/`minus(n)` achieve `ν = 2^(n−1)−1` and `2` fixed points (`2^n − 2ν = 2 = |2|S| − 2^n|`, i.e. the exact sign surplus is two points, but the pairing has `2^(n−1)−1` pairs).
- **Two action prices reported separately, never summed:** certificate verification `ν` [actions] vs matching-search cut enumeration `n·2^(n−1)` [actions] = `1024` at n = 8, exceeding `q2 = 168` (`half(8)`) and `q2 = 242` (`prng56(8)`). Exact failing term = **`1024 > 168` cut-edge actions at n = 8**; and the new local obstruction = **`AdjacentInvolutionDeficit = 6` at `prng56(5)`** (also `2, 2, 4` at n = 6, 7, 8).
- **Shadow test S1/S2 (decisive).** Cut matching via `hD` is in `FP^NP`; relative to folklore oracle `A` with `P^A = NP^A`, it is in `P^A` and would put `PP^A ⊆ P^A`, contradicting `PP^A != P^A`. **ROUTE = REFUTED** as a crossing (C7 = 0); **SURVIVES-FINITE** as the exact `SignInvolutionLaw` + `AdjacentInvolutionDeficit` receipt.

**Settlement M56-2.** **SURVIVES-FINITE / REFUTED-with-exact-term (`1024 > 168` cut-edge actions at n=8; `AdjacentInvolutionDeficit = 6` at `prng56(5)`) / OUT-OF-REACH as a crossing** (S1/S2 kill C7).

### S5.3 M56-3 `ThresholdPreservingQuotient56`: exact TP audit and composition-closure receipt

`TP(T)` (§2.3) is tested on 40 instances × 5 named ledger quotient maps = 200 exact evaluations; a sign collision is an instance where the map's majority bit disagrees with `2^n < 2·count` (equivalently identifies a TRUE circuit with a FALSE one in the induced quotient).

| quotient map (from the ledger) | sign collisions / 40 | `TP` holds? | exact first collision (n, tag, count) | exact failing term |
|---|---|---|---|---|
| `StockmeyerRel(q=4n)` (B2) | **20** | NO | `half(4)`, count `8`, `ĉ = 17/2`, sign TRUE vs exact FALSE | relative error `1/2` [count] flips exact-half sign |
| `UniqueWitness` (B5/B6/B7) | **27** | NO | `half(4)`, count `8`, output `SAT`, sign TRUE vs exact FALSE | additive error `7` [count]; multiplicity destroyed |
| `TracePrefix` (B10) | **6** | NO | `flip(2^n−1)(4)`, count `9`, scaled `8`, sign FALSE vs exact TRUE | `Δ = 1` [count] flips sign |
| `LinearSubspace(H_lin image)` (B12) | **4** | NO | `prng56(4)`, count `8`, `|H|=8, |H∩S|=5, seed=3`, sign TRUE vs exact FALSE | `Δ = 2` [count]; GF(2) annihilator `λ = 1` class |
| `MajorityVoteH_half` (B12) | **6** | NO | `flip(2^n−1)(4)`, count `9`, scaled `8`, sign FALSE vs exact TRUE | `Δ = 1` [count]; `HitLaw`/`MajLaw` gap |
| **TOTAL** | **63** | **0/5** | — | — |

**Exact receipt.** **0/5 maps satisfy `TP`**, with 63 exact sign collisions over 40 instances; hence every ledger erasure map is information-erasing with respect to C8 and cannot appear downstream of any non-relativizing component in a crossing composition (Corollary 56.3). By Lemma 56.1, no composition of relativizing maps can leave `Rel`; by Corollary 56.2, a non-relativizing component is necessary; by Corollary 56.3, its sign-information must be preserved. M56-1 and M56-2 are *preserving* quotients (C8 holds within their own step: orbit weights and fixed points carry the exact sign), but they fail C7 (relativizing); M56-3's five audited maps fail C8 and C7 simultaneously.

**Settlement M56-3.** **SURVIVES-FINITE** as the exact `TP` audit and the composition-closure law (Lemma 56.1–56.3) / **REFUTED-with-exact-term** for each of the 5 quotient maps (`63` sign collisions, `0/5` `TP`) / **OUT-OF-REACH** as a crossing.

### S5.4 Joint C₁…C₉ scorecard and settlements

| candidate | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9 | joint settlement |
|---|---|---|---|---|---|---|---|---|---|---|
| **M56-1** | PASS | FAIL (`256 > 242` at `prng56(8)`; PASS on all 35 carried) | PASS | PASS | PASS | PASS | **FAIL (S1/S2)** | PASS (preserving step) | n/a (upper bound) | **SURVIVES-FINITE / REFUTED-with-exact-term / OUT-OF-REACH** |
| **M56-2** | PASS | FAIL (`1024 > 168` cut-edge actions at n=8; PASS on `ν` pair checks 40/40) | PASS | PASS | PASS | PASS | **FAIL (S1/S2)** | PASS (preserving step) | n/a (upper bound) | **SURVIVES-FINITE / REFUTED-with-exact-term / OUT-OF-REACH** |
| **M56-3** | FAIL (63 sign collisions) | PASS (audit) | FAIL | PASS (audit) | PASS (audit) | PASS | **FAIL (S1/S2)** | **FAIL (0/5 `TP`)** | n/a (composition audit) | **SURVIVES-FINITE as law / REFUTED-with-exact-term as mechanism** |
| **INERTNESS-RelativizingFPNPJoint56** | — | — | — | — | — | — | — | — | — | **INERTNESS** (NOVELTY = 0) + **REFUTED** (S1/S2); no candidate minted |
| **SUBSTRATE-Vinodchandran56** | — | — | — | **direction mismatch** | — | — | SUPPORT = 1 | — | lower-bound substrate | **TRANSFERRED / SUBSTRATE**, not a crossing (S5) |

**CROSSES = 0 in `closure(Γ56)`.** No manufactured object satisfies C₁∧…∧C₉ simultaneously: the two *preserving* candidates (M56-1, M56-2) fail C7 (relativization) and C2 at the stated exact terms, while the *joint information audit* (M56-3) shows every ledger erasure map fails C8 with 63 exact sign collisions. The one genuinely non-relativizing PP receipt (S5) is lower-bound substrate and fails C4's direction requirement.

## S6 - PROMOTE (step 6): R_T metered

`R_T = gap(x, (T_E ∘ T_A)(x))`: 0 generators crossed up, 0 replays crossed down, **0 promotions** this room. `OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, and `TP` are finite-ground *measurements* and the `TP` composition closure is a derivation from S1/S2, not a kernel-settled crossing atom. No playback is promoted across the finite-ground/asymptotic seam (Fig 6 :22, Fig 12 :126).

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a crossing ingredient satisfying C₁…C₉ already in `closure(Γ56)` and unfound? NO: `circuit_angle_relativization.md` audited 9 receipts (CROSSES = 0); rooms 46/48/50/51/52/53/54/55 settled every named candidate in those rooms with CROSSES = 0 at every room; `tierc_45` left `PEqNP_imp_PPEqP45` uninhabited; S5's non-relativizing PP receipt is lower-bound substrate, not an upper-bound bond. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the joint residual to four new named measurements: `OrbitQuotientLaw` (`|Aut|` up to `40320`, orbits `5..16` on the 35 carried instances, `256 > 242` at `prng56(8)`), `SignInvolutionLaw` (`|2|S| − 2^n|` fixed points; `ν = 128` at `half(8)`), `AdjacentInvolutionDeficit` (`6, 2, 2, 4` at `prng56(5..8)`), and the `TP` sign-collision ledger (`20/27/6/4/6`, total `63`, `0/5` `TP`) plus the exact composition-closure law (Lemma 56.1–56.3). This is a *joint* diagnosis of the constraint system, not a re-derivation of any single ledger failing term.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a non-relativizing, sign-information-preserving decision-to-counting **upper-bound** transform that, from `CircuitSAT ∈ P`, decides `2^n < 2·count(C)` for every polynomial-size circuit `C` with additive precision `< 1` at exact half and polynomial actions, without factoring through any `TP`-failing quotient." Source gate: a published theorem with exact statement, failing S1/S2 if relativized, of upper-bound direction (excluding S5-type lower-bound substrate), and satisfying `TP` for every downstream map. **0 atoms imported into `closure(Γ56)` by this room** (Vinodchandran 2005, Aaronson arXiv:cs/0504048, Beigel 1994, folklore oracle are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: one zero-factor inertness booking, one SUBSTRATE classification, three named candidates settled by exact ground, and one named absence (`ABSENCE-CROSSING-INGREDIENT-56`) were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; `THE_FORMULA.md` :34-35). The residual narrows from "which single method crosses?" to "the exact Lean-shape specification in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving finite legs, named absence, external import shape)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite legs (M56-1, M56-2, M56-3; finite ground only, no crossing):**
```
-- Exact orbit-quotient law on U = Fin n -> Bool, Aut(f) <= Equiv.Perm (Fin n)
def IsAutomorphism (C : Circuit signature n 1) (pi : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : Fin n → Bool, C.eval interpretation x 0 = C.eval interpretation (pi x) 0

def AutGroup (C : Circuit signature n 1) : Set (Equiv.Perm (Fin n)) :=
  {pi | IsAutomorphism C pi}

def OrbitQuotientLaw (C : Circuit signature n 1) : Prop :=
  let S := {x : Fin n → Bool | C.eval interpretation x 0 = true}
  S.card = ∑ O ∈ (Quotient.out orbits of AutGroup C with C.eval = true), O.card
-- finite-ground receipt: 40/40 exact orbit-weight count identities,
-- 0 monochrome-orbit violations; orbits <= 16 on the 35 carried instances,
-- orbits = 256 > q2(desc_C prng56(8)) = 242 at prng56(8).

-- Exact sign-reversing adjacent involution law
def AdjacentInvolution (C : Circuit signature n 1) (pairing : Finset ((Fin n → Bool) × (Fin n → Bool))) : Prop :=
  (∀ p ∈ pairing, C.eval interpretation p.1 0 ≠ C.eval interpretation p.2 0 ∧
     ∃ i : Fin n, p.2 = Function.update p.1 i (!p.1 i)) ∧
  (∀ x, (∃ y, (x,y) ∈ pairing ∨ (y,x) ∈ pairing) →
     ∃! y, (x,y) ∈ pairing ∨ (y,x) ∈ pairing)

def SignInvolutionLaw (C : Circuit signature n 1) : Prop :=
  -- minimum fixed-point count over unrestricted sign-reversing involutions
  minFixedPoints C = |2 * sharpCircuitSat C - 2^n| ∧
  -- adjacent (hypercube-edge) restriction obeys fixed_points_adjacent >= |2*count - 2^n|
  ∀ (M : Finset ((Fin n → Bool) × (Fin n → Bool))), AdjacentInvolution C M →
    2^n - 2 * M.card ≥ |2 * sharpCircuitSat C - 2^n|
-- finite-ground receipt: 40/40 max cut matchings, 0 negative deficits;
-- AdjacentInvolutionDeficit = 6, 2, 2, 4 at prng56(5..8).

-- Threshold-preservation (C8) and composition closure (Lemma 56.1-56.3)
def TP (T : (Σ n, Circuit signature n 1) → α) : Prop :=
  ∀ C C', (2 ^ C.1 < 2 * sharpCircuitSat C ∧ ¬ (2 ^ C.1 < 2 * sharpCircuitSat C')) →
    T C ≠ T C'
-- finite-ground receipt: 0/5 named ledger quotient maps satisfy TP on the
-- 40-instance ground; 63 exact sign collisions (20/27/6/4/6).
```

**Named absence (`ABSENCE-CROSSING-INGREDIENT-56`).** As a formal condition on `closure(Γ56)` and `BUDGET` (not a Lean theorem and not a mathematical impossibility outside this closure):
```
ABSENCE-CROSSING-INGREDIENT-56 :
  ¬ ∃ Φ ∈ closure(Γ56), C1(Φ) ∧ C2(Φ) ∧ C3(Φ) ∧ C4(Φ) ∧ C5(Φ) ∧
                        C6(Φ) ∧ C7(Φ) ∧ C8(Φ) ∧ C9(Φ)
```
Evidence: CROSSES = 0 across `circuit_angle_relativization.md` C1–C9 and rooms 46/48/50/51/52/53/54/55; M56-1/M56-2 fail C7 (S1/S2) and C2 at `256 > 242` / `1024 > 168`; M56-3's 5 audited maps fail C8 (`63` sign collisions, `0/5` `TP`); S5's Vinodchandran receipt is lower-bound SUBSTRATE (C4 direction mismatch), with SUPPORT = 1 for non-relativizing PP techniques.

**Exact external import shape (`NonRelativizingSignPreservingUpperBond56`).** The imported atom must be a typed transform with the following slots, bonds, falsifiers, and prices, written as an ordinary bound term:
```
def NonRelativizingSignPreservingUpperBond56
    (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∃ Φ, PolyTime Φ ∧
    -- C4: uniform over arbitrary polynomial-size circuits; C5: premise hD only
    (∀ C : Σ n, Circuit signature n 1,
      -- C1: additive precision < 1 / exact strict-majority sign
      2 ^ C.1 < 2 * sharpCircuitSat C ↔ Φ C = true) ∧
    -- C7: non-relativizing (fails under S1/S2; not a lower-bound substrate)
    NonRelativizing Φ ∧ UpperBoundDirection Φ ∧
    -- C8: every downstream quotient in Φ satisfies TP; no B2/B5-B7/B8/B10/B12 erasure
    (∀ T ∈ downstreamQuotients Φ, TP T) ∧
    -- C2/C3/C6: actions <= q2(desc_C), multiplicity faithful, integral constructibility
    ActionPrice Φ ≤ q2(desc_C) ∧ MultiplicityFaithful Φ ∧ IntegralConstructive Φ

theorem bond_implies_missing (hD : CircuitSAT ∈ P (encCircuit 1)) :
    NonRelativizingSignPreservingUpperBond56 hD →
      MajCircuitSAT ∈ P (encCircuit 1) ∧ PP = P
-- M2 imported, not re-derived; no inhabitant is supplied or claimed in closure(Gamma56).
```
Prices are never summed: `(a) description_bits` [bits], `(b) actions` [actions], `(c) certificate_bits` [bits], `(d) additive_precision` [count units], `(e) sign_collisions` [pairs] = 0 required by `TP`. The import is **OUTWARD**, source-gated on a published theorem of upper-bound direction that fails S1/S2 if relativized; no atom is imported here (0 imported).

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | C₁…C₉, M56-1/2/3, M-A/M-B/M2, SUBSTRATE and the inertness booking kept in separate slots; no aggregate "crossing score" |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Kernel receipts anchor M2, exact permutation/orbit/matching/rational computations anchor finite verdicts, published theorem statements anchor S1–S5; NW/IW/KI/CTW share one hardness-vs-randomness evidence pool, counted once; S5 disagreement reported, never averaged |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → C₁…C₉ + composition-closure law → guard → candidates → ground → settlements → shape; any crossing claim read below the `n ≤ 8` finite-ground break or below S1 is a reading of nothing |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a" ; :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one." | `SHAPE56`, C₁…C₉, `TP`, `OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, `NonRelativizingSignPreservingUpperBond56` bound before the run; all accrued named residuals; no usable crossing atom |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Guard applied before minting; CROSSES = 0; 0 atoms imported; S5's external receipt cited as SUBSTRATE, not absorbed |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 56 differs from rooms 46/48/50/51/52/53/54/55: residual is the *joint* conjunction over all prior failing terms and the composition-closure law, not another single method |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Γ56)` declared [D]; `ABSENCE-CROSSING-INGREDIENT-56` is a formal condition on this closure, not an impossibility proof outside it |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound unbundled per [C] into M-A/M-B/M2, upper/lower direction, five separate prices, precision vs multiplicity, C7 vs C8; fixed `q1`/`q2` and `prng56`/flip search are filters, exact orbit identities, matchings, and sign-collision counts are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | `BUDGET`, `desc_C`, `q1`/`q2`, `closure(Γ56)`, `TP` definition and `prng56` LCG parameters are conventions; REFUTED/OUT-OF-REACH/INERTNESS/ABSENCE verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Γ56)` with 40 exact instances, exhaustive `Aut ≤ S_n` (up to 40,320 permutations), 40 cut matchings, 200 quotient evaluations; no claim that other orbits, involutions, or quotients cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | Load-bearing `⇒` (upper-bound decision-to-counting, `⇒` not `→`) and composition chain `T_k ∘ … ∘ T_1 ∘ Φ_nr`; five separate prices never summed; lower-bound `PP ⊄ SIZE(n^k)` is a different typed bond (SUBSTRATE) |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `NonRelativizingSignPreservingUpperBond56` = 0; reported as ABSENCE / OUT-OF-REACH / INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Automorphism-orbit reading, sign-involution reading, TP quotient reading, upper-bound vs lower-bound reading, and BGS-vs-folklore oracle reading kept distinct; "non-relativizing PP" vocabulary does not identify Vinodchandran's lower bound with the required upper bound |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` and `¬` (booking of CROSSES = 0, 1 INERTNESS, 1 SUBSTRATE, 1 ABSENCE, 63 sign collisions, `256 > 242`, `1024 > 168`); price of the missing bond is C1–C9 jointly, never one price alone |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ56)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57, Fig 9 :54/:60 and Fig 12 :125-126 are low-overlap lines converging on "no object satisfying C₁…C₉ in `closure(Γ56)`; required import is a non-relativizing, sign-preserving upper-bound bond". World corroboration: S1 folklore oracle, S2 Beigel 1994, S3 Arora–Barak Exercise 17.5, S5 Vinodchandran 2005 / Aaronson arXiv:cs/0504048; none overrules the figures. Strain test: no strained line; BGS attribution disagreement (§0 S1) and the nine-candidate audit disagreement (§0 S5) are reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `18553a74` and the full failing-term ledger, with the single question "what is the minimal necessary-constraint conjunction for ANY crossing ingredient, and can one object satisfy it whole?"; ended with the priced necessary conjunction C₁…C₉ (A/B/COMP separated, irredundant w.r.t. the ledger), the exact composition-closure law (Lemma 56.1–56.3), a SUPPORT × REACHABILITY × NOVELTY guard applied before minting, 3 genuinely new candidates settled by exact ground, 1 NOVELTY = 0 inertness booking, 1 SUBSTRATE classification with SUPPORT = 1 for non-relativizing PP, and the named absence `ABSENCE-CROSSING-INGREDIENT-56` with its exact external import shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 40 exact `Aut(f)` computations (0 orbit-identity failures; orbits 5..16 on the 35 carried instances, 256 at `prng56(8)`, `256 > 242` under `q2`); 40 exact maximum hypercube-cut matchings (`ν = 128` at `half(8)`, `AdjacentInvolutionDeficit = 6, 2, 2, 4` at `prng56(5..8)`, `1024 > 168` cut-edge actions at n=8); 200 exact quotient evaluations with 63 sign collisions (`20/27/6/4/6`, `0/5` `TP`); exact composition-closure law; CROSSES = 0 in `closure(Γ56)`.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `NonRelativizingSignPreservingUpperBond56`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD published upper-bound transform that is non-relativizing under S1/S2, satisfies `TP` at every downstream quotient, preserves multiplicity, and stays inside `q2(desc_C)` uniformly; or a proof that no such transform exists, not attempted here.
4. **AGGREGATE SURFACED:** joint vs single-method constraint satisfaction; irredundancy of C₁…C₉; composition closure of `Rel` + information-preservation necessity (`TP`); upper-bound vs lower-bound direction (S5 SUBSTRATE); five separate prices; orbit symmetry as a polynomial-action resource on symmetric circuits vs trivial on `prng56`; adjacent-involution locality deficit; 63 unified sign collisions across 5 erasure families; BGS and nine-candidate audit attribution disagreements reported un-averaged.
5. **STATUS PER QUESTION:** (C₁…C₉) MUST (each irredundant on the ledger); (M56-1) SURVIVES-FINITE `OrbitQuotientLaw` / REFUTED `256 > 242` and S1 / OUT-OF-REACH; (M56-2) SURVIVES-FINITE `SignInvolutionLaw` + `AdjacentInvolutionDeficit` / REFUTED `1024 > 168`, deficit `6`, and S1 / OUT-OF-REACH; (M56-3) SURVIVES-FINITE `TP` audit + composition-closure law / REFUTED all 5 quotient maps; (M-B crossing) CROSSES = 0, `ABSENCE-CROSSING-INGREDIENT-56`; (M-A) imported constraints C9, no claim; (M2) imported kernel receipt; (S5) POSSIBLY as a mathematical statement, EXCLUDED as a B-crossing by direction.
6. **WHICH ARE ROOMS:** no second finite-ground room on the joint conjunction (all 3 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on `NonRelativizingSignPreservingUpperBond56`, or a separate room on the A-side lower-bound constraints C9 / S5 substrate (outside this room's single question).
7. **TRAVERSAL:** ZOOM (single-method failing terms → joint constraint conjunction → composition-closure information loss and exact symmetry/involution quotient numerals), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `NonRelativizingSignPreservingUpperBond56` = 0; S5 raises SUPPORT for non-relativizing PP techniques but has SUPPORT = 0 for upper-bound direction by C4, and is classified SUBSTRATE rather than INERTNESS on the generic claim.
9. **SHAPE AS ANSWER:** `SHAPE56`, C₁…C₉, `OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, `TP`, `ABSENCE-CROSSING-INGREDIENT-56`, and `NonRelativizingSignPreservingUpperBond56` written as ordinary terms with falsifiers and five separate prices; all 3 minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: M2, `PEqNP40`/`PPEqP43`, `PEqNP_imp_PPEqP45`, B1–B14, A1–A8, C1–C9 of `circuit_angle_relativization.md`, BGS attribution correction, room-46 `q1(d)`, room-54 `q2(d)` and `desc_C` convention, room-55 `HitLaw`/`MajLaw`, CROSSES = 0 ledger. Did NOT transfer: S5's non-relativizing PP lower bound into an upper-bound bond (direction loss: `PP ⊄ SIZE(n^k)` vs `PEqNP40 → PPEqP43`); room-52 fractional `81/16` into integral `τ_fiber = 9`; room-55 `MajLaw` `h = 2^m` into a sub-exponential hitter; bounded-error `1/6` fraction gap into unbounded-error count gap `1`; Monty-Hall search diagnostics into lower bounds. Attached at this stratum: C₁…C₉, Lemma 56.1–56.3, `TP`, `OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, 40-instance ground, 63-collision ledger.
11. **DEPTH:** deep and narrow: one question, 40 exact instances, 40 exhaustive `Aut` computations, 40 cut matchings, 200 quotient evaluations, 91.237 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open joint-constraint question + imported ledger; N_after = 1 priced 9-condition conjunction + 3 named composition lemmas + 3 settled candidates + 4 new named measurement objects (`OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, `TP` audit) + 1 NOVELTY = 0 inertness + 1 SUBSTRATE classification + 1 named absence + 1 Lean-shape import. Closed minus spawned = +5 named refusals/absences, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = joint-constraint / composition-closure / orbit-and-involution quotient stratum; error_named = yes (exact `256 > 242`, `1024 > 168`, `6, 2, 2, 4`, `20/27/6/4/6`, `63`, `0/5`); ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** crossing ingredient → (1) C1 precision leaf: B2/B11/B12/B14 excluded, imported; (2) C2 price leaf: B3/B4/B8/B10/B11/B12/B13 excluded, M56-1 `256 > 242`, M56-2 `1024 > 168`; (3) C3 multiplicity leaf: B1/B5–B7/B10/B12 excluded, M56-1/2 preserve; (4) C4 uniformity/direction leaf: B13/B14 and S5 SUBSTRATE excluded; (5) C5 premise leaf: B12 excluded; (6) C6 integrality leaf: B8 excluded; (7) C7 non-relativization leaf: S1/S2 REFUTE M56-1/M56-2 and all relativizing maps; (8) C8 information-preservation leaf: M56-3 `63` collisions, `0/5` `TP`; (9) C9 A-side leaf: A1/A3/A4/A5–A8 imported, not attempted; (10) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 3 genuinely new candidates freely; exact ground and shadow test decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 91.237 s Python exact ground (130.801 s pre-optimization at identical budget and identical results), 0 Lean compiles, 0 wrapper calls, 0 tolerance widened.
16. **WORK SPLIT:** generation/test-heavy (~75% constraint synthesis, candidate mechanism design, exhaustive `Aut`/matching/quotient ground and published-receipt verification, ~25% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Γ56)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Γ56)` declared in §0 before the census; `closure(Γ55)`, M-A/M-B/M2, C₁…C₉ of `circuit_angle_relativization.md`, and rooms 46/48/50/51/52/53/54/55 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for M2, exact cslib names at pinned rev, exact published theorem statements plus venue/page/URL for S1–S5 (including Vinodchandran 2005 *TCS* and Aaronson **arXiv:cs/0504048** / ECCC TR05-040, not `cs/0504062`), exact exhaustive-permutation/orbit/matching/rational arithmetic for ground verdicts; BGS attribution disagreement and the earlier nine-candidate audit disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE56`, C₁…C₉, `Rel`, `TP`, Lemma 56.1–56.3, `OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, `ABSENCE-CROSSING-INGREDIENT-56`, `NonRelativizingSignPreservingUpperBond56`, M56-1/2/3, the `INERTNESS` and `SUBSTRATE` bookings); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; one code-level early-exit speedup at identical budget/instances/bars with bit-identical outputs disclosed; five separate prices (description bits / actions / certificate bits / additive precision / sign collisions) all in their own units and never summed (Fig 12 :125-130); Monty-Hall search diagnostics booked as filters, never witnesses; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one genuinely new question (the *joint* conjunction of all prior failing terms), one new ground test with exhaustive `Aut`/orbit identities, cut matchings, and unified `TP` sign-collision audit, 3 new named candidate objects/laws, 1 new composition-closure derivation, and 1 named absence; ledger numerals imported as axioms, not re-derived; S5's disagreement with the earlier nine-candidate audit reported rather than silently absorbed.

## 11. Verdict and explicit no-receipt / no-claim statement

**THE MINIMAL IRREDUNDANT JOINT NECESSARY-CONJUNCTION FOR ANY CROSSING INGREDIENT IS C₁…C₉, AND NO OBJECT IN `closure(Γ56)` SATISFIES IT WHOLE (`CROSSES = 0`, `ABSENCE-CROSSING-INGREDIENT-56`).** The conjunction separates into A-side lower-bound non-relativization (C9), B-side sign-exactness (C1), sub-exponential uniform actions and description (C2), multiplicity faithfulness (C3), uniform arbitrary-circuit domain and upper-bound direction (C4), collapse-only premise (C5), and integral constructibility (C6), plus composition-side non-relativization (C7) and sign-information preservation (C8). The exact composition-closure law is: `Rel` is closed under composition (Lemma 56.1), so any crossing composite must contain a non-relativizing component (Lemma 56.2, anchored to the folklore oracle with `P^A = NP^A, PP^A != P^A` distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged), and every downstream quotient must satisfy `TP` (Lemma 56.3). SUPPORT for "a published non-relativizing PP technique exists" is **nonzero** (Vinodchandran 2005 *TCS*, `PP ⊄ SIZE(n^k)`; Aaronson arXiv:cs/0504048, ECCC TR05-040; disagreement with the earlier nine-candidate audit reported, never averaged), but its direction is a lower bound, hence SUBSTRATE and excluded by C4, leaving every prior verdict unchanged. Three genuinely new candidates passed SUPPORT × REACHABILITY × NOVELTY (= 1) and were settled by exact ground: `M56-1 AutomorphismOrbitCount56` satisfies C1/C2/C3/C4/C5/C6/C8 on all 35 carried instances (`|Aut| = 40320`, orbits `9` at `half(8)`/`plus(8)`, max orbits `16`) and fails only at `prng56(8)` (`256 > 242` [actions]) and by S1/S2 (relativization); `M56-2 SignReversingInvolution56` proves `SignInvolutionLaw` with certificate verification inside `q2` on 40/40 but fails cut-edge actions (`1024 > 168` at n=8), fires `AdjacentInvolutionDeficit = 6, 2, 2, 4` at `prng56(5..8)`, and fails S1/S2; `M56-3 ThresholdPreservingQuotient56` delivers the exact `TP` audit (`63` sign collisions, `0/5` `TP`, first collisions `17/2`, `SAT`, `8`, `|H|=8, |H∩S|=5`, `8`) and the composition-closure law, refuting all 5 ledger erasure maps. The required external import shape `NonRelativizingSignPreservingUpperBond56` is typed in §8 and remains **uninhabited**; no atom is imported.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new crossing atoms in `closure(Γ56)` beyond its own ground script/results and this paper. `OrbitQuotientLaw`, `SignInvolutionLaw`, `AdjacentInvolutionDeficit`, `TP`, `ABSENCE-CROSSING-INGREDIENT-56`, and `NonRelativizingSignPreservingUpperBond56` are exact Lean-shape *specifications* or formal booking conditions, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier, hardness-vs-randomness, and lower-bound statements are published-statement / cslib-declaration anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, `#P ⊆ FP`, `#3SAT ∉ FP`, `MajSAT ∈ P`, or `PP ⊆ P^{NP}`, and does not assert that no object satisfying C₁…C₉ exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0`, `ABSENCE-CROSSING-INGREDIENT-56`, the `INERTNESS` booking, and the OUT-OF-REACH verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exhaustive permutation, orbit, matching, and rational-collision numerals are finite integer facts.
