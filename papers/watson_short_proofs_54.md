# WATSON ROOM 54: short proof systems for exact counting (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file, `scripts/newmath_54_ground.py`, and its exact output `scripts/newmath_54_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     if short sound complete Cook-Reckhow-style proofs of exact counting
             statements ("formula phi has exactly k satisfying assignments")
             with a polynomial-time proof-finder are shown to extend the
             P = NP short-proof guarantee for TAUT into the missing
             decision-to-counting bond PEqNP_imp_PPEqP45, then name the
             surviving mechanism and its exact unpaid residual; if the
             extension fails on the shadow test, on the Cook-Reckhow target
             change (coNP-complete TAUT vs PP-complete counting/threshold),
             on the existence-vs-finder unbundling, or on exact finite proof-
             size receipts -> book the named refusals, OUT-OF-REACH verdicts
             and zero-factor INERTNESS bookings, leaving PEqNP_imp_PPEqP45
             uninhabited. SUPPORT x REACHABILITY x NOVELTY is evaluated BEFORE
             minting; any zero factor forces INERTNESS-<name>54 and mints NO
             candidate for that item.
HOURS:       one records-only derivation + one exact Python ground test
             (0.099 s wall clock; 35 exact circuit instances over n in 4..8,
             35 exact Cook-Reckhow verifier audits with 0 false accepts and
             3472 sound rejections, 9 exact resolution ground runs with 8
             complete tree-like proof-size measurements and 1 booked CAP_HIT,
             0 identity failures). 0 Lean compiles, 0 wrapper calls,
             0 kernel receipts.
PRIOR CASE:  HEAD df5a62ee: p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF !=
             NP encCNF; Lemma 17.7 PP = P <=> #P = FP kernel-checked
             (50d8329c, e6417d03); papers/circuit_angle_relativization.md
             (CROSSES = 0 across 9 named candidates, required ingredient =
             non-relativizing upper-bound decision-to-counting bond at additive
             precision < 1); papers/watson_algorithmic_method_53.md
             (CROSSES = 0, 4 code-inspection candidates settled, CodeInspect-
             CountBond uninhabited); papers/watson_candidate_46.md (3
             candidates REFUTED; q > 2^(n-1) additive-precision boundary);
             papers/newmath_49.md (priced spec U49 = (A49, B49));
             papers/room_ao_proof_complexity.md (Cook-Reckhow Thm 2.1,
             forall-over-all-systems gap); banks/watson_route_proof_complexity.md
             (PC-0/PC-3); banks/watson_resk_ledger.md (automatizability);
             direction (4) PP subseteq P^NP shadow-refused.
ANALOGUE:    a passport validates identity in polynomial time, but a passport
             printer is not a census count (actors = proof system verifier /
             prover-finder / exact counting statement; currency = proof length
             in bits separate from verifier and finder actions, plus additive
             precision < 1 for the count; anchor = exact 2^n truth-table
             enumeration and exact minimal resolution proof-size computations).
             Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Gamma54) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every finite-ground settlement below is a formal condition on
             this declared closure and fixed budget, never an impossibility
             proof for arbitrary polynomial-size formulas or proof systems.
             No crossing atom is supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_54_ground.py` and emitted verbatim into `scripts/newmath_54_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 max n, exact full truth-table ground | n ≤ 8; `n ∈ {4,5,6,7,8}` | reached exactly (`2^n = 16, 32, 64, 128, 256`) |
| B2 instance families per n | 3 named (`half`, `plus`, `minus`) + 4 fixed single-flip positions; ≤ 7 per n | 7 used at every n; 35 total |
| B3 fixed linear action/size bars | `q1(d) = 8*d + 32` (carried bar, rooms 46/53) and `q2(d) = 2*d + 8` (tighter bar declared a priori); `d = desc_C` in the room-46/53 convention | both reported; never re-widened, neither coefficient tuned after any number |
| B4 resolution ground caps | complete clause-space BFS for m ≤ 6 vars; width cap 4 for m = 8; `20000` derived clauses; `4000000` clause pairs; exact tree-like DP | 8 complete exact tree-like proof-size measurements, 1 booked `CAP_HIT` (width-4 BFS on `CardEq(8,4)∧CardEq(8,5)`), 0 cap-widening |
| B5 wall-clock cap | 300 s, hard abort → `BUDGET_ABORTED` + refusal booked | 0.099 s, `status = OK`, `budget_aborted = false` |
| B6(i) identity tolerance | **0** failures allowed, exact integer bitmask arithmetic | 0 failures on 35 count identities, 35 tree-node identities, 35 verifier audits |
| B6(ii) precision | strict majority `2^n < 2 * count` at `count ∈ {2^(n-1)-1, 2^(n-1), 2^(n-1)+1}`; additive precision `< 1` | held |
| B6(iii) refusals booked before the run | (i) a Cook–Reckhow theorem about TAUT is not a theorem about PP-complete counting statements; (ii) short proof existence is not a poly-time proof-finder; (iii) a poly-time finder for exact-equality statements is not a threshold/majority decider; (iv) proof size in bits and finder actions are different currencies, never summed; (v) parallel resolution depth is not proof size; (vi) `CAP_HIT` is a search-resource report, never a lower bound and never absence; (vii) finite ground is not an asymptotic proof or kernel receipt; (viii) restricted-class / small-n success is not a uniform construction; (ix) no sliderule re-widening after any number | all enforced |
| B6(iv) two currencies | `proof_bits` [bits], `desc_C` [bits], `finder_actions` / `verifier_eval_actions` / `EQ queries` [actions] reported separately, **never summed** (Fig 12 :125-130) | held apart |
| B6(v) claim boundary | no P = NP / no P != NP claim | held |

**Code-defect disclosure at identical budget ([A]).** Three defects in the finite-ground script were corrected before the final results JSON was emitted, at **identical budget, identical instances, identical bars, identical caps**: (1) the resolution clause index `by_var` initially registered each derived clause only for the pivot variable, producing false `CAP_HIT_OR_NO_REFUTATION` on PHP_3^2, Tseitin C_4/C_6 and parity pairs; (2) `tree_like_resolution_size` initially returned 1 when one branch falsified a clause and branched on absent variables, corrected to `cost_left + cost_right` over active variables only; (3) `card_eq_clauses` initially emitted literals for all `m` variables instead of only `v ∈ S`, making `CardEq(4,2) ∧ CardEq(4,3)` satisfiable, and `branch_tree_nodes` used the off-by-one closed form `2^(n+1)-2` instead of `2^(n+1)-1` for full-tree nodes. No bound, `n`, `q1`, `q2`, wall cap, width cap, derived cap, pair cap, or tolerance was widened or re-dialed.

- **[B] Monty-Hall fractional coverage.** The 4 single-flip positions per n are a fixed search/selection diagnostic used to locate discriminating instances, not a proof obligation and not a receipt. All settlements below are discharged by exact verifier audits, exact closed-form proof-size laws, exact minimal resolution proof-size numerals, exact EQ-query counts, or verbatim published theorem statements.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "short proofs for counting give a decision-to-counting bond" splits into **four** named errors with different currencies, separated before minting:
  1. **M1 (open, non-relativizing upper-bound bond):** `PEqNP40 → PPEqP43`, i.e. `CircuitSAT ∈ P (encCircuit 1) ⇒ MajCircuitSAT ∈ P (encCircuit 1)` at additive precision `< 1`. This room tests proof-system candidates for M1 only.
  2. **M2 (settled, relativizing hub):** `PP = P ⇔ #P = FP` (Arora-Barak Lemma 17.7; kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). **IMPORTED**, never re-derived, never counted as traction on M1.
  3. Inside M1, **UNBUNDLE** separates (a) **existence of short proofs** (proof length in bits, a size/existential currency) from (b) **poly-time proof-finding** (finder actions, an algorithmic currency), and (c) **exact-equality statements** `EQ = {(φ,k) : #sat(φ) = k}` from (d) **threshold/majority statements** `TH = {(φ,k) : k ≤ #sat(φ)}` (`SharpSATAtLeast`, PP-complete; `MAJSAT`, PP-complete). UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE imports M2 and books the absence of a crossing atom in `closure(Gamma54)`.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma54)` = `closure(Gamma53)` (`df5a62ee`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/watson_algorithmic_method_53.md`, `papers/newmath_49.md`, `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, `papers/room_ao_proof_complexity.md`, `banks/watson_route_proof_complexity.md`, `banks/watson_resk_ledger.md`, `banks/watson_q60_collision.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50/51/53 ground scripts and results) + this room's `scripts/newmath_54_ground.py`, `scripts/newmath_54_ground_results.json`, `papers/watson_short_proofs_54.md`, and the published statements cited in §0. Outside `closure(Gamma54)` the universe is **unclosed and a compound of infinity**: all polynomial-size formula families, all Cook–Reckhow proof systems, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", or "CROSSES = 0" below is a formal condition on this declared closure and fixed finite ground, never an impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact venue/page/URL; finite-ground identities anchor to exact bitmask, verifier, tree-size and query computations in `scripts/newmath_54_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged, per `circuit_angle_relativization.md` §6.1-6.2) | **REFUTES** every relativizing proof system or proof-finder for `CircuitThreshold^A` / `MAJSAT^A`. Relativized Cook–Reckhow gives a p-bounded proof system for `TAUT^A` because `NP^A = coNP^A`, but a p-bounded sound+complete proof system for `TH^A` with polynomial-length certificates verified by an `A`-oracle machine would put `PP^A ⊆ NP^A = P^A`, contradicting `PP^A != P^A`. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count and any proof-finder that treats the `P = NP` decider as an oracle. Published theorem statement. |
| **S3 Cook–Reckhow 1979** | Theorem 2.1: a p-bounded propositional proof system for `TAUT` exists iff `TAUT ∈ NP` iff `NP = coNP` (JSL 44(1):36-50; in-repo `banks/watson_route_proof_complexity.md` PC-0/PC-3, `papers/room_ao_proof_complexity.md` §4.1) | **SUPPORTS** short proofs of `TAUT` under `P = NP` (`NP = coNP`), plus a poly-time finder via `FNP = FP` under `P = NP`. **DOES NOT SUPPORT** extension to `EQ` or `TH`: the target language changes from coNP-complete to `PP` / PP-complete, and Cook–Reckhow's equivalence is definitional in the target's NP membership. Published theorem statement, no kernel receipt. |
| **S4 automatizability** | Atserias–Müller FOCS 2019 (automating resolution is NP-hard unless P = NP); Garlik ECCC TR20-037 / CCC 2024 (`Res(k)`, k ≥ 1, not automatable unless P = NP); Krajíček–Pudlák 1998 (EF not weakly automatable unless RSA insecure against P/poly); in-repo `banks/watson_resk_ledger.md` :146 | **SUPPORTS** the existence-vs-finder unbundling: short certificates can exist without a poly-time finding procedure. Published theorem statements. |
| **S5 standing proof-size falsifiers** | Haken 1985 (exponential resolution size for PHP); Håstad 1986 / Ajtai 1988 / Pitassi–Beame–Impagliazzo 1993 (exponential constant-depth Frege size for parity/Tseitin); in-repo `papers/room_ao_proof_complexity.md` §5, `papers/loop_instrument_inventory.md` :152-154 | **CALIBRATES** the exact finite resolution proof-size measurements below. Published theorem statements; no asymptotic lower bound re-derived here. |

**Shadow-test consequence.** A construction that uses the `P = NP` decider only as an oracle cannot cross M1. Furthermore, the Cook–Reckhow short-proof guarantee itself **does not transfer from TAUT to counting**: relativization leaves `NP^A = coNP^A` intact (so `TAUT^A` keeps short proofs) while `TH^A` has no p-bounded proof system in that world. This is the decisive verdict of the room: extension of the short-proof guarantee to counting, if it holds at all, is exactly as non-relativizing as M1 itself. Existence and search remain unbundled per [C] and are decided separately in §S5.6.

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) a polynomial-time decision algorithm for `CircuitSAT` under `P = NP`, (b) a Cook–Reckhow-style sound and complete proof system with polynomial-length proofs for exact counting statements, (c) a polynomial-time proof-finder for that system, (d) a typed bond converting (a)+(b)+(c) into `MajCircuitSAT ∈ P` at additive precision `< 1`. Symmetry: decision, proof existence, proof search and threshold counting are NOT interchangeable; scale: uniform `poly(|φ|)` over arbitrary polynomial-size formulas, not a finite family and not an oracle transcript.
- **Cook–Reckhow proof-system domain:** actors = poly-time verifier `V`, proof string `π`, target language `L`; currency = `proof_bits` [bits] for `|π|` and `verifier_eval_actions` [actions], never summed; anchor = published Cook–Reckhow Thm 2.1 and exact finite verifier audits (0 false accepts / 3472 sound rejections).
- **Exact counting domain:** actors = `EQ = {(φ,k) : #sat(φ) = k}`, `TH = {(φ,k) : k ≤ #sat(φ)}`, `MAJSAT = {φ : 2^n < 2·#sat(φ)}`; currency = `finder_actions` [actions: truth-table evaluations, SAT calls, EQ queries] and additive count precision `< 1`; anchor = exact `2^n`-bit truth tables, cslib `SharpSATAtLeast_ppComplete` / `MAJSAT_ppComplete`, kernel Lemma 17.7.
- **Resolution proof-size domain:** actors = CNF encodings of PHP, Tseitin cycles, parity pairs, cardinality constraints `CardEq(2^n,k)`; currency = `min_tree_like_leaves` / `min_tree_like_inferences` / `min_tree_like_lines` [lines, i.e. proof bits per line], separate from `parallel_depth` [levels] and search work [pairs/memo states]; anchor = exact memoized DP over all tree-like resolution refutations, complete clause-space BFS for m ≤ 6, and imported Haken/Håstad/PBI size lower bounds.
- **Barrier domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}`; currency = oracle queries + time; anchor = published statements S1-S5 (no kernel receipt).
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] (M1 open vs M2 imported; existence vs finder; EQ vs TH; proof bits vs finder actions). Dependency order (Fig 3 :20-23): shadow test → fixed budget → exact verifier/proof-size ground → existence/finder verdicts → settlement → Lean-shape specification. A claim about asymptotic M1 read below the finite-ground break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION.** Under `P = NP`, every tautology has a polynomial-size proof in a sound proof system (Cook–Reckhow). Can that short-proof guarantee be extended to **short, sound, complete proofs of exact counting statements** ("formula φ has exactly k satisfying assignments") with a polynomial-time proof-*finder*, thereby giving a non-relativizing decision-to-counting bond for `PEqNP_imp_PPEqP45 : PEqNP40 → PPEqP43`?

In effect terms, Cook–Reckhow Thm 2.1 says `TAUT ∈ NP ⇔ ∃` p-bounded sound and complete proof system. `P = NP ⇒ NP = coNP ⇒ TAUT ∈ NP`, and since `FNP = FP` under `P = NP`, the proofs in that system are poly-time findable as well. The question is whether the same move works when the target changes from `TAUT` to counting statements. The exact answer depends on which counting language and which obligation:

- `EQ = {(φ,k) : #sat(φ) = k}` (`φ` over `n` inputs, `0 ≤ k ≤ 2^n`): a p-bounded sound+complete proof system exists **iff** `EQ ∈ NP`; under `P = NP` iff `EQ ∈ P`. `EQ ∈ PP`, but `P = NP` does not place `PP` in `NP` by any known argument.
- `TH = {(φ,k) : k ≤ #sat(φ)}` (`SharpSATAtLeast`, PP-complete) and `MAJSAT = {φ : 2^n < 2·#sat(φ)}` (PP-complete): a p-bounded sound+complete proof system with a poly-time finder exists **iff** `TH ∈ P` (under `P = NP`, `TH ∈ NP ⇔ TH ∈ P`), which is equivalent to `PP ⊆ P`, i.e. to M2 plus M1. Requesting the finder for threshold proofs is not a corollary of Cook–Reckhow; it is M1 restated in proof-system vocabulary.
- Even `EQ ∈ P` with a poly-time proof-finder does not give `TH ∈ P` by any known polynomial-time reduction: equality queries carry no order information (exact ground: `2^n` worst-case EQ queries vs `n+1` threshold binary-search queries, §S5.5).

**Shape as an ordinary bound term (`SHAPE54`, Fig 5 :65-66):** slots = `(hP : PEqNP40, L ∈ {EQ, TH}, V : Cook-Reckhow poly-time verifier onto L, F : poly-time proof-finder for V)`; bond = `⇒` (non-relativizing production of `PPEqP43`, `⇒` not `→`); falsifiers = S1 (`P^A = NP^A, PP^A != P^A`), S2 (Beigel 1994), exact proof-size laws (`2^n + (n+1)` bits, `(2^(n+1)-1)(n+1)` bits, `2^n` tree-like leaves, `2^n` EQ queries); prices = `proof_bits` [bits] separate from `finder_actions` [actions], additive precision `< 1` at `count = 2^(n-1)`; exact ground witness = `half` (`2^(n-1)`, FALSE) vs `plus` (`2^(n-1)+1`, TRUE) vs `minus` (`2^(n-1)-1`, FALSE). Bound before the run; it accrues a residual like any other term.

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| Cook–Reckhow short proofs of `TAUT` under `P = NP` (S3) | **TRANSFERRED** (right theorem, wrong target language, not minted) | `TAUT` is coNP-complete; the target changes to `EQ`/`TH` in `PP`, where the Cook–Reckhow equivalence demands `EQ ∈ NP` / `TH ∈ NP`, not supplied by `P = NP` |
| `INERTNESS-RelativizedCookReckhowCount54` (direct extension of S3 to counting) | **REFUTED** (inert, not minted) | SUPPORT = 0; S1 refutes any relativized extension (`PP^A ⊄ P^A = NP^A`); booked in §S3 |
| `INERTNESS-BlackBoxCountProof54` (black-box SAT-oracle search-to-count in proof clothing) | **REFUTED** (inert, not minted) | NOVELTY = 0 (verbatim relabeling of C1/C6 and rooms 46/53); S1/S2 refute; booked in §S3 |
| `CountingTTProof54` (M54-A): explicit truth table + exact count as a Cook–Reckhow certificate | **BROKEN · mechanism** | sound and complete on finite ground (0 false accepts), but `proof_bits = 2^n + (n+1)` is exponential in `desc_C = Θ(n log n)` |
| `BranchCountProof54` (M54-B): self-reducing decision tree as a counting proof certificate | **BROKEN · mechanism** | full tree on `half`/`plus`/`minus`, `(2^(n+1)-1)(n+1)` proof bits, `2^n - 1` finder actions; proof-size currency fails, distinct from room 46 C1's action currency |
| `ResolutionCountingRefutation54` (M54-C): resolution refutation of counting-cardinality CNF | **BROKEN · mechanism** | exact minimal tree-like resolution size `2^n` leaves on `parity_pair_n`, 126 leaves on `CardEq(8,4)∧CardEq(8,5)`; imported Haken/Håstad/PBI size lower bounds calibrate |
| `EqQueryFinder54` (M54-D): poly-time proof-finder equipped only with EQ answers | **BROKEN · rebinding** | EQ ∈ P decides equality but supplies no order/threshold bit; `2^n` worst-case EQ queries vs `n+1` threshold queries |
| Williams/CTW restricted-class algorithmic method | **TRANSFERRED** (wrong direction, not minted) | `circuit_angle_relativization.md` C4/C5: restricted-class upper bound yields a lower bound, not `MajCircuitSAT ∈ P` |

Only M54-A/B/C/D are minted (at most 4 distinct named candidate objects). `ROUTE = REFUTED` applies to the direct relativizing Cook–Reckhow extension and the black-box baseline: a term held is false for the required quantity, and what is owed is a refusal, not an explanation.

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>54` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `proof_bits` and `finder_actions` separately; `cost(R)` is the unattached non-relativizing decision-to-counting bond at additive precision `< 1`; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of C1-C9 or rooms 46/53) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-RelativizedCookReckhowCount54** | **0** — Cook–Reckhow Thm 2.1 (`banks/watson_route_proof_complexity.md` PC-0, `room_ao_proof_complexity.md` §4.1) has target `TAUT` (coNP-complete) and explicitly leaves the ∀-over-all-systems gap; no in-repo atom or published receipt supports extending it to PP-complete counting/threshold statements | 1 — S1 shadow test (`PP^A ⊄ P^A = NP^A`) + finite verifier/proof-size ground | 1 — not a relabeling of C1-C9 (it is the named target-change error) | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT) |
| **INERTNESS-BlackBoxCountProof54** | 1 — room 46 `SelfReduceDPLL46`; cslib `SharpP.exists_deterministic_approxCount_of_NP_subset_P` | 1 — S1/S2 shadow test + exact EQ-query ground | **0** — verbatim relabeling of `circuit_angle_relativization.md` C1/C6, room 46 C1 and room 53 `INERTNESS-BlackBoxCount53` | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY) |
| **M54-A `CountingTTProof54`** | 1 — Cook–Reckhow Thm 2.1 verifier shape (`banks/watson_route_proof_complexity.md` PC-0); exact 2^n truth-table ground (`watson_candidate_46.md` Appendix A) | 1 — 35 exact verifier audits (0 false accepts, 3472 sound rejections) + `proof_bits = 2^n + (n+1)` vs `q1(d)`, `q2(d)` at n = 4..8 | 1 — C1/C2/C3 price actions, ANF coefficients and hash buckets; room 53 prices decider-code traces/diagonals/unrolling; none builds a Cook–Reckhow verifier for counting statements with `proof_bits` as the audited currency | **1** | MINT |
| **M54-B `BranchCountProof54`** | 1 — room 46 C1 self-reducibility law `2^(n+1)-2`; handbook branch-weight shape; Cook–Reckhow proof-size currency | 1 — 35 exact decision-tree node/leaf/finder-action computations + `proof_bits` vs `q1(d)`, `q2(d)` | 1 — C1 charges SAT-decision *actions* only; M54-B audits the *proof length in bits* of a decision-tree certificate in a checkable counting-proof system, with finder actions held as a separate currency | **1** | MINT |
| **M54-C `ResolutionCountingRefutation54`** | 1 — Haken 1985 PHP, Håstad 1986 / PBI 1993 Tseitin/parity (`room_ao_proof_complexity.md` §5, `loop_instrument_inventory.md` :152-154); cslib cardinality `CardEq`; in-repo `Res(1)` size ledger (`papers/ef_sns_measurement.md`) | 1 — 9 exact resolution runs: complete tree-like minimal proof-size DP on PHP, Tseitin C_4/C_6, parity_pair_3/4/5, CardEq(4,2)∧CardEq(4,3), CardEq(8,4)∧CardEq(8,5), plus width-4 BFS CAP_HIT | 1 — C1-C9 and rooms 46/53 never encode counting statements as resolution refutations or measure exact minimal proof size in the line/bit currency | **1** | MINT |
| **M54-D `EqQueryFinder54`** | 1 — cslib `SharpSATAtLeast_ppComplete`, `MAJSAT_ppComplete` (`circuit_angle_relativization.md` §4.2); room 46 §4.5 additive-precision boundary `q > 2^(n-1)` | 1 — 35 exact EQ-query counts (`2^n` worst case, `count+1` ascending) vs `n+1` threshold binary-search queries, against `q1(d)`, `q2(d)` | 1 — separates a poly-time *equality-proof finder* from the *threshold* bond; C1-C9 and rooms 46/53 bundle search-to-count with the threshold obligation | **1** | MINT |

**Product verdict before minting:** 4 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1 × 1 × 1 = 1` and are minted below; the relativizing Cook–Reckhow extension has product `0` (SUPPORT = 0) and the black-box baseline has product `0` (NOVELTY = 0), booked as `INERTNESS-RelativizedCookReckhowCount54` and `INERTNESS-BlackBoxCountProof54` with no candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_54_ground.py`; exact output `scripts/newmath_54_ground_results.json`; Python exact integer arithmetic, 0.099 s, `status = OK`, `budget_aborted = false`, 0 identity failures. All 35 instances are inside the fixed n ≤ 8 ground and both fixed bars `q1`, `q2`.

### S5.0 Ground conventions (fixed before the run)

Truth table `tt` = exact `2^n`-bit integer, bit `x` = `φ(x)`; `count = tt.bit_count()`; `majority = (2 * count > 2^n)` (strict, matching cslib `MAJSAT : 2 ^ φ.vars.toFinset.card < 2 * SharpSAT φ`). Instances at each n: `half` = parity (count `2^(n-1)`, FALSE), `plus` = parity OR `[x=0]` (count `2^(n-1)+1`, TRUE), `minus` = parity AND NOT `[x=1]` (count `2^(n-1)-1`, FALSE), and 4 fixed single-flip circuits `flip(x*)` = parity XOR `[x=x*]` for `x* ∈ {0, 1, 2^(n-2), 2^n-1}`. `desc_C` uses the room-46/53 gate-description convention `3 + Σ_gates(3 + 2⌈log₂(n+g+1)⌉)`. `proof_bits`, `desc_C` [bits] and `finder_actions` / `verifier_eval_actions` / `EQ queries` [actions] are reported separately, never summed.

| n | `2^(n-1)-1 / 2^(n-1) / 2^(n-1)+1` | `desc_C` (half / plus, minus, flip) | `q1(d)` (half / plus) | `q2(d)` (half / plus) | `2^n` |
|---|---|---|---|---|---|
| 4 | 7 / 8 / 9 | 30 / 61 | 272 / 520 | 68 / 130 | 16 |
| 5 | 15 / 16 / 17 | 41 / 74 | 360 / 624 | 90 / 156 | 32 |
| 6 | 31 / 32 / 33 | 54 / 87 | 464 / 728 | 116 / 182 | 64 |
| 7 | 63 / 64 / 65 | 67 / 100 | 568 / 832 | 142 / 208 | 128 |
| 8 | 127 / 128 / 129 | 80 / 117 | 672 / 968 | 168 / 242 | 256 |

35/35 exact count identities matched; 0 identity failures (B6(i)).

### S5.1 M54-A `CountingTTProof54`: sound and complete Cook–Reckhow verifier, exponential proof length

A proof `π` of `(φ, k)` consists of the `2^n`-bit claimed truth table of `φ` plus an `(n+1)`-bit claimed count. The verifier `V(φ, π, k)` evaluates `φ` on all `2^n` inputs (`2^n` verifier actions), accepts iff `π` equals the exact truth table and `k = popcount(π)`. Exact finite audit over every `k' ∈ {0,...,2^n}` on all 35 instances: **35/35 sound and complete**, **0 false accepts**, **3472 sound rejections**.

| n | `proof_bits = 2^n + (n+1)` | `verifier_eval_actions` = `finder_eval_actions` | `q1(d_half)` / `q2(d_half)` | `proof_bits ≤ q1`? | `proof_bits ≤ q2`? |
|---|---|---|---|---|---|
| 4 | 21 | 16 | 272 / 68 | PASS | PASS |
| 5 | 38 | 32 | 360 / 90 | PASS | PASS |
| 6 | 71 | 64 | 464 / 116 | PASS | PASS |
| 7 | 136 | 128 | 568 / 142 | PASS | PASS |
| 8 | 265 | 256 | 672 / 168 | PASS | **FAIL (265 > 168)** |

**Settlement M54-A.** **SURVIVES-FINITE** as a sound and complete checkable counting-proof system (35/35 verifier audits) / **REFUTED-with-exact-term** under the fixed tighter linear bar `q2(d) = 2d + 8`, first violation at `half(8)` (`265 > 168`) / **OUT-OF-REACH** as a crossing by [A] refusal (viii) and Fig 9 :60: `proof_bits = 2^n + (n+1)` is exponential in `desc_C = Θ(n log n)`, and `2^n` verifier/finder actions are exponential in `desc_C`; no `q1` violation occurs within the declared n ≤ 8 cap and none is manufactured outside it. The verifier is polynomial in `|π|` (linear), not polynomial in `|φ|`: this is the exact shape of the Cook–Reckhow target change.

### S5.2 M54-B `BranchCountProof54`: proof-size currency vs finder-action currency

A proof is the full lexicographic decision-tree certificate for `φ`, with one `(n+1)`-bit field per node. On all 35 instances every proper partial assignment extends to a satisfying input, so `tree_nodes = 2^(n+1)-1`, `tree_leaves = 2^n`, `pruned_nodes = 0` (35/35 closed-form identities). Two currencies are reported separately: `proof_bits = (2^(n+1)-1)(n+1)` [bits] and `finder_actions = 2^n - 1` [SAT-decision calls, one per internal node].

| n | `tree_nodes` / `tree_leaves` | `proof_bits` [bits] | `finder_actions` [actions] | `q1(d_half)` / `q2(d_half)` | `≤ q1`? | `≤ q2`? |
|---|---|---|---|---|---|---|
| 4 | 31 / 16 | 155 | 15 | 272 / 68 | PASS | **FAIL (155 > 68)** |
| 5 | 63 / 32 | 378 | 31 | 360 / 90 | **FAIL (378 > 360)** | **FAIL** |
| 6 | 127 / 64 | 889 | 63 | 464 / 116 | **FAIL** | **FAIL** |
| 7 | 255 / 128 | 2040 | 127 | 568 / 142 | **FAIL** | **FAIL** |
| 8 | 511 / 256 | 4599 | 255 | 672 / 168 | **FAIL** | **FAIL** |

**Settlement M54-B: REFUTED-with-exact-term.** Failing term in the **proof-length** currency: `proof_bits = (2^(n+1)-1)(n+1)`, first violation at `half(4)` (`155 > 68` under `q2`) and `half(5)` (`378 > 360` under `q1`); `finder_actions = 2^n - 1` is reported separately and never added to `proof_bits`. Room 46 C1 killed self-reducibility on *actions* (`2^(n+1)-2` SAT calls); M54-B kills it on the *size of the checkable counting proof itself*, a different currency and a different obligation.

### S5.3 M54-C `ResolutionCountingRefutation54`: exact minimal proof-size receipts and standing falsifiers

Two exact measurements are run per CNF family: (i) **exact minimal tree-like resolution proof size** by memoized DP over all simplified clause sets (leaves = axiom instances, inferences = leaves − 1, lines = 2·leaves − 1; tree-like resolution is a Cook–Reckhow proof system, so these are exact proof-size numerals in the line/bit currency); (ii) **complete clause-space BFS parallel resolution depth** for m ≤ 6 (exact lower bound on *levels*, explicitly **not** a size bound; published Haken/Håstad/PBI exponential bounds are on size). Width-capped BFS for m = 8 that hits the fixed cap is booked `CAP_HIT` and is never promoted to a lower bound or to absence (Fig 9 :60).

| CNF family | m vars | initial clauses | exact `min_tree_like_leaves` | exact inferences | exact lines | BFS parallel depth | BFS status |
|---|---|---|---|---|---|---|---|
| `PHP_2^1` | 2 | 3 | 3 | 2 | 5 | 1 | OK (complete space) |
| `PHP_3^2` | 6 | 9 | 11 | 10 | 21 | 2 | OK (complete space) |
| `Tseitin_C4` | 4 | 8 | 8 | 7 | 15 | 2 | OK (complete space) |
| `Tseitin_C6` | 6 | 12 | 12 | 11 | 23 | 2 | OK (complete space) |
| `parity_pair_3` | 3 | 8 | 8 | 7 | 15 | 3 | OK (complete space) |
| `parity_pair_4` | 4 | 16 | 16 | 15 | 31 | 4 | OK (complete space) |
| `parity_pair_5` | 5 | 32 | 32 | 31 | 63 | 5 | OK (complete space) |
| `CardEq(4,2) ∧ CardEq(4,3)` | 4 | 15 | 10 | 9 | 19 | 2 | OK (complete space) |
| `CardEq(8,4) ∧ CardEq(8,5)` | 8 | 210 | 126 | 125 | 251 | — | **CAP_HIT** (width cap 4) |

**Exact short-proof families and standing falsifiers.** `parity_pair_n` gives the exact law `min_tree_like_leaves = 2^n`, `inferences = 2^n - 1`, `lines = 2^(n+1) - 1` at n = 3,4,5: tree-like resolution has **no short proofs** for parity pairs, matching Håstad's parity/Tseitin lower-bound lineage at finite scale. `PHP_3^2` needs 11 leaves and `Tseitin_C6` 12 leaves; parallel depth stays ≤ 5, demonstrating explicitly that parallel depth is not the size measure and that Haken's and PBI's exponential *size* bounds must be imported (S5), not read off a depth numeral. The counting-cardinality statement `CardEq(8,4) ∧ CardEq(8,5)` requires exactly 126 leaves / 251 lines in tree-like resolution, while the width-4 DAG BFS hits the fixed cap and books `CAP_HIT`.

**Settlement M54-C.** **SURVIVES-FINITE** as an exact proof-size measurement (8 complete minimal tree-like refutation sizes + 1 exact tree-like size under BFS `CAP_HIT`) / **REFUTED-with-exact-term** as a short-proof family for counting statements: exact failing terms `2^n` leaves on `parity_pair_n`, 126 leaves / 251 lines on `CardEq(8,4)∧CardEq(8,5)`, calibrated by imported Haken/Håstad/PBI exponential size lower bounds. `CAP_HIT` is a booked search-resource refusal, not a lower bound.

### S5.4 M54-D `EqQueryFinder54`: equality proofs vs the threshold obligation

A proof-finder for `EQ = {(φ,k) : #sat(φ) = k}` answers exact-equality queries. On a candidate set of `2^n + 1` possible counts, each NO removes exactly one candidate and gives **no order information**: the worst-case adaptive equality-query count is exactly `2^n`; canonical ascending search uses `count + 1` queries (`9 / 10 / 8` at n = 4, `17 / 18 / 16` at n = 5, `129 / 130 / 128` at n = 8 for `half`/`plus`/`minus`). By contrast a threshold oracle decides the same `±1` boundary with `n + 1` binary-search queries.

| n | ascending EQ queries (`half`/`plus`/`minus`) | worst-case EQ queries | `q1(d_half)` / `q2(d_half)` | `≤ q1`? | `≤ q2`? |
|---|---|---|---|---|---|
| 4 | 9 / 10 / 8 | 16 | 272 / 68 | PASS | PASS |
| 5 | 17 / 18 / 16 | 32 | 360 / 90 | PASS | PASS |
| 6 | 33 / 34 / 32 | 64 | 464 / 116 | PASS | PASS |
| 7 | 65 / 66 / 64 | 128 | 568 / 142 | PASS | PASS |
| 8 | 129 / 130 / 128 | 256 | 672 / 168 | PASS | **FAIL (256 > 168)** |

**Settlement M54-D: REFUTED-with-exact-term** as a decision-to-threshold bond, first violation at `half(8)` (`256 > 168` under `q2`); no `q1` violation within the declared cap. The exact unbundled verdict is stated in §S5.6.

### S5.5 Existence vs finder, unbundled (the decisive verdicts)

| slot | exact statement | verdict in `closure(Gamma54)` |
|---|---|---|
| **E-TAUT (existence, tautologies)** | `P = NP ⇒ NP = coNP ⇒ TAUT ∈ NP ⇒` ∃ p-bounded sound+complete proof system for `TAUT` | **SURVIVES as published theorem (S3)**; target is coNP-complete `TAUT`, NOT counting |
| **F-TAUT (finder, tautologies)** | Under `P = NP`, `FNP = FP` (SAT self-reducibility), so the Cook–Reckhow `TAUT` proofs are poly-time findable | **SURVIVES as published-theorem consequence (S3 + Cook–Levin)**; supplies no counting bond |
| **E-EQ (existence, exact-equality statements)** | p-bounded sound+complete proof system for `EQ` ⇔ `EQ ∈ NP`; under `P = NP` ⇔ `EQ ∈ P` | **NOT DELIVERED by `P = NP` + Cook–Reckhow** (SUPPORT = 0 for the extension, `INERTNESS-RelativizedCookReckhowCount54`); M54-A/B/C finite ground confirms explicit systems carry exponential proof length |
| **F-EQ (finder, exact-equality statements)** | poly-time proof-finder for `EQ` ⇒ `EQ ∈ P`; under `P = NP`, converse holds by `FNP = FP` | **NOT DELIVERED by `P = NP` alone**; and `EQ ∈ P` does **not** give `TH ∈ P` (M54-D exact term `2^n` EQ queries vs `n+1` threshold queries) |
| **E/F-TH (existence and finder, threshold statements)** | p-bounded sound+complete proof system for `TH = {k ≤ #sat(φ)}` with poly-time finder ⇔ `TH ∈ P` (under `P = NP`) ⇔ `PP ⊆ P` ⇔ M1 + M2 | **CIRCULAR / M1 RESTATED**: the requested extension with a finder is equivalent to the bond `PEqNP_imp_PPEqP45`, not a corollary of `P = NP`; relativizing versions are **REFUTED** by S1/S2 |
| **automatizability (unconditional separation of E and F)** | resolution and `Res(k)` (k ≥ 1) not poly-time automatable unless `P = NP`; EF not weakly automatable unless RSA insecure against P/poly (S4) | **IMPORTED**: existence does not imply findability in general; under `P = NP`, `FNP = FP` closes that gap *only* for relations in NP, which `TH` is not known to be |

### S5.6 Candidate settlement ledger

| candidate | settlement | exact failing term / exact residual |
|---|---|---|
| `INERTNESS-RelativizedCookReckhowCount54` | **INERTNESS** (zero factor: SUPPORT = 0) | Cook–Reckhow Thm 2.1 targets `TAUT` (coNP); no in-repo/published receipt extends it to PP-complete counting; S1 refutes relativized extension; no candidate minted |
| `INERTNESS-BlackBoxCountProof54` | **INERTNESS** (zero factor: NOVELTY = 0) | relabeling of C1/C6 and rooms 46/53 black-box baselines; S1/S2 refute; no candidate minted |
| M54-A `CountingTTProof54` | **SURVIVES-FINITE (sound+complete verifier) / REFUTED-with-exact-term (`q2`) / OUT-OF-REACH** | 0 false accepts, 3472 sound rejections on 35 instances; `proof_bits = 2^n + (n+1)` = 265 > 168 at `half(8)`; verifier/finder actions `2^n` |
| M54-B `BranchCountProof54` | **REFUTED-with-exact-term** | `proof_bits = (2^(n+1)-1)(n+1)`: 155 > 68 at `half(4)` (`q2`), 378 > 360 at `half(5)` (`q1`), 4599 at n = 8; `finder_actions = 2^n - 1` kept separate |
| M54-C `ResolutionCountingRefutation54` | **SURVIVES-FINITE (exact proof-size measurements) / REFUTED-with-exact-term (short-proof family)** | `parity_pair_n` exact `2^n` leaves / `2^n - 1` inferences / `2^(n+1)-1` lines; `CardEq(8,4)∧CardEq(8,5)` 126 leaves / 251 lines; `PHP_3^2` 11 leaves; `Tseitin_C6` 12 leaves; 1 booked `CAP_HIT` (width-4 BFS), never a lower bound |
| M54-D `EqQueryFinder54` | **REFUTED-with-exact-term** | `2^n` worst-case EQ queries (256 > 168 at `half(8)`, `q2`) vs `n+1` threshold binary-search queries; equality carries no order information |
| M1 crossing (`PEqNP_imp_PPEqP45`) | **CROSSES = 0 in `closure(Gamma54)`** | no short sound complete counting proof system with a poly-time finder is inhabited; the requested extension is either SUPPORT = 0 (direct), REFUTED (relativizing), OUT-OF-REACH (explicit exponential systems), or circular (threshold form ⇔ M1 + M2) |

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

Round trip: class-level `PEqNP40 → PPEqP43` → Cook–Reckhow short proofs of `TAUT` → proof-system phrasing of `EQ`/`TH` → exact finite proof-size/verifier/finder ground → back to class level. The trip is **not reversible**: `R_T = gap(x, (T_E ∘ T_A)(x))` is the entire non-relativizing decision-to-counting bond. Every finite candidate round-trips its own arithmetic correctly (35/35 verifier audits, 35/35 tree identities, 8 complete exact tree-like proof-size measurements, exact EQ-query counts) while failing to round-trip the *uniform polynomial proof-length law*, the *additive precision `< 1` threshold obligation*, or the *non-relativizing requirement*. **PROMOTE: 0 candidates promoted to a crossing; 0 kernel receipts.**

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a short-proof-to-counting atom already in `closure(Gamma54)` and unfound? NO: `tierc_45` left `PEqNP_imp_PPEqP45` uninhabited; `circuit_angle_relativization.md` audited 9 named receipts with CROSSES = 0; `watson_algorithmic_method_53.md` killed 4 code-inspection candidates and left `CodeInspectCountBond` uninhabited; `watson_candidate_46.md` killed 3 decision-to-majority candidates; `room_ao_proof_complexity.md` §5 closed all four algebraic/EF systems as COLLAPSE-IN-RESTRICTED-SYSTEMS-ONLY with the ∀-over-all-systems gap open; `banks/watson_resk_ledger.md` records the automatizability wall. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the proof-system residual to exact numerals: `proof_bits = 2^n + (n+1)` with 0 false accepts / 3472 sound rejections (M54-A); `(2^(n+1)-1)(n+1)` proof bits vs `2^n - 1` finder actions (M54-B); exact minimal tree-like resolution leaves `2^n` on `parity_pair_n` and 126 on `CardEq(8,4)∧CardEq(8,5)` (M54-C); `2^n` EQ queries vs `n+1` threshold queries (M54-D). New named measurement: **TPS (Target-Proof-System Separation)**: Cook–Reckhow's p-boundedness equivalence is exact for `TAUT` (coNP-complete) and demands `EQ ∈ NP` or `TH ∈ NP` for counting; under `P = NP`, `TH ∈ NP` is equivalent to the missing bond `PP ⊆ P`, so short threshold proofs with a finder cannot be obtained as a corollary of the `TAUT` guarantee. This is an exact statement on the declared closure, not an impossibility theorem outside it.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a non-relativizing upper-bound proof-system bond that turns `CircuitSAT ∈ P` into polynomial-length, polynomial-time-checkable and polynomial-time-findable certificates for `k ≤ #sat(C)` (equivalently `2^n < 2·#sat(C)`) at additive precision `< 1` over arbitrary polynomial-size circuits, without a `2^n`-bit truth-table proof, a `2^n`-leaf decision certificate, exponential tree-like resolution size, or `2^n` equality queries." Source gate: published theorem with exact statement, not a preprint claim; must fail under S1/S2 if relativized; must not be a restricted-class lower bound, a relative-error approximation, or a restatement of M2. **0 atoms imported into `closure(Gamma54)` by this room** (Cook–Reckhow, Atserias–Müller, Garlik, Haken, Håstad, PBI, Beigel 1994 and the folklore oracle are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: two zero-factor inertness bookings and four named settlements/refusals were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; `THE_FORMULA.md` :34-35). The residual narrows from "do short proofs extend?" to "the exact Lean-shape specification in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving legs and the uninhabited bond)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite leg (M54-A sound+complete verifier; finite ground only, no crossing):**
```
-- Cook-Reckhow-style verifier for exact counting statements at n <= 8
def CountVerifierSoundComplete (n k : ℕ) (φ : Σ n, Circuit signature n 1) : Prop :=
  ∃ V : List Bool → Bool,
    (∀ π, V π = true → π.length = 2 ^ n + (n + 1) ∧
            decodeCount π = k ∧ decodeTT π = fun x => φ.2.eval interpretation x 0) ∧
    (∃ π, V π = true ∧ π.length ≤ 2 ^ n + (n + 1))
-- finite-ground receipt: 35/35 sound+complete verifier audits, 0 false accepts,
-- 3472 sound rejections; no polynomial law in |φ| is asserted for arbitrary circuits.
```

**Required (uninhabited) decision-to-counting proof-system bond, `SHAPE54` as an ordinary term:**
```
def ShortThresholdProofBond (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∃ V : (Σ n, Circuit signature n 1) → ℕ → List Bool → Bool,
    ∃ polyLen : ℕ → ℕ,
      PolyTime (fun inp => V inp.1 inp.2 inp.3) ∧
      (∀ C k π, V C k π = true → k ≤ C.2.satCount interpretation) ∧
      (∀ C k, k ≤ C.2.satCount interpretation →
         ∃ π, V C k π = true ∧ π.length ≤ polyLen (encCircuit 1 C).length) ∧
      ∃ find : (Σ n, Circuit signature n 1) → ℕ → Option (List Bool),
        PolyTime find ∧
        ∀ C k, (k ≤ C.2.satCount interpretation ↔ (find C k).isSome) ∧
               (∀ π ∈ (find C k), V C k π = true)

def ShortEqProofBond (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  -- same shape with exact equality k = C.2.satCount interpretation;
  -- NOT sufficient for MajCircuitSAT without a further order/threshold bond

theorem shortThresholdProofBond_iff_missingBond
    (hD : CircuitSAT ∈ P (encCircuit 1)) :
    ShortThresholdProofBond hD → MajCircuitSAT ∈ P (encCircuit 1)
```
`ShortThresholdProofBond` is **equivalent** (modulo imported M2, `pp_eq_p_imp_sharpP_eq_FP42`) to the open bond `PEqNP_imp_PPEqP45`, hence uninhabited in `closure(Gamma54)`. `ShortEqProofBond` is weaker and still uninhabited in `closure(Gamma54)`; its inhabitation would give `EQ ∈ P`, not `TH ∈ P` by any known reduction. `polyLen` prices `proof_bits` [bits]; `find` prices `finder_actions` [actions]; `PolyTime V` prices verification actions; they are never summed. **No inhabitant of either bond exists in `closure(Gamma54)`, and none is claimed.**

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | E-TAUT, F-TAUT, E-EQ, F-EQ, E/F-TH and M54-A/B/C/D kept in separate slots; no aggregate "proof progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Kernel receipts anchor formal statements, exact verifier/proof-size arithmetic anchors finite verdicts, published theorem statements anchor barriers; Cook–Reckhow S3, Atserias–Müller/Garlik S4 and Haken/Håstad/PBI S5 are one shared proof-complexity evidence pool with prior rooms, counted as one witness, not three |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → ground → existence/finder verdicts → settlement → shape; any asymptotic claim read below the n ≤ 8 finite-ground break is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `SHAPE54`, `ShortThresholdProofBond` and `ShortEqProofBond` bound before the run; `TPS` refusable, not inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Factor table applied before minting; no crossing composition found; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 54 differs from room 53 (decider-code inspection) and room 46 (search-to-count actions): residual is the Cook–Reckhow proof-system target change and proof-length currency |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma54)` declared [D]; CROSSES = 0 and the 1 booked `CAP_HIT` are formal conditions inside it, not impossibility proofs |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound unbundled per [C] into M1/M2, existence/finder, EQ/TH, proof bits/actions; fixed `q1`, `q2` and `CAP_HIT` are filters, exact proof-size numerals and verifier audits are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET`, `desc_C` convention, `q1`/`q2`, and `closure(Gamma54)` are conventions; REFUTED/OUT-OF-REACH/INERTNESS verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma54)` with 35 exact instances and 9 exact resolution runs; no claim that other proof systems cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond is typed (`hD ⇒ ShortThresholdProofBond hD ⇒ MajCircuitSAT ∈ P`); `proof_bits`, `desc_C`, `finder_actions`, `verifier_eval_actions` and additive precision `< 1` held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `ShortThresholdProofBond` = 0; reported as OUT-OF-REACH / INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | TAUT-proof reading, truth-table-certificate reading, decision-tree reading, resolution-size reading and EQ-finder reading kept distinct; "proof" vocabulary does not identify Cook–Reckhow `TAUT` certificates with `TH` certificates |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (`hD ⇒ MajCircuitSAT ∈ P`, `⇒` not `→`), `¬` (booking of CROSSES = 0, 2 INERTNESS and 1 `CAP_HIT`); price of the missing bond is `2^n` proof bits / `2^n` leaves / `2^n` EQ queries vs additive precision `< 1` |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma54)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57 and Fig 9 :60 are three low-overlap lines converging on "no crossing atom in `closure(Gamma54)`, required import is a non-relativizing upper-bound proof-system bond". World corroboration: Cook–Reckhow 1979, Atserias–Müller 2019, Garlik 2020/2024, Haken 1985, Håstad 1986/PBI 1993, Beigel 1994, folklore oracle; none overrules the figures. Strain test: no strained line; the BGS attribution disagreement in §0 S1 is reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `df5a62ee` with the single question "do Cook–Reckhow short proofs for TAUT extend to short sound complete exact-counting proofs with a poly-time finder, giving `PEqNP_imp_PPEqP45`?"; ended with a decisive shadow-test verdict (relativizing extension REFUTED), a SUPPORT = 0 inertness booking for the direct target-change claim, 4 minted proof-system candidates settled by exact ground, 1 NOVELTY = 0 inertness booking, and the uninhabited `ShortThresholdProofBond` / `ShortEqProofBond` shapes (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 35 exact instances / 35 Cook–Reckhow verifier audits (0 false accepts, 3472 sound rejections) / 35 tree-node identities / 9 exact resolution runs (8 complete exact tree-like minimal proof sizes, 1 booked `CAP_HIT`) / 0 identity failures; exact proof laws `2^n + (n+1)` bits, `(2^(n+1)-1)(n+1)` bits, `2^n` tree-like leaves on parity pairs, 126 leaves on `CardEq(8,4)∧CardEq(8,5)`, `2^n` EQ queries vs `n+1` threshold queries; exact unbundled verdicts E-TAUT/F-TAUT vs E-EQ/F-EQ vs E/F-TH; `TPS` named measurement.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `ShortThresholdProofBond`, `ShortEqProofBond`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD non-relativizing upper-bound atom yielding polynomial-length, polynomial-time-checkable and polynomial-time-findable threshold/counting certificates for arbitrary polynomial-size circuits (or a proof that no such atom exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting; zero factors SUPPORT = 0 and NOVELTY = 0; target-language change (coNP-complete TAUT vs PP-complete TH); existence vs finder; EQ vs TH; proof bits vs finder actions; tree-like proof size vs parallel depth; `CAP_HIT` as filter not witness; BGS attribution disagreement reported.
5. **STATUS PER QUESTION:** (E-TAUT/F-TAUT) SURVIVES as published theorem/consequence, wrong target; (E-EQ) NOT DELIVERED, SUPPORT = 0 for the direct extension, explicit finite systems OUT-OF-REACH; (F-EQ) NOT DELIVERED and insufficient for TH (`2^n` EQ queries); (E/F-TH) REFUTED if relativizing (S1/S2), equivalent to M1 + M2 otherwise, CROSSES = 0; (M54-A) SURVIVES-FINITE / REFUTED under `q2` / OUT-OF-REACH; (M54-B, M54-C, M54-D) REFUTED-with-exact-term on their named proof-size/query laws; (M2) imported, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on proof-system counting mechanisms (all 4 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on the non-relativizing threshold-proof bond, or a separate room on `hAbs` / the Lambda-bond C-PROD line (outside this room's single question).
7. **TRAVERSAL:** ZOOM (class-level short-proof question → Cook–Reckhow target language → proof-bits and tree-like-refutation stratum → exact numerals), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `ShortThresholdProofBond` = 0; Cook–Reckhow raises SUPPORT for `TAUT` proofs but has SUPPORT = 0 for the counting extension.
9. **SHAPE AS ANSWER:** `SHAPE54`, `ShortThresholdProofBond` and `ShortEqProofBond` written as ordinary terms with falsifiers (S1/S2/exact proof-size laws) and separate prices; all 4 minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2, oracle attribution correction, room-46 `q > 2^(n-1)` and C1 `2^(n+1)-2` action law, room-53 `CodeInspectCountBond` absence, CROSSES = 0 ledger, Cook–Reckhow Thm 2.1, automatizability wall. Did NOT transfer: Cook–Reckhow p-boundedness from `TAUT` to `EQ`/`TH` (round-trip loss: target language coNP vs PP); `FNP = FP` under `P = NP` from NP relations to `TH` (loss: `TH ∉ NP` unknown); M54-A finite verifier success into a polynomial proof-length law (loss: `2^n` proof bits); tree-like parallel depth into a size lower bound (loss: different measure); `EQ ∈ P` into `TH ∈ P` (loss: `2^n` vs `n+1` queries); `CAP_HIT` into a lower bound (loss: search-resource report). Attached at this stratum: TPS, exact minimal tree-like resolution sizes, exact verifier rejection count, proof-bits vs finder-actions split.
11. **DEPTH:** deep and narrow: one question, 35 exact instances, 9 exact resolution runs, 0.099 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open short-proof/counting question; N_after = 1 zero-factor SUPPORT inertness + 1 zero-factor NOVELTY inertness + 4 settled candidates + 2 named measurement objects (TPS, tree-like proof-size ledger) + 1 uninhabited Lean-shape bond pair. Closed minus spawned = +6 named refusals/out-of-reach bookings, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = Cook–Reckhow proof-size/verifier stratum; error_named = yes (exact numerals `265/168`, `155/68`, `378/360`, `2^n` leaves, `126` leaves, `256/168`, `3472` rejections). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `PEqNP_imp_PPEqP45` → (1) direct Cook–Reckhow extension leaf: INERTNESS (SUPPORT = 0) + S1 REFUTED; (2) black-box leaf: INERTNESS (NOVELTY = 0) + S1/S2 REFUTED; (3) M54-A leaf: SURVIVES-FINITE verifier, REFUTED `q2`, OUT-OF-REACH; (4) M54-B leaf: REFUTED on proof bits; (5) M54-C leaf: SURVIVES-FINITE exact sizes, REFUTED as short-proof family, 1 `CAP_HIT`; (6) M54-D leaf: REFUTED `2^n` EQ queries; (7) M2 leaf: imported kernel receipt, not re-derived; (8) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 4 proof-system candidates freely; exact ground and shadow test decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 0.099 s Python exact ground, 0 Lean compiles, 0 wrapper calls, 0 tolerance widened.
16. **WORK SPLIT:** generation/test-heavy (~75% mechanism design, exact verifier/resolution ground and published-receipt verification, ~25% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma54)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma54)` declared in §0 before the census; `closure(Gamma53)`, M1/M2, C1-C9, and rooms 46/53 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for formal in-repo statements, exact cslib names at pinned rev, exact published theorem statements plus venue/page/URL for Cook–Reckhow, Atserias–Müller, Garlik, Haken, Håstad, PBI, Beigel 1994 and the folklore/BGS oracle, exact verifier/proof-size/query arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE54`, `TPS`, `ShortThresholdProofBond`, `ShortEqProofBond`, M54-A/B/C/D, the two `INERTNESS` bookings, `q1`, `q2`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; three code defects corrected at identical budget/instances/bars/caps before the final results JSON; `proof_bits` [bits], `desc_C` [bits], `finder_actions`/`verifier_eval_actions`/`EQ queries` [actions], parallel depth [levels], and additive count precision `< 1` all in their own units and never summed (Fig 12 :125-130); `CAP_HIT` booked as a filter, never a witness; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (Cook–Reckhow short-proof systems for exact counting), one new ground test with exact verifier audits, tree-like resolution minimal proof sizes and EQ-query counts, 4 new named settlements and 2 zero-factor inertness bookings; M2, room-46 falsifiers and room-53 absence imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**THE SHORT-PROOF GUARANTEE DOES NOT EXTEND TO EXACT COUNTING BY A COROLLARY OF `P = NP`, AND THE REQUESTED POLY-TIME PROOF-FINDER IS EQUIVALENT TO THE MISSING BOND, NOT A WAY AROUND IT.** Shadow test first: the folklore oracle with `P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged) plus Beigel 1994 `P^{NP} ⊄ PP` REFUTE every relativizing counting proof system or proof-finder, while Cook–Reckhow Thm 2.1 continues to give short proofs of `TAUT^A` because `NP^A = coNP^A`. The direct extension of Cook–Reckhow from coNP-complete `TAUT` to PP-complete counting has SUPPORT = 0 and is booked `INERTNESS-RelativizedCookReckhowCount54`; the black-box baseline has NOVELTY = 0 and is booked `INERTNESS-BlackBoxCountProof54`. Four genuinely novel proof-system candidates passed SUPPORT × REACHABILITY × NOVELTY (= 1) and were settled by exact ground on 35 instances / 9 resolution runs with 0 identity failures: M54-A is sound and complete on finite ground (0 false accepts, 3472 sound rejections) but needs `2^n + (n+1)` proof bits (`265 > 168` at `half(8)` under `q2`, OUT-OF-REACH); M54-B fails in the proof-length currency at `(2^(n+1)-1)(n+1)` bits (`155 > 68` at `half(4)`); M54-C yields exact minimal tree-like resolution sizes (`2^n` leaves on `parity_pair_n`, 126 leaves on `CardEq(8,4)∧CardEq(8,5)`, 1 booked `CAP_HIT`) and REFUTES the short-proof-family reading; M54-D shows `2^n` worst-case EQ queries (`256 > 168` at `half(8)`) carry no order information and cannot supply the additive-precision `< 1` threshold bit (`n+1` threshold queries). Unbundled verdicts: existence and finder both hold for `TAUT` under `P = NP` (S3 + `FNP = FP`), neither is delivered for `EQ` or `TH`, and a p-bounded sound+complete threshold proof system with a poly-time finder is equivalent to `PP ⊆ P` under `P = NP`, i.e. it **is** M1 + M2. The required non-relativizing bond `ShortThresholdProofBond` is typed in §8 and remains **uninhabited**; `CROSSES = 0` in `closure(Gamma54)`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma54)` beyond its own ground script/results and this paper. `CountVerifierSoundComplete`, `ShortThresholdProofBond`, `ShortEqProofBond` and `shortThresholdProofBond_iff_missingBond` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and proof-complexity statements are published-statement / venue anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, `#P ⊆ FP`, `MajSAT ∈ P`, `EQ ∈ P`, or `EQ ∈ NP`, and does not assert that no short counting proof system exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0`, the two `INERTNESS` bookings, and the OUT-OF-REACH verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exact verifier, proof-size, and query numerals are finite integer facts.
