# WATSON ROOM 60: audit of the invalid B-6 skip (`EQ`, `C_=P`, proof-carrying exact count) (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file, `scripts/newmath_60_ground.py`, and its exact output `scripts/newmath_60_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     audit the prior triage's INVALID skip of candidate B-6
             ("proof-carrying exact count" / C_=P subseteq NP), which was
             skipped as "circular" on the implication EQ in NP => PP subseteq
             NP => PP = NP; establish on opened sources that this implication
             is NOT a theorem (explicit NO-MATCH for PP subseteq P^{C_=P} =
             P^{EQ}), that EQ is C_=P-complete with C_=P = coNQP and
             C_=P subseteq PP, that C_=P subseteq NP is a genuinely weaker,
             non-relativizing (Rothe oracle), non-circular open target whose
             only unconditional collapse consequence is NP = coNP (hence
             PH = NP), and that under P = NP it gives EQ in P and
             C_=P union coC_=P subseteq P while PP subseteq P still lacks an
             equality-to-threshold bridge; settle the two surviving minted
             targets by exact finite certificate ground and shadow test; book
             zero-factor INERTNESS for the circular bridge and the missing
             bridge, supplying NO crossing atom. SUPPORT x REACHABILITY x
             NOVELTY is evaluated BEFORE minting; any zero factor forces
             INERTNESS-<name>60 and mints NO candidate for that item.
HOURS:       one records-only derivation + one exact Python ground test
             (0.097214 s wall clock; 41 distinct canonical blocking-CNF
             instances over n in {3,4,5,6} after 9 recorded truth-table
             alias removals; 657,408 exhaustive TT certificate verifier
             audits with 18 accepts and 0 false accepts; 1,120 single-flip
             falsifier audits with 0 false accepts; 41 exact minimal
             ordered-decision-tree certificate computations with 0
             leaf/subcube/encoding identity failures; 22 equal-count
             unordered pairs with 22 count-only collisions, 0 TT and 0 DT
             collisions; 0 q1/q2 bar violations, min margin 102 bits).
             0 Lean compiles, 0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  HEAD 518009f0 (starting residual declared at 18553a74):
             p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF != NP encCNF;
             Lemma 17.7 PP = P <=> #P = FP kernel-checked (50d8329c,
             e6417d03); papers/watson_short_proofs_54.md (M54-D: 2^n
             worst-case EQ queries vs n+1 threshold queries, 256 > 168 at
             half(8); M54-A/B/C exact proof-size laws);
             papers/watson_derandomization_55.md (CROSSES = 0);
             papers/watson_query_design_57.md (#P subseteq FP^NP <=>
             PP subseteq P^NP); papers/watson_trace_to_count_58.md
             (CROSSES = 0; trace-insufficiency theorem);
             papers/circuit_angle_relativization.md (CROSSES = 0 across 9
             named candidates; §6.1-6.2 BGS attribution disagreement);
             cslib-frontier pinned rev 4e3058677529fddd9cbef66184387b976c00e4b0
             (SharpSATExact_ceqPComplete, CeqP_subset_PP,
             NP_subset_coCeqP, PH_eq_SigmaP_two_of_CeqP_subset_coNP);
             folklore oracle P^A = NP^A, PP^A != P^A; Beigel 1994;
             Rothe 1998/1999 (arXiv:cs/9809001, Thm 3.1).
ANALOGUE:    a census clerk who can check "exactly k names appear on this
             roster" is not a clerk who can decide "more than half the
             names appear" (actors = exact-equality proof / EQ oracle /
             threshold predicate / count-only certificate; currency =
             certificate_bits [bits], desc_C [bits], verifier_eval_actions
             [actions], eq_queries [actions], threshold_queries [actions],
             leaves [leaves], count [count], all separate and never summed;
             anchor = exact 2^n truth tables, exact minimal ordered
             decision-tree DP, and verbatim published theorem statements).
             Equality answers are non-monotone; Monty-Hall fractional
             coverage is search only ([B]).
LIMIT:       closure(Gamma60) is declared as a formal condition per room
             ([D]); outside it the universe is unclosed and a compound of
             infinity. Every finite-ground settlement below is a formal
             condition on this declared closure and fixed budget, never an
             impossibility proof for arbitrary polynomial-size formulas,
             proof systems, or oracle constructions. No crossing atom is
             supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_60_ground.py` and emitted verbatim into `scripts/newmath_60_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 exact truth-table ground | `n ∈ {3,4,5,6}`, cap `n ≤ 6`, `N = 2^n` (8, 16, 32, 64) | reached exactly; 41 distinct canonical blocking-CNF instances after 9 recorded truth-table alias removals |
| B2 instance families per n | 3 named (`half`, `plus`, `minus`) + `card_eq(n,k)` for all `k ∈ 0..n` + 4 fixed single-flip parity circuits `x* ∈ {0, 1, 2^(n-2), 2^n−1}`; deduplicated by truth table at fixed n | 8/10/11/12 instances at n = 3/4/5/6, 41 total; 9 aliases (`plus = flip(0)`, `minus = flip(1)` at every n, plus `card_eq(3,1) = flip(7)`) removed and recorded verbatim as an audit diagnostic |
| B3 CNF encoding | canonical blocking CNF: one length-`n` clause per `z` with `tt[z] = 0`, blocking exactly `z`; `desc_C = 3 + Σ_{g=0}^{G−1}(3 + 2⌈log₂(n+g+1)⌉)` with `G = num_clauses + n` (room-54 gate-description convention) | `desc_C ∈ [57, 984]` bits; exact CNF evaluation matches `tt` on all `N` inputs for all 41 instances (0 failures) |
| B4 certificate systems (fixed before the run) | **TT**: `N`-bit claimed truth table, `V` accepts iff `τ = tt(φ)` and `popcount(τ) = k`; **DT**: ordered `x_0 < ... < x_{n−1}` constant-leaf decision tree in self-delimiting preorder (internal `1`, leaf `0`+value), exact minimal leaves `L` by DP, `bits = 3L − 1`; **CountOnly**: canonical `τ_k` = lowest `k` bits set (`N` bits), shared by every `φ` with count `k` | TT = `N` bits for all 41; DT min/max by n in the table of §S5.1; CountOnly = `N` bits; all three verifiers evaluate `φ` on all `N` assignments (`verifier_eval_actions = N`) |
| B5 verifier audit cap | exhaustive over all `2^N` candidate `τ` for `n ≤ 4`; for `n = 5,6`, uniqueness by the exact condition `τ = tt(φ)` plus `N` single-bit-flip falsifiers per instance | 657,408 exhaustive audits (18 accepts, **0 false accepts**); 1,120 flip falsifier audits (**0 false accepts**); exact DT tree-vs-truth-table subcube reconstruction check on all 41 (**0 failures**) |
| B6 collision scope | all unordered pairs of distinct instances with the **same n and the same exact count k**; ≤ 20 explicit witnesses reported | 22 equal-count pairs; 22 CountOnly collisions, **0 TT**, **0 DT**; max class size 4; inventory compression `41 → 23` (ratio `1.782609`) |
| B7 fixed linear bars | `q1(d) = 8d + 32` (carried rooms 46/53/54/55) and `q2(d) = 2d + 8` (room 54), applied to `desc_C` of B3 | both reported; **0 violations** on all three systems; minimum margin `102` bits (`DT` under `q2`) and `114` bits (`TT` under `q2`); booking R5: passing at `n ≤ 6` is NOT a polynomial certificate-length law |
| B8 wall-clock cap | 300 s, hard abort → `BUDGET_ABORTED` + refusal booked | 0.097214 s, `status = OK`, `budget_aborted = false` |
| B9 identity tolerance | **0** failures allowed, exact integer/bitmask arithmetic | 0 failures on 41 CNF evaluations × `N`, 41 DT DP encodings/subcube reconstructions, 41 CountOnly verifier audits, and 9 alias-removal identities |
| B10 precision | strict majority `2^n < 2 * count` at `count ∈ {2^(n−1)−1, 2^(n−1), 2^(n−1)+1}`; additive precision `< 1` | held |
| B11 refusals booked before the run | R1 finite ground is not asymptotic/impossibility/kernel receipt; R2 equality queries are non-monotone and binary search needs threshold `#SAT(φ) ≥ k` (PP-complete); R3 certificate bits and verifier actions are different currencies and never summed; R4 equal-count collision refutes φ-independence, not sound φ-specific proofs; R5 passing `q1/q2` at `n ≤ 6` is not a polynomial law; R6 no P = NP / P != NP / `PP ⊆ NP` / `PP ⊆ P^{C_=P}` claim; R7 no sliderule re-widening | all enforced |
| B12 separate currencies | `desc_C` [bits], `certificate_bits` [bits], `verifier_eval_actions` [actions], `eq_queries` [actions], `threshold_queries` [actions], `leaves` [leaves], `count` [count], reported separately and **never summed** (Fig 12 :125-126) | held apart |
| B13 claim boundary | no P = NP claim and no P != NP claim | held |

**Code-defect disclosures at identical budget ([A]).** Five defects in `scripts/newmath_60_ground.py` were corrected before the final results JSON was emitted, at **identical budget, identical instance families, identical certificate systems, identical bars, identical caps, identical tolerances**: (1) `count_only_verifier` used an undefined name `tau` instead of its parameter; (2) the initial instance bank admitted 9 truth-table aliases under different names (`plus = flip(0)`, `minus = flip(1)`, `card_eq(3,1) = flip(7)`), corrupting distinctness; deduplication by truth table at fixed `n` was declared in B2 and the 9 removed aliases are recorded verbatim in `removed_alias_names_same_truth_table`; (3) collision pairs were pooled across different `n`, so counts from different input lengths were compared and `TT_encoding` lacked the `n` tag; pairing was restricted to same `(n, k)` and `TT_encoding` became `n:tt`; (4) the DT DP built `prefix` unshifted while evaluating it as shifted high bits, producing wrong variable branches and colliding encodings; corrected to `base = prefix` with `free = n − depth`, and an exact `dt_tree_matches_tt` subcube reconstruction identity check was added; (5) a dead placeholder conditional in the pair loop was removed. No `n`, family, certificate encoding, `q1`, `q2`, wall cap, witness cap, or tolerance was widened or re-dialed.

- **[B] Monty-Hall fractional coverage.** The 4 single-flip positions per n, the 20-witness collision bank, and the alias diagnostic are fixed search/selection diagnostics used to locate discriminating instances, not proof obligations and not receipts. All settlements below are discharged by exact verifier audits, exact minimal DP certificate laws, exact integer collision counts, exact query counts, or verbatim published theorem statements.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "B-6 is circular because `EQ ∈ NP ⇒ PP ⊆ NP ⇒ PP = NP`" splits into **four** named errors and two distinct moves, separated before minting:
  1. **E1 (the invalid skip, SUPPORT = 0):** `EQ ∈ NP ⇒ PP ⊆ NP`. `EQ` is `C_=P`-complete; `C_=P ⊆ PP`, and **no** theorem places `PP` in `P^{C_=P}` or `NP` given `EQ ∈ NP`. **UNBUNDLE** separates the *exact-equality predicate* (`#SAT(φ) = k`, non-monotone, `C_=P`-complete) from the *threshold predicate* (`#SAT(φ) ≥ k`, monotone, `PP`-complete), and separates the class inclusion `PP ⊆ P^{C_=P}` (deterministic oracle, NO-MATCH) from Fortnow's operator `P·C_=P` (Gap·C_=P sign class) and Toda–Ogiwara/Tardos randomized operator `BP·C_=P`.
  2. **E2 (valid triviality, IMPORTED):** `PP ⊆ NP ⇒ PP = NP` holds because `NP ⊆ PP` unconditionally; this leg is not in dispute.
  3. **E3 (genuine weaker sub-target, MINTED as a specification):** `C_=P ⊆ NP ⇔ EQ ∈ NP` (by `C_=P`-completeness), unconditionally implying `NP = coNP` (and hence `PH = NP`), and under `P = NP` implying `EQ ∈ P` and `C_=P ∪ coC_=P ⊆ P`. **IMPORT-OR-ABSENCE** imports `C_=P ⊆ PP`, `NP ⊆ coC_=P`, `coNP ⊆ C_=P`, and Lemma 17.7 `PP = P ⇔ #P = FP`; it books the absence of a theorem `PP ⊆ P^{C_=P}`.
  4. **E4 (the missing bridge, SUPPORT = 0):** `PP ⊆ P^{C_=P}` (equivalently `PP ⊆ P^{EQ}`), needed to convert exact-equality answers into threshold answers. Truth-table closure of `PP` (`PP[log] = PP`, Fortnow–Reingold) and `P^{PP} = P^{#P}` (binary search on the monotone predicate `f(x) > m`, Fortnow Thm 4.14, Du–Ko Thm 9.6) are results about **PP** queries, not **C_=P** queries; importing them as a C_=P bridge is the named error.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma60)` = `closure(Gamma58)` (`518009f0`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/watson_derandomization_55.md`, `papers/watson_query_design_57.md`, `papers/watson_trace_to_count_58.md`, `papers/newmath_49.md`, `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50/51/53/54/55/57/58 ground scripts and results) + this room's `scripts/newmath_60_ground.py`, `scripts/newmath_60_ground_results.json`, `papers/watson_exact_count_certificates_60.md`, and the published statements opened and cited in §0 and §S5. Outside `closure(Gamma60)` the universe is **unclosed and a compound of infinity**: all polynomial-size formulas, all Cook–Reckhow proof systems, all oracles, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", "NO-MATCH", "INERTNESS", or "CROSSES = 0" below is a formal condition on this declared closure and fixed finite ground, never an impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to verbatim published theorem statements plus exact venue/page/URL; finite-ground identities anchor to exact bitmask, CNF-evaluation, DP-subcube, verifier-audit, and collision computations in `scripts/newmath_60_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged, per `circuit_angle_relativization.md` §6.1-6.2) | **REFUTES** every relativizing derivation of `PP ⊆ NP` or `PP ⊆ P` from `P = NP`. **DOES NOT** by itself determine whether `C_=P^A ⊆ NP^A` on this specific `A` (NO-MATCH for that exact oracle). Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count and supplies no theorem `PP ⊆ P^{C_=P}`. Published theorem statement. |
| **S3 Rothe 1998/1999** | Thm 3.1: `∃ A` such that `C_=P^A` contains a `BPP^{⊕P^A}`-immune set; "In particular, this `C_=P^A` set is immune to `PH^A` and to `⊕P^A`" (arXiv:cs/9809001; RAIRO Theor. Inform. Appl. 33, 1999) | **REFUTES** the universal relativized statement `C_=P^A ⊆ NP^A`, so `C_=P ⊆ NP` is **non-relativizing**, hence NOT a circular restatement of `PP ⊆ NP` and NOT reachable by relativizing search-to-count. Published theorem statement, no kernel receipt. |
| **S4 containments / NO-MATCH** | Complexity Zoo `C=P = coNQP` [FGH+98], `coC=P = NQP`; Fortnow 1997 Classifications 4.5/4.8/4.10/4.11/4.13, Thm 4.14 `P^PP = P^GapP`; cslib `SharpSATExact_ceqPComplete`, `CeqP_subset_PP`, `NP_subset_coCeqP`, `coCeqP_subset_PP`, `coNP_subset_CeqP` | **SUPPORTS** `EQ` is `C_=P`-complete, `C_=P ⊆ PP`, and `C_=P ⊆ NP ⇒ NP = coNP`. **EXPLICIT NO-MATCH** for `PP ⊆ P^{C_=P}` (equivalently `PP ⊆ P^{EQ}`) and for `EQ ∈ NP ⇒ PP ⊆ NP`. Exact cslib declarations and published theorem statements, no kernel receipt. |

**Shadow-test verdict (conditional disjunction on S1).** If `C_=P^A ⊆ NP^A = P^A` held on the S1 folklore oracle **and** `PP ⊆ P^{C_=P}` were a relativizing theorem, then `PP^A ⊆ P^{C_=P^A} = P^A`, contradicting `PP^A != P^A`. No relativizing theorem `PP ⊆ P^{C_=P}` surfaced in opened sources (NO-MATCH), and S3 establishes non-relativization of `C_=P ⊆ NP` on a different oracle. Hence: **`C_=P ⊆ NP` is a non-relativizing, well-formed, genuinely weaker sub-target; it is NOT sufficient for `PP ⊆ NP` or Shape B without an additional unproved equality-to-threshold bridge.** This is the exact shadow-test location requested.

## Domain census (before any figure line)

- **R (residual), arity 5, symmetry, scale:** (a) the prior skip ruling on B-6 (`EQ ∈ NP ⇒ PP ⊆ NP`); (b) the exact class of `EQ` and its completeness; (c) the class-inclusion status of `C_=P ⊆ NP` and `PP ⊆ P^{C_=P}`; (d) the finite certificate size for `(φ, #SAT(φ))` and equal-count collision/compression; (e) the exact residual for `PP ⊆ P` under `P = NP` plus `C_=P ⊆ NP`. Symmetry: equality, threshold, proof existence, proof finding and certificate inventory are NOT interchangeable; scale: uniform `poly(|φ|)` over arbitrary polynomial-size formulas, not a finite family and not an oracle transcript.
- **Class-containment domain:** actors = `C_=P = coNQP`, `coC_=P = NQP`, `PP`, `NP`, `P^{C_=P}`, `P^{EQ}`, `P·C_=P` (operator), `BP·C_=P`; currency = oracle queries [queries], class inclusion [inclusion], randomized error [fraction]; anchor = Fortnow Classifications 4.3/4.5/4.8/4.13, cslib exact declaration names, Complexity Zoo, Rothe Thm 3.1.
- **Certificate domain:** actors = truth-table certificate `TT`, exact minimal ordered decision-tree certificate `DT`, canonical count-only certificate `τ_k`; currency = `certificate_bits` [bits], `verifier_eval_actions` [actions], `leaves` [leaves], `eq_queries` [actions], `threshold_queries` [actions], `desc_C` [bits], never summed; anchor = exact `2^n` truth tables, exhaustive `2^(2^n)` audits at `n ≤ 4`, exact minimal-leaf DP with full subcube reconstruction.
- **Barrier domain:** actors = `P^A, NP^A, PP^A, C_=P^A, BPP^{⊕P^A}`; currency = oracle queries + time; anchor = published statements S1-S4 (no kernel receipt).
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] into E1-E4 and into class-vs-operator-vs-randomized readings. Dependency order (Fig 3 :20-23): shadow test → budget → exact certificate/collision ground → containment audit → settlement → Lean-shape specification. A claim about uniform `PP ⊆ NP` read below the finite-ground and NO-MATCH break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question, unbundled

**SINGLE QUESTION.** The prior triage SKIPPED candidate B-6 ("proof-carrying exact count" / `C_=P ⊆ NP`) as "circular" on the grounds that `EQ = {(φ,k) : #SAT(φ) = k} ∈ NP ⇒ PP ⊆ NP ⇒ PP = NP`. **Is that implication actually valid, and what is the exact status of `C_=P ⊆ NP` as a target?**

**VERDICT: INVALID-SKIP (the skip reason is false; the candidate target is not circular).** The exact corrected implication chain is:

```
EQ ∈ NP  ⇔  C_=P ⊆ NP                      (SharpSATExact_ceqPComplete, cslib)
         ⇒  coC_=P ⊆ coNP                  (complement of the inclusion)
         ⇒  NP = coNP  and  PH = NP         (with NP ⊆ coC_=P, Fortnow Cor 4.11)
         ⇒  [under P = NP]  C_=P ⊆ P  and  EQ ∈ P
         ⇏  PP ⊆ NP  or  PP ⊆ P            (NO-MATCH: no published theorem)
         ⇏  PP ⊆ P^{C_=P}                  (NO-MATCH: missing equality-to-threshold bridge)
```

where the last two steps are **refusals**, not deductions. The only valid leg of the triage's chain is `PP ⊆ NP ⇒ PP = NP` (since `NP ⊆ PP` unconditionally: `NP ⊆ coC_=P ⊆ PP`, Fortnow Cor 4.11 and Cor 4.10; cslib `NP_subset_coCeqP`, `coCeqP_subset_PP`). The step `EQ ∈ NP ⇒ PP ⊆ NP` is **invalid**: it silently assumes an equality-to-threshold bridge that does not exist in opened sources.

**Answers (a)-(d) of the single question:**

- **(a) Exact class of `EQ` and completeness.** `EQ = {(φ,k) : #SAT(φ) = k}` is **`C_=P`-complete under polynomial-time many-one reductions** (`SharpSATExact_ceqPComplete`, cslib `CslibFrontier/Computability/Complexity/Problems/CountingSAT.lean` :209-222). `C_=P` is the class of zero sets of `GapP` functions (Fortnow Classification 4.5; Fenner–Fortnow–Kurtz 1994), equivalently NP machines whose accepting paths exactly equal rejecting paths, equivalently exact-half accepting paths; Complexity Zoo: **"C=P: Exact-Counting Polynomial-Time ... Equals coNQP [FGH+98]"** and "coC=P: Complement of C=P ... Equals NQP [FGH+98]". `C_=P ⊆ PP` (Fortnow Cor 4.13; cslib `CeqP_subset_PP`); `coNP ⊆ C_=P`; `NP ⊆ coC_=P ⊆ PP`. Also `EQ ∈ IP` (Goldreich PDF p.388 Eq. 9.5; cslib `SharpSATExact_mem_IP` via `C_=P ⊆ PP ⊆ PSPACE = IP`).
- **(b) Does `C_=P ⊆ NP` (or `EQ ∈ NP`) imply `PP ⊆ NP` or `PP ⊆ P`?** **NO-MATCH.** No opened source states or proves either implication. Explicitly, `PP ⊆ P^{C_=P}` (equivalently `PP ⊆ P^{EQ}` since `EQ` is `C_=P`-complete) is **not** a published theorem in the opened shelf; it is not refuted by the S1 folklore oracle either, but S3 (`∃ A, C_=P^A ⊄ NP^A`) shows `C_=P ⊆ NP` itself is non-relativizing. Note also that `C_=P ⊆ NP` *does* imply `NP = coNP` (see (c)), which is weaker than `PP ⊆ NP` in the sense that `C_=P ⊆ PP` makes `PP ⊆ NP ⇒ C_=P ⊆ NP`, while the converse is open.
- **(c) Is `C_=P ⊆ NP` genuinely weaker and non-circular?** **YES** on both counts. Weaker: `C_=P ⊆ PP`, so `PP ⊆ NP` would imply `C_=P ⊆ NP`, but the converse has no known proof. Non-circular: it is a distinct, well-formed class-containment question (`EQ ∈ NP`), not a restatement of `PP ⊆ NP`; by S3 it fails relative to Rothe's oracle, so no relativizing proof exists. Its unconditional collapse consequence is `NP = coNP` (hence `PH = NP`), obtained as: `C_=P ⊆ NP ⇒ coC_=P ⊆ coNP`, and `NP ⊆ coC_=P` (Fortnow Cor 4.11 / cslib `NP_subset_coCeqP`) ⇒ `NP ⊆ coNP`. Note the *dual* collapse `C_=P ⊆ coNP ⇒ PH = Σ₂^P` is also cslib-checked (`PH_eq_SigmaP_two_of_CeqP_subset_coNP`, `CeqP/Collapse.lean` :98-101); this room does **not** claim `C_=P ⊆ NP ⇒ PH = Σ₂^P`.
- **(d) What would `C_=P ⊆ NP` give under `P = NP`, and what is still missing for `PP ⊆ P`?** Under `P = NP`, `C_=P ⊆ NP = P` gives `EQ ∈ P` and (by complementation) `coC_=P ⊆ P`; `PH = P` already follows from `P = NP`. What is still missing for `PP ⊆ P` is precisely the **equality-to-threshold bridge** `PP ⊆ P^{C_=P}` (or an equivalent order-producing mechanism turning equality queries into monotone threshold queries), together with the imported hub Lemma 17.7 `PP = P ⇔ #P = FP`. Under `P = NP`, `EQ ∈ P` gives no monotone order bit: the exact finite ground in §S5.3 confirms `2^n` worst-case EQ queries vs `n + 1` threshold queries. This reconciles room 54 M54-D with the literature check exactly: room 54 showed the *algorithmic* insufficiency of EQ answers, and this room shows the *class-level* insufficiency of `EQ ∈ NP` / `C_=P ⊆ NP` (NO-MATCH for `PP ⊆ P^{C_=P}`).

**Shape as an ordinary bound term (`SHAPE60`, Fig 5 :65-66):** slots = `(C_=P ⊆ NP, EQ ∈ P under P = NP, PP ⊆ P^{C_=P}, certificate system ∈ {TT, DT, CountOnly})`; bond = `⇏` (unproved equality-to-threshold bridge); falsifiers = S1/S2/S3, exact DT/TT laws `3·2^n − 1` / `2^n`, `2^n` EQ queries vs `n + 1` threshold queries, and the 22 exact count-only collision pairs; prices = `certificate_bits` [bits] separate from `verifier_eval_actions` [actions] and `eq_queries`/`threshold_queries` [actions]; exact ground witness = `half(6)` (`count = 32`, TT = 64 bits, DT = 191 bits, EQ worst-case = 64 queries, threshold = 7 queries).

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| Triage bridge `EQ ∈ NP ⇒ PP ⊆ NP` (E1) | **REFUTED** (inert, not minted) | SUPPORT = 0: NO-MATCH in opened sources; non-monotone equality predicate; `2^n` EQ queries; S3 non-relativization; booked `INERTNESS-CircularBridge60` |
| `PP ⊆ NP ⇒ PP = NP` (E2) | **TRANSFERRED** (valid triviality, imported) | `NP ⊆ PP` unconditionally; not a bridge from `EQ ∈ NP` and never counted as traction |
| `C_=P ⊆ NP ⇔ EQ ∈ NP` (E3, `SHAPE60`) | **NOVEL** (minted as a sub-target specification) | distinct `C_=P`-complete target; finite certificate ground + S3 shadow test + exact collapse derivation `NP = coNP`; OPEN / OUT-OF-REACH in `closure(Gamma60)` |
| `M60-B CountOnlyCertificate60` | **BROKEN · mechanism** | 22/22 exact count-only collisions, inventory compression `41 → 23`, 0 per-instance bit saving, `2^n` verifier actions still required |
| Missing bridge `PP ⊆ P^{C_=P}` (E4) | **REFUTED** (inert, not minted) | SUPPORT = 0: NO-MATCH; `PP[log] = PP` and `P·C_=P`/`BP·C_=P` are different operators; booked `INERTNESS-EqToThresholdBridge60` |
| `PP = P ⇔ #P = FP` (Lemma 17.7, M2) | **TRANSFERRED** (imported hub) | kernel-checked at `50d8329c`, `e6417d03`; never re-derived, never counted as traction on E3/E4 |
| Rothe Thm 3.1 / Beigel 1994 / folklore oracle | **TRANSFERRED** (shadow anchors) | locate non-relativization; supply no crossing atom |

Only `M60-A EqCertEquivalence60` and `M60-B CountOnlyCertificate60` are minted (2 distinct named candidate objects). `ROUTE = REFUTED` applies to E1 and E4: a claimed bridge held for the required quantity is false/unsupported, so what is owed is a refusal, not an explanation.

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>60` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `certificate_bits` [bits] and `verifier_eval_actions` [actions] separately; `cost(R)` is the unproved equality-to-threshold bridge; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of C1-C9 or rooms 46/53/54/55/57/58) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-CircularBridge60** (`EQ ∈ NP ⇒ PP ⊆ NP`) | **0** — explicit NO-MATCH in Complexity Zoo `C=P`/`PP`, Fortnow 1997, Arora–Barak, Goldreich, Du–Ko, cslib, Rothe 1998/1999; `EQ` is non-monotone and `2^n` EQ queries give no order | 1 — S1/S2/S3 shadow test + exact `2^n` vs `n+1` query ground | 1 — this is the exact named invalid-skip error | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT) |
| **INERTNESS-EqToThresholdBridge60** (`PP ⊆ P^{C_=P}`) | **0** — NO-MATCH for the deterministic oracle inclusion; Fortnow–Reingold `PP[log] = PP`, `P^PP = P^GapP`, Fortnow `PH ⊆ P·C_=P`, Toda–Ogiwara `BP·C_=P` are different operators | 1 — S1/S2 shadow test + exact EQ-query ground + opened-source audit | 1 — separates deterministic `P^{C_=P}` from operator `P·C_=P` and randomized `BP·C_=P` | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT) |
| **M60-A `EqCertEquivalence60`** (`C_=P ⊆ NP ⇔ EQ ∈ NP` as corrected non-circular sub-target, `SHAPE60`) | 1 — cslib `SharpSATExact_ceqPComplete`, `CeqP_subset_PP`, `NP_subset_coCeqP`; Fortnow Classifications 4.5/4.13, Cor 4.11; Complexity Zoo `C=P = coNQP` | 1 — exact collapse derivation `NP = coNP`; S3 non-relativization; 41-instance certificate ground | 1 — C1-C9 and rooms 46/53/54/55/57/58 never re-audit the B-6 skip as a class-containment error nor specify `C_=P ⊆ NP` with its `NP = coNP` consequence and NO-MATCH bridge | **1** | MINT (settled OPEN / OUT-OF-REACH, no crossing) |
| **M60-B `CountOnlyCertificate60`** (equal-count collision / inventory compression) | 1 — room 54 M54-A/B/D exact proof laws; Goldreich Eq. 9.5 `EQ ∈ IP`; cslib `SharpSATExact` | 1 — 22 exact equal-count pairs, 22/22 CountOnly collisions, 0 TT/DT collisions, `41 → 23` inventory, 657,408 exhaustive verifier audits | 1 — room 54 audited per-instance proof bits and EQ queries; never equal-count-pair certificate collision or inventory compression | **1** | MINT (SURVIVES-FINITE as inventory compression / REFUTED as φ-independent sound certificate) |

**Product verdict before minting:** 2 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1 × 1 × 1 = 1` and are minted below; E1 and E4 have product `0` (SUPPORT = 0) and are booked as `INERTNESS-CircularBridge60` and `INERTNESS-EqToThresholdBridge60` with no candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): opened-source audit + exact finite ground

### S5.0 Opened-source quotes (exact receipts, verbatim)

| source | verbatim statement | role |
|---|---|---|
| Complexity Zoo `C=P` (`https://complexityzoo.net/Complexity_Zoo:C#cequalsp`, oldid 7511) | "The class of decision problems solvable by an NP machine such that the number of accepting paths exactly equals the number of rejecting paths, if and only if the answer is 'yes.' Equals coNQP [FGH+98]." | exact definition of `C_=P` = `coNQP` |
| Complexity Zoo `PP` (`...:P#pp`, oldid 20348) | "PP is closed under union and intersection [BRS91] ... More generally, PP is closed under polynomial-time truth-table reductions, or even k-round reductions for any constant k [FR96]." ; "PP[log] = PP" ; "BPP ... and even BQP ... are low for PP" | PP closure facts (NOT C_=P closure); no `PP ⊆ P^{C_=P}` line anywhere on the page |
| Complexity Zoo `NQP` (`...:N#nqp`, oldid 10292) | "it turns out to equal coC=P [FGH+98]." | dual identity `coC_=P = NQP` |
| Fortnow, *Counting Complexity* (1997), Classification 4.5 (PDF p.13) | "The class C = P consists of those languages L such that for some GapP function f and all x: If x is in L then f(x) = 0. If x is not in L then f(x) != 0." | GapP zero-set characterization |
| Fortnow (1997), Cor 4.10/4.11/4.13 (PDF pp.14-15) | "co-C = P ⊆ PP" ; "NP ⊆ co-C = P" ; "PP is closed under complement. C = P ⊆ PP." | exact containment chain |
| Fortnow (1997), Thm 4.14 (PDF p.15) | "P^PP = P^GapP. Proof: ... Consider the language L = {⟨x, k⟩ \| g(x) > k} ... One can then use binary search using L as an oracle to find the value of g(x)." | threshold monotonicity behind binary search |
| Fortnow (1997), §4.3 Lemma 4.20 (PDF p.17) | "PH ⊆ P·PP ; PH ⊆ P·⊕P ; PH ⊆ P·C = P" ; note "One can replace P with BP· in each item" | **operator** `P·C_=P` / `BP·C_=P`, explicitly NOT deterministic oracle `P^{C_=P}` |
| Fortnow (1997), §6.2 (PDF p.24) | "A nice characterization of Low(PP) remains an interesting open question." | lowness status open; no C_=P-lowness theorem for PP |
| Arora–Barak, *Computational Complexity: A Modern Approach* (2009), Def 17.6 / Lemma 17.7 (PDF p.371) | "A language L is in PP if ... \|{u ∈ {0,1}^{p(\|x\|)} : M(x,u) = 1}\| ≥ 1/2 · 2^{p(\|x\|)}" ; "Lemma 17.7 PP = P ⇔ #P = FP." | imported hub (kernel-checked in-repo at `50d8329c`, `e6417d03`) |
| Arora–Barak, Exercise 17.5 (PDF p.386) | "Show that if NP = P, then for every f ∈ #P there is a randomized polynomial-time algorithm that approximates f within a factor of 1/2. ... **Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time.**" | textbook confirmation that `P = NP` gives approximate, not exact, counting |
| Goldreich, *Computational Complexity: A Conceptual Perspective* (2008), PDF p.388 Eq. 9.5 | "prove membership in the ('counting') set {(φ, k) : \|{τ : φ(τ) = 1}\| = k}. (9.5) Using adequate reductions, it follows that every problem in #P has an interactive proof system" | `EQ ∈ IP`, not `EQ ∈ NP` |
| Du–Ko, *Theory of Computational Complexity* (2014), Thm 9.6 proof (PDF p.346) | "We design in the following a PTM M that accepts (x, w_m) if and only if f(x) > m. ... the function f(x) can be computed by a binary search using L(M) ∈ PP as the oracle." ; Cor 9.30 "PH ⊆ P^#P = P^PP" | binary search needs the **monotone** `f(x) > m` PP predicate |
| cslib-frontier (pinned rev `4e305867...`), `CountingSAT.lean` :209-222 | "**Exact counting is C=P-complete**: whether a formula has exactly `target` satisfying assignments, for `target` given in binary. `theorem SharpSATExact_ceqPComplete : PolyTimeComplete CeqP encSharpSATTarget SharpSATExact`" | (a) exact class/completeness of `EQ` |
| cslib-frontier, `CeqP.lean` :88, :118, :122 | `CeqP_subset_PP : CeqP enc ⊆ PP enc` ; `NP_subset_coCeqP : NP enc ⊆ coCeqP enc` ; `coCeqP_subset_PP` | (a)/(c) containment receipts |
| cslib-frontier, `CeqP/Collapse.lean` :98-101 | `PH_eq_SigmaP_two_of_CeqP_subset_coNP`: "`C=P ⊆ coNP` implies `PH = Σ₂^P`" | dual collapse, contrasted with the `C_=P ⊆ NP ⇒ NP = coNP` derivation of this room |
| Jörg Rothe, "Immunity and Simplicity for Exact Counting and Other Counting Classes" (arXiv:cs/9809001, May 1998 / RAIRO 1999), Thm 3.1 & Abstract | "There exists some oracle A such that C=P^A contains a BPP^{⊕P^A}-immune set." ; "In particular, this C=P^A set is immune to PH^A and to ⊕P^A." | S3: `C_=P^A ⊄ NP^A`, so `C_=P ⊆ NP` is non-relativizing |

**Explicit NO-MATCH statement (addendum items (1)-(2)).** A source audit of all of the above plus Complexity Zoo `P`/`PP`/`C`, Fortnow's survey, the three downloaded textbooks, cslib-frontier's `CeqP`/`CountingSAT`/`Oracle/PP` modules, and Rothe 1998/1999 found **no** statement of `PP ⊆ P^{C_=P}` (equivalently `PP ⊆ P^{EQ}`), **no** statement of `EQ ∈ NP ⇒ PP ⊆ NP`, and **no** oracle refutation of `PP ⊆ P^{C_=P}` on the S1 folklore oracle. Therefore: (1) `PP ⊆ P^{C_=P}` is an **open bridge with explicit NO-MATCH** — not a published theorem, and not refuted relative to S1; (2) `EQ ∈ NP` (or `EQ ∈ P` under `P = NP`) is **merely a weaker non-circular sub-target**, NOT sufficient for Shape B (`PP ⊆ NP` or `PP ⊆ P`) without the additional unproved equality-to-threshold bridge. The `PP[log] = PP` / truth-table closure facts are about PP queries, and `PH ⊆ P·C_=P` / `BP·C_=P` are operator/randomized statements, so importing them as a deterministic `P^{C_=P}` bridge is the named error E4.

### S5.1 Exact finite-ground certificate sizes (41 distinct CNF instances, n ≤ 6)

Script `scripts/newmath_60_ground.py`; exact output `scripts/newmath_60_ground_results.json`; exact integer arithmetic, 0.097214 s, `status = OK`, `budget_aborted = false`, 0 identity failures, 0 false accepts. All `N = 2^n` verifier evaluations are counted as `verifier_eval_actions` [actions], kept separate from `certificate_bits` [bits] and `leaves` [leaves] and never summed.

| n | `2^n` | instances (distinct truth tables) | distinct `(n,count)` classes | TT bits (uniform) | DT bits `half` / `plus` / `minus` | DT bits `card_eq(n,0)` / `card_eq(n,n)` | `verifier_eval_actions` | EQ worst-case [actions] | threshold [actions] |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 8 | 8 | 4 | 8 | 23 / 20 / 20 | 11 / 11 | 8 | 8 | 4 |
| 4 | 16 | 10 | 6 | 16 | 47 / 44 / 44 | 14 / 14 | 16 | 16 | 5 |
| 5 | 32 | 11 | 6 | 32 | 95 / 92 / 92 | 17 / 17 | 32 | 32 | 6 |
| 6 | 64 | 12 | 7 | 64 | 191 / 188 / 188 | 20 / 20 | 64 | 64 | 7 |

**Exact minimal certificate laws (verified at every n in the fixed budget, 41/41 instances):**

| instance family | `DT_min_leaves` | `DT_certificate_bits = 3L − 1` | `TT_certificate_bits` | `verifier_eval_actions` |
|---|---|---|---|---|
| `half` (parity, count `2^(n−1)`) | `2^n` | `3·2^n − 1` | `2^n` | `2^n` |
| `plus` / `minus` (count `2^(n−1) ± 1`) | `2^n − 1` | `3·2^n − 4` | `2^n` | `2^n` |
| `card_eq(n,0)` / `card_eq(n,n)` (count 1) | `n + 1` | `3n + 2` | `2^n` | `2^n` |

The DT encoding is prefix-free and self-delimiting (internal node `1`, leaf `0` + value bit), so `bits = (L−1)·1 + L·2 = 3L − 1` exactly; the DP chooses a constant leaf whenever the restricted function is constant, otherwise splits on the next variable in fixed order. TT requires `2^n` bits uniformly because `V_TT` accepts iff `τ = tt(φ)`. In **every** case `verifier_eval_actions = 2^n`: for DT the verifier checks each leaf's subcube exhaustively, and the leaf subcubes partition `{0,1}^n`, so the total action count is exactly `2^n`. Thus the only compression obtained in this finite ground is a **certificate-bit** reduction on sparse cardinality extremes (`3n + 2` vs `2^n` bits at `n = 6`: `20` vs `64`), never a verifier-action reduction and never a threshold decision.

**Verifier audit totals.** Exhaustive over all `2^N` candidate `τ` at `n ∈ {3,4}`: 8 × 256 + 10 × 65,536 = **657,408** audits, **18** accepts (one per instance, exactly `τ = tt(φ)`), **0 false accepts**. For `n ∈ {5,6}`: 11 × 32 + 12 × 64 = **1,120** single-bit-flip falsifier audits, **0 false accepts**, with uniqueness following from the exact condition `τ = tt(φ)`. Exact `dt_tree_matches_tt` subcube reconstruction held on all 41 instances (0 failures). Canonical blocking-CNF evaluation matched `tt` on all `N` inputs (0 failures).

**Fixed bars (B7).** `desc_C ∈ [57, 984]` bits because the canonical blocking CNF has `Θ(2^n)` clauses (e.g. `half(6)`: `desc_C = 497`, `q1 = 4008`, `q2 = 1002`, `TT = 64` bits, `DT = 191` bits). All three systems pass both `q1` and `q2` on all 41 instances with minimum margin `102` bits (`DT` under `q2`) and `114` bits (`TT` under `q2`). Per R5, this passage is **not** a polynomial certificate-length law; the exact laws `3·2^n − 1` and `2^n` are exponential in the circuit-style description `Θ(n)` used in room 54.

### S5.2 Equal-count collision and inventory compression (M60-B)

Pairing scope: same `n` and same exact count `k` (never across different `n`). There are **22** equal-count unordered pairs across the 41 instances; max equal-count class size is 4.

| measure | exact numeral |
|---|---|
| `M_instances` | 41 |
| `distinct_tt_certificates` | 41 |
| `distinct_dt_certificates` | 41 |
| `distinct_count_only_certificates` (`K`) | 23 |
| inventory compression `M → K` | `41 → 23` (ratio `1.782609`) |
| `tt_certificate_collisions` among the 22 equal-count pairs | **0** |
| `dt_certificate_collisions` among the 22 equal-count pairs | **0** |
| `count_only_certificate_collisions` among the 22 equal-count pairs | **22 / 22** |

Witness sample (exact, from `collision_analysis.witnesses`, 20 of 22 emitted under B6): at `n = 3`, `minus` (`count = 3`, TT 8 bits, DT 11 bits) and `card_eq(3,1)` (`count = 3`, TT 8 bits, DT 14 bits) share the canonical count-only `τ_3` (`8` bits) while their TT and minimal DT certificates differ. At `n = 6`, `card_eq(6,0)` and `card_eq(6,6)` both have `count = 1`, TT = 64 bits, DT = 20 bits (`L = 7`), and share `τ_1`; `plus` and `flip(63)` both have `count = 33`, TT = 64 bits, DT = 188 bits, and share `τ_33`.

**Settlement M60-B.** **SURVIVES-FINITE** as a certificate-inventory compression fact (`41 → 23` distinct count-only certificates) / **REFUTED-with-exact-term** as a φ-independent sound proof of `#SAT(φ) = k`: all 22/22 equal-count pairs collide on `τ_k`, so `τ_k` cannot identify `φ`; making the verifier sound requires checking `popcount(tt(φ)) = k` over all `2^n` assignments (`verifier_eval_actions = 2^n`), and switching to φ-specific TT or DT certificates removes all collisions (`0/22`) while keeping `2^n` verifier actions. No per-instance certificate-bit saving follows from equal-count collision.

### S5.3 Reconciliation with room 54 M54-A/B/D and the triage follow-up

Room 54 (`papers/watson_short_proofs_54.md`, M54-A/B/D) measured on circuit-encoded instances over `n ∈ 4..8`: `proof_bits = 2^n + (n+1)` (TT + claimed count), `proof_bits = (2^(n+1)−1)(n+1)` (decision tree), `2^n` worst-case EQ queries vs `n+1` threshold binary-search queries, first `q2` violation `265 > 168` at `half(8)`. This room's ground agrees exactly on the underlying laws: TT `2^n` bits (with the count `k` given in the instance, hence `2^n` rather than `2^n + (n+1)`), DT `3·2^n − 1` bits on `half` (a different, self-delimiting encoding from room 54's `(n+1)`-bits-per-node encoding, hence a different bit law on the same `2^n`-leaf structure), `2^n` worst-case EQ queries, `n+1` threshold queries, and `2^n` verifier actions. Both rooms conclude the same unbundled verdict: **equality information carries no monotone order**, so an EQ oracle (even in P) cannot run binary search for the threshold bit.

The triage follow-up ("If EQ ∈ NP then under P=NP EQ ∈ P; binary search on k using EQ gives #SAT ∈ FP, hence PP = P") is **REFUTED as an invalid step** by two independent grounds: (i) the opened-source NO-MATCH for `PP ⊆ P^{C_=P}` and the textbook requirement of the monotone predicate `f(x) > m` (Du–Ko Thm 9.6, Fortnow Thm 4.14); (ii) the exact query counts `2^n` (EQ worst case) vs `n+1` (threshold), `64` vs `7` at `n = 6` (and `256` vs `9` at `n = 8` in room 54). Adding `EQ ∈ P` to `P = NP` therefore yields `#SAT ∈ FP` **only if** an unproved equality-to-threshold bridge is also supplied; it is not a consequence of `EQ ∈ NP`.

### S5.4 Candidate settlement ledger

| candidate | settlement | exact failing term / exact residual |
|---|---|---|
| `INERTNESS-CircularBridge60` | **INERTNESS** (zero factor: SUPPORT = 0) | NO-MATCH for `EQ ∈ NP ⇒ PP ⊆ NP`; S3 non-relativization; `2^n` EQ queries; no candidate minted |
| `INERTNESS-EqToThresholdBridge60` | **INERTNESS** (zero factor: SUPPORT = 0) | NO-MATCH for `PP ⊆ P^{C_=P}`; PP truth-table closure / `P·C_=P` / `BP·C_=P` are different operators; no candidate minted |
| M60-A `EqCertEquivalence60` | **OPEN / OUT-OF-REACH** as a sub-target (corrected B-6 target, `SHAPE60`) | `C_=P ⊆ NP ⇔ EQ ∈ NP` ⇒ `NP = coNP` ⇒ `PH = NP`; under `P = NP` ⇒ `EQ ∈ P`; still needs `PP ⊆ P^{C_=P}` for `PP ⊆ P`; S3 refutes any relativizing proof |
| M60-B `CountOnlyCertificate60` | **SURVIVES-FINITE** (inventory compression) / **REFUTED-with-exact-term** (φ-independent sound certificate) | 22/22 count-only collisions, `41 → 23`, 0 TT/DT collisions, `verifier_eval_actions = 2^n` |
| B-6 skip verdict | **INVALID-SKIP** | skip reason "circular via `EQ ∈ NP ⇒ PP ⊆ NP`" is false; corrected implication in §S1; `CROSSES = 0` in `closure(Gamma60)` |

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

Round trip: B-6 skip ruling → class-level containment audit (`EQ` is `C_=P`-complete, `C_=P ⊆ PP`) → shadow test (S1/S2/S3) → fixed certificate ground (41 instances, 3 certificate systems, collision analysis) → back to the corrected containment target. The trip is **not reversible**: `R_T = gap(x, (T_E ∘ T_A)(x))` is exactly the unproved equality-to-threshold bridge `PP ⊆ P^{C_=P}`. Every finite candidate round-trips its own arithmetic correctly (657,408 exhaustive audits with 0 false accepts, 1,120 flip audits, 41/41 DT subcube reconstructions, 22 exact collision pairs) while failing to round-trip the *uniform polynomial threshold decision* or the *non-relativizing bridge*. **PROMOTE: 0 candidates promoted to a crossing; 0 kernel receipts.**

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a theorem `PP ⊆ P^{C_=P}` or `EQ ∈ NP ⇒ PP ⊆ NP` already in `closure(Gamma60)` and unfound? NO: `tierc_45` left `PEqNP_imp_PPEqP45` uninhabited; `circuit_angle_relativization.md` audited 9 named receipts with CROSSES = 0; rooms 54/55/57/58 killed proof-system, hitting-set, query-design and trace-to-count candidates with CROSSES = 0; Fortnow 1997, Complexity Zoo `C=P`/`PP`, the three downloaded textbooks, cslib-frontier, and Rothe 1998/1999 were opened and quoted with an explicit NO-MATCH. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the B-6 residual to exact numerals and an exact target: TT `2^n` bits, DT `3·2^n − 1` on `half`, `3·2^n − 4` on `plus`/`minus`, `3n + 2` on `card_eq(n,0)`/`card_eq(n,n)`, `verifier_eval_actions = 2^n` uniformly, `2^n` EQ queries vs `n+1` threshold queries, 22/22 count-only collisions with `41 → 23` inventory compression. New named measurement: **ECT (Equality-to-Counting-Threshold separation)**: `C_=P ⊆ NP` (equivalently `EQ ∈ NP`) has the unconditional consequence `NP = coNP`, but no opened source places `PP` in `P^{C_=P}` or `NP`; ECT is the exact gap between the corrected B-6 sub-target and Shape B.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a non-relativizing deterministic equality-to-threshold bridge placing `PP` inside `P^{C_=P}` (equivalently `P^{EQ}`), i.e. producing the monotone predicate `k ≤ #SAT(φ)` at additive precision `< 1` from polynomial-many exact-equality answers, without `2^n` worst-case equality trials." Source gate: published theorem with exact statement, must fail under S1/S3 if relativized, must not be an operator confusion (`P·C_=P`, `BP·C_=P`) or a PP-query closure theorem (`PP[log] = PP`). **0 atoms imported into `closure(Gamma60)` by this room** (Complexity Zoo, Fortnow, Arora–Barak, Goldreich, Du–Ko, cslib declarations, Rothe, Beigel and the folklore oracle are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: one INVALID-SKIP correction, two zero-factor INERTNESS bookings, two minted settlements, one named measurement (`ECT`), and one exact Lean-shape specification (`SHAPE60`) were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; `THE_FORMULA.md` :34-35). The residual narrows from "was B-6 circular?" to "the exact equality-to-threshold bridge in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (corrected B-6 target and uninhabited bridge)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Corrected B-6 sub-target (`SHAPE60`, well-formed and non-circular, OPEN):**
```
-- EQ is C_=P-complete (cslib SharpSATExact_ceqPComplete); C_=P subseteq NP is
-- equivalent to EQ in NP across all polynomial-time encodings.
def EqSubsetNP (enc : α ↪ List Bool) : Prop :=
  {x | SharpSAT x.formula = x.target} ∈ NP encSharpSATTarget

def CeqPSubsetNP : Prop :=
  ∀ {β : Type} (encB : β ↪ List Bool), CeqP encB ⊆ NP encB

-- Unconditional collapse consequence derived in this room:
-- CeqP subseteq NP -> coCeqP subseteq coNP, and NP subseteq coCeqP, so NP = coNP.
theorem np_eq_coNP_of_CeqP_subset_NP (hC : CeqPSubsetNP)
    {α : Type} (enc : α ↪ List Bool) : NP enc = coNP enc := ...
-- (proof uses NP_subset_coCeqP and complementation of hC; no kernel term claimed here)

-- Under P = NP, the corrected target yields EQ in P:
def EqInPUnderPEqNP (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  {x | SharpSAT x.formula = x.target} ∈ P encSharpSATTarget
```

**Missing equality-to-threshold bridge (uninhabited in `closure(Gamma60)`):**
```
def EqToThresholdBridge : Prop :=
  ∀ {β : Type} (encB : β ↪ List Bool) (f : β → ℕ), f ∈ SharpP encB →
    ∃ L : Set (β × ℕ), L ∈ CeqP (encProd encB encNat) ∧
      ∃ dec : (β × ℕ) → Bool, PolyTime dec ∧
        (∀ b k, dec (b, k) = true ↔ k ≤ f b)

def EqToThresholdOracleInclusion : Prop :=
  PP ⊆ PWithCeqPOracle   -- NO-MATCH in opened sources; not claimed

-- Conditional consequence of the bridge + imported Lemma 17.7:
theorem pp_subset_P_of_eq_to_threshold
    (hBridge : EqToThresholdOracleInclusion) (hD : CircuitSAT ∈ P (encCircuit 1)) :
    PP ⊆ P := ...
-- Requires BOTH hBridge (unproved) AND EQ ∈ P / C_=P ⊆ P;
-- hD + C_=P ⊆ NP alone does NOT discharge it.
```
`certificate_bits` [bits], `verifier_eval_actions` [actions], `eq_queries` [actions] and `threshold_queries` [actions] are priced separately and never summed. `EqSubsetNP`, `CeqPSubsetNP`, `EqToThresholdBridge`, `EqToThresholdOracleInclusion`, `np_eq_coNP_of_CeqP_subset_NP` and `pp_subset_P_of_eq_to_threshold` are exact Lean-shape *specifications*, not checked terms; **no inhabitant of `EqToThresholdBridge` or `EqToThresholdOracleInclusion` exists in `closure(Gamma60)`, and none is claimed.**

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | E1-E4, B-6 verdict, M60-A/B and the two `INERTNESS` bookings kept in separate slots; no aggregate "counting progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | cslib declarations, published theorems and exact certificate/collision arithmetic anchor the INVALID-SKIP verdict; Fortnow/Complexity Zoo/cslib share an evidence pool and are counted as one witness, not three; manufacture is free, the ground decides |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → opened-source audit → exact ground → settlement → shape; any `PP ⊆ NP` claim read below the missing `PP ⊆ P^{C_=P}` bridge is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T = EqToThresholdBridge` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `SHAPE60`, `EqSubsetNP`, `EqToThresholdBridge` and `EqToThresholdOracleInclusion` bound before the run; ECT refusable, not inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | SUPPORT × REACHABILITY × NOVELTY applied before minting; 0 crossing composition found; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 60 differs from room 58 (trace-to-count) and room 54 (proof-system sizes): residual is the invalid B-6 skip and the equality-vs-threshold class gap |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma60)` declared [D]; NO-MATCH and CROSSES = 0 are formal conditions inside it, not impossibility proofs; S1/S3 relativization barriers cited |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound B-6 residue unbundled per [C] into E1-E4, TT/DT/CountOnly and class/operator/randomized readings; fixed `q1`, `q2`, `n ≤ 6` and alias dedup are filters; exact verifier audits, DP leaf laws, collision counts and verbatim theorems are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET`, `desc_C`, `q1`/`q2`, DT encoding and `closure(Gamma60)` are conventions; INVALID-SKIP, INERTNESS and NO-MATCH verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma60)` with 41 exact CNF instances, 3 certificate systems and 22 equal-count pairs; no claim that other proof systems cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond is typed (`C_=P ⊆ NP ⇒ EQ ∈ P ⇒ ⇏ PP ⊆ P`); `certificate_bits`, `desc_C`, `verifier_eval_actions`, `eq_queries`, `threshold_queries` and `leaves` held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `EqToThresholdBridge` = 0; reported as INERTNESS / NO-MATCH / OUT-OF-REACH, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | B-6 "circular" reading, `C_=P ⊆ NP` reading, `P^{C_=P}` oracle reading, `P·C_=P` operator reading, TT/DT/CountOnly certificate readings and equal-count collision reading kept distinct; "proof" and "equality query" vocabulary does not identify EQ with the threshold predicate |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇏` (unproved bridge) and `¬` (NO-MATCH, 2 INERTNESS, 22 count-only collisions); price of the missing bridge is `2^n` EQ queries vs `n+1` threshold queries |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma60)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57 and Fig 9 :60 are three low-overlap lines converging on "no crossing atom in `closure(Gamma60)`; the required import is a non-relativizing deterministic equality-to-threshold bridge". World corroboration: Complexity Zoo `C=P`/`PP`/`NQP`, Fortnow 1997, Arora–Barak, Goldreich, Du–Ko, cslib-frontier, Rothe 1998/1999, Beigel 1994, folklore oracle; none overrules the figures. Strain test: no strained line; the BGS attribution disagreement in §0 S1 is reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the triage's INVALID skip of B-6 ("`EQ ∈ NP ⇒ PP ⊆ NP ⇒ PP = NP` ⇒ circular") with starting residual at HEAD `18553a74` (current repo HEAD `518009f0`); ended with an explicit **INVALID-SKIP** verdict, the exact corrected implication chain, `EQ` identified as `C_=P`-complete with `C_=P = coNQP ⊆ PP`, an explicit NO-MATCH for `PP ⊆ P^{C_=P}`, the unconditional consequence `C_=P ⊆ NP ⇒ NP = coNP`, the S3 non-relativization verdict, 2 zero-factor INERTNESS bookings, 2 minted settlements, and `SHAPE60` (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 41 distinct canonical CNF instances over `n ∈ {3,4,5,6}`, 657,408 exhaustive TT certificate verifier audits (18 accepts, 0 false accepts), 1,120 single-flip falsifier audits (0 false accepts), 41 exact minimal DT certificate computations with 0 subcube/encoding identity failures, 22 equal-count pairs (22/22 count-only collisions, 0 TT/DT collisions, inventory `41 → 23`), 0 identity failures, exact certificate laws `2^n`, `3·2^n − 1`, `3·2^n − 4`, `3n + 2`, exact query split `2^n` EQ vs `n+1` threshold, named measurement ECT.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `C_=P ⊆ NP` (equivalently `EQ ∈ NP`), `EqToThresholdBridge` / `PP ⊆ P^{C_=P}`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD non-relativizing deterministic equality-to-threshold atom (or a proof that none exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting; zero factor SUPPORT = 0 on E1 and E4; equality vs threshold; class containment vs operator `P·C_=P` vs randomized `BP·C_=P`; proof bits vs verifier actions vs query actions; count-only collision vs φ-specific certificates; BGS attribution disagreement reported.
5. **STATUS PER QUESTION:** (a) `EQ` is `C_=P`-complete, `C_=P = coNQP ⊆ PP` (published/cslib receipt); (b) `EQ ∈ NP ⇒ PP ⊆ NP` NO-MATCH / invalid; (c) `C_=P ⊆ NP` genuinely weaker, non-relativizing (S3), non-circular, implies `NP = coNP`; (d) under `P = NP` gives `EQ ∈ P`, missing `PP ⊆ P^{C_=P}`; addendum (1) `PP ⊆ P^{C_=P}` = open bridge with explicit NO-MATCH, not refuted by S1; (2) `EQ ∈ NP` insufficient for Shape B; (M60-A) OPEN/OUT-OF-REACH; (M60-B) SURVIVES-FINITE inventory / REFUTED φ-independent soundness.
6. **WHICH ARE ROOMS:** no second finite-ground room on B-6 certificate/collision mechanisms (2 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on the deterministic equality-to-threshold bridge, or a separate room on `C_=P ⊆ coNP` dual collapse / `hAbs` (outside this room's single question).
7. **TRAVERSAL:** ZOOM (triage skip ruling → `C_=P`-completeness → oracle/operator unbundling → certificate bits, verifier actions and query actions → exact collision numerals), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `EqToThresholdBridge` = 0; the triage bridge has SUPPORT = 0 while the dual `PP ⊆ NP ⇒ PP = NP` leg is trivially valid.
9. **SHAPE AS ANSWER:** `SHAPE60`, `EqSubsetNP`, `CeqPSubsetNP`, `EqToThresholdBridge` and `EqToThresholdOracleInclusion` written as ordinary terms with falsifiers (S1/S2/S3, exact `3·2^n−1`/`2^n` laws, `2^n` EQ queries) and separate prices; both minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2 Lemma 17.7, `p_vs_NP_conditional45`, oracle attribution correction, room-46 `q > 2^(n−1)`, room-54 `2^n` EQ vs `n+1` threshold and `q1`/`q2` bars, rooms 57/58 CROSSES = 0, `NP ⊆ PP`, `C_=P ⊆ PP`, `NP ⊆ coC_=P`. Did NOT transfer: `EQ ∈ NP` into `PP ⊆ NP` (loss: no equality-to-threshold bridge); `PP[log] = PP` truth-table closure into `P^{C_=P}` (loss: different oracle); `P·C_=P` / `BP·C_=P` operator results into deterministic `P^{C_=P}` (loss: different operator); `C_=P ⊆ NP` into `PP ⊆ NP` (loss: S3 non-relativization + NO-MATCH); equal-count collision into per-instance certificate-bit saving (loss: `2^n` verifier actions). Attached at this stratum: ECT, exact TT/DT/CountOnly bit laws, exact `41 → 23` inventory compression, 22 collision witnesses.
11. **DEPTH:** deep and narrow: one question, 41 exact instances, 3 certificate systems, 0.097214 s; one targeted literature audit with verbatim opened-source quotes.
12. **DISTANCE (Doppler):** N_before = 1 invalid skip of B-6; N_after = 1 INVALID-SKIP correction + 2 zero-factor INERTNESS bookings + 2 settled candidates + 1 named measurement (ECT) + 1 uninhabited Lean-shape bridge pair. Closed minus spawned = +6 named refusals/settlements, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = `C_=P`/`EQ` containment and certificate/collision stratum; error_named = yes (exact `22/22`, `41 → 23`, `2^n` vs `n+1`, `191/64`, NO-MATCH). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** B-6 invalid skip → (1) E1 circular bridge leaf: INERTNESS (SUPPORT = 0) + NO-MATCH + S3; (2) E2 trivial `PP ⊆ NP ⇒ PP = NP` leaf: imported, not traction; (3) E3 corrected target leaf: M60-A OPEN/OUT-OF-REACH (`C_=P ⊆ NP ⇒ NP = coNP`, under `P = NP` ⇒ `EQ ∈ P`); (4) E4 missing bridge leaf: INERTNESS (SUPPORT = 0); (5) M60-B collision leaf: SURVIVES-FINITE inventory / REFUTED φ-independent soundness; (6) M2 hub leaf: imported kernel receipt, not re-derived; (7) required bridge: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 2 candidates and 2 INERTNESS bookings freely; exact ground, shadow test and opened-source audit decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 0.097214 s Python exact ground, 0 Lean compiles, 0 wrapper calls, 0 tolerance widened, 0 push.
16. **WORK SPLIT:** generation/test-heavy (~65% literature verification, shadow-test derivation and exact certificate/collision ground, ~35% figure/quote compliance and shape specification), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma60)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma60)` declared in §0 before the census; `closure(Gamma58)`, M1/M2, C1-C9, and rooms 54/55/57/58 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** cslib declarations at pinned rev, exact published theorem statements plus venue/page/URL for Fortnow 1997, Arora–Barak, Goldreich, Du–Ko, Complexity Zoo, Rothe 1998/1999, Beigel 1994 and the folklore/BGS oracle, exact CNF/DT/TT/collision arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; NO-MATCH explicitly booked instead of inferred as impossibility; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE60`, `ECT`, `EqCertEquivalence60`, `CountOnlyCertificate60`, `EqToThresholdBridge`, two `INERTNESS` bookings, `q1`, `q2`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; 5 script defects corrected at identical budget/instances/systems/bars/caps/tolerances before the final results JSON and disclosed in §0; `certificate_bits` [bits], `desc_C` [bits], `verifier_eval_actions`/`eq_queries`/`threshold_queries` [actions], `leaves` [leaves] and additive precision `< 1` all in their own units and never summed (Fig 12 :125-130); R5 booked against bar passage at `n ≤ 6`; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (the invalid B-6 skip), one new ground test (TT/DT/CountOnly certificates and equal-count collisions), one opened-source containment audit, 2 new named settlements and 2 zero-factor INERTNESS bookings; M2, room-54 query ground and rooms 57/58 absences imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**THE B-6 SKIP IS INVALID-SKIP: THE TRIAGE'S "CIRCULAR" REASON IS FALSE.** `EQ = {(φ,k) : #SAT(φ) = k}` is **`C_=P`-complete** (`C_=P = coNQP` = exact-half / GapP zero-set class, `C_=P ⊆ PP`), so `EQ ∈ NP ⇔ C_=P ⊆ NP`. The implication `EQ ∈ NP ⇒ PP ⊆ NP` used to justify the skip has **no** supporting theorem in any opened source (**explicit NO-MATCH** for `PP ⊆ P^{C_=P}` = `PP ⊆ P^{EQ}` and for `EQ ∈ NP ⇒ PP ⊆ NP`). Shadow test first: the folklore oracle (`P^A = NP^A`, `PP^A != P^A`) plus Beigel 1994 (`P^{NP} ⊄ PP`) refute relativizing derivations of Shape B, while Rothe's Thm 3.1 (`∃ A, C_=P^A ⊄ NP^A`) proves that `C_=P ⊆ NP` itself is **non-relativizing** and therefore a genuinely weaker, non-circular open target: `C_=P ⊆ NP` unconditionally yields `NP = coNP` (and `PH = NP`), and under `P = NP` yields `EQ ∈ P` and `C_=P ∪ coC_=P ⊆ P`. What is still missing for `PP ⊆ P` is the equality-to-threshold bridge `PP ⊆ P^{C_=P}`, which no opened source supplies and which the exact ground separates by `2^n` worst-case non-monotone EQ queries vs `n+1` monotone threshold queries (`64` vs `7` at `n = 6`; room 54 `256` vs `9` at `n = 8`). Two zero-factor INERTNESS bookings (`INERTNESS-CircularBridge60`, `INERTNESS-EqToThresholdBridge60`, SUPPORT = 0) mint no candidate. Two minted candidates were settled by exact ground: M60-A (`C_=P ⊆ NP` corrected sub-target, OPEN/OUT-OF-REACH) and M60-B (count-only certificate collision: 22/22 equal-count pairs collide, `41 → 23` inventory compression, 0 TT/DT collisions, `2^n` verifier actions, SURVIVES-FINITE as inventory / REFUTED as φ-independent sound certificate). The required deterministic equality-to-threshold bond `EqToThresholdBridge` is typed in §8 and remains **uninhabited**; `CROSSES = 0` in `closure(Gamma60)`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma60)` beyond its own ground script/results and this paper. `EqSubsetNP`, `CeqPSubsetNP`, `EqToThresholdBridge`, `EqToThresholdOracleInclusion`, `np_eq_coNP_of_CeqP_subset_NP` and `pp_subset_P_of_eq_to_threshold` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All containment and barrier statements are published-statement / exact-declaration anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PP ⊆ NP`, `PP = NP`, `PP ⊆ P^{C_=P}`, `PP ⊆ P`, `#P ⊆ FP`, `EQ ∈ P`, `EQ ∈ NP`, or `C_=P ⊆ NP`, and does not assert that no equality-to-threshold bridge exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], the NO-MATCH, INERTNESS, OUT-OF-REACH, REFUTED and `CROSSES = 0` verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exact verifier, certificate-size, query and collision numerals are finite integer facts.
