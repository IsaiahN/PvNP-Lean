# WATSON ROOM 64: the Tether as a domain-agnostic template — exact translation of (A) `#3SAT ∉ FP` / `#P ⊄ FP` and (B) `P = NP ⇒ PP = P` / `P = NP ⇒ #P = FP` into a SYMMETRY / INVARIANT-THEORY domain (records-only)

MODE: grounded. Tier C. Records-only room: 0 `.lean` edits, 0 Lean builds, 0 kernel receipts, 0 existing paper or script modified, 0 sibling touched. Sole deliverable: `PvNP-Lean/papers/watson_symmetry_template_64.md`. The exact-ground script `C:\Users\Admin\AppData\Local\Temp\opencode\room64_ground.py` and its output `room64_ground_out.json` are **uncommitted temp artifacts**; the complete script is reproduced verbatim in Appendix §12 so every numeral below is reproducible from this paper alone. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim; no `sorry`, `admit`, or `axiom` is used or smuggled.

```
DECIDES:     the Tether IS a domain-agnostic template (Fig 4 :20): its eight-step
             loop, mint guard, accept inequality, diagnostics and five failures
             instantiate unchanged in a SYMMETRY / INVARIANT-THEORY domain with
             actors = G = S_n and H_phi = Aut(phi) acting on the 3-CNF instance
             space X_n and assignment cube Y_n = {0,1}^n, currency = exact
             integer count and decision actions (plus group/orbit description
             bits) held strictly separate, anchor = exact #SAT. The translation
             Phi_SYM is exact in the forward (effect) direction: the orbit law
             #SAT(phi) = sum_{O in Y_n/H_phi} |O| * 1[O subseteq Sat(phi)] is an
             exact integer identity (0/135 identity failures on 27 exact 3-CNFs,
             n in {3..7}), and Psi_SYM carries any poly-time exact weighted
             orbit-quotient OR orbit-decision-to-count construction back to
             #3SAT in FP / (P=NP => #P=FP and PP=P). The REVERSE leg is NOT an
             equivalence: absence of symmetry compression does not entail
             #3SAT notin FP, and #3SAT notin FP does not entail absence of
             symmetry compression. Required objects: OrbitQuotientCompression64
             (A-side upper route) and OrbitDecisionToCount64 (B-side conditional
             upper route). Both are UNABITED in closure(Gamma64):
             ABSENCE-SYMMETRY-LOWERBOUND-64 for (A), ABSENCE-ORBIT-TO-COUNT-64
             for (B), CROSSES = 0. Exact obstructions: trivial-stabilizer wall
             (17/19 random 3-CNFs have |Aut|=1, rho=1, decision_actions=2^n),
             S1/S2 relativization (folklore oracle + Beigel 1994), WATSON-9
             Reynolds chi>0 barrier, M56-1 orbit law OUT-OF-REACH, BIP16 Thm 1.4
             occurrence exclusion, and Noether/invariant-theory shape strain.
             Verdict on the user's question: the answer is NOT "in symmetry" as
             an imported crossing atom; the template itself transfers exactly.
HOURS:       one records-only derivation + 9 newly opened full-text sources +
             6 imported in-repo archive receipts + 1 exact integer finite-ground
             run (2.673175 s wall clock; 27 distinct proper 3-CNFs over
             n in {3,4,5,6,7}; 135 exact identity checks, 0 failures;
             3 recorded generator aliases; 4 booked q3-bar failures at n=7).
             1 first-run refusal booked (m=4n infeasible at n=3). 0 Lean
             compiles, 0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  HEAD 5ba21eb6 (room 61). Starting ledger, NOT re-derived:
             papers/watson_tier3_symmetrization.md (WATSON-9: function-preserving
             symmetrization exists IFF read map is S_m-invariant, chi=0 stratum;
             no extension past chi*=0); orbit_ground_check.py (F2 orbit-reduced
             ANF VOID, even stabilizer order => no Reynolds averaging;
             FrontierB3bMint149.lean dual NO at (68,1/8,r68,2) authoritative);
             papers/watson_constraints_crossing_56.md M56-1
             AutomorphismOrbitCount56 (exact orbit law, 0/40 identity failures,
             orbits 5..16, |Aut|=40320, prng56(8) 256 > 242 => OUT-OF-REACH);
             record/THEOREM_CLASS_CENSUS.md L261-276 / L105-107 (BIP16 Thm 1.4
             excludes occurrence route for n >= m^25; multiplicity open/unproved;
             algebraic natural proofs excluded); room 48 Lambda-bond coset
             involution pi_h(x)=x xor h; rooms 50-52 exact walls; rooms 54/56/57/
             58/60/61 (hPP, EqToThresholdBridge, CROSSES=0); physics analogues
             watson_causal_sets_T.md / watson_kk_reduction_T.md /
             loop_spacetime_action.md / room_bk* (filters only, shape strain).
ANALOGUE:    a locksmith who can inventory which key permutations leave a lock
             unchanged, and can list the distinct keyways, but still cannot
             count the keys that open it from a yes/no keyway test. The exact
             orbit partition of the assignment cube is a conservation law of the
             instance's own automorphism group, not an algorithm for the count
             (actors = S_n / Aut(phi) on X_n and Y_n; currency = orbit weight
             [count], stabilizer order [count], group/orbit description [bits],
             orbit-representative decision queries [actions], all separate and
             never summed; anchor = exact #SAT by exhaustive 2^n enumeration).
             Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Gamma64) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every REFUTED, OUT-OF-REACH, NO-MATCH, ABSENCE and CROSSES = 0
             verdict below is a formal condition on this declared closure and
             fixed budget, never an impossibility proof for arbitrary symmetry
             representations, orbit algorithms, or asymptotic laws.
```

---

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure

Between-room questions from the user, quoted verbatim and shaping every step:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

User's framing words for this room, quoted verbatim: **"mathematics is symmetry right? is the answer in symmetry? can we map the problem back to symmetry and find an answer in that domain that translates back?"** and **"you underestimate what the tether can do. its a template to fit any system and any problem. treat it as such"**.

### [A] Fixed budget declared BEFORE the first run (never widened post-hoc)

| item | fixed value | exact outcome |
|---|---|---|
| B1 exact ground size | `n ∈ {3,4,5,6,7}`, hard cap `n ≤ 7`; exhaustive `Aut(φ) ≤ S_n` over all `n! ≤ 5040` permutations; assignment cube `2^n ≤ 128` | reached exactly; 27 distinct proper 3-CNF instances |
| B2 instance families | per `n`: 4 deterministic random 3-CNFs with `m(n) = min(4n, 2·C(n,3))` clauses and seeds `64001+100n+j` (`j=0..3`), `cyclic3(n)` (positive cyclic clauses `(i,i+1,i+2)` on `ℤ_n`), `allsym3(n)` (all positive 3-subsets of `[n]`); dedup by canonical clause set | 30 generated → 27 distinct; 3 aliases recorded verbatim: `(3, rand3_64304) = cyclic3(3)`, `(3, allsym3) = cyclic3(3)`, `(4, allsym3) = cyclic3(4)` |
| B3 identity tolerance | **0** failures allowed; exact Python `int` / bitmask arithmetic, `Fraction` for `ρ` only, no floating point in any identity; 5 checks per instance: Burnside, orbit-partition sum, orbit-weighted `#SAT`, `Aut` truth-table preservation, exhaustive `2^n` anchor | **0/135** identity failures (27 instances × 5 checks) |
| B4 separate currencies | `[bits] desc_G = abs(H)·n·⌈log₂ n⌉ + abs(Ω)·n` (explicit group-element list + orbit-label table); `[actions] decision_actions = abs(Ω)` (one orbit-representative SAT decision per orbit); `[count]` exact `#SAT(φ) ∈ [0,2^n]`, additive precision `0` | all three reported in separate columns of §S5; never summed |
| B5 fixed bars | orbit compression `ρ(φ) = 2^n / abs(Ω(H))` requires `ρ ≥ 2` for any quotient speedup; linear decision-action bar `q3(n) = 8n + 32` [actions] on `decision_actions` | `ρ ≥ 2`: **8/27** (0/19 random); `q3`: **4 failures**, all `128 > 88` at `n = 7` random, booked as R5 (passing at `n ≤ 6` is not a polynomial law) |
| B6 wall-clock cap | `120 s`, hard abort → `BUDGET_ABORTED` + refusal booked | final run `2.673175 s`, `status = OK`, `budget_aborted = false` |
| B7 opened-source cap | `≤ 20` newly opened **full-text** sources this room (abstracts explicitly disqualified as receipts); in-repo archive receipts imported by exact path, not re-counted | **9** newly opened full-text sources (§S5.0), 6 imported archive receipts |
| B8 first-run refusal | any nontermination/defect → `REFUSAL-<name>64`, fixed budget not widened | **`REFUSAL-ClauseCount64`** booked: first run used `m = 4n`, infeasible at `n=3` (only `C(3,3)·8 = 8` distinct 3-clauses vs `m=12`), killed at ~182 s CPU; corrected by **decreasing** `m` to `min(4n, 2·C(n,3))` at identical `n`, wall cap, identity tolerance and source cap; no tolerance widened |

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` — distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported verbatim, never averaged (`papers/circuit_angle_relativization.md` §6.1-6.2) | **REFUTES** every relativizing symmetry-domain construction of `OrbitDecisionToCount64` and of `P = NP ⇒ PP = P` / `#P = FP`. All group-theoretic steps (Burnside, orbit-stabilizer, Pólya, Schreier–Sims, `Σ₂` generator search under `P=NP`) are oracle-preserving; relative to `A` they remain valid while `PP^A ≠ P^A`. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** any polynomially many decision-oracle queries (including orbit-representative queries) determining exact `#SAT` relativizingly. Published theorem statement, no kernel receipt. |
| **S3 kernel hub (imported)** | Lemma 17.7 `PP = P ⇔ #P = FP`, kernel-checked at `50d8329c`, `e6417d03` (`papers/watson_exact_count_certificates_60.md` §0 M2) | **TRANSFERRED**, never re-derived; fixes the exact Boolean target of Ψ_SYM. |
| **S4 valuation closure (imported)** | `#3SAT` is `#P`-complete (Valiant 1979; opened in BIP16 §1 and `#P` article), `PP` reads the most significant bit of the `#P` answer (opened `#P` article) | **TRANSFERRED**; Ψ_SYM's crossing back to `#P = FP` / `PP = P` is exact. |

**Shadow-test verdict (conditional disjunction on S1).** Any candidate symmetry-domain theorem `T` proving (B) whose proof treats `SAT`/`NP` as a black-box decision resource and uses only group/orbit arithmetic and relativizing simulation yields, relative to `A`, a proof of `PP^A = P^A` from `P^A = NP^A`, contradicting `PP^A ≠ P^A`. Hence **no relativizing symmetry-domain theorem of the required shape exists**; this is a REFUTATION of the *relativizing route*, not of symmetry mathematics and not a proof of `P ≠ NP`. Beigel 1994 kills the finer "poly-many orbit decisions ⇒ exact count" route directly.

### [D] Closure declared as a formal condition per room

`closure(Gamma64)` = `closure(Gamma61)` (`papers/watson_opengoat_scan_61.md`, inheriting `closure(Gamma60)` = in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/watson_derandomization_55.md`, `papers/watson_query_design_57.md`, `papers/watson_trace_to_count_58.md`, `papers/watson_exact_count_certificates_60.md`, `papers/watson_opengoat_scan_61.md`, `papers/watson_tier3_symmetrization.md`, `papers/watson_constraints_crossing_56.md`, `papers/newmath_48.md`, `papers/newmath_49.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, `papers/watson_lambda_tiling_52.md`, `record/THEOREM_CLASS_CENSUS.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50-58/60/61 ground scripts and results, `orbit_ground_check.py`) + this room's 9 newly opened full-text sources (§S5.0), this paper, and the uncommitted temp ground script/output reproduced in Appendix §12. Outside `closure(Gamma64)` the universe is **unclosed and a compound of infinity**: all symmetry groups and representations, all invariant rings, all orbit algorithms, all oracles, all asymptotic laws, and all future literature. Every negative verdict is a formal condition on this declared closure and fixed budget.

**Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements to exact declaration names at pinned rev; published symmetry/invariant theorems to verbatim full-text statements with exact URL; finite-ground identities to exact integer bitmask/Burnside/orbit computations in Appendix §12. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

---

## Domain census (before any figure line)

- **R (residual), arity 5, symmetry, scale:** (a) the exact translation map Φ_SYM : Boolean → symmetry domain and its reverse Ψ_SYM, including which leg is lossy; (b) for (A), the symmetry-domain object whose existence would yield `#3SAT ∈ FP` and whether its *absence* could yield `#3SAT ∉ FP`; (c) for (B), the symmetry-domain object whose existence would yield `P = NP ⇒ #P = FP` / `PP = P`; (d) exact finite-ground distribution of `Aut(φ)`, orbit count `|Ω|`, compression `ρ`, and separate currency prices on proper 3-CNFs; (e) novelty relative to the archived symmetry receipts (WATSON-9, `orbit_ground_check.py`, M56-1, GCT, physics analogues, room 48). Symmetry: `Aut(φ)` is an instance-specific stabilizer, not a global symmetry of the counting problem; scale: uniform `poly(|φ|)` over arbitrary 3-CNFs, never a finite family or an oracle transcript.
- **Boolean domain (source):** actors = 3-CNF formulas `φ ∈ X_n`, `SAT` decision oracle, exact `#SAT` function, `PP` threshold predicate; currency = description bits `desc_φ` [bits], `SAT` decision queries [actions], exact integer count [count] (additive precision `0`), never summed; anchor = exact `#SAT(φ) ∈ [0,2^n]` and kernel Lemma 17.7.
- **Symmetry / invariant domain (target, census match required by Fig 4 :20):** actors = `G_n = S_n` acting on `X_n` by variable renaming and on `Y_n = {0,1}^n` by coordinate permutation, with `H_φ = Aut(φ) = Stab_{S_n}(φ)` acting on `Y_n`; currency = orbit weight `|O|` [count], stabilizer order `|H_φ|` [count], exact `#SAT` [count] separate from `decision_actions = |Y_n/H_φ|` [actions] and group/orbit description `desc_G` [bits]; anchor = exact `#SAT` (unchanged by Φ_SYM). **Relations held fixed:** exact integer count vs decision actions, exactness of the anchor, unproved non-relativizing bond. **Only actors, currency labels and anchor carrier change. No domain strain in the census.**
- **Shape-rule fit test (Fig 6 :30, Fig 12 :125-126, Fig 14 :58):** effects travel, causes do not. What travels from Boolean to symmetry: the exact `#SAT` integer, the exact weighted orbit identity, the relativization obstruction (S1/S2), and the typed missing bond. What does **not** travel: a group automorphism is not a polynomial-time counting algorithm; a Reynolds projection is not a non-relativizing oracle bypass; absence of symmetry compression is not a counting lower bound. The required shape in the symmetry domain (`|Q_φ| ≤ poly(n)` with poly-time `H_φ`, `w_φ`, and orbit-acceptance decision for **all** `φ`, including `H_φ = 1`) is **uninhabited** on the ground (0/19 random 3-CNFs compress; 17/19 have `|Aut| = 1`, `ρ = 1`). Census matches, shape fails: **NO-MATCH-on-shape, not a domain-strain substitution**; disagreement reported, never averaged.
- **Partition or union (Fig 9 :5):** UNION with two explicitly unbundled slots (A) and (B), never merged per [C]: (A) is an **upper-route compression error** (symmetry gives no worst-case compression, and absence of compression gives no lower bound); (B) is a **decision-to-counting bridge error** (orbit decisions give orbit weights only if the orbits are known, and poly-many decisions cannot yield the exact count relativizingly). Dependency order (Fig 3 :20-23): shadow test → budget → translation map → opened-source ledger → exact ground → guard/settlement → round-trip gap. Any claim of `#3SAT ∉ FP` read below the non-equivariance of FP algorithms is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question, unbundled

**SINGLE QUESTION.** Treating the Tether as a domain-agnostic template, map (A) `#3SAT ∉ FP` / `#P ⊄ FP` and (B) `P = NP ⇒ PP = P` / `P = NP ⇒ #P = FP` each into a SYMMETRY / INVARIANT-THEORY domain with actors = symmetry group acting on the instance space, currency = exact integer count and decision actions kept separate, anchor = exact `#SAT`. Does any symmetry-domain theorem or construction of the required shape exist that translates back to (A) or (B)? Name the exact translation map, the exact symmetry-domain object needed, and give either a surviving candidate with exact ground test or a named absence with the exact obstruction.

**VERDICT: TEMPLATE-TRANSFER-64 YES; CROSSING NO; CROSSES = 0.** The Tether instantiates cleanly in the symmetry domain (all eight steps, all diagnostics, all five failures, all 13+Operators+Symbols figure lines). The translation Φ_SYM and its partial inverse Ψ_SYM are exact and are given in §2. **No symmetry-domain theorem or construction of the required shape survives**, for two distinct named reasons ([C]):

- **(A) `ABSENCE-SYMMETRY-LOWERBOUND-64`.** Symmetry supplies an exact *upper-route* object (`OrbitQuotientCompression64`): a uniform poly-time exact weighted orbit quotient yielding `#SAT ∈ FP`. It does **not** supply a lower-bound object: `#3SAT ∉ FP` says no polynomial-time algorithm of *any* kind computes `#SAT`, while `H_φ`-equivariance/orbit-factorability is an extra structural restriction on algorithms. Formally, `¬∃φ_alg ∈ PolyOrbitAlg : computes(#SAT)` does **not** entail `#SAT ∉ FP`, and `#SAT ∉ FP` does **not** entail `¬∃φ_alg ∈ PolyOrbitAlg`. Moreover the orbit-quotient route itself collapses on generic instances (`|Aut(φ)| = 1`, `ρ = 1`, `|Q_φ| = 2^n`). The symmetry-domain object that *would* be needed to prove (A) is a lower bound on evaluating an `S_n`-invariant integer class function over arbitrary `S_n`-labelled inputs in polynomial time — which is `#P ⊄ FP` restated in invariant vocabulary (Fig 14 :58: indiscernibility is not identity).
- **(B) `ABSENCE-ORBIT-TO-COUNT-64`.** Symmetry would need `OrbitDecisionToCount64`: from a polynomial-time decision oracle on `X_n` (equivalently on the `S_n`-invariant quotient `X_n/S_n`, since `SAT` is `S_n`-invariant), compute the exact integer `#SAT(φ)` in polynomial time for all `φ` via the exact weighted orbit law. With `H_φ = 1`, `|Q_φ| = 2^n`, so any orbit-quotient algorithm must make `2^n` distinct orbit decisions — `128 > 88 = q3(7)` already at `n=7` on 4/4 random instances, and `2^n ≰ poly(n)` asymptotically. Any non-orbit symmetry-domain construction claiming to bypass this would have to be non-relativizing, and S1/S2 refute every relativizing such construction. The required object is exactly the missing hub `hPP` / `PP ⊆ P` / `#P ⊆ FP`, typed in orbit vocabulary, uninhabited in `closure(Gamma64)`.

**Honest answer to the user's three questions.** (i) *"mathematics is symmetry right?"* — No: mathematics is not exhausted by symmetry; symmetry is one exact structure among many, and the Tether's own Fig 14 insists that projections are not the web. (ii) *"is the answer in symmetry?"* — No crossing answer is: symmetry gives exact identities and upper routes, not the non-relativizing decision-to-counting bond, and not a counting lower bound. (iii) *"can we map the problem back to symmetry and find an answer in that domain that translates back?"* — **Yes to the mapping, no to a crossing answer**: the round trip is exact and measurable (`R_T` in §S6), and what translates back is a precise named absence plus a precise measurement of *where* symmetry helps (structured `H_φ ≠ 1` families only) and *why* it cannot close A or B. The template itself survives the domain change intact — that is the genuine receipt of this room.

**Shape as an ordinary bound term (`SHAPE64`, Fig 5 :65-66):** slots = `(A: OrbitQuotientCompression64, A-lower: symmetry-implied lower bound, B: OrbitDecisionToCount64, |Aut(φ)|, |Q_φ|, ρ(φ), desc_G [bits], decision_actions [actions], #SAT [count])`; bond = `⇒` (`OrbitDecisionToCount64 ⇒ #3SAT ∈ FP ⇒ #P = FP ⇒ PP = P`), with `⇏` booked for `¬PolyOrbitCompression ⇒ #3SAT ∉ FP`; falsifiers = `H_φ = 1` / `ρ = 1` / `decision_actions = 2^n`, `128 > 88` at `n=7`, S1/S2, WATSON-9 `χ > 0`, BIP16 Thm 1.4, R5; prices in three separate currencies.

---

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| **Tether template itself** (`Fig 4 :20` instantiation) | **TRANSFERRED** (imported, verified) | Eight steps + guard + diagnostics + 5 failures + figure rules hold unchanged under actors/currency/anchor substitution; this is the *template* receipt, not a crossing atom |
| **Exact weighted orbit law** `Burnside / orbit-stabilizer` (opened full text) | **NOVEL** as a 3-CNF-specific exact ground receipt (`M64-A`) | Prior M56-1 proved the law on Boolean truth tables; no prior archive receipt measured `Aut(φ)`, `abs(Q_φ)`, `ρ(φ)` and the 3-currency split on proper 3-CNFs with structured + random strata |
| **`OrbitQuotientCompression64` as a lower-bound route for (A)** | **REFUTED** (inert, not minted) | Direction error: absence of an equivariant compression does not imply `#SAT ∉ FP`; booked `INERTNESS-SymmetryLowerbound64` |
| **`OrbitDecisionToCount64` via relativizing orbit arithmetic** | **REFUTED** (S1/S2) | Trivial stabilizer forces `2^n` decisions; S1 folklore oracle + S2 Beigel 1994 refute the relativizing route; booked `ABSENCE-ORBIT-TO-COUNT-64` |
| **Reynolds symmetrization of asymmetric instances** | **BROKEN · mechanism** | WATSON-9: function-preserving symmetrization exists IFF read map is `S_m`-invariant (`χ = 0`); the only continuity-preserving permutation frame is `m!`-sized; averaging over F2 with even stabilizer order VOID (`orbit_ground_check.py`) |
| **GCT occurrence obstructions** (`GL_{n^2}` orbit closures) | **REFUTED** (excluded by theorem) | BIP16 Theorem 1.4 (`n ≥ m^25`): occurrence route impossible; multiplicity route open/unproved; no Boolean `#P`/`PP` crossing |
| **Noether conserved quantities / invariant rings** | **BROKEN · rebinding** | Continuous differentiable symmetries of an action → conserved currents; discrete `S_n`-invariant `#SAT` on 3-CNFs has no Noether action; Hilbert finite generation gives no poly-time evaluation (shape-rule strain) |
| **Schreier–Sims orbit computation + `Σ₂` generator search under `P=NP`** | **TRANSFERRED** (M56-1 receipt) | Poly-time given generators, but generators of `Aut(φ)` are `Σ₂`-searchable only under `P=NP` and the whole pipeline relativizes (S1/S2) |
| **Room 48 `π_h(x) = x ⊕ h` coset pairing / rooms 50-52 `Λ*`** | **TRANSFERRED** (distinct object) | `F_2^n` affine involution, not `Aut(φ)` orbit quotient of 3-CNF assignment cube; reported, never averaged |

Only `M64-A ExactAutOrbit3CNF64` is minted. `ROUTE = REFUTED` marks claimed bridges/obstructions that are false or unsupported, so what is owed is a refusal, not an explanation.

---

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** minting. A zero in any factor forces `INERTNESS-<name>64` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `desc_G` [bits] and `decision_actions` [actions] separately; `cost(R)` is the missing non-relativizing orbit-decision-to-count bond; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of WATSON-9 / M56-1 / GCT / physics analogues) | product | verdict before minting |
|---|---|---|---|---|---|
| **`M64-A ExactAutOrbit3CNF64`** (exact `Aut(φ)` distribution, orbit count, Burnside check, compression `ρ`, 3-currency split on proper 3-CNFs) | 1 — opened Burnside/Pólya/Labelled-enumeration/Schreier–Sims full texts; M56-1 `AutomorphismOrbitCount56` law | 1 — exhaustive `n! ≤ 5040`, 27 exact 3-CNFs, 135 exact identity checks, 2.673175 s | 1 — M56-1 audited Boolean truth tables (`prng56`, `half`, `plus`, `minus`), not proper 3-CNFs with `Aut`/`abs(Ω)`/`ρ`/`desc_G`/`decision_actions`/`#SAT` separated; WATSON-9 concerns `S_m` read-layer symmetrization, not `Aut(φ)` orbit quotient | **1** | MINT (settled: SURVIVES-FINITE as exact identity + structured compression; OUT-OF-REACH as crossing) |
| **`INERTNESS-SymmetryLowerbound64`** (`¬PolyOrbitCompression ⇒ #3SAT ∉ FP`) | **0** — no theorem equates equivariant orbit-factorable algorithms with all FP algorithms; `ρ = 1` absence is compatible with non-orbit FP algorithms | 1 — exact `ρ = 1` ground + direction analysis | 1 — names the exact reverse-leg loss of Φ_SYM | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT) |
| **`ABSENCE-ORBIT-TO-COUNT-64`** (`OrbitDecisionToCount64` required for B) | 1 — exact orbit law (opened Burnside), S1/S2 shadow anchors, M56-1, Lemma 17.7 | 1 — `2^n` orbit actions at `H_φ = 1`; `128 > 88` at `n = 7`; S1/S2 | 1 — prior rooms typed `EqToThresholdBridge` and `hPP`; none typed the `S_n`/`Aut(φ)` orbit-decision-to-count bond with the trivial-stabilizer wall | **1** | MINT as a **named absence specification** (settled REFUTED-relativizing / OUT-OF-REACH, no atom imported) |
| **`INERTNESS-NoetherCount64`** (Noether/invariant-ring conserved quantity for `#SAT`) | **0** — opened Noether theorem requires a differentiable action/Lagrangian; Hilbert finite generation of `k[V]^G` yields no poly-time evaluation | 1 — shape-rule census | 1 — records the exact category mismatch | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT, shape strain) |

**Product verdict before minting:** 1 finite-ground candidate (`M64-A`) and 1 named absence specification (`ABSENCE-ORBIT-TO-COUNT-64`) have product `1`; 2 items have product `0` and are booked `INERTNESS-SymmetryLowerbound64` and `INERTNESS-NoetherCount64` with no candidate minted. Minting is free; the ground decides (Fig 2 :45).

---

## §1. Exact translation map Φ_SYM and partial inverse Ψ_SYM

### §1.1 Definitions (all exact integers, no approximations)

For each `n ≥ 3`:

- `X_n` = set of proper 3-CNF formulas over `[n] = {0,…,n−1}` (clauses = 3 distinct variables with arbitrary signs; formula = canonical finite set of clauses). `S_n` acts on `X_n` by variable renaming: `(π·φ)(x) = φ(π^{−1}·x)`.
- `Y_n = {0,1}^n` = assignment space (`2^n` points); `S_n` acts by coordinate permutation `(π·x)_{π(i)} = x_i`.
- `H_φ := Aut(φ) := Stab_{S_n}(φ) = {π ∈ S_n : φ(π·x) = φ(x) ∀x ∈ Y_n}`.
- `Q_φ := Y_n / H_φ` = orbit set; `q_φ : Y_n → Q_φ`, `q_φ(x) = H_φ·x`; exact orbit weight `w_φ(O) := |O| = |H_φ| / |Stab_{H_φ}(x)|` for any `x ∈ O`.
- `c(π)` = number of cycles of `π` on `[n]`; fixed-point count of `π` on `Y_n` is `2^{c(π)}`.
- **Exact orbit law (Burnside / orbit-stabilizer):**
  `|Q_φ| = (1/|H_φ|) · Σ_{h ∈ H_φ} 2^{c(h)}` and `#SAT(φ) = Σ_{O ∈ Q_φ} w_φ(O) · 1[O ⊆ Sat(φ)]`.
  Here `#SAT(φ)` is an `S_n`-invariant integer class function on `X_n` (`#SAT(π·φ) = #SAT(φ)`), and `SAT(φ) = 1 ⇔ #SAT(φ) > 0`.
- Compression ratio `ρ(φ) := 2^n / |Q_φ|` (exact `Fraction`); `ρ = 1 ⇔ |Q_φ| = 2^n ⇔ H_φ = {id}`.

### §1.2 Forward map Φ_SYM: Boolean slot → symmetry slot

| Boolean slot (source) | symmetry/invariant slot (target) | exact relation |
|---|---|---|
| 3-CNF instance `φ ∈ X_n` | orbit-stabilizer data `(H_φ, Q_φ, w_φ, q_φ)` | `H_φ = Stab_{S_n}(φ)`; `Q_φ = Y_n/H_φ`; `w_φ(O) = abs(O)` |
| exact anchor `#SAT(φ)` | exact weighted orbit-sum `Σ_{O ∈ Q_φ} w_φ(O)·1[O ⊆ Sat(φ)]` | identity, 0 additive error, 0/135 ground failures |
| `SAT(φ)` decision (1 query per assignment) | orbit-representative decision `D(O) := SAT(phi restricted to x_O)` (`abs(Q_φ)` queries) | `SAT(φ) = 1 ⇔ ∃O, D(O)=1`; `#SAT` needs `w_φ(O)` summed |
| `desc_φ` [bits] | `desc_G` [bits] (explicit `H_φ` list + orbit-label table) | separate currency, never added to actions or count |
| `#3SAT ∉ FP` / `#P ⊄ FP` (A) | no poly-time uniform `(H_φ,Q_φ,w_φ,q_φ)` + orbit decision ⇒ `#SAT` (upper route), and **no** symmetry-only lower bound on all FP algorithms | reverse leg lossy (§1.4) |
| `P = NP ⇒ PP = P` / `#P = FP` (B) | `OrbitDecisionToCount64`: poly-time orbit-level decision ⇒ exact weighted integer count for all `φ`, including `H_φ = 1` | `Ψ_SYM` exact (§1.3) |

### §1.3 Exact reverse map Ψ_SYM and the two required symmetry-domain objects

**Object `OrbitQuotientCompression64` (A-side upper route).** A uniform deterministic algorithm `A_64`, polynomial in `|φ|`, that on input `φ` constructs `H_φ` (or a poly-size generating set), `Q_φ`, `w_φ`, `q_φ`, decides `O ⊆ Sat(φ)` for each `O ∈ Q_φ`, and outputs `Σ_{O ⊆ Sat} w_φ(O) = #SAT(φ)` exactly, with `|Q_φ| ≤ poly(n)`.

**Object `OrbitDecisionToCount64` (B-side conditional upper route).** A uniform deterministic oracle algorithm `C_64`, polynomial in `|φ|`, with oracle access to a polynomial-time `SAT` decision procedure `D` (equivalently to `D` on the `S_n`-invariant quotient `X_n/S_n`), that for **every** `φ ∈ X_n` computes `#SAT(φ)` exactly by the orbit law, including the trivial-stabilizer case `H_φ = {id}` where `|Q_φ| = 2^n`.

**Ψ_SYM (exact crossings back):**

```
Ψ_SYM(OrbitQuotientCompression64)  ⇒  #3SAT ∈ FP  ⇒  #P = FP  ⇒  PP = P       [upper bound only]
Ψ_SYM(OrbitDecisionToCount64)      ⇒  (P = NP ⇒ #3SAT ∈ FP) ⇒ (P = NP ⇒ #P = FP ∧ PP = P)   [conditional]
```
Justification: `#3SAT` is `#P`-complete (Valiant 1979, opened in BIP16 §1 and `#P` article); `PP = P ⇔ #P = FP` is kernel Lemma 17.7 (S3); `PP` reads the most significant bit of the `#P` answer (opened `#P` article). Exact integer output, additive precision `0`; no Monty-Hall approximation ([B]).

### §1.4 Exact loss on the reverse leg (why symmetry cannot answer A)

```
¬(OrbitQuotientCompression64 exists)   ⇏   #3SAT ∉ FP      [loss L1: non-equivariant FP algorithms]
#3SAT ∉ FP                             ⇏   ¬(OrbitQuotientCompression64 exists)   [loss L2: trivial by L1]
¬(OrbitDecisionToCount64 exists via orbit quotient)  ⇏   (P=NP ⇒ PP≠P)   [loss L3: non-orbit routes]
```
L1 is exact: `FP` imposes no `H_φ`-equivariance or orbit-factorability; a counting algorithm may evaluate `#SAT` without ever computing `Aut(φ)` or `Q_φ`. L2 is the contrapositive shape of L1. L3 is exact: failure of the *orbit* route does not rule out a non-orbit non-relativizing decision-to-counting bridge (e.g. an unknown P=NP consequence outside the orbit frame). Therefore **Φ_SYM is an effect-preserving translation with a strictly lossy inverse for negative statements**: a symmetry-domain *upper* construction translates back; a symmetry-domain *absence* does not. The symmetry-domain object that would be needed to prove (A) is a lower bound on computing an `S_n`-invariant integer class function on arbitrary `S_n`-labelled inputs in polynomial time — which is `#P ⊄ FP` renamed, not an imported invariant-theory theorem (Fig 14 :58, Fig 6 :30).

### §1.5 Round-trip gap `R_T` (metered, Fig 4 :30)

`R_T(A) = (loss L1, L2)` — nonzero, named, not closed; `R_T(B) = (loss L3, S1/S2 relativization, trivial-stabilizer `2^n` action wall)` — nonzero, named, not closed. The round trip does **not** preserve negative verdicts; reporting that as a symmetry "answer" would be a shape-rule violation (effects travel, causes do not — Fig 6 :30).

---

## S4 - ACCEPT and S5 - SETTLE: opened-source ledger and exact finite ground

### S5.0 Opened-source ledger (9 newly opened full-text sources; abstracts disqualified)

| # | full-text source opened this room | verbatim quote (exact statement) | exact role / obstruction |
|---|---|---|---|
| 1 | **Burnside's lemma**, Wikipedia full article (`https://en.wikipedia.org/wiki/Burnside%27s_lemma`, oldid 1376691569, §Statement, §Proof) | "Let G be a finite group that acts on a set X. For each g in G, let Xg denote the set of elements in X that are fixed by g … Burnside's lemma asserts the following formula for the number of orbits, denoted \|X/G\|: \|X/G\| = 1/\|G\| Σ_{g∈G} \|X^g\|." ; "The orbit-stabilizer theorem says that for each x∈X there is a natural bijection between the orbit G·x … and the set of left cosets G/G_x." ; "Burnside's lemma counts distinct objects, but it does not construct them." | Supplies the exact `abs(Q_φ)` law and the **exactness ≠ construction** distinction; Burnside gives orbit *count*, not the satisfying-orbit *selection* needed for `#SAT`. |
| 2 | **Pólya enumeration theorem**, Wikipedia full article (oldid 1312823528, §Simplified, §Full weighted, §Graphs on 3/4 vertices) | "\|Y^X/G\| = 1/\|G\| Σ_{g∈G} m^{c(g)}" ; "The cycle index: Z_G(t_1,…,t_n) = 1/\|G\| Σ_{g∈G} t_1^{c_1(g)} … t_n^{c_n(g)}" ; "F(t) = Z_G(f(t), f(t²), …, f(tⁿ))" ; "an isomorphism class of graphs with m vertices is the same as an orbit of the action of G on the set Y^X" | Exact labelled-vs-unlabeled counting; compression requires nontrivial `c(g)` structure, i.e. `H_φ ≠ 1`; when `Aut(φ)` is trivial, `Z_G = t_1^n` and no compression occurs. |
| 3 | **Reynolds operator**, Wikipedia full article (oldid 1392198484, §Invariant theory) | "Together these conditions imply that R is idempotent: R² = R. The Reynolds operator will also usually commute with some group action, and project onto the invariant elements of this group action." ; "For a finite group G this looks like averaging over the representations ρ(g) of each of the group elements: R_G = 1/\|G\| Σ_{g∈G} ρ(g)" ; "the Reynolds operator R is the G-invariant projection from SV to the subring SV^G of elements fixed by G" | Projects onto the invariant subring; **preserves the function only if already invariant** (WATSON-9 `χ = 0`); cannot symmetrize an asymmetric read layer for free. |
| 4 | **Noether's theorem**, Wikipedia full article (oldid 1388264151, lead, §Applications) | "Noether's theorem states that every continuous symmetry of the action of a physical system with conservative forces has a corresponding conservation law." ; "This theorem applies to continuous and smooth symmetries of physical space." ; "Noether's theorem is an on shell theorem: it relies on the use of the equations of motion—the classical path." | Exact scope: continuous differentiable symmetries + Lagrangian action → conserved current. No discrete `S_n`-invariant `#SAT` conserved charge; importing it is shape-rule strain (Fig 4 :20). |
| 5 | **Invariant theory**, Wikipedia full article (oldid 1392764528, §Introduction, §Hilbert's theorems, §GIT) | "Classically, the theory dealt with the question of explicit description of polynomial functions that do not change (are invariant) under the transformations from a given linear group." ; "First problem of invariant theory: Is k[V]^G a finitely generated algebra over k?" ; "Hilbert (1890) proved … the ring of invariants … is finitely generated." ; "The modern formulation of geometric invariant theory is due to David Mumford, and emphasizes the construction of a quotient by the group action that should capture invariant information through its coordinate ring." | Finite generation of invariant rings is not a polynomial-time evaluation theorem for `#SAT`; GIT quotient is algebraic-geometric, not a Boolean counting reduction. |
| 6 | **Schreier–Sims algorithm**, Wikipedia full article (oldid 1229971523, lead, §Background and timing) | "This algorithm can find the order of a finite permutation group, determine whether a given permutation is a member of the group, and other tasks in polynomial time." ; "Let G ≤ S_n be given by t generators. For the deterministic version of the algorithm, possible running times are: O(n² log³\|G\| + t n log\|G\|) …" ; "By the orbit-stabilizer theorem, the permutations in the returned set are coset representatives of the cosets of our subgroup." | Once generators of `H_φ` are known, orbit weights are poly-time computable; M56-1 gives `Σ₂`-generator search under `P=NP`, and the entire pipeline relativizes (S1/S2). |
| 7 | **#P**, Wikipedia full article (oldid 1369983685, §Relation to decision problems, §Formal definitions, §History) | "#P is the set of functions f:{0,1}*→ℕ such that there exists a polynomial p:ℕ→ℕ and a polynomial-time deterministic Turing machine V … such that for every x∈{0,1}*, f(x) = \|{y∈{0,1}^{p(\|x\|)} : V(x,y)=1}\|." ; "The closest decision problem class to #P is PP, which asks whether a majority … of the computation paths accept. This finds the most significant bit in the #P problem answer." ; "Larry Stockmeyer has proved that for every #P problem P there exists a randomized algorithm using an oracle for SAT … returns with high probability a number x such that (1−ε)P(a) ≤ x ≤ (1+ε)P(a)." | Anchors Ψ_SYM's `#P`-completeness/threshold link and [B]: Stockmeyer's SAT-orbit-free approximation is search/approximate only, never an exact `#SAT` receipt. |
| 8 | **Labelled enumeration theorem**, Wikipedia full article (oldid 1195473520, lead, §The re-labelling process) | "The action of G on the slots is greatly simplified compared to the unlabelled case, because the labels distinguish the objects in the slots, and the orbits under G all have the same size \|G\|." ; "every sequence belongs to an orbit of size \|G\|, hence the generating function of the orbits is given by g(z)^n/\|G\|" | Exact contrast: labelled structures have uniform orbit size `abs(G)`; unlabelled/`Aut(φ)`-quotiented assignment cubes have variable orbit weights `abs(O)` that must be carried as exact integers ([count] currency). |
| 9 | **Bürgisser–Ikenmeyer–Panova, "No occurrence obstructions in geometric complexity theory"**, full text via `https://ar5iv.labs.arxiv.org/html/1604.06431` (FOCS 2016; JAMS 2019; arXiv:1604.06431), Abstract, §1.1, §1.2, §1.4, §1(c) | "We prove that this approach is impossible. However, we do not rule out the general approach to the permanent versus determinant problem via multiplicity obstructions as proposed in [37]." ; "1.4 Theorem. Let n,d,m be positive integers with n ≥ m²⁵ and λ ⊢ nd. If λ occurs in ℂ[Z_{n,m}], then λ also occurs in ℂ[Ω_n]. In particular, Conjecture 1.3 is false." ; "there still remains the possibility that one may succeed so by comparing multiplicities." ; "It can be seen as an 'easier' version of the famous P ≠ NP problem" | Exact reason the occurrence route is **EXCLUDED**; multiplicity route open/unproved; GCT is an algebraic `GL_{n²}(ℂ)` orbit-closure program on `det`/`perm`, not a Boolean `S_n` counting reduction, and P vs NP appears as motivation, not a proved implication. |

**Imported in-repo archive receipts (6, by exact path, not re-derived):**

| path | imported receipt |
|---|---|
| `papers/watson_tier3_symmetrization.md` (WATSON-9) | Function-preserving symmetrization exists IFF the read map is `S_m`-invariant (`χ = 0`); no extension past `χ* = 0`; Reynolds projection changes the function unless already symmetric; only continuity-preserving permutation frame is the full `m!` Reynolds operator |
| `orbit_ground_check.py` + `lean/FrontierB3bMint149.lean` | Orbit reduction over F2 unsound (even stabilizer order ⇒ no Reynolds averaging), VOID; dual NO at `(68, 1/8, r68, 2)` authoritative. **Distinct object** from this room's exact integer orbit-partition identity (F2 ANF coefficient averaging ≠ exact integer `#SAT` orbit-sum); reported, never conflated |
| `papers/watson_constraints_crossing_56.md` (M56-1 `AutomorphismOrbitCount56`) | Exact orbit law, 0/40 identity failures, orbits 5..16, `abs(Aut) = 40320`, `prng56(8)` `256 > 242` → OUT-OF-REACH by S1/S2 |
| `record/THEOREM_CLASS_CENSUS.md` L261-276, L105-107 | BIP16 occurrence route excluded, multiplicity open/unproved, algebraic natural proofs excluded, `crosses_to_boolean = false` |
| `papers/circuit_angle_relativization.md` §6.1-6.2, §8 | BGS attribution correction (folklore oracle ≠ BGS collapse oracle), relativization of circuit phrasing, CROSSES = 0 across 9 candidates |
| `papers/watson_exact_count_certificates_60.md` | Lemma 17.7 `PP = P ⇔ #P = FP` (kernel), `EQ` is `C_=P`-complete, `EqToThresholdBridge` uninhabited, S1/S2/S3 shadow ledger |

### S5.1 Exact finite-ground receipts (`M64-A ExactAutOrbit3CNF64`)

All 27 instances, exact integer values. `m` = clause count; `H = |Aut(φ)|`; `Ω = |Y_n/H_φ|`; `#SAT` = exhaustive anchor; `ρ = 2^n/Ω`; `desc_G` [bits]; `act = Ω` [actions]; `q3(n) = 8n+32` [actions]. All 5 identity checks (`burnside_ok`, `partition_ok`, `weighted_ok`, `aut_tt_ok`, `anchor_ok`) = **PASS** on every row (**0/135** failures).

| n | instance | m | H | Ω | #SAT | ρ | desc_G [bits] | act [actions] | q3 pass | ρ ≥ 2 |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | rand3_64301 | 2 | 2 | 6 | 6 | 4/3 | 30 | 6 | yes | no |
| 3 | rand3_64302 | 2 | 1 | 8 | 6 | 1/1 | 30 | 8 | yes | no |
| 3 | rand3_64303 | 2 | 2 | 6 | 6 | 4/3 | 30 | 6 | yes | no |
| 3 | cyclic3 | 1 | 6 | 4 | 7 | 2/1 | 48 | 4 | yes | **yes** |
| 4 | rand3_64401 | 8 | 1 | 16 | 6 | 1/1 | 72 | 16 | yes | no |
| 4 | rand3_64402 | 8 | 1 | 16 | 6 | 1/1 | 72 | 16 | yes | no |
| 4 | rand3_64403 | 8 | 1 | 16 | 7 | 1/1 | 72 | 16 | yes | no |
| 4 | rand3_64404 | 8 | 1 | 16 | 6 | 1/1 | 72 | 16 | yes | no |
| 4 | cyclic3 | 4 | 24 | 5 | 11 | 16/5 | 212 | 5 | yes | **yes** |
| 5 | rand3_64501 | 20 | 1 | 32 | 2 | 1/1 | 175 | 32 | yes | no |
| 5 | rand3_64502 | 20 | 1 | 32 | 2 | 1/1 | 175 | 32 | yes | no |
| 5 | rand3_64503 | 20 | 1 | 32 | 0 | 1/1 | 175 | 32 | yes | no |
| 5 | rand3_64504 | 20 | 1 | 32 | 0 | 1/1 | 175 | 32 | yes | no |
| 5 | cyclic3 | 5 | 10 | 8 | 21 | 4/1 | 190 | 8 | yes | **yes** |
| 5 | allsym3 | 10 | 120 | 6 | 16 | 16/3 | 1830 | 6 | yes | **yes** |
| 6 | rand3_64601 | 24 | 1 | 64 | 2 | 1/1 | 402 | 64 | yes | no |
| 6 | rand3_64602 | 24 | 1 | 64 | 0 | 1/1 | 402 | 64 | yes | no |
| 6 | rand3_64603 | 24 | 1 | 64 | 3 | 1/1 | 402 | 64 | yes | no |
| 6 | rand3_64604 | 24 | 1 | 64 | 3 | 1/1 | 402 | 64 | yes | no |
| 6 | cyclic3 | 6 | 12 | 13 | 39 | 64/13 | 294 | 13 | yes | **yes** |
| 6 | allsym3 | 20 | 720 | 7 | 22 | 64/7 | 13002 | 7 | yes | **yes** |
| 7 | rand3_64701 | 28 | 1 | 128 | 0 | 1/1 | 917 | 128 | **NO** | no |
| 7 | rand3_64702 | 28 | 1 | 128 | 1 | 1/1 | 917 | 128 | **NO** | no |
| 7 | rand3_64703 | 28 | 1 | 128 | 4 | 1/1 | 917 | 128 | **NO** | no |
| 7 | rand3_64704 | 28 | 1 | 128 | 2 | 1/1 | 917 | 128 | **NO** | no |
| 7 | cyclic3 | 7 | 14 | 18 | 71 | 64/9 | 420 | 18 | yes | **yes** |
| 7 | allsym3 | 35 | 5040 | 8 | 29 | 16/1 | 105896 | 8 | yes | **yes** |

**Aggregate exact ground facts.**

- 30 generated → 27 distinct (3 aliases recorded in B2). 19 random, 5 `cyclic3`, 3 `allsym3`.
- **17/19 random 3-CNFs have `H = 1`** (`ρ = 1/1`, `Ω = 2^n`, `act = 2^n`); the remaining 2 (`n=3`, `m=2`) have `H = 2`, `ρ = 4/3`. **0/19 random instances reach `ρ ≥ 2`.**
- **8/8 structured instances (`cyclic3`, `allsym3`) reach `ρ ≥ 2`**: `cyclic3` `ρ ∈ {2, 16/5, 4, 64/13, 64/9}`; `allsym3` `ρ ∈ {16/3, 64/7, 16}` with `Ω = n+1` (Hamming weight strata) at `n = 5,6,7`.
- **Currency separation receipt (Fig 12 :125-126):** `allsym3(7)` achieves `act = 8` [actions] and `ρ = 16` [ratio] at the price of `desc_G = 105896` [bits] (explicit list of all `5040` permutations); `cyclic3(7)` achieves `act = 18`, `ρ = 64/9`, `desc_G = 420` bits. Action compression is **not** description-bit compression; adding the two currencies would erase this exact disagreement.
- **Booked bar failures (`q3`):** 4/27 at `n=7` random (`128 > 88`), all with `H=1`, `ρ=1`. Passing 23/27 at `n ≤ 7` is **not** a polynomial law (R5).
- **Exact identity receipt (no contradiction with `orbit_ground_check.py`):** the *integer* orbit-partition sum `Σ_{O} |O|·1[O ⊆ Sat(φ)] = #SAT(φ)` is exact on all 27 instances because it enumerates orbits and multiplies by exact integer weights; it is **not** Reynolds averaging of F2 ANF coefficients, which is VOID when stabilizer order is even (`orbit_ground_check.py`). Two different constructions, kept in separate slots (Fig 14 :58).

### S5.2 Candidate settlement ledger

| candidate | SUPPORT | REACHABILITY | NOVELTY | exact ground / shadow | settlement |
|---|---|---|---|---|---|
| `M64-A ExactAutOrbit3CNF64` | 1 | 1 | 1 | 27 instances, 0/135 identity failures, 17/19 trivial `Aut`, 0/19 random compression, 8/8 structured compression, 4 booked `q3` failures | **SURVIVES-FINITE** as exact orbit identity + structured compression / **OUT-OF-REACH** as crossing (S1/S2) |
| `ABSENCE-ORBIT-TO-COUNT-64` | 1 | 1 | 1 | `H=1 ⇒ act = 2^n`; `128 > 88` at `n=7`; S1/S2 | **REFUTED-relativizing / OUT-OF-REACH** (named absence, exact obstruction) |
| `INERTNESS-SymmetryLowerbound64` | 0 | 1 | 1 | direction analysis L1/L2 | **INERTNESS** (no candidate minted) |
| `INERTNESS-NoetherCount64` | 0 | 1 | 1 | shape-rule census | **INERTNESS** (no candidate minted) |
| **(A) crossing** | — | — | — | L1/L2 + `ρ=1` wall | **CROSSES = 0**, `ABSENCE-SYMMETRY-LOWERBOUND-64` |
| **(B) crossing** | — | — | — | S1/S2 + `2^n` action wall | **CROSSES = 0**, `ABSENCE-ORBIT-TO-COUNT-64` |

---

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

`R_T(A) = (L1, L2)`: from symmetry-domain absence of orbit compression back to `#3SAT ∉ FP`, the gap is **unbounded and structural** (non-equivariant FP algorithms are not excluded). `R_T(B) = (L3, S1, S2, 2^n action wall)`: from orbit-level decision back to exact `#SAT`, the gap is the missing non-relativizing hub `hPP`. **Promotions = 0**; no symmetry-domain receipt is promoted to a kernel term or a Boolean class separation.

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (in-closure):** all five specified symmetry domains censused with full-text sources; prior archive receipts checked for genuine novelty. No surviving crossing candidate. `CROSSES = 0` is a booked absence in `closure(Gamma64)` (Fig 8 :39: search that finds nothing is never a proof of absence).
- **INWARD (refine our representation):** the exact orbit law was sharpened into a typed 3-currency measurement (`H`, `Ω`, `ρ`, `desc_G`, `act`, `#SAT`); the reverse leg's loss L1/L2/L3 was made explicit rather than smoothed. This is the finite-ground traction (`M64-A`).
- **OUTWARD / import:** the required atom would be either (A) a non-orbit invariant-theory lower bound on computing an `S_n`-invariant integer class function in polynomial time, or (B) a non-relativizing `Aut(φ)`-decision-to-exact-`#SAT` bond. No such atom is held by any opened source: BIP16 excludes the occurrence route and leaves multiplicity unproved with no Boolean crossing; Noether/invariant theory is a different category; WATSON-9 and M56-1 give barriers, not imports. **0 atoms imported** (Fig 6 :21-22).

## S8 - REPEAT (step 8)

One loop on `closure(Gamma64)`. A second loop on the same closure with the same budget is refused as a rename (five named failures #5). The residual handed forward is `ABSENCE-ORBIT-TO-COUNT-64` / `ABSENCE-SYMMETRY-LOWERBOUND-64`, not a new finite-ground dial turn; [A] never widened.

---

## Figures compliance (all 13 + Operators + Symbols = 15 rows upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | Slots (A), (B), `M64-A`, the 2 `INERTNESS` bookings and 2 named absences kept separately; no aggregate "symmetry progress" score; 27-instance exact ground is the only metric of `M64-A` |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Exact `#SAT` enumeration anchors Φ_SYM and Ψ_SYM; Burnside/Pólya/Labelled-enumeration/Wikipedia sources share one mathematical evidence pool and count as one witness, not four; BIP16 Thm 1.4 and S1/S2 anchor negative verdicts; manufacture is free, ground decides |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → Φ_SYM/Ψ_SYM → opened-source ledger → exact ground → settlement; any (B) claim read below the missing `OrbitDecisionToCount64` bond is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census holds relations fixed while substituting `S_n`/`Aut(φ)` actors and orbit currencies; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `OrbitQuotientCompression64`, `OrbitDecisionToCount64`, `SHAPE64`, `ρ ≥ 2` and `q3(n) = 8n+32` written as ordinary refusable terms before the run; the ground paid for `M64-A` and refused the crossings |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | SUPPORT × REACHABILITY × NOVELTY applied before minting; 0 crossing composition; 0 atoms imported; **effects travel, causes do not**: exact `#SAT`, orbit identity and relativization obstruction travel; group automorphisms and Reynolds projections do not become counting algorithms |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 64 differs from room 61 (OpenGoat algorithm-family scan) and room 60 (EQ/C_=P certificates): its residual is the domain-agnostic template test in symmetry/invariant theory |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma64)` declared [D]; `CROSSES = 0` and `ABSENCE-*` are formal conditions inside it, not mathematical impossibility proofs; S1/S2 relativization barriers cited |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound residue unbundled per [C] into (A) upper-route compression / lower-bound direction error and (B) decision-to-counting bridge error; `n ≤ 7`, `q3`, `ρ ≥ 2` and source cap are filters; 135 exact identity checks, 4 `q3` failures and verbatim full-text theorems are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET`, `desc_G` explicit-list convention, `q3`, `ρ ≥ 2`, `m(n)` and `closure(Gamma64)` are conventions; `TEMPLATE-TRANSFER-64`, `ABSENCE-*`, `INERTNESS-*` and `CROSSES = 0` are verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma64)` with 9 full-text sources, 6 imported archive receipts and 27 exact 3-CNFs; no claim that other symmetry representations cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond typed (`OrbitDecisionToCount64 ⇒ #3SAT ∈ FP`); `desc_G` [bits], `decision_actions` [actions] and `#SAT`/`abs(O)`/`abs(H)` [count] held apart and never summed — `allsym3(7)` `105896` bits vs `8` actions vs `29` count is the exact receipt |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `OrbitQuotientCompression64` (as a lower bound) or `OrbitDecisionToCount64` = 0; reported as named absences / INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Boolean-counting reading, `Aut(φ)`-orbit reading, Reynolds/`χ` reading, GCT orbit-closure reading, Noether/invariant-ring reading, affine-coset reading and F2-ANF-orbit reading kept distinct; `Aut(φ)`-orbit identity is not `#SAT ∈ FP`, GCT `det`/`perm` orbit closure is not 3-CNF `#SAT`, and F2 ANF VOID is not the integer orbit sum |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (`OrbitDecisionToCount64` produces exact `#SAT ∈ FP`), `⇏` (loss L1/L2/L3), `¬` (S1/S2 REFUTATION, 0/19 random compression, 4 `q3` failures); price of the missing bond is `2^n` orbit actions at `H_φ = 1` |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma64)` is the declared formal condition; `R` per slot (A)/(B)/`M64-A`, never averaged |

Triangulation: Fig 6 :21-22/:30, Fig 8 :32/:39/:57 and Fig 9 :60 are three low-overlap lines converging on "the Tether transfers to symmetry, but no symmetry atom crosses A or B; the required imports are non-relativizing and/or directionally impossible". World corroboration: 9 opened full-text sources + 6 imported archive receipts; none overrules a figure. Strain test: no figure line strained; the BGS attribution disagreement (§0 S1) and the F2-ANF-orbit vs integer-orbit-sum distinction (§S5.1) are reported separately, never averaged.

---

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the user's two quoted questions with starting residual at HEAD `5ba21eb6`; ended with `TEMPLATE-TRANSFER-64`, the exact Φ_SYM/Ψ_SYM map, two required symmetry-domain objects, one minted finite-ground receipt (`M64-A`), two zero-factor `INERTNESS` bookings, two named absences and `CROSSES = 0` (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** exact 3-CNF orbit law verified 0/135 failures on 27 distinct instances (`n ∈ {3..7}`), 2.673175 s; 17/19 random instances have `|Aut| = 1` and `ρ = 1`; 0/19 random instances reach `ρ ≥ 2`; 8/8 structured instances reach `ρ ≥ 2` (`allsym3(7)`: `H=5040`, `Ω=8`, `ρ=16`, `desc_G=105896` bits, `act=8`, `#SAT=29`); 4 booked `q3` failures (`128 > 88`); 3 recorded aliases; 1 first-run refusal (`REFUSAL-ClauseCount64`); 9 opened full-text sources.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** (A) `#3SAT ∉ FP` / `#P ⊄ FP` and (B) `P = NP ⇒ PP = P` / `#P = FP` (equivalently `hPP`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`) remain uninhabited. Closure needs an OUTWARD non-relativizing decision-to-counting atom (for B) and a lower-bound method outside all orbit-factorable algorithms (for A), neither attempted here.
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY before minting; SUPPORT = 0 on 2 items; forward-vs-reverse leg asymmetry of Φ_SYM; labelled vs unlabelled orbit weights; `[bits]` vs `[actions]` vs `[count]` currencies; F2 ANF VOID vs integer orbit identity; BGS attribution disagreement.
5. **STATUS PER QUESTION:** (template) YES, domain-agnostic, verified in §S1-S8; (map) Φ_SYM exact forward, lossy reverse L1/L2/L3; (A) `ABSENCE-SYMMETRY-LOWERBOUND-64`, `CROSSES = 0`; (B) `ABSENCE-ORBIT-TO-COUNT-64`, `CROSSES = 0`; (`M64-A`) SURVIVES-FINITE exact identity + structured compression / OUT-OF-REACH as crossing; (`INERTNESS` ×2) no candidate minted.
6. **WHICH ARE ROOMS:** no second finite-ground room on the same symmetry closure (one question, 27 instances, five named failures #1/#5); a next room, if any, would be an OUTWARD source-gate room on non-relativizing decision-to-counting (already audited in rooms 58/60/61) or a genuinely different invariant domain, not a re-run of `n ≤ 7`.
7. **TRAVERSAL:** ZOOM (template invariance → symmetry census → exact translation map → 5-domain full-text audit → 3-currency exact ground → direction/relativization obstructions), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to either required crossing object = 0; `INERTNESS` bookings have SUPPORT = 0 while the exact orbit identity leg is trivially valid.
9. **SHAPE AS ANSWER:** `OrbitQuotientCompression64`, `OrbitDecisionToCount64`, `SHAPE64`, `ρ ≥ 2` and `q3(n)` written as ordinary terms with falsifiers (`H_φ = 1`, `128 > 88`, S1/S2, WATSON-9, BIP16) and separate prices; the minted ground candidate accrued a named residual.
10. **TRANSFER AUDIT:** carried unchanged: `TEMPLATE-TRANSFER`, M2 Lemma 17.7, M56-1 orbit law + S1/S2 OUT-OF-REACH, WATSON-9 `χ = 0` barrier, `orbit_ground_check.py` F2 VOID, BIP16 occurrence exclusion, room 48 coset involution, rooms 50-52 exact walls, BGS attribution correction. Did NOT transfer: M56-1 orbit law into a `#P` lower bound (loss: direction + relativization); Burnside/Pólya orbit count into satisfying-orbit selection (loss: decision actions); Reynolds symmetrization into exact counting of asymmetric 3-CNFs (loss: `χ > 0`); GCT occurrence obstruction into Boolean separation (loss: BIP16 Thm 1.4 + no Boolean bridge); Noether conserved charge into discrete `#SAT` (loss: category/shape strain). Attached at this stratum: `M64-A`, Φ_SYM/Ψ_SYM, L1/L2/L3, `ABSENCE-*` pair.
11. **DEPTH:** deep and narrow: one unbundled question pair, 27 exact 3-CNFs, 3 separate currencies, 2.673175 s; 9 full-text sources + 6 imported archive receipts.
12. **DISTANCE (Doppler):** N_before = 2 open user statements + a template-invariance challenge; N_after = 1 template transfer + 1 exact bidirectional map (with 3 named losses) + 1 finite-ground receipt + 2 zero-factor INERTNESS + 2 named absences + 1 first-run refusal + 0 atoms imported. Closed minus spawned = +9 named settlements/refusals, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = `Aut(φ)`/`Q_φ`/currency-stratum; error_named = yes (exact `17/19`, `0/19`, `128 > 88`, `105896` vs `8`, L1/L2/L3, BIP16 Thm 1.4). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** template challenge → (1) template leaf: `TEMPLATE-TRANSFER-64`, verified; (2) (A) upper-route leaf: `M64-A` exact identity + `ρ = 1` wall; (3) (A) lower-bound leaf: `INERTNESS-SymmetryLowerbound64` + `ABSENCE-SYMMETRY-LOWERBOUND-64`; (4) (B) bridge leaf: `ABSENCE-ORBIT-TO-COUNT-64`, S1/S2 + `2^n` actions; (5) domain-census leaves: Reynolds (BROKEN·mechanism), GCT occurrence (REFUTED), Noether (BROKEN·rebinding), Schreier–Sims (TRANSFERRED), physics analogues (TRANSFERRED, strain recorded); (6) required imports: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 1 finite-ground candidate, 1 named absence specification and 2 INERTNESS bookings freely; exact ground, shadow test and opened-source full texts decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 2.673175 s Python exact ground (plus 1 aborted first run killed at ~182 s CPU, booked `REFUSAL-ClauseCount64`), 0 Lean compiles, 0 wrapper calls, 0 tolerance widened, 0 push.
16. **WORK SPLIT:** generation/test-heavy (~60% full-text source verification, translation-map derivation and exact ground, ~40% figure/quote compliance and settlement), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma64)`; a second loop on the same closure is refused as a rename.

---

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma64)` declared in §0 before the census; `closure(Gamma61)`, `closure(Gamma60)`, M56-1, WATSON-9, BIP16 exclusion, `orbit_ground_check.py` VOID and rooms 46/48/50-58/60/61 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** 9 newly opened **full-text** sources with exact URL/oldid and verbatim statements (no abstract accepted as a receipt), 6 imported in-repo archive receipts by exact path, exact kernel declaration names where cited, and exact integer ground computations in Appendix §12; BGS attribution disagreement and the F2-ANF-orbit vs integer-orbit-sum distinction reported verbatim, never averaged; NO-MATCH/ABSENCE explicitly booked instead of inferred as mathematical impossibility; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`TEMPLATE-TRANSFER-64`, `Φ_SYM`, `Ψ_SYM`, `OrbitQuotientCompression64`, `OrbitDecisionToCount64`, `M64-A`, `SHAPE64`, `ρ`, `q3`, L1/L2/L3, 2 `INERTNESS`, 2 `ABSENCE`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; 1 first-run defect (`m=4n > 8` at `n=3`) killed and booked `REFUSAL-ClauseCount64`, corrected by **decreasing** clause count to `min(4n, 2·C(n,3))` at identical `n`, wall cap, identity tolerance and source cap, disclosed in §0 B8; `desc_G` [bits], `decision_actions` [actions] and `#SAT`/`|O|`/`|H|` [count] in their own units and never summed (Fig 12 :125-130); R5 booked against `q3` passage at `n ≤ 7` and the 4 exact `n=7` failures; 0 Lean compiles, 0 post-hoc re-dials.
5. **Repetition as traction:** one new question pair (template-instantiated symmetry translation of A and B), one new ground test (3-CNF `Aut`/orbit/compression/3-currency distribution), one new 5-domain full-text census, one new bidirectional map with 3 named losses, 1 finite-ground receipt, 2 zero-factor INERTNESS bookings, 2 named absences; WATSON-9, M56-1, BIP16, Lemma 17.7 and rooms 58/60/61 imported, not re-derived.

---

## 11. Verdict and explicit no-receipt / no-claim statement

**THE TETHER IS A DOMAIN-AGNOSTIC TEMPLATE; THE CROSSING ANSWER IS NOT IN SYMMETRY.** The full Tether instantiates unchanged in the symmetry / invariant-theory domain (`TEMPLATE-TRANSFER-64`): actors = `S_n` / `Aut(φ)`, currency = exact integer count and decision actions (plus description bits) strictly separate, anchor = exact `#SAT`. The exact translation Φ_SYM sends a 3-CNF `φ` to `(H_φ, Q_φ, w_φ, q_φ)` with the exact integer orbit law `#SAT(φ) = Σ_{O ∈ Q_φ} |O|·1[O ⊆ Sat(φ)]`, verified **0/135** identity failures on 27 exact 3-CNFs (`n ∈ {3..7}`, 2.673175 s), and Ψ_SYM carries any polynomial-time `OrbitQuotientCompression64` or `OrbitDecisionToCount64` back to `#3SAT ∈ FP` / (`P = NP ⇒ #P = FP ∧ PP = P`) exactly. The reverse leg is **lossy** (L1/L2/L3): symmetry compression is an upper route, not a lower-bound method, so (A) is booked `ABSENCE-SYMMETRY-LOWERBOUND-64`, while (B) requires `OrbitDecisionToCount64` and is booked `ABSENCE-ORBIT-TO-COUNT-64` with exact obstructions: trivial-stabilizer wall (17/19 random 3-CNFs have `H = 1`, `ρ = 1`, `act = 2^n`; 4 exact `q3` failures `128 > 88` at `n=7`), S1 folklore oracle (`P^A = NP^A`, `PP^A ≠ P^A`), S2 Beigel 1994 (`P^{NP^A} ⊄ PP^A`), WATSON-9 Reynolds `χ > 0` barrier, M56-1 `prng56(8)` `256 > 242` OUT-OF-REACH, BIP16 Theorem 1.4 occurrence exclusion, and Noether/invariant-theory shape strain. `CROSSES = 0` in `closure(Gamma64)`; 0 atoms imported; 2 zero-factor INERTNESS bookings (`INERTNESS-SymmetryLowerbound64`, `INERTNESS-NoetherCount64`) mint no candidate; 1 first-run refusal booked (`REFUSAL-ClauseCount64`).

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma64)` beyond its own paper and its uncommitted temp ground script/output. `OrbitQuotientCompression64` and `OrbitDecisionToCount64` are exact *specifications* of uninhabited symmetry-domain objects, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All complexity-class and barrier statements are published-statement / exact-declaration anchors; the orbit law and all ground numerals are exact integer finite facts.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `#3SAT ∉ FP`, `#P ⊄ FP`, `P = NP ⇒ PP = P`, `P = NP ⇒ #P = FP`, `PP ⊆ NP`, `PP = NP`, `#P ⊆ FP`, or `PP ⊆ P`, and does **not** assert that no symmetry-domain lower-bound or decision-to-counting theorem exists outside `closure(Gamma64)`. By [D], every negative verdict is a formal condition on this declared closure and fixed budget, not a mathematical impossibility statement. The honest reading of "mathematics is symmetry" is that symmetry is a powerful exact language whose conservation laws and orbit identities the Tether can inhabit and measure — not an atom that answers the counting problem.

---

## 12. Appendix: complete verbatim exact-ground script (temp, uncommitted; reproducible from this paper)

Saved at `C:\Users\Admin\AppData\Local\Temp\opencode\room64_ground.py`; output `room64_ground_out.json` (`status = OK`, `elapsed_s = 2.673175`, `total_instances = 27`, `identity_failures = {burnside_ok: 0, partition_ok: 0, weighted_ok: 0, aut_tt_ok: 0, anchor_ok: 0}`). Final corrected version (after `REFUSAL-ClauseCount64`):

```python
"""WATSON ROOM 64 — exact symmetry-domain finite ground (BUDGET FIXED BEFORE FIRST RUN).

BUDGET (never widened post-hoc):
  B1 n in {3,4,5,6,7}, cap n <= 7; exhaustive Aut(phi) <= S_n over all n! <= 5040 perms.
  B2 per n: 4 deterministic random 3-CNFs (m(n)=min(4n, 2*C(n,3)) clauses,
     seeds 64001+100*n+j, j=0..3), cyclic3(n) = {(i,i+1,i+2) positive : i in Z_n},
     allsym3(n) = all positive 3-subsets of [n]; dedup by canonical clause set.
     <= 30 instances total. (Defect of first run recorded: m=4n was infeasible at n=3
     where only C(3,3)*8=8 distinct 3-clauses exist; refusal booked, m decreased.)
  B3 exact Python int / bitmask arithmetic; 0 tolerance on 5 identity checks:
     Burnside, orbit partition sum, orbit-weighted #SAT, Aut truth-table preservation,
     anchor #SAT by exhaustive 2^n enumeration.
  B4 separate currencies: desc_G [bits] = |H|*n*ceil(log2 n) + |Omega(H)|*n,
     decision_actions [actions] = |Omega(H)| orbit-rep SAT queries,
     count [count] = exact #SAT in [0,2^n], additive precision 0.
  B5 fixed bars: rho = 2^n / |Omega(H)| >= 2 required for any orbit compression;
     q3(n) = 8n + 32 [actions] on decision_actions (bar passage at n<=7 is NOT a law).
  B6 wall-clock cap 120 s, hard abort -> BUDGET_ABORTED.
  B7 no floating point in any identity; exact Fraction for rho only.
"""
import itertools, math, random, time, json
from fractions import Fraction

BUDGET = {
    "B1": {"n_values": [3,4,5,6,7], "cap_n": 7, "aut_exhaustive": True},
    "B2": {"random_per_n": 4, "m_formula": "min(4n, 2*C(n,3))", "seed_base": 64001, "families": ["rand3","cyclic3","allsym3"]},
    "B3": {"identity_tolerance": 0, "checks": ["burnside","partition_sum","orbit_weighted_count","aut_truth_table","anchor_enum"]},
    "B4": {"desc_G_bits_formula": "|H|*n*ceil(log2 n) + |Omega(H)|*n",
           "decision_actions_formula": "|Omega(H)|", "count_precision": 0},
    "B5": {"compression_bar_rho": 2, "q3(n)": "8n+32"},
    "B6": {"wall_clock_cap_s": 120},
}

T0 = time.perf_counter()

def perm_apply(p, v):
    return p[v]

def cycles_count(p):
    n = len(p); seen = [False]*n; c = 0
    for i in range(n):
        if not seen[i]:
            c += 1; j = i
            while not seen[j]:
                seen[j] = True; j = p[j]
    return c

def act_clause(p, cl):
    # literal encoding: signed int, var = abs(lit)-1
    return tuple(sorted((p[abs(l)-1]+1) * (1 if l > 0 else -1) for l in cl))

def act_assign(p, x):
    y = 0
    for i, b in enumerate(p):
        if (x >> i) & 1:
            y |= 1 << b
    return y

def eval_3cnf(clauses, x):
    for a, b, c in clauses:
        la = ((x >> (abs(a)-1)) & 1 == (1 if a > 0 else 0))
        lb = ((x >> (abs(b)-1)) & 1 == (1 if b > 0 else 0))
        lc = ((x >> (abs(c)-1)) & 1 == (1 if c > 0 else 0))
        if not (la or lb or lc):
            return 0
    return 1

def rand_3cnf(n, m, seed):
    rng = random.Random(seed)
    out = set()
    while len(out) < m:
        vs = rng.sample(range(n), 3)
        cl = tuple(sorted((v+1) * (1 if rng.randrange(2) else -1) for v in vs))
        out.add(cl)
    return frozenset(out)

def cyclic3(n):
    if n < 3: return frozenset()
    return frozenset(tuple(sorted(((i % n)+1, ((i+1) % n)+1, ((i+2) % n)+1))) for i in range(n))

def allsym3(n):
    return frozenset(tuple(v+1 for v in c) for c in itertools.combinations(range(n), 3))

def ground_one(n, tag, phi):
    N = 1 << n
    perms = list(itertools.permutations(range(n)))
    aut = [p for p in perms if frozenset(act_clause(p, cl) for cl in phi) == phi]
    H = len(aut)
    # anchor: exhaustive 2^n truth table
    tt = [eval_3cnf(phi, x) for x in range(N)]
    anchor = sum(tt)
    # orbit partition of {0,1}^n under H
    parent = list(range(N))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb: parent[rb] = ra
    for x in range(N):
        for p in aut:
            union(x, act_assign(p, x))
    groups = {}
    for x in range(N):
        groups.setdefault(find(x), []).append(x)
    orbits = list(groups.values())
    omega = len(orbits)
    # identity 1: Burnside
    burnside_sum = sum(1 << cycles_count(p) for p in aut)
    burnside_ok = (burnside_sum == omega * H)
    # identity 2: partition sum
    partition_ok = (sum(len(o) for o in orbits) == N)
    # identity 3: orbit-weighted count
    weighted = sum(len(o) for o in orbits if tt[o[0]] == 1)
    weighted_ok = (weighted == anchor)
    # identity 4: Aut preserves truth table on all orbits
    aut_tt_ok = all(all(tt[x] == tt[act_assign(p, x)] for x in range(N)) for p in aut)
    # identity 5: anchor nonneg and bounded
    anchor_ok = (0 <= anchor <= N)
    desc_G = H * n * math.ceil(math.log2(n)) + omega * n
    decision_actions = omega
    rho = Fraction(N, omega)
    return {
        "tag": tag, "n": n, "num_clauses": len(phi),
        "H": H, "omega": omega, "anchor_count": anchor,
        "burnside_lhs": burnside_sum, "burnside_rhs": omega * H,
        "burnside_ok": burnside_ok, "partition_ok": partition_ok,
        "weighted_count": weighted, "weighted_ok": weighted_ok,
        "aut_tt_ok": aut_tt_ok, "anchor_ok": anchor_ok,
        "desc_G_bits": desc_G, "decision_actions": decision_actions,
        "rho": f"{rho.numerator}/{rho.denominator}", "rho_float": float(rho),
        "q3_bar": 8*n + 32, "q3_pass": decision_actions <= 8*n + 32,
        "rho_bar_pass": rho >= 2,
    }

def main():
    rows = []; seen = set()
    for n in BUDGET["B1"]["n_values"]:
        m_n = min(4*n, 2*math.comb(n, 3))
        fams = [("rand3_%d" % (64001+100*n+j), rand_3cnf(n, m_n, 64001+100*n+j)) for j in range(4)]
        fams += [("cyclic3", cyclic3(n)), ("allsym3", allsym3(n))]
        for tag, phi in fams:
            key = (n, phi)
            if key in seen:
                continue
            seen.add(key)
            rows.append(ground_one(n, tag, phi))
            if time.perf_counter() - T0 > 120:
                return {"status": "BUDGET_ABORTED", "rows": rows}
    by_n = {}
    for r in rows:
        d = by_n.setdefault(r["n"], {"count": 0, "trivial_aut": 0, "rho_gt_1": 0, "q3_fail": 0,
                                     "max_rho": "0", "max_omega": 0, "min_omega": 10**9})
        d["count"] += 1
        d["trivial_aut"] += (r["H"] == 1)
        d["rho_gt_1"] += r["rho_bar_pass"]
        d["q3_fail"] += (not r["q3_pass"])
        d["max_omega"] = max(d["max_omega"], r["omega"])
        d["min_omega"] = min(d["min_omega"], r["omega"])
        if Fraction(r["rho"]) > Fraction(d["max_rho"]):
            d["max_rho"] = r["rho"]
    out = {
        "status": "OK",
        "budget": BUDGET,
        "elapsed_s": round(time.perf_counter() - T0, 6),
        "total_instances": len(rows),
        "identity_failures": {
            k: sum(1 for r in rows if not r[k]) for k in
            ["burnside_ok","partition_ok","weighted_ok","aut_tt_ok","anchor_ok"]},
        "by_n": {str(k): v for k, v in by_n.items()},
        "rows": rows,
    }
    return out

if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
```
