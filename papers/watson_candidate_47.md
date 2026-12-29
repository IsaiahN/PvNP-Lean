# WATSON ROOM 47: manufactured candidates for `#P ⊄ FP` and their exact finite ground receipts

MODE: grounded. Records-only room. No `.lean` file edited, no Lean build launched, no kernel receipt produced, local commit only (no push). No `P = NP` claim, no `P != NP` claim, no unconditional `#P ⊄ FP` claim. All finite ground numbers below come from one stdlib-only Python harness (`room47_ground.py`, run 2026-12-28; exact integer arithmetic, no sampling of counts, no approximation).

```
DECIDES:     if a manufactured candidate's claimed lower-bound step reproduces on
             exact finite ground over its declared restricted model for >= 3
             consecutive sizes with an explicit failing-term search, book
             SURVIVES-FINITE for that model only; every candidate is then tested
             for whether its step survives removal of the model restriction.
             If none survives the removal, book the named absence/refusal
             "no unconditional `#P ⊄ FP` candidate in closure(Gamma_47)" and the
             exact constraints any real proof must satisfy. A = B here: the
             deliverable pays by exact failing terms and constraints, not by an
             unearned lower bound.
HOURS:       one room: 3 manufactured candidates, 3 exact finite ground models
             (DPLL + SAT/threshold oracle query games up to n=10; exact 3-CNF
             gadget realizability DP for t=3,4 and capped t=5 plus 42-row
             diagonalization; exact minimal DNF/CNF/OBDD over all 65536 Boolean
             functions on 4 bits). 0 compile attempts, 0 kernel receipts.
PRIOR CASE:  HEAD 57cfc274 `papers/downloads_reference_scan.md` (135-PDF shelf:
             M2 `PP = P <=> #P = FP` quoted verbatim, M1 `SAT in P => PP = P`
             absent, Arora-Barak Ex 17.5), `papers/circuit_angle_relativization.md`
             (circuit phrasing `PEqNP40 -> PPEqP43`, M1 booked), `lean/FrontierTierC40.lean`
             (`MissingSharpCountToPNeNP40`, `p_ne_NP_imp_valiantReceiptAbsence40`),
             `lean/FrontierTierC39.lean` (`zeroSatCount39`, `SharpPComplete encZeroSat39 zeroSatCount39`),
             `papers/banked_new_math_derivation.md` (8-step manufacture method),
             `watson/WATSON_Custom_GPT.md` Part 3, `watson/LOCAL_PRACTICE.md`.
ANALOGUE:    a locksmith manufacturing three master-key theories for a vault and
             testing each on three miniature vaults whose every internal state is
             enumerated by hand. Actors: counter / oracle / adversary / target
             function. Currency: bits (description), actions (queries/time), exact
             additive precision (integer count). Anchor: exact finite enumerator
             (2^n assignments; all 65536 four-bit functions). Monty-Hall keyword
             coverage is search only, never a verdict.
LIMIT:       at 10^6 loops or one year, no finite window (n <= 10, t <= 5,
             4 input bits) settles an asymptotic statement over arbitrary
             polynomial-time Turing machines. Every survival below is a formal
             condition on the declared finite model and on closure(Gamma_47),
             not mathematical absence and not a lower bound.
```

## 0. Before-room closure declaration [D], fixed tolerance [A], coverage [B], unbundling [C], anchor currency

- **[D] Declared closure and unclosed-universe / compound-of-infinity caveat.** `closure(Gamma_47)` = HEAD `57cfc274` in-repo TierC statements up to `FrontierTierC42` read-only + pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0` census + the 135-PDF shelf scanned in `papers/downloads_reference_scan.md` + the three finite Python ground models declared in §4 (fixed in advance: DPLL oracle n = 3..10 and minimax n = 3 exhaustive / n = 4 sample 256; exact gadget DP t = 3,4 full and t = 5 capped at 4 clauses, diagonalization t = 4 over 6 targets x 7 counters; exact DNF/CNF/OBDD over all 2^16 = 65536 functions on 4 bits). Declared as a formal condition per room. The universe of all polynomial-time machines and all asymptotic input lengths is a compound of infinity (unclosed); absence of a surviving candidate in `closure(Gamma_47)` is a formal condition on this room, never mathematical nonexistence. `hAbs : ValiantReceiptAbsence36` remains an uninhabited formal condition, not a theorem of this room.
- **[A] Sliderule / how tolerance is fixed in advance and refusal booked, never re-widened.** A candidate earns `SURVIVES-FINITE` only if (i) its claimed lower-bound step is computed exactly (no floats in counts, no heuristic timings) on at least three consecutive sizes inside its declared restricted model, (ii) an explicit failing-term search is run against that step, and (iii) the restricted model is stated with its restrictions enumerated. Refusals booked in advance, never re-widened: (R1) exponential DPLL oracle calls on a syntactically trivial family are NOT a lower bound on `#3SAT`; (R2) a decision-tree depth lower bound over an assignment/restriction oracle is NOT a bound on arbitrary polynomial-time machines that synthesize derived queries; (R3) a finite diagonalization that uses exact counting to build its diagonal target is NOT an unconditional diagonalization; (R4) a finite `large + useful` natural property in a restricted measure (DNF size, OBDD width) is NOT a natural proof against `P/poly`; (R5) approximate counting (`±1/s`, FPRAS, Stockmeyer) is NOT exact additive precision 0; (R6) a restricted-model separation (fixed depth, bounded width, bounded clauses) is NOT imported as `#P ⊄ FP`; (R7) keyword or fractional-hit coverage is NOT a proof obligation.
- **[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation.** Fractions such as `65510/65536 = 0.999603271484375` (functions with `minDNF <= 7`) and `21/42` (syntax-only diagonalization defeats) were used to locate where a candidate's step holds or breaks. The proof obligation is discharged only by exact failing terms (the 26 four-bit functions with `minDNF = 8`, the 3 rows with `wanted_k = 15` unrealizable, the 8-quote minimax depth at n=4 vs 16 assignments, the `M6_near_max` rows).
- **[C] Two independent moves, unbundle-vs-import, when a compound residue is actually two named errors.** The compound residue "manufacture a proof candidate for `#P ⊄ FP`" is two named errors with different currencies:
  1. **U1 (lower bound, open):** `#P ⊄ FP` against arbitrary uniform polynomial-time exact counters. In-repo available direction is `P != NP -> #P ⊄ FP` (`FrontierTierC40.p_ne_NP_imp_valiantReceiptAbsence40`); the converse `#P ⊄ FP -> P != NP` is booked open as `MissingSharpCountToPNeNP40`. Importing a `P != NP` proof would discharge U1; none exists in `closure(Gamma_47)`.
  2. **U2 (restricted-model lower bound, finitely testable):** an exact lower bound for a *named restricted machine* (DPLL with restriction-SAT oracle, bounded-clause diagonalizer, DNF/OBDD property). U2 is provable and testable finitely, but UNBUNDLING U2 does not supply U1 and IMPORTING U2 into U1 is refused by (R6).
  A second unbundling applies to the oracle step: **O1 = SAT/restriction-satisfiability queries** (G1 minimax depth 8 at n=3) versus **O2 = threshold/majority queries** (G1 binary search max 4 queries at n=3). O2 is exactly Room 46's open leg M1 (`SAT in P => PP = P`); O1 does not supply O2.
- **Anchor currency (five named failures, rule ii).** Formal in-repo statements have kernel-receipt anchors (`FrontierTierC39`/`40`/`42`/`43`, HEAD `57cfc274`, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`). Barrier statements have published-statement anchors (BGS 1975, Razborov-Rudich 1994, Arora-Barak Thm 23.1 / Ex 17.5, Du-Ko Thm 4.14 / 9.33 / 9.35, Aaronson-Wigderson 2008), cited as citations only and never promoted to kernel receipts. Finite ground claims have an exact-enumerator computation anchor. No citation is demanded as a Lean term, and no finite computation is promoted to an asymptotic theorem.

## 1. Single question and result in one line

**Question.** Manufacture concrete proof candidates for `#P ⊄ FP` (no polynomial-time exact counting for `#3SAT` / `SharpThreeSAT`), test each against exact finite ground on restricted computational models, and record exact failing terms plus the constraints any real lower bound must satisfy.

**Result in one line.** Three distinct named candidates were manufactured and ground-tested exactly: C1 `OracleDPLLMultiplicityGap` = SURVIVES-FINITE (n=3 exhaustive minimax depth `8 = 2^3`, DPLL empty-formula oracle calls `2^{n+1}-1` for n=3..10) but OUT-OF-REACH for U1; C2 `CountDelayedDiagonal` = REFUTED-with-failing-term (at t=4, count `k=15` is unrealizable by any 3-CNF over 4 variables across 43,146 union masks; syntax-only diagonalization defeats only `21/42` rows); C3 `CountingNaturalProperty` = SURVIVES-FINITE in the restricted DNF measure (`P_7` is large at `65510/65536 = 0.999603271484375` and excludes the `#SAT`-derived parity function with `minDNF = 8`) but REFUTED for `P/poly` (that same parity function has a 3-gate XOR circuit; Shannon counting gives `log2` fraction upper bound `-64842.162` at n=16, s=32). **Named absence booked: no candidate in `closure(Gamma_47)` survives the removal of its model restriction; zero kernel receipts; zero unconditional lower bound.**

## 2. Domain census (before any figure line is chosen)

R, by arity / symmetry / scale (Fig 9 :22, :27-28):
- **Arity 3:** an exact counting function `#3SAT`, a purported polynomial-time counter, and a lower-bound argument that separates them. Symmetry: the counter and the lower-bound argument are not interchangeable (one computes a number, the other forbids all polynomial-time computers of that number; Fig 9 :30). Scale: uniform polynomial-time Turing machines over growing binary encodings, versus fixed finite models with enumerated state.
- **Counting domain:** actors = 3-CNF formulas `φ`, `SharpThreeSAT φ`, `zeroSatCount39 φ`; currency = exact integer additive precision 0 plus description bits; anchor = the exact `2^n`-assignment enumerator (`count_sat`) and the in-repo `SharpPComplete encZeroSat39 zeroSatCount39`.
- **Oracle / query domain:** actors = DPLL counter, SAT-restriction oracle `SAT(φ|α)`, threshold oracle `[count >= t]`; currency = oracle calls (actions) and bits of output; anchor = exact minimax decision-tree depth and exact binary-search query count on enumerated formula classes.
- **Diagonalization domain:** actors = enumerated counter programs `M_0..M_6`, diagonalizer, gadget CNF; currency = clause count (description bits) versus predicted exact integer; anchor = exact gadget realizability DP over all union masks.
- **Property / invariant domain:** actors = Boolean functions on N input bits, natural property `P_s`, restricted model measure (`minDNF`, `minCNF`, OBDD width); currency = largeness fraction, constructivity (actions), usefulness (separation); anchor = exact enumeration of all 65,536 functions on 4 bits.
- **Barrier domain:** actors = relativized worlds, natural proofs, algebraization; currency = non-relativizing / non-constructive / non-algebraizing proof power; anchor = published barrier theorem statements (citation anchor).

Union with named compounds (Fig 9 :54-58): U1/U2, O1/O2, and "query lower bound" vs "time lower bound" are compounds, not partitions. Dependency order (Fig 3 :20-21): exact enumerator -> restricted model declaration -> candidate step -> finite ground test -> exact failing term -> removal of restriction -> barrier constraint. A reading taken below the break (e.g. quoting BGS before computing the exact minimax depth) is a reading of nothing (Fig 3 :22-23).

## 3. Eight-step trace (canonical order, Fig 5 / Part 3)

**1. PERCEIVE.** Bet, act, observe, `R = |Gamma(b,a) - o'|` per object slot. Slots: `s_U1` (unconditional `#P ⊄ FP`, residual open), `s_U2` (restricted-model lower bound, residual measurable), `s_C1`, `s_C2`, `s_C3` (candidate steps, residual open before testing). Every action below is one bet per slot; no global average (Fig 1 :19, :22, :28).

**2. ROUTE.** Boundary diff sorts R:
- `s_U1`: **NOVEL** (no candidate in `closure(Gamma_47)` closes it), then **BROKEN·mechanism** once three candidate mechanisms are minted: each needs a ground test, not a rebinding.
- `s_U2`: **TRANSFERRED** for finite restricted models (exact enumerator settles them), with **REFUTED** components on the two compound sub-residues (U2 ≠ U1, O1 ≠ O2; [C]).
- Five named failures checked: `zeroSatCount39`, `MissingSharpCountToPNeNP40`, M1 `SAT in P => PP = P`, Arora-Barak Ex 17.5 (approximate only), Handbook Alg 20.1 (DPLL counting enumerates all branches even with a SAT decider).

**3. MINT.** Three candidates, each a molecule with operands, typed bonds, slots, falsifiers, explicit assumptions and prices (Fig 5 :65-66, Fig 12 :5, :44). Guards as a product: SUPPORT (`|R+_s| > 0` from the open residual), REACHABILITY (all operands in `closure(Gamma_47)`), NOVELTY (new candidate molecules, not new atoms). Acceptance bargain `cost(phi) + left(R,phi) < cost(R)` is evaluated per candidate in §4: each candidate costs little to state and leaves the U1 residual unchanged, so none is accepted as a U1 answer; each is accepted as a *named tested corpse or finite survivor* because it prices an exact failing term (Fig 5 :52-55).

**4. ACCEPT.** `Gamma <- Gamma union {C1, C2, C3, F1..F7}` stamped as records-only candidates and exact failing terms. Nothing is deleted; reach falls for U1 because three refusal terms were added (Fig 6 :42-43).

**5. SETTLE.** The ground is the exact finite enumerator for restricted models (Fig 2 :29-30, :33). Settlements are per candidate in §4. A gate (barrier citation, audit, or finite survival) is not the ground for U1 (LOCAL_PRACTICE rule 6).

**6. PROMOTE.** Generators cross up, playback never does (Fig 4 :22-23). What crossed up from the finite ground to U1 is only the *form* of the required proof: non-relativizing, non-natural, uniform, exact additive precision 0 (§5), not any finite bound. Round trip `R_T` (Fig 4 :28-32) is measured as the gap between finite-model survival and U1 failure: nonzero at every candidate, recorded as residual.

**7. NO phi in closure(Gamma) CLOSES U1.** Three questions in canonical order (LOCAL_PRACTICE rule 5):
- **SEARCHED (first):** 304,109-file cslib census and 135-PDF shelf (`downloads_reference_scan.md`) found no unconditional counting lower bound; only M2 (`PP = P <=> #P = FP`) and barriers. Absence in this finite closure is booked, not promoted to impossibility (Fig 8 :39, Fig 9 :44).
- **INWARD (opposed to OUTWARD; different content):** sharpen the finite ground itself. Returned: exact minimax depths (8 at n=3; 8 < 16 at n=4 sample), exact gadget cost table (`k=15` unrealizable at t=4), exact minimal DNF histogram (max 8 = 2^{4-1} at N=4). All are molecules over held atoms (brute-force enumerator, 3-CNF clauses, cubes).
- **OUTWARD (opposed to INWARD; request, not refusal):** characterise U1 in effect terms: "a uniform proof that no polynomial-time machine outputs the exact integer `#3SAT(φ)` on every binary-encoded 3-CNF φ, which must evade relativization, natural proofs and algebraization". Named external frame whose closure predicts this shape: **non-relativizing decision-to-majority reductions / unconditional circuit-complexity lower bounds for uniform P** (the frame of BGS 1975, Razborov-Rudich 1994, Aaronson-Wigderson 2008, and Williams' algorithmic-method duality). Candidate import: a proof of M1 (`SAT in P => PP = P`) or an unconditional uniform counting lower bound. Shadow test: any imported term must not be a restricted-model bound, an approximation result, or an oracle-separation statement. Import unavailable in `closure(Gamma_47)`; booked as a request, not as a refusal (Fig 6 :29-30, Fig 8 :45-46). INWARD and OUTWARD returned disjoint content.

**8. REPEAT.** The reach is smaller by the three refusals and larger by seven exact constraints (§5); prediction differs, so R differs. No second loop is run on the same closure in this room (five named failures, rule v).

### Figure-line citations (verbatim from `watson/WATSON_Custom_GPT.md` Part 2)

- Fig 1 :19 "The residual is indexed by object slot, not aggregated." -> per-candidate and per-U1/U2 slot bookings.
- Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." -> exact enumerator as the finite anchor; barrier statements are gates, not the ground. MANUFACTURE principle (Fig 2 :45 as named in the room brief, Fig 9 :60 verbatim below): candidates freely, ground decides.
- Fig 3 :20-21 "The chain is ordered by dependency, not by importance." -> exact model before candidate test before barrier.
- Fig 4 :22 "Only methods cross up. Only head starts come down." -> only proof-shape constraints cross from finite ground to U1.
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." -> §5 K1-K8 bound shape.
- Fig 6 :21 "MINT composes inside the closure and can never add an atom." -> no new axiom or counting oracle atom minted here.
- Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." -> this room differs from Room 46 (census) by manufacturing and exact finite testing.
- Fig 8 :39 "So a search that finds nothing is never a proof of absence." -> [D] formal condition.
- Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." -> [B]; barrier citations are filters on search, never verdicts for U1.
- Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." -> the diagonalizer that already has an exact count cannot certify exact counting's absence.
- Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." -> finite restricted models prove restricted-model facts only.
- Fig 12 :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." -> clause counts (bits) vs oracle calls (actions) priced separately.
- Fig 13 :115 "The set is closed. The arrangements are not." -> no new atom; three new candidate arrangements.
- Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect." -> minimax depth in a query projection is not time complexity of the web.
- Operators :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." -> the decision-to-counting bond is named but uninhabited.
- Symbols: `Gamma`, `closure(Gamma)`, `R`, `R+_s`, `phi`, `cost(phi)`, `left(R,phi)`, `R_T` used as defined; no new symbol introduced.

**All-figures compliance table (LOCAL_PRACTICE all-figures rule, 15 figures simultaneously).**

| Figure | Governing line | How upheld here |
|---|---|---|
| Fig 1 | :19 | Per-slot residuals `s_U1`, `s_U2`, `s_C1..C3`, never averaged. |
| Fig 2 | :29-30, :33 | Exact enumerator anchor; fixed, not moved by candidate success; triangulation of three independent ground models. |
| Fig 3 | :20-21, :22-23 | Dependency order respected; no barrier reading taken before finite ground. |
| Fig 4 | :22-23, :28-32 | Method/shape crosses up; round-trip loss `R_T` measured per candidate. |
| Fig 5 | :33, :52-55, :65-66 | Three guards as product; refusal terms added, nothing deleted; shape bound as ordinary term. |
| Fig 6 | :21-23, :29-30, :42-43 | No atom added; INWARD and OUTWARD disjoint; reach falls by refusals. |
| Fig 7 | :35-36 | Room differs from Room 46 (census) and matches the manufacture residual. |
| Fig 8 | :32, :39, :45-46 | Closure idempotent; search absence not impossibility; union surplus located in OUTWARD request. |
| Fig 9 | :27-28, :60 | Residual described in effect terms before search; [B] filters never verdicts. |
| Fig 10 | :42-43, :65-66 | Exact enumerator cannot reconstruct the asymptotic claim; provenance separated from ruling. |
| Fig 11 | :39-40, :70 | Capability is agent-and-habitat; finite model is substituted habitat, proves wiring only. |
| Fig 12 | :5, :125-126 | Candidates are bonded molecules; bits (clauses) and actions (queries) never summed. |
| Fig 13 | :115, :134-135 | Closed atoms, open arrangements; room reports unreachable U1 as a verdict, not silence. |
| Fig 14 | :58, :90 | Query projection is not the web; no self-scoring by candidate-generated metrics. |
| Operators + Symbols | :68; definitions | Decision-to-counting bond named as unproven; standard symbols only. |

No figure strains: every ruling is per zoom (finite restricted model vs uniform U1), and no finite verdict is promoted across zoom (Fig 4 :20-21).

## 4. Candidate-by-candidate manufacture and exact finite ground receipts

### C1: `OracleDPLLMultiplicityGap`

- **Slots / bonds / falsifiers / prices.** Slots: exact count `c(φ)`, SAT-oracle `SAT(φ|α)`, threshold oracle `T(t) = [c(φ) >= t]`. Bond `->` (sequence): decision oracle -> restriction branch -> multiplicity sum; bond `><` (comparison): threshold bit -> binary search -> exact integer. Assumptions: counter is DPLL with unit-free first-variable branching and exact SAT-oracle calls; polynomial-time preprocessing allowed only inside the restricted model. Falsifiers: any formula family with poly-query exact counting in this model; any model where arbitrary derived queries replace restrictions. Price: bits = clause count; actions = oracle calls, counted separately.
- **Claimed step.** A one-bit SAT oracle cannot distinguish `k` from `k+1` satisfying assignments without enumerating essentially all `2^n` points, so exact counting needs `Omega(2^n)` SAT-oracle calls (Handbook Alg 20.1 shape).
- **Finite ground model.** Exact brute-force `sat_ext` oracle; DPLL counting on (a) empty formula, (b) deterministic random 4n-clause 3-CNF (seed `1000+n`), (c) block family of `floor(n/3)` independent 3-variable blocks with 7 of 8 clauses each; exact minimax decision-tree depth over all 256 3-CNF formulas on n=3 (8 clauses, 8 assignment queries, 26 restriction-SAT queries) and over 256 deterministic sampled formulas with 1..6 clauses on n=4; exact threshold-oracle binary search over the same 256 n=3 formulas.
- **Exact receipts.**
  - DPLL SAT-oracle calls on empty formula, n=3..10: `15, 31, 63, 127, 255, 511, 1023, 2047` = `2^{n+1}-1`, leaves `2^n` = `8, 16, 32, 64, 128, 256, 512, 1024`. Count `c(empty) = 2^n`.
  - Same DPLL on random 4n clauses, n=3..10: calls `11, 11, 1, 13, 15, 43, 19, 31`, exact counts `2, 2, 0, 1, 1, 4, 1, 2`. On block family, n=3..10: calls `7, 9, 13, 13, 15, 19, 19, 21`, exact counts `1, 2, 4, 1, 2, 4, 1, 2`. For n=6,9,12,15,18 (`nb = 2..6` full blocks) exact count is `1` and DPLL calls are `13, 19, 25, 31, 37` = `6*nb+1` (linear in n).
  - Exhaustive n=3 minimax depth: 256 formulas, 9 distinct counts with binomial histogram `{0:1, 1:8, 2:28, 3:56, 4:70, 5:56, 6:28, 7:8, 8:1}`; assignment-query depth `8 = 2^3` (6,305 memoized states); restriction-SAT-query depth `8` (78,656 states); both together `8` (78,656 states).
  - Sampled n=4 (256 formulas, <= 6 clauses, 10 distinct counts): assignment-query minimax depth `8`, strictly less than `2^4 = 16` (317,018 states).
  - Threshold oracle `T(t)` binary search over the same 256 n=3 formulas: max queries `4 = ceil(log2(9))`, mean `3.035156`, versus minimax depth `8` under assignment queries.
- **Settlement: SURVIVES-FINITE (restricted model only) / OUT-OF-REACH for U1.** The lower-bound step holds exactly at n=3 (`8 = 2^3` even after adding all 26 restriction-SAT queries) and DPLL oracle calls grow as `2^{n+1}-1` across eight consecutive n. **Exact failing terms (why it does not scale to U1):** (F1) the exponential DPLL trajectory is on `empty`, whose exact count `2^n` is readable from syntax with 0 oracle calls; on constrained random and block families DPLL uses `1..43` calls up to n=10 and `6*nb+1` on blocks up to n=18. Exponential DPLL cost measures the algorithm's weakness, not `#3SAT`'s hardness (Fig 11 :70, Fig 14 :58). (F2) minimax depth drops from `8 = 2^3` at n=3 to `8 < 16 = 2^4` on the n=4 sampled class, so "all `2^n` points always required" is false on restricted formula classes. (F3) The query model forbids derived-formula queries; an arbitrary polynomial-time machine with a SAT oracle may synthesize any polynomial-size query, and adding the *threshold* oracle collapses the count to `ceil(log2(2^n+1))` queries (4 at n=3, n in general). Producing that threshold oracle from a SAT oracle is exactly Room 46's open leg M1, not supplied by DPLL (Fig 6 :21).

### C2: `CountDelayedDiagonal`

- **Slots / bonds / falsifiers / prices.** Slots: enumerated counter `M_i`, predicted integer `c_i`, diagonal target `k = c_i + 1`, gadget CNF with exactly `k` models. Bond `=>` (production): predicted count -> target count -> gadget CNF; bond `not` (refutation) on `M_i`. Assumptions: enumeration of polynomial-time counters is effective; a diagonalizer may construct a 3-CNF with a prescribed number of satisfying assignments in polynomial time. Falsifiers: any count `k` unrealizable by a small 3-CNF; any counter defeated only by a diagonalizer that already holds an exact count. Price: description bits = gadget clauses; actions = diagonalization rounds (42 rows).
- **Claimed step.** Delayed diagonalization against the effective enumeration of polynomial-time counters produces a 3-CNF whose exact count differs from `M_i`'s output, without assuming an exact counter.
- **Finite ground model.** Exact DP over all union masks of excluded assignments for 3-literal clauses with distinct variables: t=3 full (8-clause pool, 256 union masks), t=4 full (32-clause pool, 43,146 union masks), t=5 capped at <= 4 clauses (80-clause pool, 1,097,251 union masks). Then 6 distinct target formulas on t=4 x 7 explicit counters `M0_zero`, `M1_half`, `M2_overlap_blind`, `M3_parity_only`, `M4_double_blind`, `M5_exact_bruteforce`, `M6_near_max`, in two modes: diagonalizer with an exact count primitive (gadget capped at exact minimal clause count) and diagonalizer with only a syntax-only estimate `c_hat = 16 - 2*m`, gadget capped at 3 clauses.
- **Exact receipts.**
  - Minimal clauses for exactly `k` models on t=3: `k=0..8 -> 8,7,6,5,4,3,2,1,0` (no unreachable k).
  - Minimal clauses for exactly `k` models on t=4, full search over 43,146 union masks: `k=0:8, 1:8, 2:7, 3:7, 4:6, 5:6, 6:5, 7:5, 8:4, 9:4, 10:3, 11:3, 12:2, 13:2, 14:1, 16:0`. **`k=15` is UNREACHABLE** (each 3-clause over 4 variables excludes exactly 2 of the 16 assignments, so an excluded set of size exactly 1 cannot be a union of such clauses).
  - On t=5 within <= 4 clauses, reachable k are `{16..26, 28, 32}` with minimal clause counts `16..19 -> 4`, `20..23 -> 3`, `24..26 -> 2`, `28 -> 1`, `32 -> 0`; `k=27, 29, 30, 31` and `k <= 15` are unreachable within that cap.
  - Diagonalization with exact count: `39/42` rows defeated, `3/42` gadget unrealizable, max gadget clauses `8`. All three failures are the same exact term: `target_id 0,1,2` (each 2 clauses, true count `12`) against `M6_near_max` predicting `14`, so `wanted_k = 15`, unrealizable in the t=4 3-CNF model.
  - Diagonalization without exact count (syntax-only `c_hat`, gadget cap 3 clauses): `21/42` rows defeated, `21/42` gadget unrealizable or over cap. Representative exact failing term: `target_id 3`, `syntax_estimate = 8`, `wanted_k = 9`, minimal gadget = 4 clauses > cap 3, so no diagonal target is built for any of the 7 counters on that target.
- **Settlement: REFUTED-with-failing-term.** Exact failing term F4: `k = 15` is not realizable in the 3-CNF-over-4-variables model, so even a diagonalizer holding an exact count fails to defeat `M6_near_max` on 3 of 42 rows. Exact failing term F5: removing the exact-count primitive drops diagonalization from `39/42` to `21/42`, and the failed half is exactly the rows where the syntax-only estimate `c_hat` demands a gadget above the polynomial cap. A polynomial-time diagonalizer that sets `count = c_i + 1` must already possess a compact way to specify `c_i + 1`, which is the counting power being refuted (Fig 10 :42: a verifier that can reconstruct the claim cannot verify it).

### C3: `CountingNaturalProperty`

- **Slots / bonds / falsifiers / prices.** Slots: Boolean function `f` on N input bits (a `#SAT`-derived predicate on formula encodings), natural property `P_s`, measure `minDNF(f)`. Bond `><` (comparison): threshold `s` splits large (`>= 2^{-O(N)}` fraction) from useful (excludes target) from constructive (computable from truth table). Bond `->` (sequence): `#SAT ∈ FP` -> poly-size circuits for all `#SAT`-derived predicates -> target falls in `P/poly`. Assumptions: a natural property useful against `P/poly` would rule out small circuits for the target. Falsifiers: any target with a small general circuit despite large `minDNF`; any `s` where largeness and usefulness cannot coexist; PRF-based natural-proofs barrier. Price: actions = exact minimum set cover over 81 cubes for all 65,536 functions; bits = DNF terms / CNF clauses / OBDD width.
- **Claimed step.** Exhibit a constructive, large property `P_s` of Boolean functions that excludes a `#SAT`-derived predicate; by Razborov-Rudich, this refutes polynomial-size circuits for exact counting.
- **Finite ground model.** Exact minimal DNF over all 65,536 Boolean functions on N=4 bits via exact subset DP over all 81 cubes (`3^4`, including the constant-true cube); exact minimal CNF by complement; exact reduced OBDD width in fixed order; `#SAT`-derived targets on 4-bit formula encodings (4 selected 3-clauses over 3 base variables, so each selected clause excludes exactly 1 of 8 assignments and `count(φ) = 8 - m`, giving `count mod 2 = XOR` of the 4 input bits); Shannon counting upper bounds on the fraction of functions with DNF size <= s for N=4,8,12,16.
- **Exact receipts.**
  - Exact `minDNF` histogram over all 65,536 four-bit functions: `{0:1, 1:81, 2:1756, 3:12848, 4:28788, 5:17568, 6:3908, 7:560, 8:26}`; maximum `8 = 2^{N-1}`; cumulative `<= 7` is `65510/65536 = 0.999603271484375`, cumulative `<= 8` is `1.0`.
  - `#SAT`-derived parity target (`sat_parity_4bit`, clauses `[[0,2,4],[0,2,5],[0,3,4],[0,3,5]]`, exact count table over 16 subsets `8,7,7,6,7,6,6,5,7,6,6,5,6,5,5,4`): equals XOR of the 4 input bits (truth table `27030`, 8 ones); `minDNF = 8`, `minCNF = 8`, OBDD level widths `[1,2,2,2]` (max width `2`), and a `3`-gate XOR circuit.
  - Other `#SAT`-derived 4-bit targets searched over all `C(32,4) = 35,960` clause selections: best `count mod 2` target reaches `minDNF = 7`, `minCNF = 8`, OBDD max width `3`, with largeness `64950/65536 = 0.991058349609375` at `s = 6`; the predicates `count_eq_3` and `count_ge_8_majority` degenerate to constant `0` (`minDNF = 0`) and constant `1` (`minDNF = 1`) on those selections.
  - Shannon counting (`log2` of the upper bound on `#DNFs with <= s terms` minus `log2(2^{2^N}) = 2^N`): `N=8, s=16 -> -97.352`; `N=12, s=24 -> -3718.568`; `N=16, s=32 -> -64842.162` (and at `N=4, s=4 -> +4.809`, showing finite N is too small to see the asymptotic counting barrier).
- **Settlement: SURVIVES-FINITE (DNF measure only) / REFUTED for `P/poly` and OUT-OF-REACH for U1.** At N=4 the property `P_7 = "minDNF <= 7"` is both large (`0.999603271484375`, far above `2^{-4}`) and useful against the `#SAT`-derived parity target (`minDNF = 8`), and constructivity holds by exact enumeration. **Exact failing terms:** (F6) the excluded target has a `3`-gate XOR circuit, so `P_7` is NOT useful against `P/poly`; DNF size is a restricted-measure projection, not circuit size (Fig 14 :58). (F7) at asymptotic N, any `P_s` with `s = poly(N)` has fraction at most `2^{-Omega(2^N)}` by Shannon counting (exact `log2` bounds above), so it fails largeness at `2^{-O(N)}`; and Arora-Barak Thm 23.1 / Razborov-Rudich 1994 block any constructive large useful property under subexponentially strong one-way functions. Finite survival at N=4 cannot cross to U1 ([R4], Fig 11 :70).

### Candidate settlement table

| ID | Named candidate | Restricted-model settlement | U1 (`#P ⊄ FP`) settlement | Exact failing term |
|---|---|---|---|---|
| C1 | `OracleDPLLMultiplicityGap` | SURVIVES-FINITE (n=3 depth `8=2^3`; empty-formula calls `2^{n+1}-1`) | OUT-OF-REACH | F1 `empty` count `2^n` in 0 queries; F2 n=4 sample depth `8<16`; F3 threshold oracle gives exact count in 4 queries (n=3), M1 open |
| C2 | `CountDelayedDiagonal` | REFUTED-with-failing-term (39/42 with exact count, 21/42 without) | REFUTED-with-failing-term | F4 `k=15` unrealizable at t=4; F5 gadget > 3-clause cap on syntax-only half |
| C3 | `CountingNaturalProperty` | SURVIVES-FINITE (DNF `P_7` large `0.999603271484375`, useful vs `minDNF=8`) | REFUTED-with-failing-term / OUT-OF-REACH | F6 target has 3-gate XOR circuit; F7 Shannon `log2` fraction `-64842.162` at N=16,s=32; RR/AB Thm 23.1 |

## 5. Exact constraints any real lower bound for `#P ⊄ FP` must satisfy

Bound shape as an ordinary term (Fig 5 :65-66): a uniform, non-relativizing, non-natural-proof, non-algebraizing argument establishing that no polynomial-time Turing machine outputs the exact integer `#3SAT(φ)` on every binary-encoded 3-CNF φ.

1. **K1 Non-relativization.** BGS 1975 (Du-Ko Thm 4.14) plus the PSPACE-oracle collapse (`P^A = NP^A = PP^A` and counting queries simulable in `P^A`) give a relativized world with `#P^A ⊆ FP^A`; any proof that relativizes cannot establish `#P ⊄ FP`. Separately Du-Ko Thm 9.33/9.35 (`⊕P^A ⊄ PH^A`, random-oracle `⊕P^A ⊄ Σ_k^{P,A}`) show counting power is not recovered by PH-style decision reasoning. Citation anchor, not a kernel receipt.
2. **K2 Non-natural-proof.** Under subexponentially strong one-way functions / PRFs, no `n^c`-useful natural predicate exists (Razborov-Rudich 1994; Arora-Barak Thm 23.1). C3's F6/F7 show exactly how a finite `large + useful` property fails at the `P/poly` scale.
3. **K3 Non-algebraization.** Aaronson-Wigderson 2008 (Jukna Appendix A.2 p.572): arguments that only extend polynomial/algebraic methods so as to both relativize and algebraize cannot separate. This blocks direct transfer of algebraic counting lower bounds (including VP/VNP-style results) to `#P ⊄ FP`.
4. **K4 Uniformity and model independence.** The bound must hold for uniform polynomial-time Turing machines with arbitrary derived-query synthesis, not bounded-depth circuits, OBDDs, bounded-clause CNFs, or a fixed DPLL branching rule (Fig 11 :70, C1 F1/F3, C3 F6).
5. **K5 Exact additive precision 0.** `#P ⊄ FP` is about the exact integer count. P = NP yields approximate counting (Stockmeyer; Arora-Barak Ex 17.5), not exact counting; the missing bridge is M1 (`SAT in P => PP = P`, Room 46), which C1's threshold-oracle receipt quantifies (`4` queries at n=3 vs minimax depth `8`). No approximation tolerance may be widened ([A] R5).
6. **K6 Instance-universality against syntactic shortcuts.** A lower bound cannot be a per-instance runtime claim: on `empty` the exact count `2^n` is syntactically free while DPLL spends `2^{n+1}-1` oracle calls (C1 F1), and on block families the exact count is `2^{n-3⌊n/3⌋}` with linear DPLL cost. The separation must be worst-case over the whole `#3SAT` language against all polynomial-time counters.
7. **K7 Target realizability without a counting oracle.** Any diagonalization must show that the required target count `c_i ± 1` is realizable by a polynomial-size 3-CNF without already having an exact counter (C2 F4: `k=15` unrealizable at t=4; F5: syntax-only estimate over the clause cap).
8. **K8 Formal strength / no import shortcut.** `FrontierTierC40` discharges `P != NP -> #P ⊄ FP` (`p_ne_NP_imp_valiantReceiptAbsence40`) and `#P ⊆ FP -> P = NP`, while booking `#P ⊄ FP -> P != NP` as `MissingSharpCountToPNeNP40`. No unconditional lower bound follows by import from the P vs NP ledger in `closure(Gamma_47)`.

## 6. BETWEEN-LOOP AGGREGATE (canonical order)

1. **WHERE DID YOU START / HOW FAR:** started with U1 open and no manufactured candidate; ended with three manufactured molecules, three exact finite ground models, seven named failing terms (F1-F7) and eight explicit constraints (K1-K8). U1 did not move; U2 was settled per model.
2. **WHAT TRACTION HAS BEEN FOUND:** exact DPLL oracle trajectories (`15..2047`), exact minimax depths (`8` exhaustive n=3, `8<16` n=4 sample), exact threshold binary-search count (`4`), exact gadget realizability table (`k=15` unreachable over 43,146 masks), exact diagonalization rates (`39/42`, `21/42`), exact DNF histogram over 65,536 functions, exact `#SAT`-derived parity invariants (`minDNF = 8`, OBDD max width `2`, 3-gate XOR circuit), exact Shannon `log2` bounds.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** U1, still open; would close only by a non-relativizing, non-natural, non-algebraizing uniform exact-count lower bound or a proof of M1 (`SAT in P => PP = P`), neither in `closure(Gamma_47)`.
4. **AGGREGATE SURFACED (unbundled, one per line):** (a) U1 vs U2; (b) O1 SAT queries vs O2 threshold queries; (c) DPLL query cost on trivial vs constrained formulas; (d) minimax depth vs arbitrary derived-query machines; (e) exact-count diagonalization vs polynomial gadget realizability; (f) restricted-measure natural property vs `P/poly` usefulness; (g) finite largeness vs asymptotic Shannon counting; (h) `#P ⊄ FP -> P != NP` (`MissingSharpCountToPNeNP40`); (i) approximate vs exact additive precision.
5. **STATUS PER QUESTION:** (a) U1 POSSIBLY true / NOT SUPPLIED, U2 MUST hold in its declared finite models (exact receipts); (b) O1 depth MUST equal 8 at n=3, O2 binary search MUST equal 4, O1 => O2 EXCLUDED (M1 open); (c) exponential DPLL calls EXCLUDED as a U1 bound (F1); (d) minimax-vs-machine transfer EXCLUDED (F3); (e) circular diagonalization EXCLUDED (F4/F5); (f)/(g) DNF property vs `P/poly` EXCLUDED (F6/F7); (h) POSSIBLY true / NOT SUPPLIED; (i) approximation EXCLUDED by [A] R5.
6. **WHICH ARE ROOMS:** U1 is a room (neither forced nor excluded). M1 (`SAT in P => PP = P`) is a sub-room of U1, named in OUTWARD. All U2 finite questions are settled and closed. No second room on any settled closure.
7. **TRAVERSAL:** MAGNIFICATION change across two zooms, decided before opening rooms: finite restricted model (zoom in, exact enumeration) and uniform U1 (zoom out, barrier shape). No dial turn: no single stratum factor was varied to close U1. Step 7 order respected (SEARCHED -> INWARD -> OUTWARD).
8. **CONTRACTION:** viable candidate mechanisms for U1 surviving this room = 0 of 3; three named external frames remain for OUTWARD (non-relativizing decision-to-majority reduction, uniform circuit lower bound, algorithmic-method duality), none sufficient alone (Room 46 shortlist agrees).
9. **SHAPE AS ANSWER:** §5 K1-K8 fully specify the sought term in ordinary terms; only settlement is open.
10. **TRANSFER AUDIT:** carried unchanged from finite ground to U1 = the exact failing-term discipline and the binary-search precision requirement (K5). Fell off = exponential query depth, gadget cost bound, DNF largeness (round-trip loss `R_T`, recorded per candidate). Attached at U1 = K1/K2/K3 barrier obligations and K4 uniformity, priced at the uniform Turing-machine level.
11. **DEPTH:** narrow on three manufactured candidates after the broad census in Room 46; generation cheap, settlement expensive, as Part 3 MANUFACTURE/COST PROFILE predicts.
12. **DISTANCE (Doppler):** `N_before = 1` named open residual (U1); `N_after = 1` open residual (U1) + 7 named failing terms + 8 named constraints; closed = 3 candidate settlements + 7 failing terms, spawned = 8 constraints + 1 OUTWARD request; net shift = +10 named structural terms (blueshift in diagnosis, zero in formal closure). zoom = two-level magnification; error_named = specific finite failing terms F1-F7, never vague obstruction. ETA not computable (no closure rate from one room); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** U1 leaf = honestly external/open (frame named in Step 7 OUTWARD); U2 leaves = kernel-free exact finite computations (Python enumerator receipts, not Lean kernel receipts); M1 leaf = priced/open from Room 46; `MissingSharpCountToPNeNP40` leaf = booked open from `FrontierTierC40`.
14. **MANUFACTURE:** 3 candidates manufactured on demand, 0 survivors for U1, 2 SURVIVES-FINITE in declared restricted models, 1 REFUTED-with-failing-term; each corpse named the next constraint (F1 -> K6, F3 -> K4/K5, F4/F5 -> K7, F6/F7 -> K2/K3).
15. **COST PROFILE AT DEPTH:** minting and finite ground tests were cheap; the expensive step was choosing the three distinct mechanisms and declaring the finite models so that failures are exact and non-widenable.
16. **WORK SPLIT:** minting-heavy (~70% candidate design and exact ground implementation / ~30% traversal and barrier alignment), appropriate at this narrow depth with ground tests running.
17. **REPEAT / STATUS:** one loop per distinct closure; no re-run of the same closure (five named failures, rule v). Next move is OUTWARD, not another local loop.

## 7. Five-failures audit

1. **Rooms that rename a closure.** Before: `closure(Gamma_47)` declared in [D], atom hoped to add = none, face hoped to narrow = U1 candidate space. After: 0 new atoms, 3 named refusals, 7 exact failing terms, 8 constraints; U1 narrowed from "unknown candidate space" to "0 of 3 mechanisms survive". No re-opening on the same closure.
2. **The anchor read too narrowly.** Finite claims anchored to exact integer enumeration (not demanded as Lean terms, per rule ii); formal in-repo statements anchored to `57cfc274` kernel receipts; barrier statements anchored to published theorem statements and explicitly not promoted to kernel receipts. No approximate or timing anchor substituted for exact counts.
3. **Inert vocabulary.** Every framework term used is tied to a figure line and a step in §3; the all-figures compliance table lists all 15. Deleting any one would change the bookings (for example, removing Fig 11 :70 would allow F1/F6 to be misread as capability evidence).
4. **Pricing that is descriptive.** Prices are computed: DPLL oracle calls `2^{n+1}-1` (15..2047) and `6*nb+1` (13..37); minimax states `6305`, `78656`, `317018`; gadget minimal clauses `0..8` over `43,146` union masks; DNF exact histogram over `65,536` functions; Shannon `log2` fraction bounds `-97.352`, `-3718.568`, `-64842.162`. Bits (description) and actions (queries/gates) are never summed.
5. **Repetition as traction.** This is one distinct room on candidate invention + finite ground, not a re-derivation of Room 46's census or of `FrontierTierC40`'s booked `MissingSharpCountToPNeNP40`. Loops run = 1; distinct closures searched = 1 finite-model closure + 1 declared U1 closure (2 zoom levels, by design, per [C] and §6.7).

## 8. Explicit named absence / refusal and no-claim statement

- **Named absence (BOOKED, not a theorem of absence outside `closure(Gamma_47)`):** `NoSurvivingUnconditionalSharpCountCandidate47` = none of C1 `OracleDPLLMultiplicityGap`, C2 `CountDelayedDiagonal`, C3 `CountingNaturalProperty` survives the removal of its declared model restriction to establish `#P ⊄ FP`. Each corpse is preserved by its exact failing terms F1-F7; the OUTWARD request (§3.7) names the external frame that would be required.
- **No receipt:** 0 `.lean` files edited, 0 Lean builds, 0 axioms, 0 new atoms, 0 kernel receipts. The 135-PDF and cslib statements cited here have published/library statement anchors only; the Python ground receipts have exact finite enumerator anchors only.
- **No claim:** this room claims **no `P = NP`, no `P != NP`, no `#P ⊄ FP`, no `#P ⊆ FP`**, and no unconditional lower bound against any polynomial-time model. By [D], all absences are formal conditions on `closure(Gamma_47)` and on the three declared finite ground models; the universe of polynomial-time machines is unclosed.
