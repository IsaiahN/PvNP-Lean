# Room `solved_problems_96` — real named existing/solved problems assuming the three typed shapes, and the fix hunt

MODE: grounded. Records-only external-source research room. Deliverables: `papers/solved_problems_matching_shapes_96.json` + `papers/solved_problems_matching_shapes_96.md`. 0 Lean builds, 0 git commands, 0 edits to existing files, `REMAINING_TASKS.md` untouched.

```
DECIDES:     Are there REAL, NAMED, EXISTING OR SOLVED mathematical/complexity
             problems whose statement or proof assumes an isomorphic effect
             shape to SHAPE-1/2/3, and does any supply a transferable FIX or an
             inhabitant for hAbs / hPP / ExactEqualityFromCode56 /
             thresholdComparisonEQ49? YES to the first part: 23 primary sources
             opened, of which 8 contain a genuine restricted-model positive FIX
             component. NO to the second: 0 inhabitants, REACHABILITY = 0 on
             all four targets, CROSSES = 0.
HOURS:       Fixed budget <= 600 s, records-only; 0 Lean builds, 0 git
             commands, 0 tolerance turns, 0 refusal re-widenings ([A]).
             HOURS measures the opening/quoting act only, never what the
             theorems tell us (Fig 12 :126-130).
PRIOR CASE:  lean/FrontierTranslation95.lean (commit c9dbb3df, EXIT=0,
             trio-only axioms, 0 sorryAx), papers/translation_room_95.md,
             papers/candidate_likelihood_index_95.md,
             papers/watson_promote_halflinetest_81.md :136 (C1..C48),
             papers/watson_trace_to_count_58.md :184-192 (Theorem 58.2 /
             Cor 58.3), papers/watson_outward_import_77.md (C37),
             pinned cslib-frontier rev 4e3058677529fddd9cbef66184387b976c00e4b0.
ANALOGUE:    A comparison desk with a fixed intake form: actors = 23 opened
             published/formal sources, currency = typed effect terms
             ([bits]/[actions]/[count]/[precision] + oracle/communication
             currencies held apart), anchor = exact quoted theorem statements
             and in-repo file:line constraints; effects travel, causes do not
             (Fig 6 :30). Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Gamma_solved_96) declared formally below ([D]); the
             universe outside it is unclosed and a compound of infinity.
             No unconditional P=NP or P!=NP claim; CROSSES = 0; 0 kernel
             receipts produced here. A restricted-model FIX is NOT a crossing
             unless it satisfies C2/C5/C14/C37 and Theorem 58.2.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## 0. Declared closure ([D]), budget booking ([A]), and opening ledger

`closure(Gamma_solved_96)` = the 23 opened sources `S01`–`S23` in `papers/solved_problems_matching_shapes_96.json` + the in-repo pinned anchors `lean/FrontierTierC45.lean`, `FrontierTierC46.lean`, `FrontierTierC48.lean`, `FrontierTierC49.lean`, `lean/FrontierTranslation95.lean`, `papers/watson_promote_halflinetest_81.md` :136 (`C1..C48`; full ledger `C1..C229`), `papers/watson_trace_to_count_58.md` :184-192 (Theorem 58.2 / Cor 58.3), `papers/translation_room_95.md`, `papers/candidate_likelihood_index_95.md`, and the 16 verbatim figure/table rows below. Outside this closure the universe is unclosed and a compound of ∞; no atom is imported and no external theorem is asserted to cross.

**Number of opened sources: 23** (all with exact quotes in the JSON ledger; access mode recorded per entry: 8 via direct WebFetch of HTML/abstract/primary Lean source, 15 via published PDF/journal full-text extraction surfaced by WebSearch after direct WebFetch PDF failures). Unreachable / misattributed pages are booked verbatim in the JSON `unreachable_or_misattributed` array: `arxiv.org/abs/1809.10232` (wrong initial guess for CLV 2019 — unrelated stat.ML paper), ECCC TR22-152 download (503 during Weizmann server update), and direct WebFetch errors on DROPS storage PDFs, `lance.fortnow.com/papers/files/{gaps,counting,pptt}.pdf`, `ics.uci.edu/~vazirani/ValVaz.pdf`, `math.ucdavis.edu/.../mulmuley.vazirani.vazirani.pdf`, `pages.cs.wisc.edu/~dieter/Papers/isolation-ccc12.pdf`, `people.eecs.berkeley.edu/~sinclair/cs294/n4.pdf`. No tolerance widened, no uncited theorem smuggled.

**Attribution corrections surfaced by opening the primary sources (reported, never averaged):**
- "Calabro–Impagliazzo–Kabanets, *Fine-grained reductions from approximate counting to decision* (2017)" is actually **Holger Dell & John Lapinskas** (arXiv:1707.04609, STOC 2018) (`S09`); Calabro–Impagliazzo–Kabanets–Paturi authored *The complexity of Unique k-SAT: An isolation lemma for k-CNFs* (JCSS 2008).
- Green 1993 (`S14`) proves `∃A, ⊕P^A ⊄ P^{C_=P^A}` and `BPP^A ⊄ P^{C_=P^A}`; the direct `PP^A`-immunity strengthening is Rothe 1999 Thm 3.1 / Thm 4.4 (`S15`) and Spakowski–Thakur–Tripathi 2005 Thm 4.12 (`S21`). The in-repo shorthand "Green 1993 / Rothe 1999 Thm 4.12" thus compresses three distinct published statements.
- Beigel–Reingold–Spielman 1991/1995 (`S18`) is PP closure under intersection and special truth-table reductions; general truth-table closure is **Fortnow–Reingold** 1991/1996 (`S19`).

## 1. The three typed shapes (verified kernel receipt, in-repo anchors)

From `lean/FrontierTranslation95.lean`, commit `c9dbb3df`, `papers/translation_room_95.md`, `papers/candidate_likelihood_index_95.md`:

| Shape | Exact Lean form | Effect (Fig 6 :30, effects travel) | Open target | Governing C_i |
|---|---|---|---|---|
| **SHAPE-1** | `NonRelativizingSignPreservingUpperBond56 hD → PPEqP43` | exact sign at half `2^(n−1)`, additive half-width `< 1/2`, zero sign collisions, consuming `code(D)` | `hPP` (`PEqNP40 → PPEqP43`) | C2, C5, C14, C1, C37 |
| **SHAPE-2** | `∃ k, HalfCertShape k ↔ PPEqP43` (+ `TieCert`, `tieCert_of_threshold_decider`) | majority/count threshold from code, additive `< 1/2` | `hPP`, `thresholdComparisonEQ49` | C2, C4, C5, C13, C14 |
| **SHAPE-3** | `ExactEqualityFromCode56` (+ `ExactEqualityDecider k`, `CountLevelNegation67 hD`, `SharpPSubsetFP40`, `thresholdComparisonEQ49`, `PPSubsetPCeqP48_iff_thresholdComparisonEQ49`) | exact equality of `#SAT` built from a SAT decider's code; exact equality → half-line threshold | `ExactEqualityFromCode56`, `thresholdComparisonEQ49`, `hAbs : ValiantReceiptAbsence36` (via `SharpPSubsetFP40`) | C13, C40, C46, C49, C14, C37 |

**Effect-travel rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` A communication oracle bit, an NP-query answer, a random hash seed, a GapP path-count gap, or a perceptron weight is a *cause* local to its model and never travels; only the typed effect (exact sign at half, threshold from code, exact equality of counts) is admissible for comparison.

## 2. Per-shape mapping tables (effect terms only)

### 2.1 SHAPE-1 mapping — exact sign at half / sign-preserving aggregation

| Source | What it assumes in effect terms | Actually solved, model / currency | Failing term / barrier | Genuine fix? |
|---|---|---|---|---|
| `S13` FFK 1994 | `L ∈ PP ↔ ∃g∈GapP, g(x)>0` (exact sign of a count gap); `C_=P ↔ g(x)=0`; equality→sign via `1−f(x)^2` | Exact sign characterization in GapP/NTM path-count currency | C23/C32/C14/Theorem 58.2: must build the GapP machine from `code(D)` without reading all `2^n` assignments; normal form is unrelativized (C37) | **YES (restricted currency only)** — `g = 1 − f^2` is the cleanest exact equality→sign conversion in the literature |
| `S17` Beigel 1994 (majority gates) | `m` majority sign bits → 1 root majority sign bit, zero sign error | `2^{m^{O(1)}}` size AC^0 + one majority gate; perceptron order polylog | C1/C11/C37 (relativizing; fails Green–Rothe), C2/C5/C14, Theorem 58.2 | **YES (restricted circuit model only)** |
| `S18` BRS 1991/1995; `S19` Fortnow–Reingold 1996 | Exact sign-preserving aggregation of many PP truth-table answers | PP closed under intersection / general truth-table reductions; threshold-gate collapse | C1/C11/C37 + BRS's own oracle barrier: "Relative to oracles, this collapse cannot be extended to a larger number of queries"; Beigel 1994 `P^{NP^A} ⊄ PP^A` (S2) | **YES (restricted sign aggregation only)** |
| `S16` Beigel 1994 (perceptrons) | Bounded-weight sign test vs `Δ₂^p` predicate | ∃A `P^{NP^A} ⊄ PP^A`; perceptron size/order/weight hierarchy | C1/C12/C30/C35/C37, S2 shadow; blocks relativizing SHAPE-1 | NO — negative separation |
| `S05` Chattopadhyay–Mande 2022 | Exact-equality decision list vs bounded-weight majority sign | `THR∘THR` vs `THR∘MAJ` size `2^{Ω(n^{1/4})}`; `P^MA ⊄ UPP` | C40/C46 restricted-model shadow; no code(D) comparator | NO — negative separation |
| `S08` Sipser 1983 | Randomized majority search → `Σ₂^p` quantifier cover | `BPP ⊆ Σ₂^p` via universal hashing | C2/C5/C6/C14/C23; bounded-error only, not exact sign | NO — filter/derandomization |

### 2.2 SHAPE-2 mapping — majority / count threshold from code

| Source | What it assumes in effect terms | Actually solved, model / currency | Failing term / barrier | Genuine fix? |
|---|---|---|---|---|
| `S06` Stockmeyer 1983/1985; `S07` pinned cslib-frontier formalization; `S22` Gharibian–Kamminga 2024; `S23` Chakraborty et al. 2023 | Decision oracle → count threshold estimate with `1±1/q(n)` (multiplicative), `O(log n)` / `Θ(log n)` queries | Formal Lean theorem `SharpP.exists_approxCount_SAT`; tight `Θ(log n)` existential-query bounds; deterministic branch under `NP ⊆ P` | C2 additive `< 1/2` at exact half `2^(n−1)`, C5 TP at every quotient, C14 (`encCNF '' SAT` oracle ≠ `code(D)`), Theorem 58.2 (`N = 2^n` actions; "without approximation (r=1) or without randomization (δ=0), the obvious upper bound of N samples cannot be significantly improved") | **YES (partial search/estimator fix only)** — k-fold affine-hash estimator; NOT an additive-<1/2 sign fix |
| `S09` Dell–Lapinskas 2017/2018 | Decision oracle → multiplicative approximate count in fine-grained time | ETH ⇔ approximate #3-SAT; `ε^{-2} O(2^{(π_{k,s}+δ)n})` | C2/C5/C14, exponential time, probability 2/3 | NO — approximation/equivalence |
| `S01` CLV 2019; `S02` Pitassi–Shirley–Shraibman 2023; `S03` Göös–Harms–Riazanov 2025; `S04` Goh–Hatami 2026 | Equality/threshold oracle vs randomized/majority search | `P^EQ ⊊ BPP`, `BPP_0 ⊄ P^Eq`, `BPP_0 ⊄ NP^Eq`, `R(PL)=O(1)` vs `D^EQ(PL)=Ω(n)`; `D^Eq(GT_n)=O(log n)` | C2/C5/C14/C31/C35/C40/C46 + Theorem 58.2; communication bits and `[actions]` do not add (Fig 12 :125) | **YES for `S01`/`S03` EQ→GT binary search (restricted communication model only)**; others negative |

### 2.3 SHAPE-3 mapping — exact equality of counts built from code / equality→threshold

| Source | What it assumes in effect terms | Actually solved, model / currency | Failing term / barrier | Genuine fix? |
|---|---|---|---|---|
| `S13` FFK 1994 | `f(x)=0 ↔ 1−f(x)^2>0`; `PP = {gap>0}`, `C_=P = {gap=0}` | Exact equality↔sign conversion in GapP | C13/C23/C32/C14/C37/Theorem 58.2 | **YES (GapP currency only)** |
| `S10` Valiant–Vazirani 1986; `S11` MVV 1987; `S12` Dell et al. 2012 | Multiplicity-to-unique isolation from a CNF/circuit's code | Randomized isolation `P_n(S) ≥ 1/4`; Isolation Lemma `Pr ≥ 1/2`; barrier: `>2/3` isolation ⇒ `NP ⊆ P/poly` | C2/C4/C5/C6/C13/C14; randomized, never exact `#SAT`; derandomization barred | NO as crossing; `S12` is a barrier explaining why isolation cannot be sharpened |
| `S14` Green 1993; `S15` Rothe 1999; `S20` Beigel 1991; `S21` Spakowski–Thakur–Tripathi 2005 | Exact-equality oracle (`C_=P`) vs majority/randomized classes under deterministic reductions | `BPP^A, ⊕P^A ⊄ P^{C_=P^A}`; `PP^A ⊄ C_=P^A`; `∀C∈{BPP,BQP,Σ₂∩Π₂,AWPP,APP,C_=P,PP}, C^A` contains a `P^{C_=P^A}`-immune set | **C37** + C1 + C40 + C46: relativized lifts of `thresholdComparisonEQ49` and `ExactEqualityFromCode56` are falsified in the fourth (Green–Rothe) world | NO — negative separations |
| `S05` Chattopadhyay–Mande 2022 | Decision list of exact equalities (`ETHR`) vs majority | `THR∘THR ⊄ THR∘MAJ`, exponential size gap | C40/C46 restricted-model shadow | NO — negative separation |

## 3. Exact quotes with citations (verbatim from opened primary sources)

1. **Chattopadhyay, Lovett, Vinyals, CCC 2019** (`S01`, `10.4230/LIPIcs.CCC.2019.14`): "we exhibit a total function on n bits with randomized one-sided communication complexity O(log n), but such that every deterministic protocol with access to 'Equality' oracle needs Omega(n) cost to compute it"; "giving access to an Equality oracle is equivalent to giving access to a Greater-Than oracle up to a logarithmic factor"; Theorem 1.2: "For any t ≥ 6, the total function IIP_t on n bits can be computed with O(log n) bits of randomized communication but requires Omega(n) cost to be solved by P^EQ protocols"; Lemma 4.2: "There is a coRP protocol for IIP_{m,t} of cost O(t log m)".
2. **Pitassi, Shirley, Shraibman, ITCS 2023** (`S02`, `10.4230/LIPIcs.ITCS.2023.89`): "the previously-studied Integer Inner Product function ... cannot be computed using sublinear communication in the nondeterministic Equality model"; "for the studied communication models, a single Equality oracle call suffices without loss of generality".
3. **Göös, Harms, Riazanov, arXiv:2507.11162 (2025)** (`S03`): "We exhibit an n-bit communication problem with a constant-cost randomized protocol but which requires n^{Ω(1)} deterministic (or even non-deterministic) queries to an Equality oracle"; "BPP_0 ⊈ P^Eq"; Example 1: "D^Eq(GT_n) = O(log n)"; Corollary 15: "approximate spectral norm ‖f̂‖_{1,1/3} = O(1) but exact spectral norm ‖f̂‖_1 = 2^{Ω(n)}".
4. **Goh, Hatami, arXiv:2606.25192v2 (2026)** (`S04`): Theorem 1.1: "There exist sets U,V ⊆ R^2 ... |U|=|V|=2^n such that R(PL_{U,V}) = O(1) and D^EQ(PL_{U,V}) = Ω(n)"; eq. (4): "D^EQ(F) ≥ 1/2 log ‖F‖_{γ₂}".
5. **Chattopadhyay, Mande, SICOMP 51(3):820–848 (2022)** (`S05`, `10.1137/19M1271348`): "a natural function F_n ... can be computed by just a linear-size decision list of 'Equalities,' but whose sign-rank is 2^{Ω(n^{1/4})}"; "any THR ∘ MAJ circuit ... requires size 2^{Ω(n^{1/4})}"; "P^{MA} ⊄ UPP".
6. **Stockmeyer, STOC 1983 / SIAM J. Comput. 14(4):849–861 (1985)** (`S06`, `10.1145/800061.808740`; `10.1137/0214060`): "Instead of 'singleton sampling' the algorithm is allowed to sample a large set S ... the information returned from the sample is whether S contains any element having the property being counted"; Theorem 2.1: "H(N, A_all, 1, δ) = Ω(N)" and "H(N, A_all, r, 0) = Ω(N)"; "without approximation (i.e. r = 1) or without randomization (i.e. δ = 0), the obvious upper bound of N samples cannot be significantly improved, even using all subsets".
7. **Pinned cslib-frontier `CslibFrontier/Computability/Complexity/Classes/SharpP/ApproximateCounting.lean`** (`S07`, rev `4e305867`): docstring :39–42 "Stockmeyer showed that the number #R(a) of witnesses of an NP relation R can be approximated within any factor 1 ± 1 / q(n) ... by a probabilistic polynomial-time algorithm with an NP oracle [Stockmeyer1983]"; theorem `one_sub_inv_two_pow_le_dens_estimator` :514–518 gives `#(R.witnessSet a) ≤ estimator ∧ q * estimator ≤ (q+1) * #(R.witnessSet a)` with density ≥ `1 − 2^{−(|enc a|+2)}`; theorem `SharpP.exists_approxCount_SAT` :775–781 gives `ComputableInPolyTimeWithOracle (encCNF '' SAT) E ...`; theorem `exists_deterministic_approxCount_of_NP_subset_P` :848–852 assumes `h : ∀ {β} (encB : β ↪ List Bool), NP encB ⊆ P encB` — i.e. the unproved `hPP`-class premise.
8. **Sipser, STOC 1983** (`S08`, `10.1145/800061.808762`): "This notion, together with universal hashing, can be used to show that problems solvable probabilistically in polynomial time are all within the second level of the polynomial time hierarchy."
9. **Dell, Lapinskas, STOC 2018 / arXiv:1707.04609** (`S09`): "we introduce a general framework for fine-grained reductions of approximate counting problems to their decision versions"; Theorem 1: "makes at most ε^{-2} · O(log^5 n log log n) calls to the independence oracle"; "ETH is equivalent to the seemingly-weaker statement that there is no algorithm to approximate #3-SAT to within a factor of 1 + ε in time 2^{o(n)}/ε²".
10. **Valiant, Vazirani, TCS 47:85–93 (1986)** (`S10`, `10.1016/0304-3975(86)90135-0`): Theorem 1.1 "There is a randomized polynomial-time reduction from SAT to USAT_Q that is valid for any predicate Q"; Corollary 1.2 "If, for some predicate Q, USAT_Q ∈ RP, then NP = RP"; Theorem 2.4 (i) "P_n(S) ≥ 1/4".
11. **Mulmuley, Vazirani, Vazirani, Combinatorica 7(1):105–113 (1987)** (`S11`): Lemma 1 (Isolating Lemma): "Pr[There is a unique minimum weight set in F] ≥ 1/2"; Theorem: "There is an RNC^3 parallel algorithm which finds a perfect matching in the given graph."
12. **Dell, Kabanets, van Melkebeek, Watanabe, CCC 2012** (`S12`): "there exists a non-uniform randomized polynomial-time witness-isolating procedure with success probability bigger than 2/3 if and only if NP ⊆ P/poly. Thus, an improved witness-isolating procedure would imply the collapse of the polynomial-time hierarchy."
13. **Fenner, Fortnow, Kurtz, JCSS 48(1):116–148 (1994)** (`S13`, `10.1016/S0022-0000(05)80024-8`): Proposition 4.2: "L ∈ PP iff (∃M)(∀x)[x ∈ L ↔ gap_M(x) > 0]; L ∈ C_=P iff (∃M)(∀x)[x ∈ L ↔ gap_M(x) = 0]"; proof of `C_=P ⊆ PP`: "define g(x) = 1 − [f(x)]². Clearly, g ∈ GapP, and for all x, x ∈ L iff g(x) > 0"; Corollary 4.13 "PP is closed under complement. C_=P ⊆ PP."
14. **Green, Mathematical Systems Theory 26(2):215–233 (1993)** (`S14`, `10.1007/BF01202284`): "there exists an oracle A such that ⊕P^A ⊄ P^{C_=P^A} and BPP^A ⊄ P^{C_=P^A}. Therefore, techniques that would prove that C_=P and PP are polynomial-time Turing equivalent ... would not relativize."
15. **Rothe, RAIRO TIA 33(2):159–176 (1999)** (`S15`, `arXiv:cs/9809001`): Theorem 3.1 "There exists some oracle A such that C_=P^A contains a BPP^{⊕P^A}-immune set"; Theorem 4.2 "⊕P^D contains ... a PP^{PH^D}-immune set"; "Our proof technique requires a circuit lower bound for 'exact counting' ... derived from Razborov's circuit lower bound for majority."
16. **Beigel, Comput. Complexity 4(4):339–349 (1994)** (`S16`): "A consequence is that there is an oracle relative to which P^{NP} is not contained in PP."
17. **Beigel, Comput. Complexity 4(4):314–324 (1994)** (`S17`): "Suppose that a Boolean function f is computed by a constant depth circuit with 2^m AND-, OR-, and NOT-gates — and m majority-gates. We prove that f is computed by a constant depth circuit with 2^{m^{O(1)}} AND-, OR-, and NOT-gates — and a single majority-gate, which is at the root."
18. **Beigel, Reingold, Spielman, STOC 1991 / JCSS 50(2):191–202 (1995)** (`S18`): "We give a positive answer to this question [Gill's intersection question]. We also show that PP is closed under a variety of polynomial-time truth-table reductions. ... Similar techniques allow us to combine several threshold gates into a single threshold gate. ... Relative to oracles, this collapse cannot be extended to a larger number of queries."
19. **Fortnow, Reingold, Information and Computation 124(1):1–6 (1996)** (`S19`, `10.1006/inco.1996.0001`): "We extend their techniques to show that PP is closed under general polynomial-time truth-table reductions. We also show that PP is closed under constant-round truth-table reductions."
20. **Beigel, JCSS 42(1):87–116 (1991)** (`S20`): THEOREM 9 "There exists an oracle A such that NP^A ⊄ C_=P^A"; "Since NP ⊆ PP via a proof that relativizes, the oracle A in the preceding theorem has the property that PP^A ⊄ C_=P^A."
21. **Spakowski, Thakur, Tripathi, Information and Computation 200(1):62–78 (2005)** (`S21`): Theorem 4.10 "[Tarui, Green] There exists an oracle A such that BPP^A ⊄ P^{C_=P^A}"; Theorem 4.12 "There exists some oracle A such that for every complexity class C ∈ {BPP, BQP, Σ₂^p ∩ Π₂^p, AWPP, APP, C_=P, PP}, C^A contains a P^{C_=P^A}-immune set."
22. **Gharibian, Kamminga, ICALP 2024 / arXiv:2401.03943** (`S22`): "Stockmeyer showed [Sto83] that an FBPP machine making O(log n log log n) NP queries suffices to approximate the number of solutions within a constant multiplicative factor, and that at least Ω(log n) queries are required. This gap was closed by Chakraborty, Meel, and Vardi ... improved the upper bound to O(log n) queries."
23. **Chakraborty, Chakraborty, Kumar, Meel, ICALP 2023, LIPIcs 261:123** (`S23`): "Stockmeyer showed that under the above-mentioned query model, log n calls to an NP oracle are necessary and sufficient (for a fixed ε and δ)"; "the height of the tree (i.e., the number of NP calls) must be Ω(log n)"; Theorem 1.1 "For any ε, δ ∈ (0, 1), given a formula φ, computation of (ε, δ)-approximation of |sol(φ)| requires Ω̃(log n) queries to a SAT oracle."

## 4. Ranked "closest to a fix" shortlist

`transferable_fix.value = true` below means **a genuine positive restricted-model FIX component exists** — never a crossing (`CROSSES = 0`).

| Rank | Source | Exact restricted-model FIX component | Why it does NOT cross into our interface |
|---:|---|---|---|
| 1 | `S13` FFK 1994 | `g(x) = 1 − [f(x)]²` (exact equality→strict sign, zero slack), `PP = {gap_M > 0}`, `C_=P = {gap_M = 0}` | Needs a GapP/NTM path-count generator whose gap is `2·#SAT(C) − 2^(n−1)`, built from `code(D)`; that is C23 + C32 + C14 + Theorem 58.2 (`N = 2^n` full-read floor). Unrelativized normal form fails Green–Rothe fourth world (C37). |
| 2 | `S18` BRS 1991/1995 + `S19` Fortnow–Reingold 1996 | Exact sign-preserving aggregation of many majority/threshold predicates into one threshold gate / one PP query | Relativizing (Fortnow survey Thm 5.1) and BRS's own oracle ceiling; aggregates PP-oracle answers, not exact-equality answers into a half-line bit at `2^(n−1)` from `code(D)` (C1/C11/C37, C2/C5/C14). |
| 3 | `S17` Beigel 1994 | Collapse of `m` majority gates into one root majority gate with `2^{m^{O(1)}}` size, zero sign error | Input is an AC^0 majority circuit, not `code(D)`; relativizes (C1/C37); no additive `<1/2` guarantee at `2^(n−1)` (C2/C5/Theorem 58.2). |
| 4 | `S06`/`S07` Stockmeyer 1983 + pinned cslib-frontier Lean proof | Verified k-fold affine-hash estimator `estimator`, `levelYes`, `estimateOf`, `computableInPolyTimeWithOracle_estimator`; deterministic Sipser–Lautemann branch under `NP ⊆ P` | Multiplicative `1+1/q(n)` with `2^{-n}` failure, not additive `<1/2` sign-exact; SAT oracle ≠ `code(D)`; deterministic branch assumes `NP ⊆ P` (the very `hPP` target). C2/C5/C14/Theorem 58.2. |
| 5 | `S01` CLV 2019 + `S03` Göös–Harms–Riazanov 2025 | EQ ↔ GT oracle equivalence up to log factor; `D^Eq(GT_n) = O(log n)` binary search | C40 EqualityToOrderRequiresExponentialAnchorCover and C46: `log n` equality queries suffice only over an `n`-bit order domain, not over the `2^n`-sized `#SAT` count range; communication currency ≠ `[actions]` on `code(D)` (Fig 12 :125). |
| 6 | `S10` VV 1986 + `S11` MVV 1987 (with `S12` barrier) | GF[2] / min-weight randomized multiplicity-to-unique isolation | Randomized, `Ω(1/n)` single-restriction success; `S12` proves `>2/3` isolation ⇒ `NP ⊆ P/poly`; never yields exact `#SAT` equality or tie decider (C2/C4/C5/C6/C13/C14). |

**Honest verdict on inhabitation:** **NO real, named, existing or solved problem supplies an inhabitant for any of `hAbs : ValiantReceiptAbsence36`, `hPP : PEqNP40 → PPEqP43`, `ExactEqualityFromCode56`, or `thresholdComparisonEQ49`.** Every positive result above lives in a distinct currency (two-party communication bits/queries, NP/SAT decision queries with multiplicative approximation, randomized reduction, GapP/NTM path counts, constant-depth majority circuits, GF[2]/weighted isolation, finite field / algebraic identity testing) and fails at least one load-bearing constraint among C1, C2, C5, C14, C23, C32, C37, C40, C46, and Theorem 58.2. The negative results (`S14`, `S15`, `S16`, `S20`, `S21`, `S03`, `S04`, `S05`) *strengthen* the case that no relativizing or proxy-based transplant exists: `S21` Theorem 4.12 falsifies the relativized lift of `thresholdComparisonEQ49` outright. `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` for all 23 rows; `CROSSES = 0`; `EXIT=0` kernel receipts produced here = 0. No unconditional `P = NP` or `P ≠ NP` claim is made.

## 5. ALL-FIGURES COMPLIANCE (16 rows, verbatim line + independent application)

| Figure (verbatim line) | Independent application in `solved_problems_96` |
|---|---|
| Fig 1 :3 "Everything here either produces a residual or consumes the library." | Each of the 23 opened sources either produces a booked residual (exact failing term / currency mismatch) or consumes an already-named in-repo atom (`C1..C48`, Theorem 58.2, S1/S2/Green–Rothe); none produces a ground for the four open targets. |
| Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The eight equality-oracle communication separations (`S01`–`S04`, `S05`) and the six exact-counting oracle separations (`S14`, `S15`, `S16`, `S20`, `S21`) are each counted as ONE evidence pool per typed shape, never 23 independent crossings; citation counts are search-grade only ([B]). |
| Fig 3 :19 "Optimising a link that already works cannot rescue one that does not." | Tightening Stockmeyer's `O(log n log log n)` to `O(log n)` queries (`S22`, `S23`) improves a working approximate link but cannot rescue the broken link from multiplicative `1+1/q` to additive `<1/2` exact sign at `2^(n−1)` (C2/C5). |
| Fig 4 :22 "Only methods cross up. Only head starts come down." | The comparison method (open → quote → effect-term map → C_i barrier) crosses up into the ledger; a published paper's authority or a library's formalization of approximation is a head start, never a kernel receipt for `hPP`/`ExactEqualityFromCode56`. |
| Fig 5 :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | `REACHABILITY = 0` on all four targets stops the mint for all 23 sources; failures are booked verbatim rather than tolerances widened ([A]). |
| Fig 6 :21 "MINT composes inside the closure and can never add an atom." | `closure(Gamma_solved_96)` is declared in §0; every source is mapped onto already-named interface atoms; `CROSSES = 0`, 0 atoms imported, 0 Lean builds. |
| Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | `solved_problems_96` differs from `translate_95` by opening 23 external primary sources to test whether the typed shapes are already inhabited in the published literature; it matches the residual `C2/C14/C37/Theorem 58.2` surfaced there. |
| Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." | Reading 23 solved problems, including a kernel-checked formalization of Stockmeyer (`S07`), leaves `closure(Gamma_solved_96)` unchanged; no new constraint or atom minted. |
| Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Search hits, h-index, citation counts and [B] fractional coverage are filters for which sources to open; only exact quoted theorem statements checked against `file:line` anchors and C_i decide the verdict (and they decide `CROSSES = 0`). |
| Fig 10 :47 "a convention that decides an outcome has stopped being one" | The ledger's field `transferable_fix.value = true` is a declared convention marking restricted-model positive constructions; it cannot decide `PPEqP43` or `ExactEqualityFromCode56`, and every `true` row carries its non-crossing exact part. |
| Fig 11 :43 "The habitat is enumerated, never composed." | Habitat = the 23 enumerated opened sources `S01`–`S23` + pinned in-repo `FrontierTierC45..49` / `FrontierTranslation95.lean` / C1..C48 / Theorem 58.2; no hypothetical external frame is composed into the ledger. |
| Fig 12 :125 "A composition costs in two currencies, and they do not add." | `[bits]`, `[actions]`, `[count]`, `[precision]` are held apart from `[communication bits]`, `[oracle queries]`, `[sample height]`, `[gamma_2 norm]`, `[perceptron order]`, `[random bits]`; no bits-actions sum, no query-to-actions conversion rate, and no Monty-Hall fractional coverage promoted to proof ([B]). |
| Fig 13 :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" | The 23 sources exhaust the reachable published effect shapes for SHAPE-1/2/3 encountered in this room; `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape`, `ExactEqualityDecider`, `CountLevelNegation67`, `thresholdComparisonEQ49` remain the reachable typed targets and are all uninhabited here. |
| Fig 14 :90 "A frame cannot score itself with a quantity it also produces." | The room's own source selection cannot certify its own verdict; only the quoted published statements read against the fixed C_i/Theorem 58.2/Shadow anchors do, and they return `CROSSES = 0`. |
| Operators :70 "a refutation is a negation, which is why a vocabulary without it can only accumulate" | Negative separations (`S14` `BPP^A ⊄ P^{C_=P^A}`, `S21` `PP^A`-immunity, `S16` `P^{NP^A} ⊄ PP^A`, `S12` isolation barrier, `S05` `THR∘MAJ` lower bound) are entered as explicit negations/barriers, not as accumulated positive evidence; unreachable pages are booked as refusals. |
| Symbols :104-106 "Whatever settles the question and does not change its answer because of what any frame thinks. It is not a frame and has no vantage to update from. Not in the library; the loop cannot modify it." | The ground = the verbatim quoted theorems plus the in-repo pinned `file:line` constraints (C1..C48, Theorem 58.2 :184-192, `FrontierTranslation95.lean`, S1/S2/Green–Rothe shadows); it does not move when any published frame pushes on it. |

All 16 figures are upheld simultaneously; where a line governs only the reading and not an empirical quantity (Fig 4 :22 on method-vs-head-start), that limit is stated rather than strained. No `NO-LINE-GOVERNS` row is fabricated. **Explicit figure silence:** no figure line governs whether an unexamined external published theorem outside `closure(Gamma_solved_96)` could inhabit one of the four targets, or the truth of `P = NP` / `#3SAT ∉ FP`; those are gaps for the Ground Maintainer, not licences to assert existence or impossibility.

## 6. Guard, shape rule and five-failures audit

- **Guard:** `SUPPORT × REACHABILITY × NOVELTY` applied per opened source: `SUPPORT = 1` (real, named, published/formal source with exact quote), `NOVELTY = 1` relative to `atoms(Gamma)` for the comparison (duplicate evidence pools explicitly carved under Fig 2 :40), `REACHABILITY = 0` on `hAbs`, `hPP`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49` ⇒ `0` for all 23. Fixed budget `<= 600 s`, **0 Lean builds**, **0 git commands**, **0 edits to existing files**, `REMAINING_TASKS.md` untouched, no `REMAINING_TASKS.md` touch. [A] tolerance fixed before the first source opened, no re-widening; unreachable pages booked honestly. [B] Monty-Hall fractional coverage and search-index ranking remain search diagnostics only. [C] `UNBUNDLE` (four target slots, two independent error families: C2/C5 sign-exactness vs C14/C37 code-level non-relativization) and `IMPORT` (does the source's exact quoted effect term cross?) are two independent moves, neither a proof attempt (Fig 9 :54-57). [D] closure declared formally per room in §0.
- **Shape rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Field/model vocabulary is free across the 23 sources; the required **shape** is fixed: granularity 1, zero additive slack, half-width `< 1/2` at `2^(n−1)`, fixed degree `k`, separate currencies, C1..C229, Theorem 58.2 and S1/S2/Green–Rothe shadow survival. `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`: a source's affinity to counting is not a typed priced bond, and `+`, `∥`, `≡`, `→`, `⇒`, `−`, `⋛` are not interchangeable (Fig 12 :46).

**Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415; Fig 2 :40):**

1. **Rooms that rename a closure.** No prior room or mechanism is re-run: C1..C229, P1–P10, Theorem 58.2/Cor 58.3, S1/S2/Green–Rothe worlds and the 16 verbatim rows are imported anchors. New work = opening 23 primary sources and mapping exact quotes to effect shapes and failing terms; no banked constraint renumbered or re-derived.
2. **The anchor read too narrowly.** Four grades kept distinct: published theorem statement = elementary/theorem grade (quoted verbatim, with authors/venue/year/URL); in-repo `file:line` + `EXIT=0` trio-only axioms + `0 sorryAx` = formal grade (quoted from already-certified files, 0 new builds); search-index citations/h-indices and [B] fractional coverage = filter/search grade; [A]–[D] and `REMAINING_TASKS.md` = verbatim user-word grade. No external paper treated as a kernel receipt.
3. **Inert vocabulary.** Every operative term (`SHAPE-1/2/3`, `transferable_fix.value`, `blocking_term`, `c_refs`, `closure(Gamma_solved_96)`) names a declared shape, constraint or status and decides a table cell; model-local causes (fingerprints, perceptron weights, totally real number fields, Tutte determinants, blocky covers) are confined to `model`/`currency` and explicitly marked effect-term-only (Fig 6 :30).
4. **Pricing that is descriptive.** `[bits]`, `[actions]`, `[count]`, `[precision]` are never summed, and external model currencies are kept separate; `HOURS` (≤600 s records-only) is stated separately from what the 23 quotes tell us (Fig 12 :125-126).
5. **Repetition as traction.** Duplicate evidence pools (8 EQ-oracle communication sources, 6 exact-counting oracle sources, 2 Stockmeyer formalization/primary rows) are carved under Fig 2 :40 rather than counted as independent crossings; attribution corrections are reported verbatim. `CROSSES = 0`.

## 7. Deliverables and final receipt

- Machine-readable ledger: `papers/solved_problems_matching_shapes_96.json` (23 entries; 8 with `transferable_fix.value = true` restricted-model FIX components; every entry has `authors, title, venue, year, url, quote, model, currency, shape_match, what_is_solved, transferable_fix {value, exact_part}, blocking_term, c_refs`).
- This paper: `papers/solved_problems_matching_shapes_96.md`.
- **Opened sources: 23.** **Kernel receipts produced here: 0.** **Lean builds: 0.** **Git commands: 0.** **Edits to existing files: 0.** **`REMAINING_TASKS.md` untouched.** **`CROSSES = 0`.**
- **Closest-to-fix verdict:** the strongest genuine restricted-model FIX components to build on are (1) FFK's exact equality→sign polynomial `g(x) = 1 − [f(x)]²` in GapP currency (`S13`), (2) BRS / Fortnow–Reingold exact sign aggregation of multiple majority predicates (`S18`, `S19`), and (3) Stockmeyer's kernel-verified k-fold affine-hash estimator (`S06`, `S07`). Each solves a real named problem in its own model; **none crosses into the polynomial-time exact code-level interface**, and **none inhabits `hAbs`, `hPP`, `ExactEqualityFromCode56`, or `thresholdComparisonEQ49`**. No unconditional `P = NP` or `P ≠ NP` claim.
