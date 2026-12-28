# Circuit angle and relativization: the exact boolean-circuit form of `PEqNP40 → PPEqP43`

MODE: grounded. RECORDS-ONLY ROOM. No `.lean` file is edited, no Lean build is launched, and no kernel receipt is produced by this report.

DECIDES: if the boolean-circuit formulation of `PEqNP40 → PPEqP43` is a uniform decision-to-counting implication over `CircuitSAT` and `CircuitThreshold`, then audit each non-relativizing receipt in `closure(Γ)` for a typed bond from CircuitSAT decision to exact counting or majority; if none carries that bond, then record the named failing term for each and name the required non-relativizing ingredient (upper-bound decision-to-counting, not a restricted-class lower bound) - DOES NOT CROSS for all candidates, so no new room on the same closure.
HOURS: records-only, 0 compile attempts, 0 wrapper calls; reading and cross-checking of in-repo Lean headers and pinned cslib files; no sliderule consumed and no refusal booked ([A]).
PRIOR CASE: `tierc_40` (`c445c46b`, `MissingSharpCountToPNeNP40`), `tierc_42` (`50d8329c`, `pp_eq_p_imp_sharpP_eq_FP42`), `tierc_43` (`e6417d03`, `sharpPEqFP43_imp_pPEqP43` + `PEqNP_imp_PPEqP43` booked), `mint_153` (`3a4d9136`, CTW frontier link), `tierc_44` (`cb524cd3`, cslib API inventory); `_pdf_scan/SCAN_NOTES.md` (Arora-Barak Exercise 17.5, PDF p.386).
ANALOGUE: a universal key that opens one lock (a poly-time CircuitSAT decider) is not thereby a scale that weighs the contents of the lock (an exact `#CircuitSAT` count or its majority bit); approximation gives a coarse weighing, not the exact bit that tips a balance at the halfway mark. Actors: decider / counter / verifier. Currency: actions (time) for the decider, description bits for the circuit, additive precision for the count. Anchor: the kernel receipt for formal statements and the published theorem statement for barrier arguments.
LIMIT: at `10^6` loops or one year of lifetime, no amount of recomposition inside `closure(Γ)` adds the missing decision-to-counting bond; only an IMPORT of a non-relativizing upper-bound theorem can move that wall (Fig 6 :21-22, Fig 8 :32).

## 0. Sliderule, tolerance, and Monty-Hall booking ([A], [B])

- Fixed before the room: records-only, 0 compile attempts, no tolerance widened, no refusal booked. Monty-Hall fractional coverage was used as search only (which candidate receipts exist in `closure(Γ)`) and is not a proof obligation.
- Two independent moves ([C]): UNBUNDLE (six single questions, each with its own verdict and exact failing term, section 2) and IMPORT-OR-ABSENCE (each candidate receipt is checked for a typed bond from CircuitSAT decision to exact counting; absence of that bond is booked per receipt, never promoted to an impossibility proof).
- Before-room closure declaration ([D]): `closure(Γ)` = in-repo TierC up to `FrontierTierC42` (inclusive) + TierB CLOSED at `3a4d9136` (`mint_153`) + cslib-frontier at pinned rev `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared as a formal condition per room; the universe outside it is unclosed. Formally this is the conjunction of `TierC42.ClosureGamma42` with `TierC40.closureGamma40` and the `mint_153` transfer. No new axiom, no new atom, no `P = NP` or `P != NP` claim.

## 1. Anchor currency (five named failures rule ii)

- Formal in-repo statements are anchored to kernel receipts: `tierc_40` (`c445c46b`), `tierc_42` (`50d8329c`), `tierc_43` (`e6417d03`), `mint_153` (`3a4d9136`), `tierc_44` (`cb524cd3`). All are EXIT=0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`.
- cslib theorem statements are anchored to the exact named declarations at pinned rev `4e305867...` (quoted by module path and declaration name below). They are published/library statements, not receipts minted in this room.
- Oracle-separation and textbook barrier statements are anchored to published theorem statements (Baker-Gill-Solovay 1975, Beigel 1994, Aaronson's BQP/PH discussion, Arora-Barak Exercise 17.5 p.386 and Lemma 17.7 p.371). No kernel term is demanded for an informal barrier argument, and no citation is promoted to a kernel receipt. Where the room's phrasing disagrees with the published statement, the disagreement is reported, never averaged (section 5).

## 2. Unbundling the compound question ([C])

The room's single question is compound: it mixes one formal translation task, three receipt audits, one oracle-barrier question, and one ingredient question. Unbundled into six single questions, routed explicitly:

| ID | Single question | Route |
|---|---|---|
| Q1 | What is the exact boolean-circuit formulation of `PEqNP40 → PPEqP43` in in-repo language? | TRANSFERRED from `tierc_40`, `tierc_42`, `tierc_43`, pinned cslib `CircuitSAT` / `SatCount` / `CountingSAT` |
| Q2 | Does `mint_153` (CTW depth-2 THR o THR frontier link) cross it? | NOVEL audit, refused on named failing terms |
| Q3 | Do Razborov-Smolensky / Hastad ACC^0 cslib receipts cross it? | NOVEL audit, refused on named failing terms |
| Q4 | Does the Williams-style algorithmic method cross it? | BROKEN, rebinding: lower-bound direction vs upper-bound direction |
| Q5 | Does an oracle `P^A = NP^A, PP^A != P^A` relativize the circuit phrasing too? | OUTWARD / published barrier statement, with attribution disagreement reported |
| Q6 | What specific non-relativizing ingredient is required to cross the gap? | SHAPE AS ANSWER (Fig 5 :65-66), named type, not inhabited |

Auxiliary candidate receipts `SharpP.exists_deterministic_approxCount_of_NP_subset_P` (cslib Stockmeyer), `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42`, and `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` are audited in the same table because each is a plausible near-miss in `closure(Γ)`.

## 3. Domain census (before any figure line)

**R**, the residual of this room, by arity / symmetry / scale (Fig 9 :22, :27-28):
- Arity 3: a decision algorithm for boolean circuits (`CircuitSAT`), an exact counting or majority algorithm for the same circuits (`CircuitThreshold` / `MajCircuitSAT`), and a proof bond converting the first into the second. Symmetry: the two algorithms are not interchangeable (one is a filter over satisfiability, the other is a verdict over count thresholds; Fig 9 :60). Scale: uniform polynomial-time computation, not fixed-depth circuit families and not exponential-time uniform classes.

One line per domain (actors / currency / anchor):
- **Decision class domain**: actors = `P enc`, `NP enc`, `PP enc` (`enc : α ↪ List Bool`); currency = polynomial time on `enc`-encoded inputs; anchor = `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP43`.
- **Boolean-circuit domain**: actors = `Circuit signature n 1`, `satCount`, `encCircuit 1`; currency = description bits (`encCircuit 1` length) separate from evaluation actions (`poly-time`); anchor = `Cslib.Complexity.CircuitSAT_npComplete`, `Cslib.Circuits.Circuit.satCount`.
- **Restricted-circuit / algorithmic-method domain**: actors = `XorThrThr2`, `RealAccThrCircuit`, `AC0Mod`, `Unbounded.extSignature`; currency = depth, size, degree, seed/advice count; anchor = `mint_153`, `Smolensky.modGate_notMem_AC0Mod`, `Unbounded.two_pow_le_size_of_computes_parity`, `not_forall_NQuasiP_mem_ACC0Thr`.
- **Oracle / barrier domain**: actors = oracle Turing machines and relativized classes `P^A`, `NP^A`, `PP^A`; currency = oracle queries plus time; anchor = published oracle separation statements (section 5).

Partition or union: UNION with a named compound. `PEqNP40 → PPEqP43` sits at the intersection of the decision-class domain and the boolean-circuit domain (Fig 9 :54-58); the restricted-circuit results sit in a third domain whose overlap with the compound is only surface vocabulary ("circuit"), not shared currency or anchor.

Dependency order (Fig 3 :20-21): cslib circuit/counting definitions -> in-repo class equalities (`PEqNP40`, `PPEqP43`) -> exact circuit phrasing (Q1) -> receipt audit (Q2-Q4) -> relativization of that phrasing (Q5) -> required ingredient (Q6). A reading taken below the break (e.g. auditing ACC^0 lower bounds before fixing the circuit phrasing) is a reading of nothing (Fig 3 :22-23).

## 4. Q1: exact boolean-circuit formulation in in-repo language

### 4.1 In-repo formal statements (kernel receipts, quoted by name)

From `lean/FrontierTierC40.lean` (`TierC40`):
```
def PEqNP40 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc
```
with `cookLevin_PEqNP40_iff_encCNF : PEqNP40 ↔ P encCNF = NP encCNF` and `sharpPSubsetFP40_imp_pEqNP40 : SharpPSubsetFP40 → PEqNP40`.

From `lean/FrontierTierC43.lean` (`TierC43`):
```
def PPEqP43 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), PP enc = P enc

def PEqNP_imp_PPEqP43 : Prop :=
  TierC40.PEqNP40 → PPEqP43
```
`PEqNP_imp_PPEqP43` is the single open leg, never inhabited. `tierc_43` proved `sharpPEqFP43_imp_pPEqP43 : SharpPEqFP43 → PPEqP43` and `missingSharpCount43_imp_pEqNP_imp_pPEqP43 : MissingSharpCountToPNeNP40 → PEqNP_imp_PPEqP43`.

From `lean/FrontierTierC42.lean` (`TierC42`, `50d8329c`):
```
def PEqPP42 : Prop := ∀ {β : Type} (encβ : β ↪ List Bool), PP encβ = P encβ
def SharpPEqFP42 : Prop := ∀ {α : Type} (enc : α ↪ List Bool), SharpP enc = FP enc
theorem pp_eq_p_imp_sharpP_eq_FP42 (hPP : PEqPP42) : SharpPEqFP42
```
so `PPHubConverse43 := PPEqP43 → SharpPEqFP43` is discharged, and `PEqNP_imp_PPEqP43 ↔ MissingSharpCountToPNeNP40` holds modulo that named condition (`pEqNP_imp_pPEqP43_iff_missingSharpCount43`).

### 4.2 Pinned cslib circuit atoms (exact declarations at rev `4e305867...`)

- `Cslib.Circuits.Circuit.satCount {n} (c : Circuit σ n 1) (I : Interpretation σ Bool) : ℕ := (Finset.univ.filter fun x : Fin n → Bool => c.eval I x 0 = true).card` (`Computability/Circuit/SatCount.lean`, line 57).
- `Cslib.Complexity.CircuitSAT : Set (Σ n, Circuit signature n 1) := {c | ∃ x : BitString c.1, c.2.eval interpretation x 0 = true}` with encoding `Cslib.Circuits.Boolean.encCircuit 1` (`Computability/Complexity/Problems/CircuitSAT.lean`, lines 92-93), `CircuitSAT.verifier` (line 110), `CircuitSAT_npComplete` (line 418), and `SAT.polyTimeReducible_CircuitSAT` (line 406).
- `Cslib.Complexity.MAJSAT : Set (CNF ℕ) := {φ | 2 ^ φ.vars.toFinset.card < 2 * SharpSAT φ}` and `Cslib.Complexity.SharpSATAtLeast : Set SharpSATTarget := {x | x.target ≤ SharpSAT x.formula}`, with `MAJSAT_ppComplete`, `SharpSATAtLeast_ppComplete` (`Computability/Complexity/Problems/CountingSAT.lean`, lines 118, 135, 76-81).
- `Cslib.Complexity.mem_PP_iff_exists_SharpP : A ∈ PP enc ↔ ∃ f ∈ SharpP enc, ∃ q, ∀ a, a ∈ A ↔ 2 ^ q.eval (enc a).length < 2 * f a` (`Classes/PP/Characterization.lean`, line 131), `exists_SharpP_testBit_of_mem_PP` (`Classes/PP/Bit.lean`, line 53), `setOf_le_mem_PP` (`Classes/Oracle/PP.lean`, line 162).
- Multiplicity-exact circuit-to-CNF compiler: `Cslib.Circuits.Frontier.Compiler.acceptCount_eq_two_pow_freeShift_mul_modelCount` (`Computability/Circuit/Frontier/Compiler/CNF.lean`, line 444), used in `CircuitCounting.lean` for exact counting across `2 ^ freeShift`.

### 4.3 The exact boolean-circuit statement (in-language definition, no new `.lean` file)

Write `c` for a single-output De Morgan circuit `Σ n, Circuit signature n 1`. Define in the report's in-repo vocabulary:
- `sharpCircuitSat (c) := c.2.satCount interpretation` (the number of `2 ^ c.1` inputs on which `c.2.eval interpretation x 0 = true`).
- `CircuitThreshold := {p : (Σ n, Circuit signature n 1) × ℕ | p.2 ≤ sharpCircuitSat p.1}` at encoding `encProd (encCircuit 1) encNat`.
- `MajCircuitSAT := {c | 2 ^ c.1 < 2 * sharpCircuitSat c}` (strict majority of all `2 ^ c.1` assignments accept) at encoding `encCircuit 1`.

Then the exact boolean-circuit formulation of `PEqNP40 → PPEqP43` is:

> **`CircuitSAT ∈ P (encCircuit 1)` implies `CircuitThreshold ∈ P (encProd (encCircuit 1) encNat)`, equivalently `MajCircuitSAT ∈ P (encCircuit 1)`; and by `tierc_42`, further implies `(fun c => sharpCircuitSat c) ∈ FP (encCircuit 1)`.**

Equivalence with the class form, item by item:
1. `PEqNP40 ↔ CircuitSAT ∈ P (encCircuit 1)`: `cookLevin_PEqNP40_iff_encCNF` globalizes `P = NP` from `encCNF`, and `CircuitSAT_npComplete` + `SAT.polyTimeReducible_CircuitSAT` move the complete problem from CNF-SAT to `CircuitSAT` with uniform polynomial-time reductions.
2. `PPEqP43 ↔ CircuitThreshold ∈ P (encProd (encCircuit 1) encNat)`: one direction is `mem_PP_iff_exists_SharpP` / `setOf_le_mem_PP` applied to `sharpCircuitSat`; the reverse direction is PP-hardness of `SharpSATAtLeast` / `MAJSAT` composed with the multiplicity-exact circuit/CNF compiler (`acceptCount_eq_two_pow_freeShift_mul_modelCount`), plus PP closure under polynomial-time many-one reductions (precomposition in `mem_PP_iff_exists_SharpP`). This globalizes from the complete encoding to arbitrary `enc` the same way Cook-Levin globalizes NP.
3. The single decision-to-counting bond is exactly `MissingSharpCountToPNeNP40 ≡ (PEqNP40 → SharpPSubsetFP40)` (`FrontierTierC40.missing_iff_PEqNP_imp_sharpPSubset40`), which by `tierc_42`'s `pp_eq_p_imp_sharpP_eq_FP42` is equivalent (modulo the named condition `PPHubConverse43` inside this room's declared closure) to `PEqNP_imp_PPEqP43`. Sibling room `tierc_45` (`fe993b22`, landed outside this room's declared closure) discharged the unconditional kernel equivalence `missing_iff_PEqNP_imp_PPEqP45`; this report keeps its declared closure unchanged and imports only that receipt's statement, not a new proof term. Arora-Barak Exercise 17.5 (PDF p.386) states verbatim: "**Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time.**"

Status of this equivalence: an in-language derivation assembled from named cslib receipts and kernel-checked TierC equalities, **not** a new kernel receipt (no `.lean` file edited, no build run). The statement of `PEqNP_imp_PPEqP43` itself remains uninhabited in `closure(Γ)`.

### 4.4 Why decision does not obviously yield majority in circuit terms

`P = NP` gives polynomial-time search by SAT self-reducibility (fix one input bit at a time and ask a decision query), hence a satisfying assignment of `c`. It does not give `sharpCircuitSat c`: binary search for `k ≤ sharpCircuitSat c` requires a decision oracle for the threshold language `CircuitThreshold`, which is PP-complete, not NP-complete. Reducing `CircuitThreshold` to `CircuitSAT` by a polynomial-time many-one map would put `PP ⊆ NP ⊆ P` under `P = NP`; such a reduction is not known and is oracle-separable (section 5). Self-reducibility counts branches, not solutions; branching on all assignments is exponential.

## 5. Q2-Q4: named verdict for every candidate non-relativizing receipt

**CROSSES: NONE in `closure(Γ)`.** Every named candidate is **DOES NOT CROSS**, with its exact failing term. Receipt grades are kept separate: K = kernel receipt (EXIT=0, trio, 0 `sorryAx`), L = published/library theorem statement at pinned cslib rev, B = published barrier/textbook statement, S = in-repo conditional skeleton (not a theorem).

| # | Candidate receipt | Grade | Verdict | Exact failing term |
|---|---|---|---|---|
| C1 | `mint_153`: `ctwUnconditionalFrontierTransfer153`, `frontierShapeInstantiation153`, `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`, `Mint30.CAPP_ThrThr_depth2_boundedOut ε W0` (CTW depth-2 THR o THR link) | K + L | **DOES NOT CROSS** | Circuit class `XorThrThr2 n h` with `BoundedOutWeightCircuit C W0` instead of arbitrary `Circuit signature n 1`; conclusion is a randomized `card/Rr ≥ 1 - errProb n` approximation over seeds with advice, not an exact deterministic `MajCircuitSAT` decider; no typed bond from `CircuitSAT ∈ P (encCircuit 1)` to `CircuitThreshold ∈ P (encProd (encCircuit 1) encNat)` |
| C2 | `Cslib.Circuits.Boolean.Smolensky.{modGate_notMem_AC0Mod, compl_modGate_notMem_AC0Mod, parity_notMem_AC0Mod}` (Razborov-Smolensky) | L | **DOES NOT CROSS** | Lower bound for constant-depth `AC^0[q]` against `MOD_p` (`p != q` primes); `Circuit signature n 1` with polynomial size and unbounded depth is outside `AC^0[q]`, and a lower bound against a subclass yields no upper bound for `PP` or `#P` under `P = NP` |
| C3 | `Cslib.Circuits.Boolean.Unbounded.two_pow_le_size_of_computes_parity`, `...two_pow_le_size_of_formula_computes_parity` (Hastad); `Hastad.{Sharp, AverageCase, ParityCorrelation}` | L | **DOES NOT CROSS** | Size-depth tradeoff `n < s (16 s + 1)^d` for constant-depth unbounded-fan-in circuits computing parity; same class mismatch as C2, plus conclusion is a lower bound on size, not a counting algorithm |
| C4 | `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr` / `not_forall_NQuasiP_quasiPoly_ACC0Thr`; `exists_accThrSAT_decider` (Murray-Williams, Williams algorithmic method in cslib) | L | **DOES NOT CROSS** | `NQuasiP ⊄ ACC^0 ∘ THR` (or `NEXP ⊄ ACC^0` lineage): lower bound for a large uniform class against `ACC^0[m] ∘ THR`, driven by a faster-than-brute-force SAT algorithm for that restricted class. Its input is not `PEqNP40` and its output is not `CircuitThreshold ∈ P`; it never converts decision-SAT speedup into exact counting |
| C5 | In-repo Williams skeletons: `BridgeInstShadow.WilliamsTransferHyp`, `BridgeInstShadow.williams_conditional`, `BridgeEquivShadow.WilliamsSepTransferHyp`, `FastSatShadow`, `SepACC0Thr` | S | **DOES NOT CROSS** | CONDITIONAL/INVENTED-SKELETON: transfer is a named hypothesis field, never inhabited; `BridgeInstShadow.lean` :82-85 records "NO-CONCRETE-CONTENT for ACC0/P-poly restriction; the Williams implication is a labelled CONDITIONAL skeleton"; `GAP_CIRCUIT_TM_GROUNDING` (:79) remains open |
| C6 | cslib Stockmeyer under `NP ⊆ P`: `SharpP.exists_approxCount_SAT`, `SharpP.exists_approx_of_NP_subset_P`, `SharpP.exists_deterministic_approxCount_of_NP_subset_P`, `SharpP.exists_deterministic_approx_of_NP_subset_P` (`Classes/SharpP/ApproximateCounting.lean`, lines 775, 815, 848, 874) | L | **DOES NOT CROSS** | Multiplicative precision `|E - f(a)| ≤ f(a)/q(n)` (deterministic factor `1 + 1/q(n)` under `P = NP`), which is relative error, not additive error `< 1`. Deciding `2 ^ c.1 < 2 * sharpCircuitSat c` or `k ≤ sharpCircuitSat c` requires exact high-order/threshold bit; when `sharpCircuitSat c ≈ 2^(n-1)`, an error of `sharpCircuitSat c / q(n)` is exponentially larger than 1 and cannot resolve the threshold. This receipt is relativizing (NP oracle queries), hence cannot cross a relativized barrier anyway |
| C7 | `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` (`tierc_42`, `50d8329c`) | K | **DOES NOT CROSS** | Hypothesis is `PEqPP42` itself: binary search over `{x : α × ℕ | x.2 ≤ f x.1} ∈ P (encProd enc encNat)` obtained from `setOf_le_mem_PP`. It consumes `PPEqP43`, it does not produce it |
| C8 | `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` (`tierc_43`, `e6417d03`) | K | **DOES NOT CROSS** | Antecedent is `SharpPEqFP43` (`#P = FP`), which is strictly stronger than `PEqNP40` in the current state of the art; direction is `#P = FP ⇒ PP = P`, not `P = NP ⇒ PP = P` |
| C9 | `FrontierTierC40.sharpPSubsetFP40_imp_pEqNP40` (`tierc_40`, `c445c46b`) | K | **DOES NOT CROSS** | Wrong direction (`#P = FP ⇒ P = NP` via Toda + `PWithSharpPOracle_subset_P_of_SharpP_subset`); the converse is `MissingSharpCountToPNeNP40` |

Receipt-specific notes on C1 and C4:
- C1 is genuinely non-relativizing in the *lower-bound/algorithmic-structure* sense: CTW's Lemma 5.1 (`eventually_exists_oneHotSum_listApprox`) and the Mint152 unary-to-binary gate lift inspect low-degree structure of a specific circuit representation and are not derivable by black-box diagonalization. That is exactly why it is worth auditing here. But its typed target is `Mint152.FrontierLinkRequirement152 ε W0` over `XorThrThr2`, and its guarantee is a probability-over-seeds approximation with `errProb n → 0` and bounded output weights `W0`; it is neither uniform over all `Circuit signature n 1` nor exact. It supplies no bond to `PP` or `SharpP`.
- C4's cslib form (`exists_accThrSAT_decider`, `not_forall_NQuasiP_mem_ACC0Thr`) is the strongest non-relativizing circuit statement in `closure(Γ)`. It is a *lower bound* obtained from an *upper bound on a restricted class*, via the easy-witness lemma and nondeterministic time hierarchy. Our open leg needs an *upper bound on a general counting problem* from an *upper bound on general decision*. The two are dual in vocabulary and opposite in direction (Fig 14 :3, :58).

## 6. Q5: the oracle question, with attribution disagreement reported

### 6.1 Attribution disagreement (report it, never average)

The canonical Baker-Gill-Solovay (1975) oracle for `P^A = NP^A` is a PSPACE-complete (or EXP-complete) oracle such as TQBF. Relative to that oracle, `NP^A ⊆ PSPACE^A = PSPACE = P^A`, and **also** `PP^A ⊆ PSPACE^A = PSPACE = P^A`, because `PP ⊆ PSPACE` relativizes. Hence the canonical BGS collapse oracle satisfies `PP^A = P^A` and does **not** witness `PP^A != P^A`. The room's phrase "the Baker-Gill-Solovay oracle `P^A = NP^A, PP^A != P^A`" conflates two different oracle constructions.

The statement `∃ A, P^A = NP^A and PP^A != P^A` is a distinct, standard folklore oracle construction (not BGS 1975's collapse oracle): start with an oracle encoding exponentially large MAJORITY instances that separates `PP^A` from `PH^A` via the Håstad/Yao `AC^0` parity lower bound (Aaronson, "BQP and the Polynomial Hierarchy", §7, notes "oracles A relative to which PP^A ⊄ PH^A"; cf. Green 1990/1991 for `⊕P^A ⊄ PP^{PH^A}` and Beigel 1994 for `P^{NP} ⊄ PP`), then add a staggered PH-collapse outer layer so `P^B = NP^B = PH^B = PH^A` while `PP^B` still contains the majority language (construction sketch: cstheory.stackexchange.com/q/17093). Grade: published/folklore barrier statement, **no kernel receipt**; the attribution is corrected here rather than averaged.

### 6.2 Does the barrier relativize the circuit phrasing too? YES.

Relativize the machine-based definitions to a fixed oracle `A`: `P^A`, `NP^A`, `PP^A` are defined by `A`-oracle Turing machines, `CircuitSAT^A` is the `NP^A`-complete satisfiability problem for circuits whose evaluation calls `A` (equivalently, the `A`-verifier accept-language of the cslib `CircuitSAT.verifier` shape), and `CircuitThreshold^A := {p | p.2 ≤ acceptCount(V^A, p.1)}` with `V^A` a polynomial-time `A`-oracle verifier is `PP^A`-complete via the relativized `mem_PP_iff_exists_SharpP` / `setOf_le_mem_PP`. The relativized circuit implication is exactly:

> `CircuitSAT^A ∈ P^A` implies `CircuitThreshold^A ∈ P^A` (equivalently `MajCircuitSAT^A ∈ P^A`).

In the oracle world with `P^A = NP^A` and `PP^A != P^A`, the antecedent holds (`CircuitSAT^A ∈ NP^A = P^A`) and the consequent fails (`CircuitThreshold^A ∈ PP^A \ P^A`). Therefore **the boolean-circuit phrasing is oracle-separable too**: any proof of it that treats the `CircuitSAT` algorithm as a black box, using only relativizing simulation and diagonalization, fails in that world.

Two sharp corroborating separations at the same grade:
- Beigel 1994, "Perceptrons, PP, and the Polynomial Hierarchy" (Computational Complexity 4:339-349): an oracle relative to which `P^{NP} ⊄ PP`. Even polynomially many NP-oracle queries cannot decide PP relativizingly, so no black-box search-to-count reduction can prove `PEqNP40 → PPEqP43`.
- Arora-Barak Exercise 17.5 (PDF p.386): under `NP = P`, only randomized/deterministic **approximate** counting is known; the note explicitly says exact #P computation is unknown.

Subtlety recorded, not strained: nonuniform circuit classes (`P/poly`, `SIZE[n^k]`) have oracle-gate semantics that do not coincide with uniform `P^A` oracle machines. Our formulation is uniform (machine-based `P`, `NP`, `PP` phrased through complete circuit problems, per `PEqNP40` and `PPEqP43`), so the relativization barrier applies at exactly the level where the open leg lives. No strain is needed.

## 7. Q6: the specific non-relativizing ingredient required

Required type, stated as a shape (Fig 5 :65-66), not claimed to exist:

> A non-relativizing **upper-bound** bond from polynomial-time CircuitSAT decision to exact `#CircuitSAT` / majority computation, valid for arbitrary polynomial-size boolean circuits: formally a proof of `PEqNP40 → SharpPSubsetFP40` (equivalently, modulo `tierc_42`, `PEqNP_imp_PPEqP43`), which cannot survive relativization to the oracle of section 6.1.

Why this is exactly the missing atom:
- It must be non-relativizing, because section 6 shows the circuit implication is false in a relativized world, and Beigel's oracle shows even `PP ⊆ P^{NP}` fails relativizingly.
- It must be an upper-bound/decision-to-counting mechanism, not a lower bound. All existing non-relativizing receipts in `closure(Γ)` (C1-C5) inspect restricted circuit structure to obtain *lower bounds on large uniform classes* or *approximations for restricted classes*. None turns a general decision algorithm into an exact count.
- It must close the precision gap left by C6: multiplicative approximation within `1 + 1/q(n)` does not determine a threshold bit at additive precision 1. The ingredient must supply exact additive precision or an exact high-order bit for `sharpCircuitSat c`, uniformly over all polynomial-size `Circuit signature n 1`.
- Candidate shape, NOT a claim: circuit-structure-exploiting algebraic or combinatorial analysis of the *verifier/circuit representation* (the kind of non-black-box access CTW and Williams use) scaled from `XorThrThr2` / `ACC^0 ∘ THR` to all polynomial-size circuits, yielding `PP ⊆ P^{NP}` under `P = NP` or directly `PP = P`. No such theorem is in `closure(Γ)`.

We do not assert that this ingredient exists, is unattainable, or is near. Naming its type is the shape-as-answer discipline (Fig 5 :65-66, Fig 13 :134), not a proof.

## 8. Figures compliance (all canon figures, 13 + Operators + Symbols, plus Fig 14, upheld simultaneously)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | `PEqNP_imp_PPEqP43`, `MissingSharpCountToPNeNP40`, and each receipt's failing term are kept in separate slots; no aggregate "non-relativizing progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Kernel receipts anchor formal statements, published theorem statements anchor the barrier analysis; CTW and cslib share the circuit-algorithm evidence pool, so their agreement on non-relativization is one witness, not two |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Circuit phrasing fixed before auditing receipts; ACC^0 results read below the break are not readings of the open leg |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census holds the relations fixed while changing actors/currency/anchor; round trip from circuit phrasing to class equalities and back (section 4.3) measures exact multiplicity and encoding loss |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | Q6 bound as an ordinary term (non-relativizing decision-to-counting bond); CROSSES count is 0 because no candidate is settled to that bond |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | No composition of `closure(Γ)` yields the bond; the required ingredient is an IMPORT, not a rearrangement |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This room differs from `tierc_44` (API inventory) and `tierc_43` (easy direction): its residual is the circuit phrasing plus relativization audit |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | Census of `closure(Γ)` finds no crossing receipt; that is a booked absence inside the declared closure, not a proof of mathematical impossibility |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound question unbundled into Q1-Q6; cslib receipts and oracle statements are corroborating filters, only the exact failing terms and published theorem statements carry the verdict |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `closure(Γ)` declaration and slot names are conventions; the non-crossing verdicts are not conventions |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = in-repo TierC <= C42 + TierB CLOSED + pinned cslib + published barrier literature; `closure(Γ)` substitution is declared, not a claim of exclusion outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | The missing bond is typed (`CircuitSAT ∈ P` => `CircuitThreshold ∈ P`), not an ingredient list; circuit description bits, evaluation actions, degree/seed prices, and additive count precision are never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable paths in `closure(Γ)` from the held receipts to `PEqNP_imp_PPEqP43`: 0; reported as a named lack, not an absence proof |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Decision-class reading, circuit-threshold reading, restricted-circuit lower-bound reading, and oracle-barrier reading kept distinct; "circuit" vocabulary does not identify `XorThrThr2` with `Circuit signature n 1` |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing bonds: `⇒` (`PEqNP40 → PPEqP43`, production of a new decider, not `→` sequence) and `¬` (booking of CROSSES = 0); the price of the missing bond is the choice of exact over approximate counting |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ)` is the declared formal condition; `R` is per slot (Q1-Q6), never averaged |

Triangulation: Fig 6 :21-22 (composition vs import), Fig 8 :32/:39/:57 (closure idempotence, search != absence, relativization barriers named), and Fig 9 :60 (filter != witness) are three low-overlap lines converging on "no crossing receipt in `closure(Γ)`, required import is a non-relativizing upper-bound bond". World corroboration: Arora-Barak Exercise 17.5, Beigel 1994, Aaronson §7, and the cslib theorem statements; none overrules the figures. Strain test: no strained line; the attribution disagreement in section 6.1 is reported separately, not smoothed.

## 9. Between-loop aggregate (in the required order)

- **WHERE DID YOU START**: Start with the single open leg `PEqNP_imp_PPEqP43` and a question about whether `closure(Γ)`'s non-relativizing circuit receipts can cross it; nominal sliderule and closure declared before any reading.
- **WHAT TRACTION**: Exact circuit formulation stated in in-repo + pinned cslib terms (section 4), 9 named candidate receipts given CROSSES/DOES NOT CROSS with exact failing terms (section 5), oracle barrier verified to hit the circuit phrasing too with BGS attribution corrected (section 6), required ingredient typed (section 7); 0 compile attempts, no refusal booked.
- **STILL OPEN**: `PEqNP_imp_PPEqP43`, `MissingSharpCountToPNeNP40`, `ValiantReceiptAbsence36` remain uninhabited; the required non-relativizing decision-to-counting bond is not in `closure(Γ)`.
- **AGGREGATE SURFACED**: (a) exact circuit statement; (b) does CTW/`mint_153` cross; (c) do Razborov-Smolensky/Hastad cross; (d) does Williams algorithmic method cross; (e) does the oracle hit circuit phrasing and under what attribution; (f) what ingredient is required; (g) does Stockmeyer approximation cross; (h) do `tierc_42`/`tierc_43` directions cross.
- **STATUS PER QUESTION**: (a) MUST (in-language derivation from named receipts); (b)-(d), (g)-(h) EXCLUDED as crossings inside `closure(Γ)` on the named failing terms; (e) MUST for relativization of the circuit phrasing, DISAGREEMENT on the BGS attribution corrected; (f) POSSIBLY as a mathematical statement, EXCLUDED as a proof in `closure(Γ)`.
- **WHICH ARE ROOMS**: None on `closure(Γ)` as declared (five named failures #1 and #5: do not re-open a spent closure). Q6 is an OUTWARD import request, not an inward room.
- **TRAVERSAL**: MAGNIFICATION out from class equalities to circuit-complete problems and oracle worlds, then back down to the exact failing terms; no dial turn on restricted-circuit parameters, which would rename a closed receipt.
- **CONTRACTION**: Viable paths from held receipts to `PEqNP_imp_PPEqP43` in `closure(Γ)`: 0. Categories separated: restricted-class lower bounds, restricted-class approximations, relativizing multiplicative approximations, wrong-direction class collapses.
- **SHAPE AS ANSWER**: `PEqNP_imp_PPEqP43` bound as `CircuitSAT ∈ P (encCircuit 1) → CircuitThreshold ∈ P (encProd (encCircuit 1) encNat)`; slots, bonds, falsifier (oracle world of section 6.1), and price (exact additive precision vs multiplicative approximation) written down.
- **TRANSFER AUDIT**: Carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP43`, `MissingSharpCountToPNeNP40`, `pp_eq_p_imp_sharpP_eq_FP42`, `ctwUnconditionalFrontierTransfer153`, cslib theorem statements at pinned rev. Did NOT transfer: `mint_153`'s bounded-weight THR o THR CAPP into general `#CircuitSAT`; ACC^0 lower bounds into a PP upper bound; Williams' NQuasiP separation into `PP ⊆ P^NP`; Stockmeyer's approximation into exact majority.
- **DEPTH**: Deep and narrow: one class-hub residual, one closure, zero compiles, exact failing terms at cslib declaration granularity.
- **DISTANCE (Doppler)**: N_before = 1 named open leg + 3 candidate receipt families; N_after = 1 exact circuit phrasing + 9 named non-crossing verdicts + 1 named required ingredient + 1 attribution correction. Closed = the circuit phrasing (a) and every receipt audit; spawned = the OUTWARD import request (f). Net shift = +1 on named terms, 0 on unconditional collapse. Depth = circuit-complete-problem / relativized-oracle stratum. error_named = yes (each of C1-C9). ETA = 1 external non-relativizing import, assumption stated; closure rate on the open leg = 0 in `closure(Γ)`. Triangulation of term count, closure rate, and error specificity agree; rate decaying to 0 with terms remaining signals a zoom/import problem, not persistence.
- **PATH MAPPING**: `PEqNP_imp_PPEqP43` node -> (1) circuit formulation: in-language discharge from named cslib receipts (section 4); (2) C1-C5 non-relativizing receipts: each refused with exact failing term; (3) C6 approximation: refused on relative vs additive precision; (4) C7-C9 class collapses: refused on direction/hypothesis; (5) oracle barrier: published statement + attribution correction; (6) required ingredient: honestly external/open. No leaf claimed kernel-discharged without its receipt.
- **MANUFACTURE**: Manufactured the exact in-language circuit statement and the typed failing-term ledger; no candidate survived to a CROSSES verdict. Survival is the ground's ruling, not manufacture.
- **COST PROFILE AT DEPTH**: Deep/narrow: search (identifying exact cslib declarations and kernel headers) dominated; manufacture cheap; certification not attempted (records-only) and not owed for this report.
- **WORK SPLIT**: Search-heavy (closure already mapped by `tierc_44`, cslib rev pinned); next allocation is OUTWARD on the required non-relativizing decision-to-counting bond, not further inward search in `closure(Γ)`.

## 10. Five named failures audit

1. **Rooms that rename a closure**: closure named in section 0 before the census; `PEqNP40`, `PPEqP43`, `MissingSharpCountToPNeNP40`, `ctwUnconditionalFrontierTransfer153` carried, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly**: kernel receipts for formal statements, exact cslib declarations for library statements, published theorem statements for the oracle barrier; no citation promoted to a kernel receipt and no kernel term demanded for the informal barrier argument; BGS attribution disagreement reported verbatim.
3. **Inert vocabulary**: every named term decides a step (Q1-Q6, C1-C9, exact failing terms); no descriptive label kept that cannot refuse a candidate.
4. **Pricing that is descriptive**: 0 compile attempts, 0 tolerance widened, 0 refusal booked ([A]); precision gap priced in units (relative `f/q(n)` vs additive `< 1`), circuit description bits kept separate from evaluation actions (Fig 12 :125-127).
5. **Repetition as traction**: 1 loop, 1 closure searched; `tierc_40`/`tierc_42`/`tierc_43` receipts imported, not re-derived; `mint_153` imported, not re-litigated; Arora-Barak Exercise 17.5 used as corroboration, not re-proved.

## 11. Verdict and explicit non-claim

**EXACT CIRCUIT FORMULATION DELIVERED; CROSSES = 0 IN `closure(Γ)`.** The exact boolean-circuit form of `PEqNP40 → PPEqP43` is `CircuitSAT ∈ P (encCircuit 1) → CircuitThreshold ∈ P (encProd (encCircuit 1) encNat)` (equivalently `MajCircuitSAT ∈ P (encCircuit 1)`, and with `tierc_42`, `(fun c => c.2.satCount interpretation) ∈ FP (encCircuit 1)`). None of `mint_153` (CTW depth-2 THR o THR), Razborov-Smolensky, Hastad ACC^0, the Williams algorithmic method, cslib Stockmeyer approximation, or the TierC easy/converse directions crosses it; each is booked with its exact failing term in section 5. The oracle world with `P^A = NP^A` and `PP^A != P^A` (a folklore AC^0-based construction, **not** the canonical BGS PSPACE-complete collapse oracle, which satisfies `PP^A = P^A`) does relativize the circuit phrasing too, so any proof must supply a non-relativizing decision-to-counting upper-bound bond for arbitrary polynomial-size circuits.

**This report produces no kernel receipt, no Lean proof term, and no unconditional `P = NP` or `P != NP` claim.** All formal statements cited are prior kernel receipts; all barrier statements cited are published theorem statements at their stated grade. No `.lean` file and no sibling paper was touched.
