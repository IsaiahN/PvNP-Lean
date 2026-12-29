# WATSON ROOM 59: bootstrapping Vinodchandran's `PP ⊄ SIZE(n^k)` to `PP ⊄ SIZE(poly)` (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file and `scripts/newmath_59_ground.py` (exact integer/structural check, stdlib only). LOCAL COMMIT ONLY (no push; main session pushes sequentially). No `P = NP` claim, no `P != NP` claim, no unconditional `#3SAT ∉ FP` claim.

```
DECIDES:     if a concrete published bootstrap theorem with quoted body has
             hypothesis satisfied by the fixed-polynomial PP lower bound and
             conclusion PP not subset SIZE(poly) (= PP not subset P/poly),
             then name it and its exact Lean shape; if every opened published
             bootstrap/magnification/transfer theorem fails REACHABILITY on a
             named hypothesis or target mismatch (NO-MATCH for the requested
             lift), then book ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59 with the
             exact missing hypothesis, leaving PP not subset P/poly and
             PP != P unclaimed. SUPPORT x REACHABILITY x NOVELTY is evaluated
             BEFORE minting; any zero factor forces INERTNESS-<name>59 with
             the factor named and NO candidate minted (A != B: the ground
             test was run on the opened theorem bodies and the quantifier
             order).
HOURS:       one records-only literature audit + one exact integer/structural
             Python check (scripts/newmath_59_ground.py; 15 Shannon-style
             circuit-count rows over n in 4..8, k in 1..3, 14/15 forced-hard,
             0 identity failures, 5 symbolic quantifier-order witnesses and
             refuters, 0 tolerance). 0 Lean compiles, 0 wrapper calls,
             0 kernel receipts.
PRIOR CASE:  HEAD 18553a74 (Room 55, hitting-set/PRG derandomization of PP):
             p_vs_NP_conditional45; Lemma 17.7 PP = P <=> #P = FP kernel-
             checked (50d8329c, e6417d03); papers/
             circuit_angle_relativization.md (9-candidate audit, CROSSES = 0,
             exact circuit phrasing, §6.1-6.2 BGS attribution disagreement);
             papers/downloads_reference_scan.md (135-PDF shelf, M2 quoted,
             M1 absent); papers/watson_candidate_47.md (3 candidates REFUTED,
             constraints K1-K8); papers/watson_algorithmic_method_53.md,
             watson_short_proofs_54.md, watson_derandomization_55.md,
             watson_constraints_crossing_56.md (S5 Vinodchandran SUPPORT = 1
             but lower-bound SUBSTRATE; CROSSES = 0);
             CslibFrontier.Computability.Complexity.Classes.PP.Vinodchandran
             (exists_mem_PP_notMem_SIZE, pinned rev 4e3058677529fddd9cbef661
             84387b976c00e4b0).
ANALOGUE:    a surveyor who has proved that for every rung k there is a
             bridge plank that cannot support k tons, and now asks for one
             plank that cannot support any finite tonnage (actors = the
             per-k hard language L_k / the sought single superpolynomial
             language L / the class hierarchy SIZE(n^k) ⊊ SIZE(poly);
             currency = description bits [bits], evaluation actions
             [actions], circuit size [gates], quantifier scope [orders],
             all four kept separate and never summed; anchor = exact quoted
             theorem bodies and exact integer arithmetic). Monty-Hall
             fractional coverage is search only ([B]).
LIMIT:       closure(Gamma59) is declared as a formal condition per room
             ([D]); outside it the universe is unclosed and a compound of
             infinity. NO-MATCH and every INERTNESS booking below are formal
             conditions on this declared closure and the opened theorem
             bodies, never a proof that no bootstrap can exist. No crossing
             atom is supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], shadow test FIRST, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed tolerance, declared BEFORE any reading (never widened post-hoc)

| item | fixed value | exact outcome |
|---|---|---|
| A1 admission bar for SUPPORT | a theorem counts as SUPPORT only if its **body** (not abstract, title, citation or search snippet) was opened and its exact statement quoted with venue/page/URL, and its hypothesis/conclusion checked by name against `PP` and `SIZE(poly)` | 10 full bodies opened and quoted in §3; 0 abstract-only receipts |
| A2 target exactness | the target is `PP ⊄ SIZE(poly)` = `PP ⊄ P/poly`, i.e. `∃ L ∈ PP` with no polynomial circuit-size bound; `∀k PP ⊄ SIZE(n^k)` is NOT accepted as the target and NOT accepted as equivalent to it | quantifier-order gap proved structurally in §7 |
| A3 exact arithmetic tolerance | **0** identity failures allowed, exact Python `int` only, no floats, no sampling, no re-dial of `n`, `k`, or profile degrees | 15/15 rows computed, 14 forced-hard, 0 identity failures |
| A4 refusals booked in advance, never re-widened | (i) an abstract or citation is NOT support; (ii) a fixed-polynomial lower bound `∀k PP ⊄ SIZE(n^k)` is NOT a `PP ⊄ P/poly` bound; (iii) a lower-bound substrate is NOT an upper-bound decision-to-counting bond; (iv) an oracle/collapse theorem in the *wrong direction* (`PP ⊆ P/poly ⇒ collapse`) is NOT a lift; (v) a magnification theorem whose hypothesis is MCSP/MKtP/Clique/sparse-NP hardness is NOT instantiated by `PP ⊄ SIZE(n^k)`; (vi) restricted-model amplification (constant-depth `TC^0` wire count, `NC^1` self-reduction) is NOT general Boolean-circuit amplification for `PP`; (vii) keyword/fractional hit counts are NOT receipts; (viii) finite arithmetic is NOT an asymptotic proof or kernel receipt | all enforced; see §4 guard table |
| A5 four separate prices | `(a) description bits`, `(b) evaluation actions`, `(c) circuit size [gates]`, `(d) quantifier scope`, reported separately, never summed (Fig 12 :125-126) | held apart |

- **[B] Monty-Hall fractional coverage.** Search queries over the 135-PDF shelf and the web located candidate theorem bodies; fractions such as "14/15 forced-hard rows" and "10 opened bodies, 0 matching bootstrap" are **search/selection diagnostics only**, never proof obligations and never receipts. Every verdict is discharged by an exact quoted theorem statement, a named hypothesis check, or exact integer arithmetic.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "bootstrap Vinodchandran's `PP ⊄ SIZE(n^k)` to `PP ⊄ SIZE(poly)`, hence `PP ≠ P`, hence `#3SAT ∉ FP`" splits into three independently priced legs with different currencies:
  1. **B1 (the single unbundled question of this room, lower-bound amplification):** `∀k PP ⊄ SIZE(n^k) ⇒ PP ⊄ SIZE(poly)` (`PP ⊄ P/poly`), where `SIZE(n^k)` is a fixed exponent uniform over the class and `SIZE(poly) = P/poly` is per-language polynomial degree. This room searches published bootstraps/magnifications/transfers for B1 only.
  2. **B2 (settled, relativizing, IMPORTED, never re-derived):** `PP = P ⇔ #P = FP` (Arora–Barak Lemma 17.7, PDF p.371 / book p.345; kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). Given B1, `P ⊆ SIZE(poly)` (`Cslib.Complexity.P_subset_PPolyOn`) gives `PP ≠ P`, and B2 gives `#3SAT ∉ FP`. **IMPORTING B2 supplies no traction on B1.**
  3. **B3 (separate target, carried residual):** `#3SAT ∉ FP` (`#P ⊄ FP`) is weaker than `P ≠ NP` (`P ≠ NP ⇒ #3SAT ∉ FP` proved at HEAD `18553a74`); the converse is `MissingSharpCountToPNeNP40`, still open. No claim about B3 is made by this room.
  A second unbundling inside B1 separates **quantifier scope** (`∀k ∃L_k` vs `∃L ∀k`, §7), **uniform vs nonuniform circuit families**, and **fixed-polynomial vs superpolynomial lower bound**. UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE finds no published B1 atom and books `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59`.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Γ59)` = HEAD `18553a74` in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/downloads_reference_scan.md`, `papers/watson_candidate_46.md`, `papers/watson_candidate_47.md`, `papers/newmath_48.md`, `papers/newmath_49.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, `papers/watson_lambda_tiling_52.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/watson_derandomization_55.md`, `papers/watson_constraints_crossing_56.md`, `papers/watson_constraints_crossing_56.md`'s S5 (Vinodchandran/Aaronson SUPPORT = 1, SUBSTRATE), pinned cslib-frontier rev `4e3058677529fddd9cbef66184387b976c00e4b0`, the finite 135-PDF shelf, this room's `scripts/newmath_59_ground.py`, `papers/watson_pp_bootstrap_59.md`, and the ten full published theorem bodies quoted in §3. Outside `closure(Γ59)` the universe is **unclosed and a compound of infinity**: all polynomial-size circuit families, all asymptotic size laws, all future published bootstraps, and the evolving literature are not closed by this declaration. Every `NO-MATCH` and `INERTNESS` below is a formal condition on this declared closure, never a mathematical impossibility proof.

- **Anchor currency (five named failures, rule ii).** Published statements anchor to the **opened theorem body plus exact venue/page/URL** (citation anchor); formal in-repo statements anchor to kernel receipts (`50d8329c`, `e6417d03`, `fe993b22` statement imported only, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; finite arithmetic anchors to exact integer outputs of `scripts/newmath_59_ground.py`. No citation is promoted to a kernel receipt, and no kernel term is demanded for an informal barrier argument.

### DECISIVE SHADOW / BARRIER TEST (run FIRST, before minting)

| # | exact statement | verdict in this room |
|---|---|---|
| **S0 (direction of containment)** | `P ⊆ SIZE(poly)` (`P_subset_PPolyOn` in pinned cslib; Vinodchandran p.3: `P/poly = ∪_k SIZE(n^k)`). Hence `PP ⊄ SIZE(poly) ⇒ PP ⊄ P`. But `SIZE(n^k) ⊊ SIZE(n^{k+1}) ⊆ SIZE(poly)` for every fixed k ≥ 1 (pinned cslib `Cslib.Circuits.Boolean.SIZE_pow_ssubset`; finite Shannon-style witnesses in §7), so `PP ⊄ SIZE(n^k)` for fixed k is a lower bound against a **strictly smaller class** and gives **no information** about `SIZE(poly)` | **BLOCKS** any inference from Vinodchandran's Corollary 2 to `PP ⊄ SIZE(poly)` without an additional amplification theorem. Quoted published definition + exact cslib declarations. |
| **S1 (relativization, oracle A of Aaronson cs/0504048)** | Aaronson Theorem 2 (PDF p.7): "There exists an oracle relative to which PP has linear-size circuits." | **REFUTES** every relativizing bootstrap of `PP ⊄ SIZE(n^k)` to `PP ⊄ SIZE(poly)` (indeed refutes `PP ⊄ SIZE(n^2)` relativizingly). Published theorem body. |
| **S2 (relativization, folklore oracle)** | `∃ A, P^A = NP^A` and `PP^A != P^A` — a folklore AC^0/perceptron-based construction, **distinct** from the canonical Baker–Gill–Solovay 1975 TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A` (attribution disagreement carried from `circuit_angle_relativization.md` §6.1, never averaged) | **REFUTES** any relativizing decision-to-counting upper-bound step, and confirms any B1-or-B2 crossing must be non-relativizing. Published/folklore barrier statement, no kernel receipt. |
| **S3 (natural proofs)** | Arora–Barak Theorem 23.1 (PDF p.525 / book p.499): "Suppose that subexponentially strong one-way functions exist. Then there exists a constant c in N such that there is no n^c-useful natural predicate P."; Jukna Appendix A.2 (PDF pp.570-571) | **BLOCKS** natural-proof routes to `PP ⊄ P/poly` (since `NP ⊆ PP ⊆ PSPACE`, a P/poly-natural property useful against `SIZE(poly)` would separate `PP ⊄ P/poly`) under standard cryptographic assumptions. Published textbook statements. |
| **S4 (algebrization, two-sided)** | Aaronson–Wigderson Theorem 3.16 (PDF p.15): "For all A, Ã and constants k, we have PP^Ã ⊄ SIZE^A(n^k)." Its proof assumes `PP^Ã ⊆ P^A/poly` and imports Kannan's fixed-k lower bound. | **DOES NOT BLOCK the fixed-k bound** (it algebrizes), but **BLOCKS `PP ⊄ P/poly` by algebrizing methods**: with `A = Ã =` Aaronson's Theorem 2 oracle, an algebrizing proof of `PP ⊄ P/poly` would yield `PP^A ⊄ P^A/poly`, contradicting S1. Exact split: fixed-k algebrizes; superpolynomial does not. |
| **S5 (magnification / locality)** | Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam ITCS 2020 Theorem 1 (hypotheses = almost-linear MCSP hardness) and locality barrier (PDF p.1): "existing magnification theorems unconditionally show that the problems Q considered above admit highly efficient circuits extended with small fan-in oracle gates, while lower bound techniques against weak circuit models quite often easily extend to circuits containing such oracles" | **EXCLUDES** the naive move "apply published hardness magnification to `PP ⊄ SIZE(n^k)`": magnification hypotheses are MCSP/MKtP/Clique/sparse-NP, not PP fixed-k bounds. Published theorem body. |

**Shadow-test consequence.** Any proposed bootstrap that is relativizing is REFUTED by S1/S2. Any algebrizing proof of the target is REFUTED by S1+S4. Any natural-proof route is blocked by S3 under cryptographic assumptions. The fixed-k lower bound itself is non-relativizing yet algebrizing (S4), so the missing step is not simply "more non-relativization": it is a **quantifier-order lift** from per-k hard languages to a single superpolynomial-hard language (§7), for which no published theorem in `closure(Γ59)` supplies the hypothesis.

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) Vinodchandran's `∀k PP ⊄ SIZE(n^k)`, (b) a concrete published bootstrap/amplification theorem, (c) the target `PP ⊄ SIZE(poly)` (`PP ⊄ P/poly`), (d) the exact hypothesis check binding (a)+(b)→(c). Symmetry: `SIZE(n^k)` at fixed k and `SIZE(poly)` are not interchangeable, and the hard language `L_k` is not interchangeable across k (Fig 9 :60); scale: asymptotic nonuniform circuit families over growing n, not a finite n window and not a uniform-time simulation.
- **Nonuniform circuit-size domain:** actors = `SIZE(c(n+1)^k)`, `PPolyOn encBits` (`P/poly`), `PP encBits`, `P encBits`; currency = circuit size [gates] with quantifier scope over `k` and `L`, description bits, evaluation actions; anchor = Vinodchandran p.3 definition, `Cslib.Complexity.exists_mem_PP_notMem_SIZE`, `Cslib.Complexity.P_subset_PPolyOn`.
- **Karp–Lipton / collapse domain:** actors = `PP ⊆ P/poly`, `PH`, `MA`, `AM`, `P^#P`, `#SAT`; currency = collapse direction (`⇒`), advice bits, interactive proof rounds; anchor = Vinodchandran Theorem 1 proof, LFKN 1992, Toda 1991, Arvind–Köbler–Schöning–Schuler 1995, CMMW19 Theorem 4.
- **Amplification / magnification domain:** actors = downward self-reducible `NC^1` functions, `TC^0` wire counts, `MCSP`/`MKtP`/`Clique`, `NEXP`/`NP`; currency = depth, wire count [wires], hardness parameter [ε], locality [fan-in], advice [bits]; anchor = Allender–Koucký Theorem 12/18, Chen et al. ITCS 2020 Theorem 1, CMMW19 Theorems 1/4, FSW Theorems 8/10/12, Williams algorithmic method (`accnexp.pdf` Thm B.1/B.2).
- **Barrier domain:** actors = `P^A`, `NP^A`, `PP^A`, `SIZE^A(n^k)`, `PP^Ã`, natural predicates; currency = oracle queries, low-degree extensions, largeness/constructivity fractions; anchor = S1–S5 (published statements, no kernel receipts).
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] (B1 vs B2 vs B3; `∀k ∃L` vs `∃L ∀k`; upper-bound vs lower-bound direction; relativizing vs non-relativizing vs algebrizing). Dependency order (Fig 3 :20-23): shadow/barrier test → fixed tolerance → opened theorem bodies → SUPPORT × REACHABILITY × NOVELTY guard → exact quantifier check → named absence → Lean-shape specification. A claim about B1 read below the S1 shadow break or the §7 quantifier break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION (unbundled).** Is there a known or manufacturable bootstrapping/amplification step that lifts Vinodchandran's non-relativizing fixed-polynomial circuit lower bound `PP ⊄ SIZE(n^k)` (for every constant k) to `PP ⊄ SIZE(poly)`, which would immediately give `PP ≠ P` and hence `#3SAT ∉ FP` (`#P ⊄ FP`)? Unbundled into (a) existence in the published literature, (b) exact hypothesis and conclusion, (c) applicability to `PP`.

In effect terms, Vinodchandran gives: for each k, a language `L_k ∈ PP` whose Boolean circuit complexity exceeds `c n^k` for every constant c. The target requires a **single** `L ∈ PP` whose circuit complexity exceeds every polynomial `p(n)`. The two statements differ in quantifier order (`∀k ∃L_k` vs `∃L ∀p`), and no published theorem in `closure(Γ59)` bridges that difference for `PP`.

## S2 - ROUTE (step 2): boundary diff per slot

| slot | exact residual | ROUTE |
|---|---|---|
| s_(a) published bootstrap existence | 0 opened theorem bodies with hypothesis `∀k PP ⊄ SIZE(n^k)` and conclusion `PP ⊄ P/poly` | **REFUTED** as a claim of literature support in `closure(Γ59)` (`NO-MATCH`); the refusal is a booking, not an explanation |
| s_(b) exact hypothesis/conclusion of Vinodchandran's own theorem | dichotomy `PP ⊄ P/poly ∨ ∀k MA ⊄ SIZE(n^k)`, Corollary `∀k PP ⊄ SIZE(n^k)` | **TRANSFERRED** from the opened TCS 2005 body and pinned cslib `Vinodchandran.lean` (nothing owed) |
| s_(c) applicability to `PP` of named bootstraps | every opened bootstrap fails on a named hypothesis or target mismatch | **BROKEN · mechanism** (an amplification theorem would be owed; none is grounded) and **REFUTED** for relativizing/algebrizing versions by S1/S4 |
| s_(B2) `PP = P ⇔ #P = FP` | 0 | **TRANSFERRED**, IMPORTED verbatim, never counted as traction on s_(a) |
| s_(disagreement) nine-candidate audit coverage | `circuit_angle_relativization.md` C1–C9 lists no non-relativizing PP receipt, while Vinodchandran/Aaronson supply one (wrong direction) | **BROKEN · rebinding** of the audit's coverage claim; reported, never averaged, no prior verdict changed |

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Guard definition (canonical Part 3): `SUPPORT = |R⁺_s| > 0 for some s before the search` (a concrete published theorem body, never an unopened claim); `REACHABILITY = φ ∈ closure(Γ)` with an exact named check of the hypothesis against `PP` and the target `SIZE(poly)`; `NOVELTY = φ ∉ atoms(Γ)` after. Any zero factor ⇒ `INERTNESS-<name>59` with the factor named and **NO candidate minted**.

| # | named published bootstrap / amplification / transfer (opened body, §3) | exact hypothesis (verbatim-anchored) | exact conclusion | SUPPORT | REACHABILITY (exact check vs `PP`, `SIZE(poly)`) | NOVELTY | product | verdict |
|---|---|---|---|---|---|---|---|---|
| G1 | **Vinodchandran 2005 Theorem 1 + Corollary 2** (TCS 347:415–418; author PS `pp.ps` pp.1,3) | dichotomy proof assumes `PP ⊆ P/poly` to derive `PH = MA`; Corollary 2 assumes nothing | `PP ⊄ P/poly ∨ ∀k MA ⊄ SIZE(n^k)`; `∀k PP ⊄ SIZE(n^k)` | **1** (opened body quoted) | **0** — its own hypothesis is the *negation* of the target (`PP ⊆ P/poly`); to select branch (a) one must prove `¬(b)` = `∃k MA ⊆ SIZE(n^k)`, an open fixed-polynomial *upper bound* for MA, not implied by `∀k PP ⊄ SIZE(n^k)` | 1 (absent from C1–C9) | 0 | `INERTNESS-VinodchandranDichotomy59`, **TRANSFERRED/SUBSTRATE**, no candidate minted |
| G2 | **LFKN 1992 + Toda 1991 + Kannan 1982 triad** (Vinodchandran p.3 proof; Aaronson cs/0504048 p.3 footnote 3) | `PP ⊆ P/poly` ⇒ `P^#P ⊆ P/poly` ⇒ `PP = MA = P^#P`; `∀k Σ_2^p ⊄ SIZE(n^k)` | `∀k PP ⊄ SIZE(n^k)` | **1** (bodies quoted via Vinodchandran/Aaronson/FSW) | **0** — premise is `PP ⊆ P/poly` (collapse direction); conclusion is fixed-k, not `PP ⊄ P/poly`; algebrizes only at fixed k (S4) | 1 | 0 | `INERTNESS-LFKNTriadLift59`, no candidate minted |
| G3 | **Aaronson cs/0504048 Theorem 2** (ECCC TR05-040; PDF p.7) | none (oracle construction) | `∃ A, PP^A` has linear-size circuits | **1** (opened body) | **0** — opposite direction: oracle-separates the target, REFUTES relativizing lifts (S1) | 1 | 0 | `INERTNESS-AaronsonOracleLift59` (barrier anchor, not a bootstrap), no candidate minted |
| G4 | **Aaronson–Wigderson Theorem 3.16** (`alg.pdf` PDF p.15) | `PP^Ã ⊆ P^A/poly` (algebrized collapse premise) | `∀A, Ã, k, PP^Ã ⊄ SIZE^A(n^k)` | **1** (opened body) | **0** — conclusion is fixed-k; target `PP ⊄ P/poly` fails to algebrize by S1+S4 | 1 | 0 | `INERTNESS-AlgebrizationFixedKLift59`, no candidate minted |
| G5 | **Fortnow–Santhanam–Williams CCC 2009 Theorem 12 / Corollary 13 / Corollary 17** (PDF pp.1,6,7) | `C ⊄ SIZE(n^k)` (C includes `PP`), or relativized `P^PP ⊆ MA` | `C/1 ∩ SIZE(poly) ⊄ SIZE(n^k)`; `PP ⊄ SIZE(n^k)` | **1** (opened body) | **0** — downward/advice translation at the **same fixed k**, not an upward lift to `PP ⊄ SIZE(poly)`; explicitly distinguishes fixed-k circuits from `SIZE(poly)` (p.4 remark) | 1 | 0 | `INERTNESS-FSWDownwardTransfer59`, no candidate minted |
| G6 | **Chen–McKay–Murray–Williams CCC 2019 Theorem 4** (LIPIcs 137:30:1–30:21, PDF p.3) | `NP ⊄ SIZE(n^k)` for all k (open) | `∀ C ∈ {⊕P, PP, PSPACE, EXP}, C ⊆ P/poly ⇒ C ⊆ i.o.-NP/n^ε` | **1** (opened body) | **0** — hypothesis is an NP fixed-k lower bound (not `PP` fixed-k); conclusion is a *conditional collapse* to `i.o.-NP/n^ε`, not `PP ⊄ P/poly` | 1 | 0 | `INERTNESS-CMMWConditionalCollapse59`, no candidate minted |
| G7 | **Allender–Koucký JACM 2010 Theorem 12 / Corollary 13 / Theorem 18** (author PDF pp.8–9) | pure `NC^0` downward self-reduction `f_n → f_{n^ε}` for every ε>0, with `f ∈ NC^1`; Theorem 18: such reductions already imply `f ∈ NC` | `f` has `TC^0` circuits with `O(s(n)n^{ε'})` **wires**; `Ω(n^{1+ε})` wire lower bound ⇒ `TC^0 ≠ NC^1` | **1** (opened body) | **0** — constant-depth `TC^0` wire count and `NC^1` domain, not unbounded-depth Boolean circuit size for `PP`; its hypothesis already places `f ∈ NC`/`P`, which `PP` is not known to satisfy | 1 | 0 | `INERTNESS-AllenderKouckyTC059`, no candidate minted |
| G8 | **Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam ITCS 2020 Theorem 1 + locality barrier** (PDF pp.1,6) | `MCSP[(n^c,0),(2^{n^γ},n^{-c})] ∉ Circuit[N^{1+ε}]` (almost-linear MCSP hardness) | `NP ⊄ P/poly`, no natural proofs, non-learnability; locality barrier on weak-model techniques | **1** (opened body) | **0** — hypothesis is MCSP hardness, not `∀k PP ⊄ SIZE(n^k)`; conclusion targets `NP`, not `PP`; locality barrier blocks direct adaptation (S5) | 1 | 0 | `INERTNESS-MCSPMagnification59`, no candidate minted |
| G9 | **Williams algorithmic-method magnification** (`accnexp.pdf` Thm B.1/B.2, `Revision2OfTR19-167.pdf` Thm 1.18, shelf quotes in `downloads_reference_scan.md` §3(b)) | faster-than-brute-force `CKT-SAT` / `GAP-SAT` / `CAPP` algorithm for a restricted circuit class (`ACC^0`, `(NP ∩ coNP)/poly` oracle circuits) | `NEXP ⊄ ACC^0`, `NEXP ⊄ (NP ∩ coNP)/poly` | **1** (shelf bodies quoted) | **0** — input is a restricted-class *upper bound* (faster SAT algorithm), not `PP ⊄ SIZE(n^k)`; output is a uniform-class lower bound, not `PP ⊄ P/poly` | 1 | 0 | `INERTNESS-WilliamsAlgorithmicMethod59`, no candidate minted |
| G10 | **Karp–Lipton 1980 / Meyer collapse** (Vinodchandran p.3 [KL80], FSW p.1, `downloads_reference_scan.md` §3(b)) | `NP ⊆ P/poly` | `PH` collapses (`Σ_2^p ⊆ Π_2^p`); `P = NP ⇒ EXP ⊄ P/poly` | **1** (published body statements quoted in opened FSW/Vinodchandran bodies) | **0** — collapse *from* `P/poly` containment, wrong direction; does not lift `PP ⊄ SIZE(n^k)` | 1 | 0 | `INERTNESS-KarpLiptonCollapse59`, no candidate minted |

**Explicit NO-MATCH.** Across all ten opened bodies: **0** published theorems have hypothesis `∀k PP ⊄ SIZE(n^k)` and conclusion `PP ⊄ SIZE(poly)` (`PP ⊄ P/poly`). Every row has `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0`. **NO candidate is minted.** Minting is free; the ground decides (Fig 2 :45, Fig 9 :60).

## S4 - ACCEPT, S5 - SETTLE, S6 - PROMOTE (steps 4-6)

- **ACCEPT:** no new atom enters `closure(Γ59)`; `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59` and the ten `INERTNESS-<name>59` bookings are recorded as refusals (a refusing term removes a term's standing to be composed over, Fig 5 :65-66).
- **SETTLE:** settled by the exact quoted theorem bodies + the exact quantifier-order check (§7); `Γ` did not grow by a crossing atom, so no promotion is owed.
- **PROMOTE:** `R_T = gap(x, (T_E ∘ T_A)(x))` measured on the exact hypothesis check: for every G1–G10, `T_A` cannot fire because its input type is not `∀k PP ⊄ SIZE(n^k)`; `R_T = 1` (full mismatch), no generator crosses up, no prior descends.

## S7 - NO φ IN closure(Γ) CLOSES R (step 7): SEARCHED first, then INWARD, then OUTWARD/import

- **SEARCHED (asked first).** Searched the finite 135-PDF shelf (`papers/downloads_reference_scan.md`), pinned cslib-frontier `Vinodchandran.lean`, and ten opened full theorem bodies (Vinodchandran, Aaronson cs/0504048, Aaronson–Wigderson, FSW CCC 2009, CMMW19, Allender–Koucký, Chen et al. ITCS 2020, plus shelf textbooks and Williams/Dhayal–Impagliazzo). Result: **NO-MATCH** for the requested lift; absence is booked in `closure(Γ59)` (Fig 8 :32/:39), not promoted to mathematical nonexistence.
- **INWARD (opposed to OUTWARD; never read against it).** Extended the instrument from one already returning something: Vinodchandran's dichotomy (G1) and cslib's `exists_mem_PP_notMem_SIZE`, sharpened by the exact quantifier-order check in §7 and the exact Shannon-style hierarchy rows. The sharp result is the exact **missing hypothesis** `∃ k, MA ⊆ SIZE(n^k)` (branch (b) of Vinodchandran's Theorem 1 falsified) or, equivalently, a single `L ∈ PP` of superpolynomial circuit complexity — neither available.
- **OUTWARD / IMPORT (source gate, shadow test, debited against independence).** Effect-terms characterisation of the required import: a published theorem whose hypothesis is `∀ k, ∃ L_k ∈ PP, ∀ c, L_k ∉ SIZE(c(n+1)^k)` (or an equivalent uniform PP hard-family premise) and whose conclusion is `∃ L ∈ PP, L ∉ PPolyOn encBits`, proven by a non-relativizing, non-algebrizing argument (S1+S4), without assuming `P ≠ NP` or `#3SAT ∉ FP`. **0 atoms imported by this room**; the cited bodies are anchors, not absorbed atoms.
- **REPEAT (step 8).** The reach is smaller by the ten refused standing-to-compose terms and unchanged by any accepted crossing atom, so a second loop on `closure(Γ59)` would be a rename (five named failures rule v). Next room requires an OUTWARD import or a different unbundled question.

## §3 Exact quoted literature statements (bodies opened, verbatim up to PDF line wrapping and font ligatures)

### 3.1 N. V. Vinodchandran, "A note on the circuit complexity of PP", *Theoretical Computer Science* 347(1–2):415–418, 2005 (doi:10.1016/j.tcs.2005.07.032; ECCC TR04-056; author PostScript `https://cse.unl.edu/~vinod/papers/pp.ps`, June 28, 2005, 4 pp.)

- **Abstract (PDF p.1):** "In this short note we show that for any integer k, there are languages in the complexity class PP that do not have Boolean circuits of size n^k."
- **§1 (PDF p.1):** "In this short note we show that for any fixed k, there are languages in PP that do not have Boolean circuits of size n^k. This result is incomparable with the S_2^P result since we do not know whether S_2^P is contained in PP or not."
- **§1.1 Definitions (PDF p.3):** "Let SIZE(n^k) denote the class of languages accepted by Boolean circuit families of size bounded by n^k. Then P/poly = ⋃_k SIZE(n^k). Kannan showed that for any fixed k, Σ_2^P ∩ Π_2^P ⊄ SIZE(n^k) [Kan82]."
- **§2 Theorem 1 (PDF p.3):** "**Theorem 1** One of the following holds: (a) PP ⊄ P/poly. (b) For any integer k, MA ⊄ SIZE(n^k)."
- **§2 Proof (PDF p.3):** "Suppose (a) is not true and PP ⊆ P/poly. In this case we will show that actually PH = MA. Since for any integer k, PH ⊄ SIZE(n^k) [Kan82], the theorem will follow. From [LFKN92] we know that PP ⊆ P/poly ⇒ PP ⊆ MA. From an extension of Toda's theorem for a number of counting classes including PP, we know that PH ⊆ BP · PP [TO92]. Hence we have PH ⊆ BP · MA = AM [Bab85]. Since NP ⊆ PP, under our assumption we have NP ⊆ P/poly. From [AKSS95] we have, NP ⊆ P/poly ⇒ AM = MA. Therefore PH = MA."
- **§2 Corollary 2 (PDF p.3):** "**Corollary 2 (Main Result)** For any integer k, PP ⊄ SIZE(n^k). Proof: If PP ⊄ P/poly then the result holds. Otherwise from the above theorem MA ⊄ SIZE(n^k). But we know that MA ⊆ PP [Ver92] and hence PP ⊄ SIZE(n^k)."
- **§3 Concluding Remarks (PDF p.5):** "We are using non-relativizing techniques in our proofs. Is our main result non-relativizing? Indeed in a very recent work Aaronson constructed an oracle relative to which PP has circuits with linear size thus showing that our result is non-relativizing [Aar05]."

**Exact hypothesis / conclusion check.** Hypothesis of Theorem 1's dichotomy proof: `PP ⊆ P/poly` (the *negation* of the target); conclusion of Corollary 2: `∀k PP ⊄ SIZE(n^k)` (fixed-k). No step in the body converts `∀k PP ⊄ SIZE(n^k)` into `PP ⊄ P/poly`.

### 3.2 S. Aaronson, "Oracles Are Subtle But Not Malicious", arXiv:cs/0504048v1 (12 Apr 2005), ECCC TR05-040, CCC 2006 pp.340–354 (**NOT** cs/0504062; `https://arxiv.org/pdf/cs/0504048`, 20 pp.)

- **Abstract (PDF p.1):** "First, we give an oracle relative to which PP has linear-sized circuits, by proving a new lower bound for perceptrons and low-degree threshold polynomials. ... For Vinodchandran showed, by a nonrelativizing argument, that PP does not have circuits of size n^k for any fixed k."
- **§1.1 (PDF p.3, footnote 3):** "Suppose by contradiction that PP has circuits of size n^k. Then P^#P ⊆ P/poly, and therefore MA = PP = P^#P by a result of LFKN [22] (this is the only part of the proof that fails to relativize). Now MA ⊆ Σ_2^p ⊆ P^#P by Toda's theorem [35], so Σ_2^p = PP as well. But we already know from Kannan's theorem [18] that Σ_2^p does not have circuits of size n^k."
- **§2 Theorem 2 (PDF p.7):** "**Theorem 2** There exists an oracle relative to which PP has linear-size circuits."
- **§6 Open Problems (PDF p.17):** "The main open problem is, of course, to prove better nonrelativizing lower bounds."

### 3.3 S. Aaronson & A. Wigderson, "Algebrization: A New Barrier in Complexity Theory" (`https://scottaaronson.com/papers/alg.pdf`, 50 pp.)

- **§3.4 Theorem 3.16 (PDF p.15):** "**Theorem 3.16** For all A, Ã and constants k, we have PP^Ã ⊄ SIZE^A(n^k)."
- **§3.4 Proof (PDF pp.15–16):** "If PP^Ã ⊄ P^A/poly then we are done, so assume PP^Ã ⊆ P^A/poly. Then certainly PP^Ã ⊆ P^Ã/poly, so Theorem 3.5 implies that P^#P^A ⊆ MA^Ã. ... But Kannan's Theorem [23] (which also relativizes) tells us that Σ_2^p ⊄ SIZE(n^k) for fixed k, and hence (Σ_2^p)^A ⊄ SIZE^A(n^k). Therefore MA^Ã ⊄ SIZE^A(n^k). So since MA ⊆ PP and this inclusion relativizes, PP^Ã ⊄ SIZE^A(n^k) as well."

### 3.4 L. Fortnow, R. Santhanam & R. Williams, "Fixed-Polynomial Size Circuit Bounds", CCC 2009 pp.19–26 (ECCC TR06-157; `https://people.csail.mit.edu/rrw/circuit.pdf`, 8 pp.)

- **§II Preliminaries (PDF p.2):** "Given a complexity class C, coC is the class of languages L such that A_L ∈ coC. Given a function s : N → N, SIZE(s) is the class of Boolean functions f = {f_n} such that for each n, f_n has Boolean circuits of size O(s(n))."
- **§III Theorem 8 (Kannan) and surrounding text (PDF pp.3–4):** "**Theorem 8 (Kannan [Kan82]): For any k > 0, Σ_2^p ⊄ SIZE(n^k).** ... The smallest uniform complexity class for which we can show unconditional lower bounds is S_2^p [Cai07]. Circuit lower bounds have recently been shown for the promise version of MA [San07] but showing such lower bounds for uniform MA and smaller classes remains an important open question."
- **§III remark before Theorem 10 (PDF p.4):** "We note that improving our results to show that NP ⊆ SIZE(n^k) implies P^NP ⊆ SIZE(n^{k'}) for some fixed k' depending only on k would require nonrelativizing techniques. This is because there is a relativized world [BFFT01] where NEXP ⊆ P^NP ∩ SIZE(poly). In this world, NP has fixed polynomial-size circuits, but P^NP does not."
- **§III Theorem 12 (PDF p.6):** "**Theorem 12:** Let C be a complexity class such as NP, P^NP, MA, BPP or PP. If C does not have circuits of size O(n^k), then C/1 ∩ SIZE(poly) does not have circuits of size O(n^k)."
- **§V Corollary 17 (PDF p.7):** "**Corollary 17 (Vinodchandran):** Relative to all oracles, if P^PP ⊆ MA then PP ⊄ SIZE(n^k) for any fixed k."

### 3.5 L. Chen, D. M. McKay, C. D. Murray & R. R. Williams, "Relations and Equivalences Between Circuit Lower Bounds and Karp-Lipton Theorems", CCC 2019, LIPIcs 137:30:1–30:21 (doi:10.4230/LIPIcs.CCC.2019.30, 21 pp.)

- **§1 footnote 1 (PDF p.2):** "Both Vinodchandran and Aaronson's proofs of PP ⊄ SIZE[n^k] use the Karp-Lipton-style theorem 'PP ⊂ P/poly then PP = MA', which follows from [28]. Aaronson shows further that 'PP ⊂ P/poly then PPP = MA'. From there, one can directly construct a function in PPP without n^k-size circuits."
- **§1 Theorem 4 (PDF p.3):** "**Theorem 4 (NP Circuit Lower Bounds Imply Better Karp-Lipton Collapses).** Let C ∈ {⊕P, PSPACE, PP, EXP}. Suppose NP ⊄ SIZE[n^k] for all k. Then for all ε > 0, (C ⊂ P/poly ⇒ C ⊂ i.o.-NP/n^ε). In particular, polynomial-size circuits for any C-complete language L can be constructed in NP infinitely often, with n^ε advice."

### 3.6 E. Allender & M. Koucký, "Amplifying Lower Bounds by Means of Self-Reducibility", *J. ACM* 57(3):14:1–14:36, 2010 (CCC 2008; author PDF `https://iuuk.mff.cuni.cz/~koucky/papers/gap.pdf`, 18 pp.)

- **Abstract (PDF p.1):** "We observe that many important computational problems in NC^1 share a simple self-reducibility property. We then show that, for any problem A having this self-reducibility property, A has polynomial size TC^0 circuits if and only if it has TC^0 circuits of size n^{1+ϵ} for every ϵ > 0 (counting the number of wires in a circuit as the size of the circuit)."
- **§3 Theorem 12 (PDF p.8):** "**Theorem 12** If, for every ϵ > 0, f_n is downward self-reducible to f_{n^ϵ} by a pure reduction of depth O(1/ϵ) and size s(n), and f ∈ C, then for every ϵ′ > 0, f has circuits of type C with O(s(n)n^{ϵ′}) wires."
- **§4 Theorem 18 (PDF p.9):** "**Theorem 18** Let f : {0,1}* → {0,1}* be a function, and m(n) : IN → IN be such that m(n) < n^ϵ for some 0 < ϵ < 1 and all n ≥ 2. 1. If f_n is downward self-reducible to f_{m(n)} by TC^0-reductions, then f ∈ NC and has TC^0 circuits of size 2^{n^δ} for every δ > 0. 2. If f_n is downward self-reducible to f_{m(n)} via polynomial time Turing reductions then f is in P."

### 3.7 L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal & R. Santhanam, "Beyond Natural Proofs: Hardness Magnification and Locality", ITCS 2020, LIPIcs 151:70:1–70:48 (doi:10.4230/LIPIcs.ITCS.2020.70, 48 pp.)

- **Abstract (PDF p.1):** "Hardness magnification reduces major complexity separations (such as EXP ⊈ NC^1) to proving lower bounds for some natural problem Q against weak circuit models. ... This is captured by a locality barrier: existing magnification theorems unconditionally show that the problems Q considered above admit highly efficient circuits extended with small fan-in oracle gates, while lower bound techniques against weak circuit models quite often easily extend to circuits containing such oracles."
- **§1.2 Theorem 1 (PDF p.6):** "**Theorem 1 (Equivalences for Hardness Magnification).** The following statements are equivalent: (a) Hardness of approximate MCSP against almost-linear size circuits. There exist c ≥ 1, 0 < γ < 1, and ε > 0 such that MCSP[(n^c, 0), (2^{n^γ}, n^{-c})] ∉ Circuit[N^{1+ε}]. (b) Hardness of worst-case MCSP against almost-linear size circuits. ... (d) Non-existence of natural properties against polynomial size circuits."

### 3.8 Shelf statements (downloaded library, `papers/downloads_reference_scan.md` §3)

- **Arora & Barak, `Computational complexity_ a modern approach.pdf`, PDF p.371 (book p.345):** "Lemma 17.7 PP = P <=> #P = FP." (M2, imported, not traction on B1.) Same page, PDF p.386 (book p.360), Exercise 17.5: "Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time."
- **Arora & Barak, PDF p.525 (book p.499), Theorem 23.1:** "Suppose that subexponentially strong one-way functions exist. Then there exists a constant c in N such that there is no n^c-useful natural predicate P."
- **`accnexp.pdf`, PDF p.1 (book p.459), Theorem B.1:** "Theorem B.1 (Williams, 2010) NEXP not subseteq ACC0"; PDF p.2 Theorem B.2: "For every depth d there is a delta = delta(d) > 0 and an algorithm A with the following property. Given an instance of CKT-SAT which is a depth-d ACC0 circuit with n-bit input and up to 2^{n delta} gates, the algorithm solves it in 2^{n - n delta} time."
- **`Revision2OfTR19-167.pdf`, PDF p.8, Theorem 1.18:** "An NTIME(2^n/sp(n)) GAP-SAT algorithm for n-input polynomial-size (NP intersect Co-NP)-oracle circuits, for any super-polynomial function sp(n), implies NEXP not subset (NP intersect Co-NP)/poly."
- **Pinned cslib-frontier `CslibFrontier/Computability/Complexity/Classes/PP/Vinodchandran.lean` lines 924–938:** "**Vinodchandran's theorem** ... for every fixed `k`, some language in `PP` lies in no circuit-size class `SIZE (c (n + 1) ^ k)` (either `PP ⊄ P/poly`, or `PP ⊆ P/poly` collapses `PH ⊆ PP` and imports Kannan's `Σ₃` lower bound). `theorem exists_mem_PP_notMem_SIZE (k : ℕ) : ∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧ ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ k`".

**Explicit NO-MATCH (repeated for clarity).** No opened body contains a theorem of the form `(∀ k, PP ⊄ SIZE(n^k)) → PP ⊄ SIZE(poly)`. The closest named items are Vinodchandran's dichotomy (G1: its (a) branch *is* the target, its (b) branch is the open fixed-k MA lower bound), FSW Theorem 12 (G5: downward fixed-k transfer), and CMMW19 Theorem 4 (G6: conditional collapse under an *NP* fixed-k lower bound).

## §4 SUPPORT × REACHABILITY × NOVELTY verdict before minting

See the guard table in S3. Product = 0 for G1–G10 on factor **REACHABILITY = 0**; ten `INERTNESS-<name>59` bookings, **zero candidates minted**. SUPPORT = 1 for each opened body (so no generic `SUPPORT = 0` claim is made about non-relativizing PP techniques; compare `watson_constraints_crossing_56.md` §0 S5). NOVELTY = 1 relative to C1–C9 because Vinodchandran/Aaronson/FSW/CMMW19/Allender–Koucký/Chen et al. do not appear in that nine-candidate audit; novelty does not rescue a zero reachability factor.

## §5 Barrier test and attribution disagreements (reported, never averaged)

1. **Direction and class hierarchy (S0).** `P ⊆ SIZE(poly)` (`P_subset_PPolyOn`) makes `PP ⊄ SIZE(poly) ⇒ PP ⊄ P` a valid conditional. `SIZE(n^k) ⊊ SIZE(poly)` (strict nonuniform hierarchy) makes `PP ⊄ SIZE(n^k)` at fixed k insufficient. Vinodchandran's `∀k` quantification still leaves `∃L ∀k` unproved (§7).
2. **Relativization (S1, S2).** Aaronson cs/0504048 Theorem 2 gives `PP^A` with linear-size circuits, so `PP ⊄ SIZE(poly)` is non-relativizing; Aaronson–Wigderson Theorem 3.16 shows the fixed-k bound algebrizes while the P/poly target cannot (S1+S4). The folklore oracle `P^A = NP^A, PP^A ≠ P^A` is **not** the canonical BGS 1975 TQBF/PSPACE collapse oracle (`PP^A = P^A`); attribution disagreement carried from `circuit_angle_relativization.md` §6.1, reported not averaged. Aaronson's linear-size oracle is a **third, distinct** oracle and is not conflated with either.
3. **Natural proofs (S3).** Arora–Barak Thm 23.1 blocks natural routes to `PP ⊄ P/poly` under subexponential one-way functions; consistent with K1–K8 of `watson_candidate_47.md`.
4. **Algebrization (S4).** Fixed-k PP bound algebrizes (Theorem 3.16); superpolynomial PP bound does not algebrize (S1+S4). This is a *two-sided* barrier result, not a generic "algebrization blocks everything" claim.
5. **Magnification / locality (S5).** Hardness magnification hypotheses are MCSP/MKtP/Clique/sparse-NP, not PP fixed-k bounds; the locality barrier explains why direct adaptations of known weak-model lower bounds stall.
6. **DISAGREEMENT WITH `papers/circuit_angle_relativization.md`'S NINE-CANDIDATE AUDIT.** That audit (C1–C9, §5) lists no non-relativizing PP receipt. Vinodchandran 2005 (`PP ⊄ SIZE(n^k)`, TCS 347:415–418; non-relativizing, algebrizing) and Aaronson cs/0504048 / ECCC TR05-040 (explicitly attributed, **not** cs/0504062) supply a genuine published non-relativizing PP lower bound. **SUPPORT for "a published non-relativizing PP technique exists" is nonzero (1), not 0.** The disagreement is reported here rather than averaged, and **no prior verdict changes**: Vinodchandran's bound is a *circuit-size lower bound* (SUBSTRATE, direction mismatch with the required decision-to-counting upper-bound bond and with the `PP ⊄ P/poly` quantifier lift). This matches `watson_constraints_crossing_56.md` §0 S5.
7. **Minor attribution check.** Wikipedia's PP article currently states "PP is not included in SIZE(n^k) for any k, by Kannan's theorem"; Kannan's theorem is for `Σ_2^p ∩ Π_2^p` (improved to `S_2^p`), while the PP bound is Vinodchandran 2005. Reported as a citation hygiene note, never averaged.

## §6 Unbundled verdicts (a)(b)(c), named absence, missing hypothesis

- **(a) Does such a bootstrap exist in the published literature?** **NO-MATCH in `closure(Γ59)`.** Ten opened full theorem bodies; zero have hypothesis `∀k PP ⊄ SIZE(n^k)` and conclusion `PP ⊄ SIZE(poly)`.
- **(b) What is the exact hypothesis and conclusion of the nearest named theorems?** Vinodchandran 2005 Theorem 1: `PP ⊄ P/poly ∨ ∀k MA ⊄ SIZE(n^k)`, proved via `PP ⊆ P/poly ⇒ PH = MA` (LFKN + Toda + Babai + AKSS + Kannan); Corollary 2: `∀k PP ⊄ SIZE(n^k)`. The *only* way to obtain branch (a) from Vinodchandran's own dichotomy is to prove `¬(b)`, i.e. **∃ k, MA ⊆ SIZE(n^k)** (a fixed-polynomial MA circuit upper bound), which is open (FSW p.4: "showing such lower bounds for uniform MA and smaller classes remains an important open question"). No other opened theorem has a hypothesis satisfied by `∀k PP ⊄ SIZE(n^k)`.
- **(c) Why does it not apply to `PP`?** Because (i) the premise/conclusion quantifier orders differ (`∀k ∃L_k` vs `∃L ∀p`, §7) and the hard language `L_k` may depend on k; (ii) fixed-polynomial lower bounds for uniform MA (branch (b)) are open, so branch (a) is not forced; (iii) collapse theorems G2/G10 assume `PP ⊆ P/poly` (wrong direction); (iv) downward transfer G5 stays at fixed k; (v) conditional collapse G6 assumes an NP fixed-k lower bound; (vi) Allender–Koucký amplification G7 needs `NC^1` pure self-reduction and constant-depth `TC^0` wire count; (vii) magnification G8/G9 need MCSP/MKtP hardness or restricted-class faster SAT algorithms; (viii) relativizing and algebrizing lifts are refuted by S1/S4.
- **Named absence:** `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59` — no published bootstrap lifting `∀k PP ⊄ SIZE(n^k)` to `PP ⊄ SIZE(poly)` in `closure(Γ59)`; ten `INERTNESS-<name>59` bookings (REACHABILITY = 0), no candidate minted, no atom imported.
- **Exact missing hypothesis (one of, sufficient for the target):** (M1) `∃ L ∈ PP, L ∉ PPolyOn encBits` directly (the target itself); (M2) `∃ k, MA ⊆ SIZE(n^k)` fed into Vinodchandran's Theorem 1 to force branch (a); (M3) a single uniform `L ∈ PP` with superpolynomial circuit complexity from an explicit non-relativizing, non-algebrizing construction. None is supplied by `closure(Γ59)`.

## §7 Exact-arithmetic / structural ground check (`scripts/newmath_59_ground.py`)

Fixed budget (never widened): `B1 n ∈ {4,5,6,7,8}`, `k ∈ {1,2,3}`; `B2` profile degrees and k in `{1,2,3,4,5}`; `B3` tolerance `0`, exact Python `int`, 0 floats, 0 sampling. Status `OK`, `identity_failures = 0`.

1. **Strict finite size hierarchy (Shannon-style exact circuit count).** For AND2/OR2/NOT1 circuits with constants and `s = n^k` gates, the exact upper bound on the number of syntactic circuits of size ≤ s is `1 + Σ_{t=0}^{s-1} (2(n+2+t)^2 + (n+2+t))`, compared with `2^(2^n)` Boolean functions on n bits. **14 of 15** rows force `upper_bound < 2^(2^n)`, hence a function of size > `n^k` exists at that n; the single non-forcing row is `(n=4, k=3)`: `226081 > 65536` (small-n slack, reported honestly, budget not re-widened). Representative exact rows: `(n=4,k=1,s=4)`: `491 < 65536` (slack `65045`); `(n=5,k=2,s=25)`: `21126 < 4294967296` (slack `4294946170`); `(n=8,k=3,s=512)`: `94687489 < 2^256` (slack `115792089237316195423570985008687907853269984665640564039457584007913034952447`). This illustrates the strict nonuniform hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1}) ⊆ SIZE(poly)` (formally `Cslib.Circuits.Boolean.SIZE_pow_ssubset` at pinned cslib rev) at finite n (not an asymptotic PP bound).
2. **Quantifier-order countermodel to the bootstrap step.** Model over positive integers `d, k`: profile `L_d ∈ SIZE(n^k) ⟺ d ≤ k`. Symbolic premise witness `d(k) = k + 1 > k` gives `∀ k ≥ 1, ∃ L_d ∉ SIZE(n^k)` (exact check on `k ∈ {1..5}`: `in_SIZE_nk = false` for `d = k+1` in 5/5). Symbolic conclusion refuter `k(d) = d ≥ d` gives `∀ d ≥ 1, ∃ k, L_d ∈ SIZE(n^k)` (exact check on `d ∈ {1..5}`: `in_SIZE_nk = true` in 5/5). Hence the inference `∀k ∃L_k ∉ SIZE(n^k) ⇒ ∃L ∀k L ∉ SIZE(n^k)` is **invalid** even in a class where every language has polynomial-size circuits. This is a structural countermodel to the naive bootstrap, not a claim about `PP`'s asymptotic circuit complexity.

## §8 Exact Lean-shape specification of the missing / surviving statement (shape-as-answer, Fig 5 :65-66)

No candidate survives to a Lean receipt. The **required import shape** is specified exactly in pinned cslib / in-repo vocabulary (specification only; no `.lean` file edited, no axiom, no `sorry`):

```lean
-- Pinned cslib rev 4e3058677529fddd9cbef66184387b976c00e4b0:
--   Cslib.Complexity.exists_mem_PP_notMem_SIZE (k : ℕ) :
--     ∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
--       ∀ c, L ∉ SIZE (fun n => c * (n + 1) ^ k)
--   Cslib.Complexity.P_subset_PPolyOn : P enc ⊆ PPolyOn enc
-- In-repo (TierC42/43):
--   FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42 : PEqPP42 → SharpPEqFP42
--   FrontierTierC43.sharpPEqFP43_imp_pPEqP43 : SharpPEqFP43 → PPEqP43
--   TierC43.PPEqP43 : Prop := ∀ {α : Type} (enc : α ↪ List Bool), PP enc = P enc
--   TierC42.SharpPEqFP42 : Prop := ∀ {α : Type} (enc : α ↪ List Bool), SharpP enc = FP enc

-- MISSING BOOTSTRAP (uninhabited; NOT a theorem, NOT an axiom):
def PPFixedKToPPolyBootstrap59 : Prop :=
  (∀ k : ℕ, ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c, L ∉ SIZE (fun n => c * (n + 1) ^ k)) →
  ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ PP encBits ∧ L ∉ PPolyOn encBits

-- Conditional consequence if such an atom were imported (derivable shape, NOT claimed):
--   h : ∃ L ∈ PP encBits, L ∉ PPolyOn encBits
--   ⊢ ¬ TierC43.PPEqP43
--     (intro hEq; exact h.2 ((hEq encBits ▸ Cslib.Complexity.P_subset_PPolyOn) h.1))
--   ⊢ ¬ TierC42.SharpPEqFP42
--     (via FrontierTierC43.sharpPEqFP43_imp_pPEqP43 contrapositive, i.e. Lemma 17.7
--      direction #P = FP ⇒ PP = P; #3SAT ∉ FP)
```

The type makes the missing quantifier lift explicit: the antecedent is `∀ k ∃ L_k` (Vinodchandran's `exists_mem_PP_notMem_SIZE`, a kernel receipt in pinned cslib), while the consequent is `∃ L ∀ p` (`PP ⊄ P/poly`, uninhabited in `closure(Γ59)`). No proof term is supplied, and no axiom is introduced to inhabit it.

## §9 Figures compliance (all 13 + Operators + Symbols + Fig 14, upheld simultaneously)

| figure | governing line (verbatim, `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | s_(a), s_(b), s_(c), s_(B2), s_(disagreement) kept in separate slots; no aggregate "progress toward PP ≠ P" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | anchors = opened theorem bodies, exact quantifier check, exact integer rows; Vinodchandran / Aaronson / cslib share the LFKN–Toda–Kannan evidence pool, so their agreement on fixed-k is one witness, not two |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can." ; :23 "reading. It is a reading of nothing." | shadow test and fixed tolerance precede body opening; a `PP ≠ P` claim read below the missing bootstrap break is a reading of nothing |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | domain census holds relations fixed across circuit/collapse/amplification/barrier domains; round trip from `SIZE(n^k)` to `SIZE(poly)` and back measures the exact quantifier-scope gap |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a" ; :66 "residual like anything else." ; :70 "A term is settled when the ground pays for it." | `PPFixedKToPPolyBootstrap59` bound as an ordinary uninhabited term (§8); 0 crossings because the ground paid for none |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | composing Vinodchandran with LFKN/Toda/Kannan inside `closure(Γ59)` reproduces fixed-k only; the lift is an IMPORT with SUPPORT = 0 |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 59 differs from Room 56 (joint necessary-constraint conjunction) and `circuit_angle_relativization.md` (decision-to-counting upper-bound audit): its residual is the *lower-bound amplification* quantifier lift |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | NO-MATCH booked in `closure(Γ59)`, never promoted to mathematical nonexistence; Aaronson oracle S1 and Aaronson–Wigderson S4 are the named barriers |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :22 "arity · symmetry · scale" ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | compound unbundled into (a)(b)(c) and B1/B2/B3; search keyword fractions are filters only; exact quoted bodies and quantifier witnesses carry the verdict |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `closure(Γ59)` and the fixed tolerance [A] are conventions; NO-MATCH and the ten `INERTNESS` verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | habitat = 135-PDF shelf + pinned cslib + 10 opened bodies + exact script; the §7 countermodel is a substituted habitat demonstrating quantifier invalidity, not a PP capability |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | load-bearing `⇒` (fixed-k ⇒ P/poly, uninhabited) vs `⇐` (P/poly ⇒ fixed-k, valid); description bits, actions, circuit gates, quantifier scope never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | viable paths from Vinodchandran's `∀k PP ⊄ SIZE(n^k)` to `PP ⊄ SIZE(poly)` in `closure(Γ59)`: 0; reported as `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59` |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | lower-bound-amplification reading, Karp–Lipton collapse reading, magnification/locality reading, and decision-to-counting upper-bound reading kept distinct; "non-relativizing PP" does not identify Vinodchandran's lower bound with `PP ⊄ P/poly` or with M1 |
| Operators table | :48 "production" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | load-bearing `⇒` (production of a superpolynomial-hard PP language, not present) and `¬` (NO-MATCH booking); price of the missing bond is the quantifier-order lift |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ59)` declared formal condition; `R` per slot (a)(b)(c) and G1–G10, never averaged |

**Triangulation.** Fig 6 :21-22 (composition vs import), Fig 8 :32/:39/:57 (closure idempotence, search ≠ absence, relativization barrier), Fig 9 :60 (filter ≠ witness), and Fig 12 :46/:125 (typed bond, non-additive currencies) converge on "no published bootstrap in `closure(Γ59)` lifts `∀k PP ⊄ SIZE(n^k)` to `PP ⊄ P/poly`; the missing hypothesis is `∃ k MA ⊆ SIZE(n^k)` (Vinodchandran branch (b) falsified) or a single superpolynomial-hard PP language". World corroboration: Vinodchandran TCS 2005, Aaronson cs/0504048, Aaronson–Wigderson Theorem 3.16, FSW CCC 2009, CMMW19, Allender–Koucký, Chen et al. ITCS 2020; none overrules the figures. **Strain test:** no strained line; the nine-candidate audit disagreement (§5.6), the BGS-vs-folklore attribution disagreement (§5.2), and the Wikipedia Kannan attribution note (§5.7) are reported separately, never smoothed.

## §10 BETWEEN-LOOP AGGREGATE (canonical order)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `18553a74` and candidate A-1 (bootstrap Vinodchandran's fixed-k PP bound to `PP ⊄ SIZE(poly)`); ended with the exact quantifier-order diagnosis, 10 opened full theorem bodies with verbatim quotes, a SUPPORT × REACHABILITY × NOVELTY guard with 10 named REACHABILITY = 0 `INERTNESS` bookings, `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59`, the exact missing hypothesis, an exact integer/structural check, and the exact Lean-shape specification of the missing bootstrap (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** Vinodchandran Theorem 1 dichotomy and Corollary 2 quoted verbatim from the author's TCS PostScript; Aaronson Theorem 2 oracle and footnote 3; Aaronson–Wigderson Theorem 3.16 (fixed-k algebrizes, P/poly does not); FSW Theorem 12/Corollary 17/fixed-k-vs-P/poly remark; CMMW19 Theorem 4; Allender–Koucký Theorems 12/18; Chen et al. ITCS 2020 Theorem 1/locality barrier; exact Shannon-style 15 rows (14 forced-hard) and exact symbolic quantifier-order countermodel; exact disagreement with the nine-candidate audit reported.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `PPFixedKToPPolyBootstrap59`, `PP ⊄ P/poly`, `PP ≠ P`, `#3SAT ∉ FP`, `∃ k MA ⊆ SIZE(n^k)` (Vinodchandran branch (b) negation), and M1 `SAT in P ⇒ PP = P` remain uninhabited/unproved; would close only by a non-relativizing, non-algebrizing IMPORT supplying a single superpolynomial-hard PP language (or a proof of `∃ k MA ⊆ SIZE(n^k)`), plus a Lean kernel receipt for the formalized statement.
4. **AGGREGATE SURFACED:** unbundling (a)/(b)/(c) and B1/B2/B3; `∀k ∃L_k` vs `∃L ∀p` quantifier scope; fixed-k uniform exponent vs per-language polynomial degree; non-relativizing vs algebrizing split; collapse direction vs lift direction; lower-bound substrate vs upper-bound bond; MCSP/sparse-NP magnification hypotheses vs PP fixed-k; constant-depth `TC^0` wire amplification vs unbounded-depth Boolean circuits; BGS-vs-folklore-vs-Aaronson oracle attribution; nine-candidate audit coverage disagreement.
5. **STATUS PER QUESTION:** (a) NO-MATCH for a published bootstrap in `closure(Γ59)` (formal absence, not impossibility); (b) nearest exact hypothesis/conclusion = Vinodchandran Theorem 1 `PP ⊄ P/poly ∨ ∀k MA ⊄ SIZE(n^k)` / Corollary 2 `∀k PP ⊄ SIZE(n^k)`, missing hypothesis `∃ k MA ⊆ SIZE(n^k)`; (c) does not apply to `PP` on the ten named failing terms; B2 (`PP = P ⇔ #P = FP`) MUST remain true (imported, no traction on B1).
6. **WHICH ARE ROOMS:** no further loop on `closure(Γ59)` (five named failures rules i and v); an OUTWARD import of a non-relativizing, non-algebrizing quantifier-lift theorem is a new room, not a re-run.
7. **TRAVERSAL:** Step 7 order SEARCHED first (shelf + 10 bodies), then INWARD (quantifier check and exact hierarchy rows), then OUTWARD/import (0 atoms imported); MAGNIFICATION outward from one dichotomy to the full published bootstrap literature and back to the exact missing hypothesis; no stratum dial turned.
8. **CONTRACTION:** viable published paths in `closure(Γ59)` from `∀k PP ⊄ SIZE(n^k)` to `PP ⊄ SIZE(poly)`: **0**. Separated categories: collapse-from-P/poly (G2/G10), fixed-k downward transfer (G5), conditional collapse under NP fixed-k (G6), constant-depth wire amplification (G7), MCSP/NEXP magnification (G8/G9), barrier oracles (G3/G4).
9. **SHAPE AS ANSWER:** `PPFixedKToPPolyBootstrap59` (§8) states exactly what an answer would look like in pinned cslib / in-repo Lean vocabulary, with the conditional consequence `PP ⊄ PPolyOn encBits → ¬ PPEqP43 → ¬ SharpPEqFP42` (`#3SAT ∉ FP`); the term is bound and accrues a residual of 1 (uninhabited).
10. **TRANSFER AUDIT:** carried unchanged: M2 (`PP = P ⇔ #P = FP`), `PPEqP43`, `PP ⊆ PSPACE`, `P ⊆ SIZE(poly)`, `PP ⊄ SIZE(n^k)` for every fixed k, K1–K8, BGS attribution correction, nine-candidate audit disagreement. Did NOT transfer: Vinodchandran's per-k hard language `L_k` into a single superpolynomial-hard `L` (quantifier-order loss); fixed-k algebrization (Aaronson–Wigderson Thm 3.16) into P/poly algebrization; `PP ⊆ P/poly ⇒ PH = MA` into `PP ⊄ P/poly`; `TC^0` wire amplification into unbounded-depth PP circuits; MCSP magnification into PP fixed-k. Attached at this stratum: the exact missing hypothesis `∃ k MA ⊆ SIZE(n^k)`, `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59`, ten `INERTNESS-<name>59` bookings, exact Shannon/quantifier ground.
11. **DEPTH:** deep and narrow: one unbundled lower-bound-amplification question, one declared closure, ten full theorem bodies opened, zero compiles, exact theorem-statement and quantifier granularity.
12. **DISTANCE (Doppler):** `N_before = 1` named candidate (A-1) + 1 fixed-k theorem; `N_after = 1` exact quantifier-order diagnosis + 10 opened bodies + 10 `INERTNESS` bookings + 1 named absence + 1 exact missing hypothesis + 1 Lean-shape specification + 1 attribution disagreement report. Closed = (a)(b)(c) verdicts and the audit disagreement; spawned = OUTWARD import request for the missing hypothesis; net shift = +14 named structural terms, 0 on unconditional collapse. Depth = nonuniform circuit-size / quantifier-scope stratum; error_named = yes (G1–G10 exact failing terms). ETA not computable (no closure rate from a literature audit); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** A-1 node → (1) shadow/barrier test S0–S5: relativizing and algebrizing lifts REFUTED; (2) G1–G10 opened bodies: each REACHABILITY = 0; (3) quantifier countermodel: invalid inference proved structurally; (4) (a) NO-MATCH, (b) exact dichotomy/missing hypothesis, (c) ten named failing terms; (5) `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59` and `PPFixedKToPPolyBootstrap59` typed, uninhabited. No leaf claimed kernel-discharged without its receipt.
14. **MANUFACTURE:** manufactured the exact quantifier-order countermodel, the exact Shannon-style hierarchy rows, and the typed Lean-shape specification; **no candidate bootstrap minted** (all ten guard products = 0). Survival is the ground's ruling, not manufacture.
15. **COST PROFILE AT DEPTH:** deep/narrow: opening full theorem bodies and checking exact hypothesis/conclusion dominated; manufacture cheap; certification not attempted (records-only) and not owed for this report.
16. **WORK SPLIT:** search-and-audit heavy (~90% locating/opening/quoting theorem bodies, ~10% exact quantifier/arithmetic check); next allocation is OUTWARD on `∃ k MA ⊆ SIZE(n^k)` or a single superpolynomial-hard PP language, not further inward search in `closure(Γ59)`.
17. **REPEAT / STATUS:** one loop on `closure(Γ59)`; no second loop on the same closure (five named failures rule v). Reach fell by ten refused standing-to-compose terms; no crossing atom was accepted.

## §11 Five named failures audit

1. **Rooms that rename a closure:** closure named in §0 [D] before the census; `p_vs_NP_conditional45`, `PP ⊄ SIZE(n^k)`, M2, and K1–K8 carried, not re-issued; no second loop on `closure(Γ59)`.
2. **Anchor read too narrowly:** full theorem bodies opened and quoted verbatim for all G1–G10 (no abstract-as-receipt); kernel receipts for formal in-repo statements; exact cslib declaration names at pinned rev; exact integer/structural computation anchor; nine-candidate audit disagreement, BGS-vs-folklore-vs-Aaronson attribution disagreement, and Wikipedia Kannan attribution note reported verbatim, never averaged; no citation promoted to a kernel receipt and no kernel term demanded for informal barriers.
3. **Inert vocabulary:** every named term decides a step (`ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59`, ten `INERTNESS-<name>59` with the zero factor named, `PPFixedKToPPolyBootstrap59`, `∃ k MA ⊆ SIZE(n^k)`, S0–S5); no descriptive label kept that cannot refuse a candidate.
4. **Pricing that is descriptive:** 0 tolerance widened, 0 refusals booked post-hoc ([A]); four separate prices (description bits / actions / circuit gates / quantifier scope); exact integer arithmetic with 0 identity failures; fixed-k vs P/poly priced in quantifier scope, not averaged.
5. **Repetition as traction:** 1 loop, 1 closure searched; Vinodchandran/Aaronson/cslib receipts imported as anchors, not re-derived; M2 imported, not re-proved; room-47 K1–K8 and room-56 S5 carried, not re-litigated.

## §12 Explicit no-receipt / no-claim statement

- **No receipt:** this room produced **zero Lean kernel receipts**, zero new `.lean` declarations, zero axioms, zero `sorry`, and zero new atoms in `closure(Γ59)`. Every quoted theorem above has a **published-statement / citation anchor** (opened body plus venue/page/URL), not a kernel receipt. In particular Vinodchandran's `PP ⊄ SIZE(n^k)`, Aaronson's linear-size oracle, Aaronson–Wigderson Theorem 3.16, and FSW/CMMW19/Allender–Koucký/Chen et al. theorems are world statements quoted from opened PDFs/PostScript; none is a checked Lean term in this repository by virtue of this report. The pinned cslib receipt `Cslib.Complexity.exists_mem_PP_notMem_SIZE` is prior work, not minted here.
- **No claim:** this room makes **no `P = NP` claim, no `P != NP` claim, and no unconditional `#3SAT ∉ FP` or `PP ≠ P` claim**. It does **not** claim `PP ⊄ P/poly`, does **not** claim that no bootstrap can ever exist, and does **not** claim that `∀k PP ⊄ SIZE(n^k)` implies `PP ⊄ P/poly`. The reported facts are: (i) within `closure(Γ59)`, ten opened published bootstrap/amplification/transfer bodies yield **NO-MATCH** for the requested lift (every guard product `= 0` on REACHABILITY); (ii) the nearest exact statement is Vinodchandran's dichotomy `PP ⊄ P/poly ∨ ∀k MA ⊄ SIZE(n^k)` whose open missing hypothesis is `∃ k MA ⊆ SIZE(n^k)`; (iii) a relativizing or algebrizing lift is refuted by Aaronson's oracle (Theorem 2) together with Aaronson–Wigderson Theorem 3.16; (iv) the disagreement with `papers/circuit_angle_relativization.md`'s nine-candidate audit (SUPPORT = 1 for a non-relativizing PP lower bound, SUBSTRATE, wrong direction) is reported, not averaged. By [D], every absence is a formal condition on `closure(Γ59)`, not mathematical absence.
