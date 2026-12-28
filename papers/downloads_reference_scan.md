# Records-only reference scan of the downloaded library: ingredients for the decision-to-counting leg

MODE: grounded. Room: DOWNLOADS-SCAN (records only). Deliverable: this file ONLY. No `.lean` file touched; no sibling paper touched; no build run; no axiom, no new atom, no P = NP or P != NP claim.

```
DECIDES:     if the downloaded reference shelf contains a quoted theorem, algorithm, or
             proof technique for SAT in P => majority (PP) or exact count (#P)
             -> record exact page/theorem quotes and rank the concrete ingredients;
             if it contains only the relativizing PP = P <=> #P = FP bridge plus
             isolation and Williams speedups
             -> book that unbundling and report "no non-relativizing conversion found"
                (A = B here: both acts produce this census, so the scan pays by refusal
                 of an unearned ingredient, not by a new theorem).
HOURS:       one records-only scan pass over 135 PDFs (132 in Downloads, 3 in _pdf_scan);
             text extraction, targeted phrase search, exact-page verification. No Lean
             build hours. No kernel receipts produced.
PRIOR CASE:  _pdf_scan/SCAN_NOTES.md (three textbooks already scanned; this room cites
             only NEW passages), PvNP-Lean/papers/cslib_pp_sharp_inventory.md (sibling
             room on Lean API), PvNP-Lean/papers/read_arxiv_2603_22211.md (sibling room
             auditing an external arXiv claim; not evaluated here),
             PvNP-Lean/papers/methods_canon.md :8-16 (pinned done-when).
ANALOGUE:    a librarian checking a fixed shelf against one named missing volume
             (actors: shelf / searcher / missing step; currency: exact quoted statements;
             anchor: the finite shelf as scanned). Monty-Hall fractional keyword coverage
             is search only; finding many pages with "counting" is not finding the bridge.
LIMIT:       at 10^6 pages or one year, this shelf is finite and already exhausted here;
             the scan's cost stays bounded by the shelf, but its silence is silence of
             this closure only, not mathematical absence.
```

## 0. Before-room closure declaration [D], fixed tolerance [A], coverage [B], unbundling [C], anchor currency

- **[D] Scanned library and `closure(Gamma)` declared before the census:** the scanned library is every `*.pdf` in `C:\Users\Admin\Downloads` (132 files) plus every `*.pdf` in `C:\Users\Admin\Desktop\decode\_pdf_scan` (3 files), 135 files total, checked on 2026-12-28. `closure(Gamma)` for this room is the finite set of extractable text (pymupdf `get_text`) of those 135 files, plus title-page renders for image-only PDFs whose names could plausibly be CS/complexity (`08995844-MIT.pdf`, `math proof theory.pdf`, `t2.pdf`). Every "no relevant hit" below means *no qualifying statement in this finite closure*, not mathematical nonexistence. **Unclosed-universe / compound-of-infinity caveat:** the downloadable literature is an open-ended, evolving universe (compound of infinity); a missing conversion theorem in this scanned closure is a formal condition on this room's closure, not a proof of unprovability, and no absence is promoted to a receipt. No new atom, no axiom, and no P = NP / P != NP claim is introduced by this room.
- **[A] Sliderule / how tolerance is fixed in advance, refusal booked, never re-widened:** a file counts as RELEVANT only if it yields an exact, page-locatable theorem number, algorithm, or named proof technique with a verbatim-quoted statement bearing on (a) decision-to-counting/majority conversions, (b) arithmetization / algorithmic-method / Williams-style speedups applied to counting, (c) isolation lemma / unique-witness reductions, or (d) explicit barriers to such conversions. CORROBORATING is reserved for restricted-model analogues, negative-boundary statements, and in-house records (never external authority). Everything else is booked NO RELEVANT HIT with its reason. Refusals booked in advance, never re-widened: (i) an approximate-counting consequence of P = NP is NOT accepted as exact counting; (ii) an algebraic VP/VNP separation is NOT accepted as a Boolean decision-to-counting conversion; (iii) a model-specific separation (communication complexity, branching programs) is NOT accepted as a Turing-machine conversion; (iv) a citation or preprint is NOT accepted as a Lean kernel receipt; (v) keyword counts are NOT accepted as hits.
- **[B] Monty-Hall fractional coverage:** keyword hit counts across the library were used as **search only** to locate candidate pages. Fractional coverage (for example "147 pages mention counting in the Handbook") is not a proof obligation and is not reported as a receipt; only exact quoted passages with page numbers discharge the room's obligation.
- **[C] Unbundle-vs-import (two independent moves):** the single compound residue "convert a polynomial-time SAT algorithm into a polynomial-time majority or exact-counting algorithm" is actually two named errors with different currencies:
  1. **M1 (non-relativizing):** `SAT in P => PP = P` (decision to majority). This is the genuinely open leg; no file in `closure(Gamma)` supplies it.
  2. **M2 (relativizing, elementary):** `PP = P => #P = FP` (majority to exact count, via threshold decision and binary search). This IS supplied verbatim by three textbooks in the shelf (Arora-Barak Lemma 17.7; Goldreich Proposition 6.15 + Exercise 6.20; Du-Ko Theorem 9.6 proof). Importing M2 does NOT discharge M1; unbundling M1 does NOT supply M2.
  A second unbundling applies to isolation: **Valiant-Vazirani affine/pairwise hashing isolation** (Arora-Barak Thm 17.18, Goldreich Thm 6.29) and **Mulmuley-Vazirani-Vazirani weighted min-weight isolation** (Du-Ko Lemma 6.48, Jukna Lemma 15.4) are two named lemmas, both imported into the shelf, neither of which by itself converts decision-SAT to exact counting deterministically.
- **Anchor currency (five named failures, rule ii):** this is a records-only literature census. The anchor is the **published theorem statement plus exact page number**, checked by direct text extraction from the downloaded file. It is a citation/statement anchor, NOT a kernel receipt; no Lean term is demanded for an informal technique, and no citation is promoted to a kernel receipt. Statements from the three already-scanned textbooks are cited only where they are NEW passages absent from `_pdf_scan/SCAN_NOTES.md`.

## 1. Single question (as asked)

Among these downloaded references, what concrete theorems, algorithms, or proof techniques bear on (a) non-relativizing conversions from decision (SAT in P) to counting/majority (#P subset FP / PP = P), (b) arithmetization / algorithmic-method / Williams-style speedups applied to counting, (c) isolation lemma / unique-witness reductions, (d) explicit barriers showing why such conversions are hard?

**Result in one line:** the shelf contains the elementary relativizing bridge M2 (`PP = P <=> #P = FP`), three isolation lemmas, a Williams/Yates arithmetized speedup toolkit, and the standard barrier statements; it contains **no theorem, algorithm, or proof of M1** (`SAT in P => PP = P`), and Arora-Barak Exercise 17.5 explicitly records exact counting from P = NP as unknown.

## 2. File-by-file census

Page notation: `PDF p.N` = 1-based page in the PDF file; `book p.M` = printed page where the book has one. Duplicate downloads of the same textbook are listed once with both paths named.

### 2.1 RELEVANT (exact quoted ingredients, see section 3 for verbatim passages)

| File | Bearing | Verdict |
|---|---|---|
| `Computational complexity_ a modern approach.pdf` (Arora & Barak 2009; identical copy in `Downloads` and `_pdf_scan`) | (a) Lemma 17.7 `PP = P <=> #P = FP`, Def 17.6 PP; (b) Lemma 17.22 modulus-amplifying polynomials, Toda step 2; (c) Thm 17.18 VV, Lemma 17.19 pairwise hashing, Cor 17.20; (d) Thm 3.7 BGS, Thm 23.1 natural proofs, Thm 7.15 Sipser-Gacs contrast | RELEVANT (new passages beyond `SCAN_NOTES.md`, which already noted Ex 17.5, Thm 17.11, Thm 17.14 and Toda's placement) |
| `Computational Complexity_ A Conceptual Perspective.pdf` (Goldreich 2008; identical copy in `Downloads` and `_pdf_scan`) | (a) Prop 6.15 threshold decision equals exact count by binary search; Ex 6.20 PP Cook-reducible to #P and vice versa; Def 2.14/Prop 2.15 self-reducibility of SAT search; (c) Thm 6.29 VV with explicit `1/(8(ell+1))` success | RELEVANT (new passages beyond `SCAN_NOTES.md`) |
| `Du_Ko_Theory_of_Computational_Complexity.pdf` (Du & Ko 2014; also `Theory of Computational Complexity (Du_...).pdf` in `Downloads` and `_pdf_scan`) | (a) Thm 9.6 proof: explicit PP machine accepting `f(x) > m` + binary search; (c) Lemma 6.48 MVV isolation lemma, Thm 9.24 `NP subset BP(xor P)`; (d) Thm 9.33 / 9.35 relativized `xor P` vs `PH` separation, Thm 4.14 BGS, §4.4 unrelativizable techniques | RELEVANT (new passages beyond `SCAN_NOTES.md`, which already noted Thm 9.6 statement, Cor 9.30, isolation provenance and BGS remark) |
| `accnexp.pdf` (Arora & Barak, Appendix B: `NEXP not subset ACC0`, 7 pp.) | (b) Thm B.1 Williams 2010, Thm B.2 `2^{n-n^delta}` ACC0 CKT-SAT, Thm B.3 Yao-Beigel-Tarui SYM+, Lemma B.4 Yates/FFT all-points multilinear evaluation, Ex B.1; (c) VV Lemma 17.19 used for OR-gate fan-in reduction; (d) natural-proofs duality and Remark B.6 (approximate SAT with >= 1/10 fraction suffices) | RELEVANT |
| `Revision2OfTR19-167.pdf` (Dhayal & Impagliazzo, ECCC TR19-167 rev 2, 38 pp.) | (b) Thm 1.16, Thm 1.18 GAP-SAT/CAPP with `(NP intersect coNP)` oracles => `NEXP not subset (NP intersect coNP)/poly`; Karp-Lipton/Meyer `P = NP => EXP not subset P/poly`; (d) Thm 1.7 unique property, Williams equivalence `NEXP not subset C` <=> `P/log n` constructive property, natural proofs | RELEVANT |
| `Boolean Function Complexity_ Advances and Frontiers  .pdf` (Jukna 2011, 624 pp.) | (c) §15.3 "Counting versus nondeterminism", Lemma 15.4 MVV isolation `Prob >= 1 - n/N`, Thm 15.5 Wigderson `xor BP(f) <= c^n NBP(f)`; (d) Appendix A.2 natural proofs definition + theorem, p.572 algebrization | RELEVANT |
| `Handbook of Satisfiability` (Biere, Heule, van Maaren, Walsh eds., 2009, 981 pp.), Ch. 20 Model Counting | (a) §20.1 counting reduction `(R,S)`, parsimonious reductions, PP as majority of certificates, `P^PP = P^#P` (Angluin), MSB/bit-by-bit; §20.2.1 Algorithm 20.1 CDP exact DPLL counting with `2^{n-t}` branch weight (negative evidence for naive decision->count); (c) §20.3 XOR-streamlining with VV86 random parity hashing / Stockmeyer Sto85 | RELEVANT |

### 2.2 CORROBORATING (bounded analogue, negative boundary, or in-house record; not external authority for M1)

| File | What it contributes | Verdict |
|---|---|---|
| `jukna2005.pdf` (Jukna, IPL 96 (2005) 202-206, 5 pp.) | Best-partition communication analog: `P` proper subset of `RP intersect coRP`, while fixed-partition has `P = NP intersect coNP` (PDF p.2, book p.203). Model-dependent decision/class-collapse behavior; no decision-to-counting theorem | CORROBORATING (model dependence only) |
| `paper.pdf` (VP != VNP over every field, Anthropic preprint, 70 pp.) | PDF p.1 (book p.1): "This is the algebraic analogue of the conjecture P != NP, but it does not settle that conjecture" and "no implication in the other direction is known". Algebraic lower bound for permanent/HC; explicitly does not transfer to Boolean counting | CORROBORATING (negative transfer boundary; preprint, not a kernel receipt) |
| `What_P_versus_NP_Whittles_Down_To_v12.pdf` (3 identical copies: base, `(1)`, `(2)`, 56 pp.) | Own record: §8.5 four named borders (PDF p.21): BGS 1975, Razborov-Rudich 1994, Mahaney 1982, Ladner 1975 | CORROBORATING (in-house record, not external authority) |
| `A_Machine_Verified_Antichecker_Ladder_v2.pdf` (19 pp.) | Own record: §7 barrier audit (PDF p.14), naturality calibration of the program's own property | CORROBORATING (in-house record) |
| `CITATIONS - FINAL.pdf` (17 pp.) | Own bibliography: BGS75 (PDF p.3), Razborov-Rudich 1997 and Aaronson-Wigderson 2009 (PDF p.4) | CORROBORATING (in-house provenance) |
| `Tether - Specs.pdf`, `math proof theory.pdf`, `tether math formalization proof.pdf`, `aotf.pdf`, `The_Tether_Figures*.pdf`, `TETHER_ARCHITECTURE_FIGURES_amended.pdf`, `THE_SEAT_MAP_Field_Guide_amended.pdf`, `How a Society of Agents Would Work, in Tether Terms.pdf`, `Egocentric - Agent View.pdf`, `Allocentric - Network View (old).pdf`, `The released agent vs the Tether, and its Umwelt ranking.pdf`, `The Tether Workbench - rough sketch.pdf`, `markdowntotext-202608190554.pdf` | Own Tether corpus; "isolation" occurrences are island-model isolation (`Tether - Specs.pdf` PDF p.18, p.37), not computational isolation. Image-only Tether PDFs checked by metadata/title-page render | CORROBORATING / NO RELEVANT HIT (own record, not external authority) |

### 2.3 NO RELEVANT HIT (named explicitly; no padding)

- `978-3-030-99429-7.pdf` (FASE 2022, LNCS 13241, 357 pp.): software engineering proceedings. Exact search found only "majority classifier"/"majority of cases" (PDF pp.146-148, 162, 237, 242, 249, 268, 272, 308), "Williams" as a person citation (p.165), and "over integers" in an arithmetic-expression grammar (p.119). No #P, PP, isolation, arithmetization, or barrier theorem.
- `HeFJoC03.pdf` (Heylighen & Joslyn, "Cybernetics and Second-Order Cybernetics", 15 pp.): one regex match "Toda" in a name list (PDF p.3), not Toda's theorem. No relevant hit.
- `2405.17739v1.pdf` (Prather & Reeves, generative AI for novice programmers, 27 pp.): no strict hit in (a)-(d).
- `2506.14276v2.pdf` (Cole et al., deep learning for ARC, 21 pp.): no strict hit.
- `2506.21734v3.pdf` (Wang et al., Hierarchical Reasoning Model, 24 pp.): no strict hit.
- `2603.15031v1.pdf` (Kimi Team, Attention Residuals, 21 pp.): no strict hit.
- `High Quality Test Pattern Generation and Boolean Satisfiability.pdf` (212 pp.) and `Test Pattern Generation using Boolean Proof Engines.pdf` (195 pp.): SAT-based ATPG engineering. Only "majority of faults", "#PIs", and author named Williams appear (e.g. pp.23, 92, 181, 204 / pp.26, 172, 184). No counting/PP algorithm or complexity theorem.
- `paper (1).pdf` (BSD conjecture, 896 pp.), `paper (2).pdf` (Arithmetic tensor geometry, 104 pp.), `paper (3).pdf` (Schanuel's conjecture, 21 pp.): regex "nexp" matched "nonexpanding"/"nonexpansive", not NEXP; no complexity conversion.
- `612925455.pdf` / `Arithmetic algebraic geometry.pdf` (IAS/Park City vol. 9), `Diophantine Geometry_ An Introduction.pdf` (Hindry-Silverman): math with broken font encodings and incidental "relativization"/"toda" substrings; no relevant hit.
- `08995844-MIT.pdf` and `08995844-MIT (1).pdf` (identical, 762 pp.): image-only scan. Title page rendered and checked: Brian Cantwell Smith, "Procedural Reflection in Programming Languages", MIT PhD thesis, February 1982. Programming languages, no text layer, no relevant hit on (a)-(d).
- `aotf.pdf` (32 pp.), `architects.pdf` (24 pp.), `combo.pdf` (26 pp.), `hiw.pdf` (55 pp.), `lonnie.pdf` (1 p.), `t2.pdf` (1 p.), `interesting discussion between proctor and reviewer, both agents.pdf` (5 pp.), `Figure_13_The_Minimum_Viable_Set.pdf` (1 p.), `The Geometry of Spacetime PDF.pdf` (469 pp.): image-only / in-house / personal; metadata identified them as Tether docs, ARC writeups, a cartoon, a Scribd export. No relevant hit.
- Non-CS personal files (financial plans, earnings statements, CVs, resumes, medical allergy results, relationship/therapy handouts, recipes/food-assembly papers, Navier-Stokes manuscripts, ARC-AGI engineering reports, Nature s41586-023-06668-3, travel/order/bandage files): filtered out by header/abstract check; no relevant hit.

## 3. Exact quoted passages with page numbers

All quotes are verbatim up to PDF line wrapping and font ligatures; wording in square brackets is explanatory only. Page numbers are `PDF p.N` and, where printed, `book p.M`.

### (a) Decision to majority to exact count: the relativizing bridge that IS in the shelf

1. **Arora & Barak, `Computational complexity_ a modern approach.pdf`, PDF p.371 (book p.345), Definition 17.6 and Lemma 17.7:**
   > "Definition 17.6 (PP) A language L is in PP if there exists a polynomial-time TM M and a polynomial p : N -> N such that for every x in {0,1}*, x in L <=> |{u in {0,1}^{p(|x|)} : M(x,u) = 1}| >= 1/2 * 2^{p(|x|)}"
   > "Lemma 17.7 PP = P <=> #P = FP."
   > "Proof: The nontrivial direction is that if PP = P, then #P = FP. Let f be a function in #P. Then there is some polynomial-time TM M such that for every input x, f(x) is the number #M(x) of strings u in {0,1}^m such that M(x,u) = 1, where m is some polynomial in |x| that is the length of certificates that M takes."
   > "If PP = P then we can determine in polynomial-time if #M_N+M(x) = N + #M(x) >= 2^m (17.2). Thus to compute #M(x) we can use binary search to find the smallest N that satisfies (17.2), which will equal 2^m - #M(x)."
   > "Intuitively speaking, PP corresponds to computing the most significant bit of functions in #P: if the range is [0, N - 1], we have to decide whether the function value is >= N/2."
   This is M2, settled and relativizing. It does NOT give M1.

2. **Arora & Barak, PDF p.370 (book p.344), §17.2 (boundary of what is known):**
   > "Since computing the number of certificates is at least as hard as finding out whether a certificate exists, if #P = FP, then NP = P. We do not know whether the other direction also holds: whether NP = P implies that #P = FP. We do know that if PSPACE = P, then #P = FP, since counting the number of certificates can be done in polynomial space."
   And PDF p.386 (book p.360), Exercise 17.5 (already noted in `_pdf_scan/SCAN_NOTES.md`, quoted here only to fix the refusal boundary):
   > "Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time."

3. **Goldreich, `Computational Complexity_ A Conceptual Perspective.pdf`, PDF p.229 (book p.203), Proposition 6.15:**
   > "Proposition 6.15 (a decisional version of #P): For any f in #P, deciding membership in S_f def= {(x, N) : f(x) >= N} is computationally equivalent to computing f."
   > "Computing f is reducible to deciding S_f by using a binary search (see Exercise 2.9). This relies on the fact that, on input x and oracle access to S_f, we can determine whether or not f(x) >= N by making the query (x, N). Note that we know a priori that f(x) in [0, 2^{p(|x|)}]."
   Same for PDF p.261 (book p.235), Exercise 6.20:
   > "Prove that PP is Cook-reducible to #P and vice versa."

4. **Du & Ko, `Du_Ko_Theory_of_Computational_Complexity.pdf`, PDF p.346 (book p.336), proof of Theorem 9.6 `P^#P = P^PP`:**
   > "For any integer m >= 0, let w_m denote its binary expansion. We design in the following a PTM M that accepts (x, w_m) if and only if f(x) > m. Thus, the function f(x) can be computed by a binary search using L(M) in PP as the oracle."
   > "Note that Pr[M(x) = 1] = (2^{p(n)} - m + f(x))2^{-(p(n)+1)}, and so Pr[M(x) = 1] > 1/2 if and only if f(x) > m."
   Also PDF p.344 (book p.334), opening of Chapter 9:
   > "complexity of a counting problem cannot be characterized precisely from the complexity of the corresponding decision problem."

5. **Handbook of Satisfiability, Ch. 20 §20.1, PDF p.650 (book p.635):**
   > "There are two parts to a counting reduction from B to A: a polynomial-time computable function R that maps an instance z of B to an instance R(z) of A, and a polynomial-time computable function S that recovers from the count N of R(z) the count S(N) of z."
   PDF p.651 (book p.636):
   > "While #P is a class of function problems (rather than decision problems, for which the usual complexity classes like P and NP are defined), there does exist a natural variant of it called PP (for 'probabilistic polynomial time') which is a class of essentially equally hard decision problems. For a polynomial-time decidable relation Q, the corresponding PP problem asks: given x, is (x, y) in Q for more than half the y's? The class PP is known to contain both NP and co-NP, and is quite powerful. The proof of Toda's theorem mentioned earlier in fact relies on the equality P^PP = P^#P observed by Angluin [Ang80]."
   > "The other direction is a little less obvious, and uses the fact that PP has the power to provide the 'most significant bit' of the answer to the #P query and it is possible to obtain all bits of this answer by repeatedly querying the PP oracle on appropriately modified problem instances."

6. **Handbook of Satisfiability, §20.2.1, PDF p.652 (book p.637), Algorithm 20.1 CDP (negative evidence on naive decision-to-count):**
   > "when a branch is declared satisfied and the partial truth assignment at that point has t fixed variables ... we associate 2^{n-t} solutions with this branch ... The model count for the formula is finally computed as the sum of such 2^{n-t} counts obtained over all satisfied branches."
   Even with a polynomial-time SAT decision oracle pruning every unsatisfiable subtree, the recursion still sums over every satisfying branch; this is why self-reducibility of SAT search (Goldreich Prop 2.15) does not yield counting.

7. **Arora & Barak, PDF p.161-162 (book p.135-136), Theorem 7.15 (Sipser-Gacs) and §7.5 (contrast showing why M1 is not a routine collapse):**
   > "Furthermore, we show that BPP is a subset of Sigma_2^p intersect Pi_2^p and so if NP = P, then BPP = P."
   > "Theorem 7.15 (Sipser-Gacs Theorem) BPP subset Sigma_2^p intersect Pi_2^p."
   PP is not BPP: Arora-Barak PDF p.371 (book p.345) notes "the fraction of accepting paths in the two cases could be >= 1/2 or <= 1/2 - exp(-n), and the lack of a 'gap' between the two cases means that random sampling would require exp(n) trials".

### (b) Arithmetization / algorithmic-method / Williams-style speedups

8. **`accnexp.pdf` (Arora-Bak Appendix B), PDF p.1 (book p.459), Theorem B.1:**
   > "Theorem B.1 (Williams, 2010) NEXP not subseteq ACC0"
   > "Williams's proof gives a fairly general way to translate a different meta-algorithm for C (a slightly non-trivial circuit satisfiability algorithm) into a lower bound showing that NEXP not subset C."
   PDF p.2 (book p.460), Theorems B.2, B.3 and Lemma B.4:
   > "Theorem B.2 For every depth d there is a delta = delta(d) > 0 and an algorithm A with the following property. Given an instance of CKT-SAT which is a depth-d ACC0 circuit with n-bit input and up to 2^{n delta} gates, the algorithm solves it in 2^{n - n delta} time."
   > "Theorem B.3 ([Yao90, BT91]) There is an algorithm that given any ACC0 n-variable circuit C of depth d and size s runs in s^{polylog(s)} and outputs a SYM+ circuit (P, Theta) of degree at most polylog(s) and size at most s^{polylog(s)} such that Theta(P(x)) = C(x) for every x in {0,1}^n."
   > "Lemma B.4 There is an algorithm that given an integer multilinear polynomial P(x1, ..., x_n') = sum_{y in {0,1}^{n'}} P-hat(y) prod x_i^{y_i} in the form of the array P-hat : {0,1}^{n'} -> Z, outputs the evaluations of P on all inputs in {0,1}^{n'} in time 2^{n'} poly(n', log s) where s = max_y |P-hat(y)|."
   > "Lemma B.4 is proven via a simple but clever dynamic programming algorithm, somewhat reminiscent of the Fast Fourier Transform, see Exercise B.1."
   PDF p.4 (book p.462), Remark B.6:
   > "The proof above does not really require a full-fledged satisfiability algorithm for ACC0. It's enough to come up with an approximate satisfiability algorithm that distinguishes between circuits that are unsatisfiable and those that have, say, at least 1/10 fraction of satisfying assignments."
   PDF p.7 (book p.465), Exercise B.1 (Yates 1937 via Williams 2010): "Give a 2^n poly(n, s)-time algorithm that given the length 2^n array P-hat(0^n), ..., P-hat(1^n) outputs the array P(0^n), ..., P(1^n)."
   Relevance: this is the exact all-points evaluation (zeta-transform) primitive; combined with a coefficient-producing arithmetization it is a counting-shaped engine, but the shelf supplies no polynomial-time coefficient producer from SAT in P.

9. **`Revision2OfTR19-167.pdf`, PDF p.8 (book p.8), Theorem 1.18 and surrounding definitions:**
   > "We also extend Williams's connection between non-trivial GAP-SAT algorithm and NEXP lower bounds. GAP-SAT is the promise problem, where the positive inputs are tautology circuits, and negative inputs are s-size circuits that have at most 2^{n(1 - 1/s)} satisfying assignments. Note that, a tautology or a CAPP algorithm also imply a GAP-SAT algorithm. CAPP is the problem of computing the acceptance probability of s-size circuits within an additive error of +/- 1/s."
   > "Theorem 1.18. An NTIME(2^n/sp(n)) GAP-SAT algorithm for n-input polynomial-size (NP intersect Co-NP)-oracle circuits, for any super-polynomial function sp(n), implies NEXP not subset (NP intersect Co-NP)/poly."
   Same page, Karp-Lipton/Meyer:
   > "the first paper where the non-uniform class P/poly was discussed (by Karp and Lipton [55]), where one of the corollaries (credited to Meyer) is that P = NP => EXP not subset P/poly."
   PDF p.4 (book p.4): "for any super-polynomial function sp, a 2^{n/sp(n)} time Ckt-SAT algorithm for polynomial-size Boolean circuits implies NEXP not subset P/poly."

10. **Arora & Barak, PDF p.383 (book p.357), Lemma 17.22 (modulus-amplifying polynomials used by both Toda and Williams):**
    > "Lemma 17.22 There is a (deterministic) polynomial-time transformation T that, for every formula Boolean alpha formula beta = T(alpha, 1^ell) is such that alpha in xorSAT => #(beta) = -1 (mod 2^{ell+1}); alpha not in xorSAT => #(beta) = 0 (mod 2^{ell+1})"
    And `accnexp.pdf` PDF p.5 (book p.463): "The proof of Theorem B.3 uses the ideas of the proof of Toda's Theorem (Theorem 17.14)... We will use a family of univariate polynomials over the integers {P_t} such that P_t has degree at most t^10 (with coefficients of size at most 10^t) and such that P_t(y) (mod 3^t) = y (mod 3). (These are known as Modulus amplifying polynomials, see also Lemma 17.22 and Problem B.3.)"

### (c) Isolation lemma and unique-witness reductions

11. **Arora & Barak, PDF p.380 (book p.354), Theorem 17.18 and Lemma 17.19:**
    > "Theorem 17.18 (Valiant-Vazirani Theorem [VV86]) There exists a probabilistic polynomial-time algorithm f such that for every n-variable Boolean formula phi: phi in SAT => Pr[f(phi) in USAT] >= 1/(8n); phi not in SAT => Pr[f(phi) in SAT] = 0"
    > "Lemma 17.19 (Valiant-Vazirani Lemma) Let H_{n,k} be a pairwise independent hash function collection from {0,1}^n to {0,1}^k and S subseteq {0,1}^n such that 2^{k-2} <= |S| <= 2^{k-1}. Then Pr_{h in R H_{n,k}}[there is a unique x in S satisfying h(x) = 0^k] >= 1/8"
    And PDF p.381 (book p.355): "It is an open problem to boost the probability of 1/8n in the Valiant-Vazirani reduction to USAT (Theorem 17.18) to even a constant, say 1/2."

12. **Goldreich, PDF p.243 (book p.217), Theorem 6.29 (VV isolation with exact probability bound):**
    > "Theorem 6.29: Let R in PC and suppose that every search problem in PC is parsimoniously reducible to R. Then solving the search problem of R (resp., deciding membership in S_R) is reducible in probabilistic polynomial time to finding unique solutions for R (resp., to the promise problem (US_R, S_R)). Furthermore, there exists a probabilistic polynomial-time computable mapping M such that for every x in S_R it holds that Pr[M(x) in S_R] = 1, whereas for every x in S_R it holds that Pr[M(x) in US_R] >= 1/poly(|x|)."
    Proof, PDF p.245 (book p.219): "Thus, Pr[M(x) in US_R] >= 1/(8(ell + 1)), and the theorem follows."

13. **Du & Ko, PDF p.256 (book p.244), Lemma 6.48 (MVV Isolation Lemma), and PDF p.360 (book p.350), Theorem 9.24:**
    > "Lemma 6.48 (Isolation Lemma) Let S be a finite set {x1, ..., x_n} with a weight w_i, chosen independently and randomly from 1 to 2n, assigned to each element x_i, for 1 <= i <= n. Let F be a nonempty family of subsets of S. For each set T in F, its weight is the total weight of elements in T. Then, with probability at least 1/2, there is a unique minimum-weight set T in F."
    > "Theorem 9.24 NP subseteq BP(xor P)."
    > "Therefore, this is a random reduction from F to the parity of the minimum-weight truth assignments to F."
    PDF p.361 (book p.351): "The above proof relativizes; in particular, it holds relative to an oracle in Pi_{k-1}^P."

14. **Jukna, `Boolean Function Complexity_ Advances and Frontiers  .pdf`, PDF p.456 (book p.444), §15.3 "Counting versus nondeterminism", Lemma 15.4, and PDF p.457 (book p.445), Theorem 15.5:**
    > "Lemma 15.4 (Mulmuley-Vazirani-Vazirani 1987) For every family F of subsets of X, Prob[w is isolating for F] >= 1 - n/N."
    > "Theorem 15.5 (Wigderson 1994) There is a constant c such that for every boolean function f of n variables, we have that xor BP(f) <= c^n * NBP(f)."
    This is a restricted-model (branching-program) decision-to-parity-count conversion using isolation, not a Turing-machine conversion.

15. **Handbook of Satisfiability, §20.3, PDF p.663 (book p.648), XOR-streamlining:**
    > "A surprising feature of this approach is that it does not depend at all on how the solutions are distributed throughout the search space. It relies on the very special properties of random parity constraints, which in effect provide a good hash function, randomly dividing the solutions into two near-equal sets. Such constraints were earlier used by Valiant and Vazirani [VV86] in a randomized reduction from SAT to the related problem UniqueSAT ... Stockmeyer [Sto85] had also used similar ideas under a theoretical setting."

### (d) Explicit barriers bearing on decision/counting conversions

16. **Du & Ko, PDF p.366 (book p.356), Theorem 9.33, and PDF p.368 (book p.358), Theorem 9.35:**
    > "Theorem 9.33 There exists a set A such that xor P^A not subseteq PH^A and, hence, PH^A is a proper subset of P^{#P^A} subseteq PSPACE^A."
    > "Theorem 9.35 Let k >= 0. Relative to a random oracle A, xor P^A not subseteq Sigma_k^{P,A}."
    Relevance: the separation between counting/parity classes and the decision hierarchy IS relativizing, in contrast to P vs NP; it does not by itself rule out `P = NP => PP = P`, but it shows why counting power cannot be recovered from PH-style decision reasoning alone.

17. **Du & Ko, PDF p.142 (book p.129), Theorem 4.14, and PDF p.144 (book p.131), §4.4:**
    > "Theorem 4.14 (a) There exists a recursive set A such that P^A = NP^A. (b) There exists a recursive set B such that P^B != NP^B."
    > "As most proof techniques developed in recursion theory, including the basic diagonalization and simulation techniques, relativize, any attack to the P =? NP question must use a new, unrelativizable proof technique."

18. **Jukna, PDF p.570-571 (book p.558-559), Appendix A.2 "Natural proofs", and PDF p.572 (book p.560):**
    > "A Gamma-natural proof against Lambda is a property Phi : B_n -> {0,1} satisfying the following three conditions: (1) Usefulness against Lambda: Phi(f) = 1 implies f not in Lambda. (2) Largeness: Phi(f) = 1 for at least 2^{-O(n)} fraction of all functions f in B_n. (3) Constructivity: Phi in Gamma..."
    > "Theorem If a complexity class Lambda contains a pseudo-random function generator which is secure against Gamma-attacks, then there is no Gamma-natural proof against Lambda."
    > "Besides natural proofs and relativization, yet another barrier towards proving P != NP - algebraization - was recently discovered by Aaronson and Wigderson (2008)."

19. **Arora & Barak, PDF p.525 (book p.499), Theorem 23.1 (Natural proofs):**
    > "Theorem 23.1 (Natural proofs [RR94]) Suppose that subexponentially strong one-way functions exist. Then there exists a constant c in N such that there is no n^c-useful natural predicate P."

20. **`Revision2OfTR19-167.pdf`, PDF p.5 (book p.5), §1.2 and Theorem 1.7:**
    > "He showed that the lower bound NEXP not subset C is equivalent to the existence of P/log n constructive property against C circuits. As it is believed that there can't be any Natural Proofs against TC0 and more expressive circuit classes, this is a negative result in the sense that any NEXP lower bound, already satisfies two of the three conditions of Natural Proofs, regardless of the technique used to obtain it."
    > "Theorem 1.7. UE/n not subset C if and only if a P/log n computable unique property exists against C."

## 4. Ranked shortlist of the top concrete ingredients for the remaining leg

Ranked by what each actually supplies to M1 (`SAT in P => PP = P`), with the priced gap stated per item. No item below is a kernel receipt.

1. **M2 binary-search/MSB bridge (Arora-Barak Lemma 17.7; Goldreich Prop 6.15 + Ex 6.20; Du-Ko Thm 9.6 proof; Handbook §20.1).** Rank 1 because it is the exact, settled, relativizing second half of the target: once a PP oracle is available in P, `#P subset FP` follows by `2^{p(n)}` threshold queries and binary search. What it leaves open: M1, producing the majority/PP decision from SAT in P.
2. **Williams-style decision-to-lower-bound duality + Yates/FFT all-points multilinear evaluation (`accnexp.pdf` Thm B.1/B.2/B.3, Lemma B.4, Ex B.1; `Revision2OfTR19-167.pdf` Thm 1.18, GAP-SAT/CAPP).** Rank 2 as the only arithmetization engine in the shelf with an exact counting-shaped primitive: Lemma B.4 evaluates a multilinear integer polynomial at all `2^{n'}` Boolean points in `2^{n'} poly(n', log s)`, and Thm B.3 converts ACC0 to such a polynomial. Priced gap: the coefficient array `P-hat` is supplied only for ACC0 circuits (sub-exponential size), not for general CNF under `SAT in P`; Williams' method converts a *faster SAT algorithm* into a *lower bound*, not into a deterministic majority algorithm.
3. **Valiant-Vazirani / MVV isolation and unique-witness reductions (Arora-Barak Thm 17.18 / Lemma 17.19; Goldreich Thm 6.29; Du-Ko Lemma 6.48 / Thm 9.24; Jukna Lemma 15.4 / Thm 15.5; Handbook §20.3 XOR-streamlining).** Rank 3: supplies randomized one-sided isolation (`Pr >= 1/(8n)`, `>= 1/2`, `>= 1 - n/N`), and in the branching-program model converts nondeterminism to parity counting with `c^n` blowup. Priced gap: probabilistic one-sided, requires `NP = coNP`-style amplification or a derandomization to become a deterministic PP algorithm; the Turing-machine conversion is not supplied.
4. **Explicit barriers and negative evidence (Du-Ko Thm 9.33/9.35/4.14; Arora-Barak Thm 3.7/23.1/Ex 17.5; Jukna Appendix A.2; Dhayal-Impagliazzo §1.2; Handbook Algorithm 20.1).** Rank 4 as a *gate on search strategy*, not an ingredient for a proof: any proposed M1 step must be non-relativizing (BGS), must not be a natural large constructive property (RR), and must overcome the fact that DPLL-style exact counting still enumerates every satisfying branch even with a polynomial SAT decision oracle.

**No ingredient in the shelf closes M1.** The nearest honest statement is Arora-Barak Ex 17.5: P = NP yields approximate counting (FPRAS/FPTAS), not exact counting; exact counting remains explicitly unknown.

## 5. BETWEEN-LOOP AGGREGATE (in the canonical order)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the single residual "SAT in P => majority/exact count is missing and non-relativizing"; ended with the shelf mapped, M2 settled by verbatim lemma, M1 still open, zero Lean terms changed.
2. **WHAT TRACTION HAS BEEN FOUND:** exact page quotes for M2 (3 independent textbooks), 4 isolation statements, Williams/Yates arithmetized speedup chain, 5 barrier statements, and a complete file-by-file refusal record over 135 PDFs.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** M1 (`SAT in P => PP = P`), still open; would close only by a non-relativizing construction not present in this shelf (and, separately, a kernel receipt for the formalized statement in Lean, which this room does not produce).
4. **AGGREGATE SURFACED:** unbundle M1 vs M2; distinguish VV hashing isolation vs MVV weighted isolation; distinguish BPP collapse (Thm 7.15) from PP collapse; distinguish restricted-model counting (branching programs) from Turing-machine counting; separate algebraic VP/VNP from Boolean #P.
5. **STATUS PER QUESTION:** (a) M1 POSSIBLY true / NOT SUPPLIED, M2 MUST remain true (Lemma 17.7 + Prop 6.15 + Thm 9.6); (b) POSSIBLY useful, engine quoted but not applicable to general SAT in P; (c) MUST remain true as stated (4 quoted lemmas), insufficient alone for deterministic M1; (d) MUST remain true (quoted barriers), none excludes M1.
6. **WHICH ARE ROOMS:** M1 is a room (neither forced nor excluded by the shelf). M2 is done (forced by published theorem, not a room). Deterministic derandomization of isolation into PP is a sub-room of M1, not an independent import.
7. **TRAVERSAL:** MAGNIFICATION change outward (step 7 SEARCHED first: distribute an independent shelf search), not a dial turn; no stratum parameter was varied here.
8. **CONTRACTION:** viable local paths from the scanned shelf that deliver M1 = 0; three concrete ingredient families survive for a future M1 attempt (binary-search MSB bridge, Williams/Yates arithmetization, VV/MVV isolation), none sufficient alone.
9. **SHAPE AS ANSWER:** the sought term in ordinary form is a deterministic polynomial-time reduction from a SAT decider to a PP decider (threshold of accepting paths), composed with the already-quoted binary-search `#P subset FP` lemma. Shape specified; ground unsettled for the first component.
10. **TRANSFER AUDIT:** what carried unchanged across the shelf is the relativizing MSB/binary-search bridge (M2). What fell off in crossing from branching programs / ACC0 to general CNF is uniformity of the coefficient array and determinism of isolation (round-trip loss, recorded as residual). What attached at the Turing-machine level is the BGS non-relativization requirement, priced at that level.
11. **DEPTH:** broad early census across 135 PDFs, then narrow on 7 relevant files; generation is not the bottleneck here, search/citation location was.
12. **DISTANCE (Doppler):** N_before = 1 named missing leg (M1); N_after = 2 named legs (M1 open, M2 forced); closed = 1 named unbundling + 0 kernel terms; spawned = 0; net shift = +1 named structural separation (blueshift in *diagnosis*, zero in formal closure); zoom depth = outward to library shelf; error_named = "no `SAT in P => PP = P` theorem in `closure(Gamma)`; Arora-Barak Ex 17.5 explicitly records exact count from P = NP as unknown". ETA not computable (no closure rate from search alone); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** M1 leaf = honestly external/open (frame needed: non-relativizing decision-to-majority reduction, not found in this shelf); M2 leaf = published theorem (citation anchor, unformalized here); isolation/Williams leaves = priced ingredients, not discharges.
14. **MANUFACTURE:** no candidate manufactured; this room's job was census and refusal, not minting.
15. **COST PROFILE AT DEPTH:** at this breadth, generation of candidates was cheap and irrelevant; the expensive step was locating exact theorem passages and verifying no M1 theorem was hidden in unrelated files. Budget went to search decisions and page verification.
16. **WORK SPLIT:** search-heavy (~95% search / ~5% unbundling), as expected at the shallow end of the crossover; no minting-heavy work because no grounded candidate exists in the shelf to test.
17. **REPEAT / STATUS:** no second loop on this closure; two loops with nothing new on the same shelf would be a rename (five named failures, rule v). OUTWARD to a new frame is required for M1.

## 6. Explicit no-receipt / no-claim statement

- **No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma)`. Every quoted theorem above has a **published-statement / citation anchor**, not a kernel receipt. In particular, `PP = P <=> #P = FP`, the Valiant-Vazirani and Mulmuley-Vazirani-Vazirani isolation lemmas, and Williams' `NEXP not subset ACC0` are world statements quoted from downloaded PDFs; none is a checked Lean term in this repository by virtue of this report.
- **No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `P = NP => #P = FP` or `P = NP => PP = P`, and does not evaluate the external arXiv preprint audited in the sibling room `papers/read_arxiv_2603_22211.md`. The single reported fact is that within the declared finite closure (135 downloaded PDFs), the relativizing majority-to-counting bridge and the isolation/speedup/barrier ingredients are present and quoted, while the non-relativizing decision-to-majority step is absent. By [D], that absence is a formal condition on this closure, not mathematical absence.
