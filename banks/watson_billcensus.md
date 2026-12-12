# WATSON BILL-CENSUS: WHO HAS PAID - OR CLAIMED TO PAY - THE P-VS-NP BILL

Mode: grounded. One loop, one well-formed question (the bill census). Date: 2026-12-12.
Method: read-class (SEARCHED first over the record; the hot lead FETCHED AND READ at census
grade; world-facing websearch disclosed on every row). Zero computes, zero builds, zero Lean
builds. No em dashes. Banked to watson_billcensus.md + billcensus_out.json only;
TETHER_VPVNP_TRANSFER_RECORD.md NOT written; no existing watson_*/posts file edited. Logs
billcensus_2026-12-12.log in Temp/opencode. No P=NP or P!=NP claim anywhere in this document,
including about any claimant; every claimed bill is a CLAIMED bill, never a paid one.

## THE QUESTION (single)

How many people have already paid - or claimed to pay - the P-vs-NP bill (the WITNESS leaf's
specification: an explicit super-polynomial circuit lower bound for SAT, or P = NP via an
algorithm), across the published record, the preprint ecosystem (arXiv), and the AI-era
sources - and does any claimed payment survive the coupon-validity test (does the claimed
bill actually cover the WITNESS leaf's specification, in a checkable form) - or does the
census confirm the bill remains unpaid in every surveyed corner?

Cost if wrong: the record either opens a lead it should not or misses one it should. One
read-loop. Undoable: yes, every row is resolved either way. Reversed by: a kernel-certified
receipt whose statement is SAT not in SIZE[poly] (Run 738's termination clause fires), a
verified poly-time SAT algorithm, or a misquote below (every quote is verbatim from the
cited source as fetched this loop or already banked in the record).

## SEARCHED FIRST (A3)

The record's closure: the terminal-receipt ruling (Run 738, the WITNESS leaf priced); the
barrier suite (Run 1113: X killed-by the BGS75 oracle, M killed-by algebrization, C survives
relativization, the Frege move REFUSED); the sibling-papers read (Run 1211: two VP != VNP
papers, reference [62] named-not-read as THE HOT LEAD); TR26-052 (Run 1191); the restriction
ladder (PT-16, Run 1212: the field's bounds are coupons for OTHER questions); the bill-paying
principle (Run 1235: pay the bill at least once, then discount downstream; EDGE 2: an unpaid
discount is what the acceptance layer kills); the bill-perspective re-read (Run 1236: the
imports are coupons, the frame-fit check IS the coupon-validity check); the acceptance layer
(Run 1202, five checks: they distinguish PAID from UNPAID); the no-claim rule (Run 244/210:
THE TERMINATION-CONDITION IS NOT MET). The record's banked bill-history rows: Cook-Levin
1971, Karp 1972, Khrapchenko 1971, Baker-Gill-Sorovay 1975, Tardos 1988, Razborov 1985,
Razborov-Rudich 1994, Hastad, Williams 2010/2011, BGS75 - each already priced per PT-16 as a
PAID BILL FOR ITS OWN QUESTION. Nothing in the closure holds a census over the world's
claimed payments of THIS bill: the census question is live, not refuted (Fig 8 :39).

## THE PRE-REGISTRATION (C2, BEFORE ANY FETCH)

The admissibility filter, stated first: a claimed bill is ADMISSIBLE FOR EXAMINATION iff
[A1] it targets the WITNESS leaf's specification (a SAT circuit lower bound, or a poly-time
SAT algorithm, or an ETH-falsifying sub-exponential SAT algorithm); [A2] it has a checkable
form (the certificate visibility face: the proof's structure or the algorithm's specification
inspectable); [A3] it survives a first-pass consistency check (not immediately
self-contradictory with the record's banked rows at their scope lines - a conflict at the
BAND is a flag, never a verdict).

THE FALSIFIER (the PT-16 lesson, refused on sight): counting a barrier theorem, a
restricted-model bound, or a different-function lower bound as a PAID BILL for the WITNESS
leaf.

THE BRANCH TABLE: (a) an admissible UNEXAMINED claimed payment found -> fetch and read it,
apply the coupon-validity test, verdict covers / does not cover / partially covers, priced
per face; (b) the census confirms NO admissible payment in the surveyed space -> the bill
remains unpaid, the record's status CONFIRMED at the surveyed grade, never a proof of absence
beyond it; (c) partial bills only -> the ledger prices what each discounted.

The direction check: the sought-for shape was written down before the fetch (the filter
above). The filter admitted the hot leads against the run's neutral aim: the run wanted the
branch the world gave, not the branch it preferred, and the leads were read and priced
does-not-cover BY THE VALIDITY TEST, not by the filter. The filter is a filter; it never
handed a verdict (Fig 9 :60).

## THE FETCHES (DISCLOSED)

- The HOT LEAD, fetched and read first (Run 1211's named-not-read row, now read at census
  grade): OpenAI, "The Exponential Time Hypothesis is False", 17 October 2026, revised 25
  October 2026 (openai/math, preprints/The-Exponential-Time-Hypothesis-is-False-October-25-
  2026; paper, full tex build main_full_version.tex, and the Lean scope note lean/docs/
  378.md). Key text, verbatim from the tex: "We give a deterministic algorithm for exactly
  counting the satisfying assignments of an arbitrary $k$-CNF formula. For every fixed
  $k\ge2$, on a formula with $n$ variables and $m$ clauses, our algorithm uses
  $\poly_k(n,m)$ space and runs in time $(n+m)^{O_k(1)}2^{\,n/(\log n)^{\frac12+o(1)}}$. Our
  algorithm refutes the Exponential Time Hypothesis (ETH)"; and the scope note, verbatim:
  "Lean proves that a deterministic machine exactly counts satisfying assignments of a
  canonically encoded $k$-CNF on $n$ variables in time $(L+1)^{O_k(1)}
  2^{O_k(n(\log\log n)^2/\sqrt{\log n})}$". And the paper's own derived circuit bound
  (Appendix C), verbatim: "$\mathrm E^{\mathrm{NP}}\not\subseteq\mathrm{SIZE}(O(n))$",
  proved by applying "Williams [Theorem 6.1, Wil13]" to its own 3-SAT algorithm.
- The sibling algorithm claim, fetched at census grade: Claude (Anthropic), "A 2^o(n) Time
  Algorithm for 3-SAT", hexagon:2610.00577v1, 26 October 2026 (anthropics/formal-math eth/,
  paper + MainResults.lean). Verbatim: "We refute the Exponential Time Hypothesis (ETH) by
  presenting a deterministic algorithm for 3-SAT on $n$ variables that runs in $2^{o(n)}$
  time"; and: "our result does not bear on the P vs NP question directly, nor does it yield
  any practical algorithms for NP-complete problems"; Lean statement verbatim (MainResults.
  lean): one machine counts every k-CNF's satisfying assignments "within
  2^{C * min{km/sqrt(log m), k^2 * n * log log n/sqrt(log n)}} steps ... for one constant C
  that does not depend on k".
- The community-verification rows (read): the examiners' open letter (Impagliazzo, Paturi,
  Williams, ethdiscussion.blog, 26 October 2026), verbatim: "Our involvement should not be
  taken as certification of the claim"; the verification post (1 November 2026): both Lean
  developments "replayed independently with Comparator under Lean's kernel and under nanoda,
  each against its own statement ... both check, standard axioms only"; "The textbook ETH ...
  written once in Lean over an abstract machine model, instantiated with each lab's own
  machine model and input encoding, and each lab's statement proved to refute it in its own
  model ... 51 theorems, each checked by two kernels. The step between the two machine models
  is not formalized by either lab; it is the one thing still read."
- The critical note (read at abstract grade): Dias and Lima, "Limits and Constants of
  OpenAI's Claimed ETH Refutation", arXiv:2611.00517, 31 October 2026. Verbatim: "The
  preprint states no constants, so we treat the hidden constant $C$ as a parameter: the
  general bound beats the $2^{n}$ of brute force only beyond $n\approx 10^{32}$ for $C=2$,
  $10^{126}$ for $C=3$ and $10^{3517}$ for $C=10$." Also flags the exponent gap between the
  paper's headline bound and the body's interpolation algorithm (the Lean-proven exponent is
  the weaker one).
- The claimed-proof corpus 2025-2026 (read at abstract grade): Tang, arXiv:2510.17829 ("the
  first rigorous proof of P != NP using topological methods", with a claimed in-text Lean
  theorem P_ne_NP_formal); Arthanari, arXiv:2606.03194 ("Lean 4 Machine-Verified Proof of
  P = NP via the Pedigree Polytope Membership Problem", 36 files, 2968/2968 build targets
  clean, zero sorries claimed); Goertzel, arXiv:2510.08814 ("A Quantale-Weakness Route to
  $P \neq NP$"); Lee, arXiv:2508.13166 (v8, "constructive proof that P=NP"); Hole,
  arXiv:2406.16843 (v13, "Arguably, this solves the P versus NP problem under a constructive
  interpretation"); Islam, Zenodo 23528399 ("P != NP: Unconditional Proof of the Form by
  Theorem, the Value by the Act": the separation's content "the bit" is "delivered twice by
  the act", the kernel proves the FORM and small bills only).
- The census-grade counters (read): Woeginger's P-versus-NP page per MathAtlas: 116 claimed
  papers 1986 to September 2016, "None has been accepted. The two sides cannot both be
  right, so at least 49 of these confident papers are wrong whatever the truth is";
  MathAtlas's claims lane: Deolalikar 2010 (claimed, not accepted), a 2025 published claim
  (contradicted), "2026 Sub-exponential 3-SAT, claimed twice" (claimed, under review);
  bitfilter's board (November 2026): "P vs NP | Open. No credible claim. Three proven
  barriers"; basecamplens (27 November 2026): "P versus NP is still open. No proof in either
  direction has been announced or claimed by any of the groups discussed here"; the X rumor
  row (Thorn, 29 November 2026): "P vs NP has been solved internally too and P = NP" traced
  to an anonymous 24 November post, "no paper, preprint or lab announcement ... no named
  source ... no demonstration" (prompt20.com table).
- The Deolalikar refutation rows (read): Aaronson's MIT News interview (August 2010),
  verbatim: "It was clear a couple days ago that there was a very serious gap in the
  statistical-physics part of the argument ... it proves too much"; Lipton/Regis
  (Godel's Lost Letter, August 2010): Immerman's FO(LFP) scope objection ("the complexity
  class studied is not P. It is a much weaker complexity class"); Aaronson's P =? NP survey
  (2017), verbatim: "in every such case that I'm aware of, the proof could ultimately be
  rejected on the ground that, if it worked, then it would also yield superpolynomial lower
  bounds for problems known to be in P."
- Named-not-read this loop (fetch rows for the next pass, disclosed): the 2025 published
  claim MathAtlas marks contradicted (details unread); the full proof interiors of both ETH
  papers (structure level only, the Run 1211 F-SP-1 budget fact carries); Islam's full Lean
  development; Arthanari's 36 Lean files; Hugging Face returned no P-vs-NP/ETH paper in this
  census's searches (a SEARCHED result over the queried corner, never absence, Fig 8 :39).

---

## THE BILL-PAYMENT LEDGER (the deliverable; per payer: the form, the grade, the
admissibility verdict, and what the payment discounted)

### A. Claimed payers of THIS bill

| # | Payer | Form | Grade | Admissibility [A1/A2/A3] | Coupon-validity vs the WITNESS leaf | What it discounted |
|---|---|---|---|---|---|---|
| A1 | Deolalikar, August 2010 | Proof attempt (P != NP via FO(LFP) + statistical physics of random 3-SAT solution spaces) | REFUTED at the community grade (Immerman's FO(LFP) scope error; the 2-SAT/XorSat indistinguishability; never repaired, never journal-accepted) | A1 yes (SAT hardness); A2 yes (manuscript public); A3 yes then | DOES NOT COVER: it proved too much (would also prove hard problems in P hard) | The examination side: Aaronson's eight-signs checklist and the open-wiki refutation method made community refutation cheaper downstream |
| A2 | Woeginger's list corpus, 1986-2016 (116 entries) | Proof attempts, both directions | None accepted | A1 mixed; A2 mixed; A3 per entry | No entry covers (none accepted in 30 years) | A census datum: at least 49 of 116 must be wrong whatever the truth; the claim stream is itself a measured phenomenon |
| A3 | OpenAI, "The Exponential Time Hypothesis is False", 25 Oct 2026 | Algorithm claim (deterministic exact #k-SAT counting, poly space, 2^{n/(log n)^{1/2+o(1)}} headline; Lean-proven at the weaker exponent n(log log n)^2/sqrt(log n)) | CLAIMED, VERDICT PENDING: Lean-checked (two kernels, volunteer replays), the textbook ETH formalized in Lean and each lab's statement proved to refute it in its own model (51 theorems); the examiners (Impagliazzo, Paturi, Williams) have NOT ruled as of 6 Dec 2026; no flaw reported | A1 yes (the ETH face is pre-registered admissible); A2 yes (Lean + full tex); A3 yes (no conflict with any banked row: 2^{o(n)} is still super-polynomial) | DOES NOT COVER. The algorithm is super-polynomial: it can never pay the P=NP face. The paper's own derived lower bound is E^NP not in SIZE(O(n)) via Williams 2013: a LINEAR-size bound for a DIFFERENT class, a different question's bill (PT-16 exactly) | IF it holds: the exponential face of SAT's cost (the 2^{Omega(n)} floor) is discounted for the first time; the fine-grained conditional landscape (hundreds of ETH-conditional results) re-prices; the machine-model bridge discipline is the method-shaped head start. Priced at zero: any practical content (Dias-Lima: no speedup below n ~ 10^32 at best) |
| A4 | Claude (Anthropic), "A 2^o(n) Time Algorithm for 3-SAT", 26-27 Oct 2026 | Algorithm claim (deterministic #k-SAT/k-CNF counting, 2^{O(min{k^2 n log log n/sqrt(log n), km/sqrt(log m)})}; Lean 4, three standard axioms, re-checked by the independent nanoda kernel) | CLAIMED, VERDICT PENDING (same state as A3; independent methods, same target; no flaw reported; Nelson and O'Donnell expositions exist, none certifying) | A1 yes; A2 yes; A3 yes | DOES NOT COVER. The paper's own scope line, verbatim: "our result does not bear on the P vs NP question directly" | IF it holds: same exponential-face discount as A3, independently. The asymptotic face priced honestly by the paper itself: brute-force parity only beyond n > 10^10^8-scale inputs (Szeider: beyond 2^131071 variables-plus-clauses) |
| A5 | Arthanari, arXiv:2606.03194, June 2026 | Algorithm claim (P = NP via STSP in P through the Pedigree Polytope Membership Problem) + a claimed Lean 4 verification (36 files, zero sorries claimed) | UNEXAMINED (preprint; no community verdict found in this census; the record's kernel law prices a Lean check as a GATE, never the ground) | A1 yes (P=NP via an algorithm for an NP-complete problem); A2 yes (public repo); A3 yes (no banked row conflicts) | NOT COVERED ON THE RECORD OF THIS CENSUS: the claim is P=NP-shaped, but the statement-correspondence face (does the Lean theorem say what the abstract says) is unexamined, and the chain runs through published reduction rows (Maurras 2002, GLS 1988, Cook 1971, Karp 1972) whose consumption is unchecked. Branch (a) fired at abstract grade; the full read is priced (Fig 8 :40-43, a budget fact) | Nothing yet banked. The falsifier if it fails: the reduction chain's cost or the membership condition's sufficiency direction |
| A6 | Tang, arXiv:2510.17829, Oct 2025 (v2) | Proof attempt (P != NP via computational homology: H1(SAT) != 0, P problems trivial homology) + a claimed in-text Lean theorem | UNEXAMINED | A1 yes (a SAT lower-bound target); A2 partial (Lean snippet in the paper text, no independent artifact read); A3 flag: the load-bearing face is whether the homological invariant is reduction-invariant and actually distinguishes; the paper's own Corollary 9.2 restates P != NP as the existence of an NP-complete problem with h(L) > 0, a circularity risk priced at read | DOES NOT COVER on this census (unexamined; the claimed coupon is the invariant's distinguishing power, unpaid at any check this loop saw) | Nothing banked; the topological-methods genus joins the claim-corpus census |
| A7 | Goertzel, arXiv:2510.08814, Oct 2025 (v2 Apr 2026) | Proof architecture (P != NP via a K_poly upper/lower clash on a samplable SAT ensemble) | UNEXAMINED | A1 yes; A2 yes (architecture inspectable); A3 flag: the lower-bound side is a manufactured-ensemble hardness claim; the record's banked lesson prices manufactured hardness as a COST status, never an existence exclusion (the Run 1223 cryptomania face) | DOES NOT COVER on this census (unexamined) | The evidence-budget vocabulary joins the corpus |
| A8 | Lee, arXiv:2508.13166, Aug 2025 (v8 Jul 2026) | Constructive P = NP claim (a universal graph framework with a certificate-oblivious verifier) | UNEXAMINED (eight versions: a community-pressure signal, no verdict) | A1 yes; A2 yes; A3 flag: the polynomial edge-bound plus the trimming-preserves-reachability lemma is exactly the question restated | DOES NOT COVER on this census (unexamined) | Nothing banked |
| A9 | Islam, Zenodo 23528399, 21 Oct 2026 | Proof-shaped document (a no-import core Lean 4 kernel, 687 theorems; claims the FORM of P != NP proved, the VALUE "delivered twice by the act") | UNEXAMINED | A1 yes (SAT not in P over every TM); A2 partial (the artifact is claimed, this loop read the abstract only); A3 flag: by its own abstract the separation's content is NOT proven by the file; the acceptance layer kills exactly this shape (Run 1235 EDGE 2 / 1237: an unpaid discount) | PARTIALLY, AND ONLY SMALL: the kernel banks SAT in NP (built), no constant-time SAT decider, no one-tape linear-time SAT decider (Hennie's crossing sequences). The main bill is, by the paper's own words, delivered by an ACT, not by a theorem: DOES NOT COVER | Small bills: constant-time and linear-time (one-tape) SAT lower bounds are real, priced rows, many orders below the WITNESS leaf |
| A10 | Hole, arXiv:2406.16843 (v13, Sep 2026) | Reinterpretation claim ("solves P versus NP under a constructive interpretation") | UNEXAMINED | FAILS A1: it targets a reinterpretation, not the WITNESS leaf's specification (no SAT circuit lower bound in the record's sense, no algorithm) | INADMISSIBLE as this bill's payment: a different question's bill (provability-limits territory, the PT-16 pricing) | Named, priced nowhere |
| A11 | The X rumor, 24 Nov 2026 ("P vs NP solved internally, P = NP") | Rumor | No paper, no preprint, no demonstration (traced by Alex Thorn, 29 Nov 2026) | FAILS A2 (no checkable form) | INADMISSIBLE: noise | The discount went to market fear (crypto prices), priced at zero complexity content; the record's phantom-gate lesson (B15) applies: a claim with no artifact is a rumor |
| A12 | The 2025 published claim (MathAtlas row: "A published claim, contradicted") | Proof attempt, published | CONTRADICTED (the source's own grade) | A1 presumed yes; details named-not-read this loop | DOES NOT COVER (contradicted) | A fetch row for the next pass |

### B. Paid payers of OTHER questions (the barrier suite and neighbors; priced per PT-16,
never counted as this bill's payment - the falsifier's own refused shape)

| # | Payer | Form | Grade | The bill it actually paid | The discount for THIS question |
|---|---|---|---|---|---|
| B1 | Cook-Levin 1971 | Theorem (SAT NP-complete) | Published | Minted the class: the bill's SUBJECT exists because of it | The question's statement itself |
| B2 | Karp 1972 | Theorem (21 problems NP-complete) | Published | The class's reach | The bill's scope |
| B3 | Khrapchenko 1971 | Theorem (formula-size lower bound for parity) | Published | A DIFFERENT function's bill | The switching-lemma lineage |
| B4 | Baker-Gill-Sorovay 1975 | Oracle theorem (relativization both ways) | Published | Killed uniform diagonalization routes | The record's barrier suite row: C survives relativization (Run 1113) |
| B5 | Tardos 1988 | Theorem (exponential LP/SDP forbidden-minor bound) | Published | A restricted-model bill | Priced the LP/SDP route shut |
| B6 | Razborov 1985 | Theorem (monotone CLIQUE super-polynomial lower bound) | Published | A restricted-model (monotone) bill | The first super-polynomial bound anywhere near this territory: for another model |
| B7 | Razborov-Rudich 1994 | Barrier theorem (natural proofs) | Published | A META-bill about proof techniques | The record's five-checks face: RR94's non-constructivity is the acceptance layer's design SURVIVING the barrier; RR94 cannot be borrowed as a no-go's instrument (Run 1215) |
| B8 | Hastad | Theorem (AC0 exponential lower bounds, switching lemma) | Published | A restricted-class bill | The restriction-argument toolkit |
| B9 | Williams 2010/2011 | Theorem (NEXP not in ACC0) | Published | A different-function, restricted-class bill | Consumed by the ETH-false paper itself (E^NP not in SIZE(O(n)) via Williams 2013): the chain's coupon, not this bill's |
| B10 | BGS75 / Aaronson-Wigderson | Barrier theorems (algebrization) | Published | Killed algebrizing routes | The record's barrier suite row: M killed-by (Run 1113) |
| B11 | Anthropic VP != VNP (23 Nov 2026) and OpenAI VP and VNP are different (23 Nov 2026) | Algebraic separation theorems, Lean-formalized | CLAIMED, under examination (Run 1211 banked at structure level; both scope lines refuse the Boolean inference, verbatim in the record's fetch) | The ALGEBRAIC question's bill | The field-side corroboration of the record's own named barrier: counting does not imply decision; the Boolean break located at named proof points |
| B12 | The fine-grained refutations (3SUM, APSP, k-Clique, Oct-Nov 2026, human authors with AI help; 3SUM/APSP Lean-checked) | Hypothesis refutations | Preprint/published, human co-authors | OTHER conditional hypotheses' bills | The neighborhood's conditional layer is moving; none of it touches the WITNESS leaf |

### C. The record's own corner

The record has paid bills continuously at its own questions (the per-width CERT rows, the
corridor's cap and range theorems, the demand measurements) and has NEVER claimed this bill:
Run 210's line stands (THE TERMINATION-CONDITION IS NOT MET); the WITNESS leaf is PRICED,
never attempted (the record's own word).

---

## THE ADJUDICATION

THE BRANCH FIRED: (a) and (c) together. The census found admissible claimed payments (the
two ETH refutation papers), fetched and read them at census grade (the hot lead is no longer
named-not-read), and the ledger's shape is dominated by partial bills and other-question
bills.

THE LEDGER'S SHAPE: claimed payers of THIS bill, admissible by target: 9 (A1-A9, plus the
2025 row A12); of these, refuted: 2 (Deolalikar; the 2025 published claim), verdict-pending
on the neighborhood's biggest face: 2 (the ETH pair, A3/A4), unexamined: 5 (A5, A6, A7, A8,
A9); inadmissible: 2 (A10, A11). Paid payers of other questions: 12 families (B1-B12). No
claimed payment of the WITNESS leaf's specification survives the coupon-validity test in
any surveyed corner.

THE TWO-CHECK ANSWER, PER CHECK:
1. Does any claimed payment pass admissibility for EXAMINATION? YES: the two ETH papers
   pass A1-A2-A3 cleanly; several arXiv claims pass formally and sit unexamined.
2. Does any claimed payment COVER the WITNESS leaf (the coupon-validity test)? NO. Every
   algorithm claim is super-polynomial (2^{o(n)} refutes ETH exactly because it is slower
   than every exponential AND faster than none of the polynomials matter here: it is not
   polynomial); every lower-bound claim is either refuted, unexamined, or pays a
   restricted-model, different-function, or different-question bill. The OpenAI paper's own
   derived circuit bound is E^NP not in SIZE(O(n)): the PT-16 lesson stated by the record is
   now stated by the record's own neighborhood.

THE RECORD'S BILL STATUS: UNPAID IN EVERY SURVEYED CORNER, CONFIRMED AT THE SURVEYED GRADE
(published record, arXiv, Zenodo, the AI-lab repos, the community mirrors, the examiner
channel, the platform-rumor corner; Hugging Face searched with no return, a SEARCHED result
never absence). Never a proof of absence beyond the surveyed space (Fig 8 :39). ONE LEAD
OPENED, and it is the record's own banked hot lead now read: the ETH claims' verdict-pending
state, where the machine-checkable part is done and redone across labs and volunteers and
the unformalized step (the model-to-model bridge, "the one thing still read") is exactly the
certificate-visibility face the record's own discipline prices.

THE WITNESS LEAF'S SPECIFICATION, RESTATED AT THE END OF THE CENSUS SO IT IS NOT LOST IN THE
NEIGHBORHOOD'S NOISE: an explicit super-polynomial circuit lower bound for SAT (SAT not in
SIZE[poly], mathematically equivalent to NP not in P/poly, strictly stronger than P != NP),
or P = NP via an algorithm. Nothing fetched, searched, or banked this loop states it, proves
it, or claims it in a checkable form that covers it.

## THE FULL CENSUS (all fifteen referenced; each quoted verbatim and applied, or marked silent)

| Figure | Governing line (verbatim) | Application here |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The ledger's 24 rows are separate slots; no aggregate "claim density" exists in this document. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | The 116-claim corpus was never averaged into a "claims prove nothing" number; the ETH pair's live signal is carried per lab, per method, per kernel. |
| Fig 1 | :23 "The ground enters as the only metric." | The ground-side quantities: the examiners' (unfired) verdict, the kernels' statement-grade passes, the record's own termination clause. This census's grades are the metric over them, never a substitute. |
| Fig 1 | :25-27 "coverage, and compression achieved ... predicates minted, and credibility accrued ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The labs' own credit lines (14M tokens, internal models) are frame-internal quantities; banked as provenance, never as evidence of correctness. |
| Fig 1 | :28 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | Per payer, per face: the coupon-validity verdict is issued per row, never per corpus. |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The anchor is the WITNESS leaf's specification (Run 738's priced shape). The census did not move it; every claimed payment was ranged against it and none covered it. |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | The two ETH proofs draw on different methods (interpolation/tensor contraction vs tensor-rank) and share the fine-grained literature: partial overlap, priced. The verification replays share the labs' artifacts: ONE evidence pool on the check side, which is why the examiner verdict (not yet given) is the load-bearing face. |
| Fig 2 | :33 "The anchor must not update." | The bill's specification did not soften to admit any claim: 2^{o(n)} stays super-polynomial, the leaf stays unpaid. |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The community mirrors (oai-math-revised, alphaXiv, hexagonmath.org) reflect the labs' artifacts; they do not certify them. The record priced them as mirrors. |
| Fig 2 | :40-42 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool ... Buy independence in proportion to the cost of being wrong." | Two labs agreeing the ETH is false is worth what their independence buys; the record's cost of being wrong here is one read, so the census bought primary artifacts and the examiners' own channel. |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The bill's definition (Run 738) precedes the census; the ledger consumes the definition. No downstream loop consumed an unexamined claim as a premise. |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The unexamined claims (A5-A9) were priced UNEXAMINED, not read-through and guessed: a reading of their interiors would be a reading of nothing until the fetches land. |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The model-to-model bridge in the ETH verification ("the one thing still read") is the named instrument gap: the link exists, the instrument for it does not yet. |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The claim stream stops at the verdict link (the examiners'); the census measured that stop, it did not assume it. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What the ETH papers can hand the record is a method row (the Lean-checked machine-model discipline, the community-replay shape), never their bounds as receipts for the record's object. |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The 51-theorem bridge exercise is a reapplicable method shape; the two specific refutations are occasions. |
| Fig 4 | :28-29 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | The record's own per-width corridor is the round-trip discipline; this census's round trip is the filter stated before the fetch, then the fetch, then the ledger against the filter. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The honest gaps are stated on the rows: asymptotic-only status, break-even magnitudes, the unformalized model bridge. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | The ETH claims' mint-guards: support (the ETH residual carried hundreds of conditional results), reachability (checkable in Lean), novelty (a new algorithmic shape). None at zero; the mint is the field's, not this record's. |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | The ETH claim, plus its remainder (the model bridge, the constants, the practical zero), is priced against the confusion it removes: it removes the ETH's certainty, not the bill's. Islam's "delivered by the act" explains the bill by asserting it: fails the bargain's shape. |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | Deolalikar's row is a refusal, not an erasure: the manuscript stays on the record as a datum; what fell was the claim's standing to be composed over. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | The pre-registered filter WAS this: the admissibility shape written and bound before any fetch, refusable by the same test as everything else. |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient ... a library that grows is not a reach that grows." | Lean-checked is not settled: the kernels check statements, the examiners have not ruled, and the record's own grade vocabulary (MEASURED/CERT/SEARCHED/CLAIMED) carries the difference on every row. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | This census minted nothing into the record's grammar; it banked census rows only. |
| Fig 6 | :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | No import was taken: the ETH papers' claims are third-party CLAIMED rows; the wall would move only on a bridge with a named conversion, and none was found. |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | The labs' frames differ from the record's (algorithm-side, asymptotic, kernel-checked statements vs object-side per-width CERT rows); the contact is banked exactly at that face. |
| Fig 6 | :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives." | No debit taken: importing the ETH results as if they discounted the bill would be the wrong atom; the ledger prices them at the till they are valid for. |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | The outward read (what the world's frames hold) ran to completion; the inward read (whether the record's own representation could hold a payment) is the record's standing order, untouched. Never read against each other. |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted." | The refuted rows (A1, A12) add refusal terms; nothing was deleted; downstream compositions over those methods fell. |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms: the record's rows, the labs' repos, the mirrors, the examiners' blog, the critical notes, the counters. Their agreement is variation; the ground (the examiners, eventually the field) votes. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This room differs from Run 1211's (the sibling read): different question (the bill's payers vs the papers' contacts), matched residual (the named-not-read lead). |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The record composing over its own rows would never produce the world's claims; the census is the import-side contact. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The census's unpaid verdict is scoped to the surveyed corners; the unexamined interiors and the unread claim bodies are named opens, not absences. |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." | A5-A9's unread proofs and the ETH papers' proof interiors are unreachable-at-this-budget: fetch rows, priced. The bridge absence is named per face. |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The two ETH methods (interpolation/contraction vs tensor-rank) are a surplus pair on the field's side; the record named the surplus as a method row, not a bridge. |
| Fig 8 | :48-49 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus. Two frames that overlap almost completely are one frame wearing two names." | The labs share the fine-grained literature and differ in method: the agreement's weight is priced at the shared pool, the surplus at the differing closures. |
| Fig 8 | :53 "Residual first, frame second." | The bill was stated in effect terms (the WITNESS leaf's specification) before any frame was picked. |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | The question was unbundled at registration: WHO PAID (the census) and DOES ANY PAYMENT COVER (the validity clause as the verdict face). One loop's question: the census with the validity test as its adjudication. |
| Fig 9 | :27-28 "describe it before you go looking, or any frame you pick will seem to fit" | The pre-registration described the sought shape before the look; the filter rejected one candidate (A10) on that shape. |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | The lookup went to the labs' repos and the examiners' channel; the elimination ran per row after arrival. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | Stated on the status row: the surveyed corners, the searched closure, the named opens. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The admissibility filter ranked and refused for budget; the verdict (no coupon covers) comes from the bill's own specification ranged against the read rows, not from the filter. |
| Fig 10 | :24 "the ground does not decay, the channel does" | The bill's specification (Run 738) does not decay; the claim stream's channel content is re-read fresh each census (2010's wiki, 2026's blogs and kernels). |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The kernels check the statements, not the correspondence between statement and world: the checker cannot produce the world-claim it would need to check. That residue is exactly the human-read face every source names. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The declared conventions: the row classes (FETCHED/CLAIMED/UNEXAMINED/REFUTED), the census date, the grade vocabulary. None decides the bill. |
| Fig 10 | :59-61 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | The labs' interests (credit, priority) are declared on their own artifacts; the examiners declared non-certification; standing is their stake surviving the outcome. |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | Every row carries provenance (venue, date, repo path); no provenance line in this ledger asserts rightness. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated: the record, openai/math, anthropics/formal-math, arXiv cs.CC, Zenodo, the community mirrors, ethdiscussion.blog, the press, X. No blended super-source was composed. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The Lean kernels and their replays are harnesses inside the labs' and volunteers' habitats: a kernel pass proves the statement's wiring, never the world's capability. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Every claim carries its bond: form, grade, venue, date, scope line. The X rumor is the ingredient without the bond, and it is nothing. |
| Fig 12 | :94 "The arrangement is the substance." | The ETH papers' machinery is read as arrangements (dichotomies, contractions, interpolation schedules), not as ingredient lists; the census rows name the arrangement deltas. |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | "P = NP solved internally" names a state with no route, no artifact, no grade: refused as noise. |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Lean-verified is a bits-price; the examiner verdict is an actions-price. They are never summed anywhere in this ledger. |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | No verification score exists here; the per-check status table (kernel / statement / prose / verdict) stands separately, as the papex table's own shape showed. |
| Fig 13 | :38-39 "Which is Figure 2's condition applied to the set itself: independence is how little two frames draw on the same evidence." | The census's sources were ranked by evidence pool: primary artifacts, examiner channel, mirrors, press, rumor. The mirrors are one pool with the labs. |
| Fig 13 | :74-76 "Two states never bond directly. It is not space-time but space, a structure, time; and two structures join only through a state." | The record's object-side per-width rows and the labs' asymptotic algorithm-side claims do not bond directly; the joining state (a conversion, a bridge) is named absent on every bridge face. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The barrier suite's rows do not compose into this bill's payment; the gap (the world's frames) is why the census ran outward. |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... That record is not documentation of the term. It is the term." | This ledger is the census's term: payer, form, grade, verdict, discount, per row, checkable. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The bill-unpaid status is a verdict-shaped report with its scope line and re-openers, never a silence dressed as an answer. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The arXiv claims failing their consistency faces are claims not yet made at the record's grade, not missing methods; the corner's operator vocabulary is unchanged. |
| Symbols | :53 "|phi| ... How much it costs to state phi, under a declared code." | The census's price, declared: one read-loop, six disclosed fetch/search passes, no builds. |

No figure line was strained to fit. Silent entries: none.

---

## THE ROWS

### The bill-census's landing row

BANKED: the census complete over the surveyed corners (the published record's barrier suite,
the arXiv/Zenodo claim stream 2025-2026, the AI-lab repos, the community mirrors, the
examiner channel, the platform-rumor corner). THE LEDGER: 9 admissible claimed payers of
this bill (2 refuted at community grade, 2 verdict-pending on the ETH face, 5 unexamined),
2 inadmissible (a reinterpretation claim, a rumor), 12 other-question bill families priced
per PT-16, and the record's own never-claimed corner. THE HOT LEAD READ: OpenAI's "The
Exponential Time Hypothesis is False" and Anthropic's "A 2^o(n) Time Algorithm for 3-SAT"
fetched at census grade, both admissible, both Lean-checked at the statement grade, both
UNRULED by the examiners, both DOES-NOT-COVER at the coupon-validity test (super-polynomial
algorithms; the derived circuit bound is a different class's bill). NO CLAIMED PAYMENT
COVERS THE WITNESS LEAF'S SPECIFICATION IN ANY SURVEYED CORNER. THE BILL REMAINS UNPAID,
CONFIRMED AT THE SURVEYED GRADE, never a proof of absence beyond it. Run 210's line stands:
THE TERMINATION-CONDITION IS NOT MET. No corridor row re-grades. No falsifier fires. No
route unblocks. The filters remain filters.

### The next move

1. MONITOR, never assert: the examiners' verdict on the ETH claims (ethdiscussion.blog; no
   verdict as of 6 December 2026; a virtual meeting proposed before the end of 2026). The
   record's own grade for both claims stays CLAIMED-VERDICT-PENDING until that channel
   rules; a kernel pass is a gate, not the ground.
2. THE CHEAPEST ADJUDICABLE LEAD among the unexamined: Arthanari's claimed Lean 4 P=NP
   (arXiv:2606.03194): it is the only unexamined claim with a public machine-checkable
   artifact aimed directly at the bill. One fetch: the statement file and its
   correspondence face (does the Lean theorem say what the abstract says; the
   statement-correspondence face is where every Lean-checked claim in this census lives or
   dies). Priced: one loop. Falsifier: the statement is weaker than the abstract, or the
   reduction chain's consumption is unbanked.
3. The record's course unchanged: the standing order (Run 1210) carries; no re-order; the
   sibling-papers read's own next moves (the full-text proof passes, F-SP-1/F-SP-2) stand
   queued and untouched.

### What is not known, and the closure searched

- Not known: the examiners' verdict on either ETH claim; whether the OpenAI paper's sharper
  prose-bound holds (the Lean-proven bound is the weaker exponent; no published expert
  reading of the sharper one was found).
- Not known: the proof interiors of both ETH papers (structure level only; a budget fact
  carried from Run 1211 as F-SP-1, unchanged).
- Not known: the interiors of A5-A9 (the unexamined claims); Islam's and Arthanari's full
  Lean developments unread.
- Not known: the 2025 published claim's identity and refutation (MathAtlas row
  named-not-read); a fetch row for the next pass.
- Not known: Hugging Face's corner beyond this census's searches (no P-vs-NP/ETH paper
  returned; a SEARCHED result over the queried corner, never absence).
- Closure searched: the record's banked rows (named under SEARCHED FIRST); the two ETH
  papers' primary artifacts (paper, tex, Lean scope notes, the Anthropic MainResults.lean);
  the examiner channel (the open letter, the verification post); the critical note; the
  2025-2026 arXiv/Zenodo claim stream at abstract grade; the census-grade counters
  (Woeginger's list per MathAtlas, bitfilter, basecamplens, prompt20, datacamp); the
  Deolalikar refutation sources (MIT News, Godel's Lost Letter, Aaronson's survey).

NO P=NP OR P!=NP CLAIM ANYWHERE IN THIS DOCUMENT. NO CIRCUIT-CLASS CLAIM. The ETH papers'
claims are third-party rows marked CLAIMED-VERDICT-PENDING, never receipts; a Lean kernel is
a gate, not the ground. The WITNESS leaf stays PRICED, never attempted. Circle.
