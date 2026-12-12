# WATSON ARTHANARI CLAIM READ (the bill-census's cheapest adjudicable lead, fired)

Mode: grounded. (A7: the field's published sources and the artifact's own bytes settle the
per-face reads; the record's banked rows settle the standard applied. The verdicts are about
the COUPON - the correspondence between the artifact's formalized statement and the claimed
statement - never about the mathematics the claimant holds.)
Date: 2026-12-12. Follow-up to the bill-census (Run 1239), next move 2.

Scope line (carried by every row below): THIS READ IS ABOUT WHETHER THE LEAN ARTIFACT'S
FORMALIZED STATEMENT IS THE CLAIMED STATEMENT AND WHETHER THE ARTIFACT'S PROOF CHAIN REDUCES
THE CLAIM TO CHECKED CONTENT. NOT a P=NP or P!=NP claim anywhere, including about the
claimant; every claimed bill is a CLAIMED bill; P VS NP: OPEN. The WITNESS leaf stays PRICED,
never attempted. One well-formed question, one loop, one branch fired. No Lean build was run
(priced at section F3; the refusal does not wait on it). No existing watson_*/posts file
edited; TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).

## THE QUESTION (single)

DOES THE ARTIFACT'S FORMALIZED STATEMENT CORRESPOND TO THE CLAIMED STATEMENT - is the claimed
Lean 4 P = NP actually the P = NP [the statement-correspondence face], and does the artifact's
proof chain reduce the claim to banked mathematics [the reduction-chain face] - or does the
claim fail at the correspondence/reduction face [the coupon refused, the face named]?

Cost if wrong: the census's A5 row re-grades wrongly (a lead opened or closed that should not
be). One read-loop, fully undoable. Reversed by: a revision of arXiv:2606.03194 or the repo
whose main-chain theorem states a defined class equality (P_class = NP_class with both classes
defined in the artifact), or a Lean build whose OLEAN audit shows p_equals_np depending on no
opaque axiom carrying the conclusion, or a misquote below (every quote verbatim as fetched
2026-12-12).

## SEARCHED FIRST (A3)

The record's closure: the bill-census (Run 1239: A5 admitted at A1/A2/A3, branch (a) fired at
abstract grade, the statement-correspondence face named unexamined); the admissibility filter
(Run 1239); the statement-correspondence test (the coupon-validity test's finest form); the
acceptance layer (Run 1202: a check layer is necessary not sufficient; a gate is not the
ground); the PT-16 lesson (Run 1212: the falsifier is the statement weaker than the abstract,
or the reduction chain unbanked - refused on sight); the no-claim rule (Run 244/210: THE
TERMINATION-CONDITION IS NOT MET). No prior row examines the Arthanari artifact's interior:
the read is live, not refuted (Fig 8 :39).

## THE PRE-REGISTRATION (C2, BEFORE THE FETCH)

Faces stated first: [F1 the statement-correspondence face: does the formalized theorem state
the class equality in the standard encoding, or a weaker/different statement]; [F2 the
reduction-chain face: does the proof reduce to banked, checkable lemmas, or rest on an
unbanked core - which lemmas carry the load, proved in-artifact or cited]; [F3 the kernel
face: build instructions, does the claimed theorem compile, the OLEAN/axiom audit]; [F4 the
community face: any examiner response, any repository status].

Falsifiers, armed: [AR-F1] the statement weaker than the abstract (the coupon-fraud face -
refused on sight); [AR-F2] the chain resting on an unproved/unbanked core the abstract does
not disclose; [AR-F3] the artifact does not compile (the kernel face fails at its own chosen
currency).

Branch table: (a) corresponds + banked chain + kernel holds -> CLAIMED-VERIFIABLE, the next
face named; (b) statement does NOT correspond -> THE COUPON REFUSED, the face named exactly;
(c) chain rests on an unbanked core -> the load-bearing lemmas NAMED, the status PRICED;
(d) does not compile or repo absent -> F-A3 fails.

Direction check: the faces and the branch table were written before any fetch. The read aimed
at the correspondence face first regardless of which way it cut, and the branch it fired is a
falsifier firing against the census's branch-(a) hope, banked as the deliverable (A8). The
filter handed no verdict (Fig 9 :60).

## THE FETCHES (DISCLOSED; all fetched 2026-12-12)

1. arXiv:2606.03194 abs page (v1, 2 Jun 2026, T.S. Arthanari, cs.CC/math.CO/math.OC, 33
   pages): the abstract verbatim: "The main contribution is the Lean~4 machine verification
   of all proofs in the main chain, resulting in \texttt{theorem p\_equals\_np}: P = NP.
   The Lean~4 formal verification covers the sufficiency of MCF(n-1) for membership in
   $\mathrm{conv}(P_{n})$, and the P = NP chain via Maurras (2002), Grötschel–Lovász–Schrijver
   (1988), Cook (1971), and Karp (1972). The complete lean project (36 Lean~4 files,
   2968/2968 build targets clean) is available at https://github.com/TiruArt/Pedigree-Polytopes-Lean4."
   The abstract's theorem display, verbatim: "theorem p_equals_np | : P_class = NP_class".
2. The repository main tree (283 entries) via the GitHub API; the active Core chain:
   MembershipProject/Core/N_*.lean + VN_*.lean (61 .lean files under MembershipProject/).
3. MembershipProject/Core/N_PEqualsNP.lean (raw, main) - read in full.
4. MembershipProject/Core/N_complexity.lean (raw, main) - read in full.
5. AxiomCheck.lean, HANDOVER_NOTES.md, README.md, MembershipProject.lean,
   MembershipProject/Theory/Complexity.lean (raw, main) - read.
6. GitHub issues (state=all): #1 log2cn OPEN; #5 Twilight-Dream-Of-Magic OPEN; #6
   LouisCaixuran OPEN; #2, #3, #4 non-substantive. Issue bodies read.
7. The P-versus-NP Register, corroboration.org/pvnp/claims/159.html (Dossier 159) - read.
8. SEARCHED: "P_class" and "NP_class" return no hits in the artifact's fetched files.

## F1. THE STATEMENT-CORRESPONDENCE FACE: REFUSED (branch b)

THE CLAIMED STATEMENT (the abstract's display, verbatim): "theorem p_equals_np :
P_class = NP_class" - an equality of two named complexity classes.

THE ARTIFACT'S ACTUAL STATEMENT (N_PEqualsNP.lean, verbatim):
  theorem p_equals_np (n : ℕ) (hn : 5 ≤ n) : P_equals_NP
where the stated type is an OPAQUE AXIOM CONSTANT, declared in the same file, verbatim:
  /-- P = NP: the complexity classes P and NP coincide.
      Established via STSP ∈ P (this chain) + STSP NP-complete (Karp 1972)
      + Cook's theorem (1971). -/
  axiom P_equals_NP : Prop
No definition of P_class, NP_class, P, or NP as classes exists anywhere in the artifact
(SEARCHED over the fetched files: no hits). The statement's content ("the complexity classes
P and NP coincide") lives in a doc comment, which no kernel checks. The machine-verifiable
content of the theorem's type is: an uninterpreted proposition constant.

THE ARTIFACT'S EARLIER FORM (repo issue #1, log2cn, OPEN, quoted verbatim): "N_PEqualsNP.lean
defines: def P_equals_NP : Prop := True / def SAT_in_P : Prop := True. So the theorem
p_equals_np (n : ℕ) (hn : 5 ≤ n) : P_equals_NP does not prove a formalized `P = NP` statement.
It proves `True`." The repository changed the declaration from `def ... := True` to
`axiom P_equals_NP : Prop` after the issue; neither form is a class equality. The abstract
(v1, 2 Jun 2026, never revised) still displays the class-equality form that exists in neither
revision.

VERDICT F1: the formalized statement is NOT the claimed statement. Weakest observed form:
literally True (v-history); current form: an uninterpreted constant; the abstract's display:
a class equality that exists nowhere in the artifact. AR-F1 FIRES: the statement weaker than
the abstract, the oldest coupon-fraud form. THE COUPON IS REFUSED AT THE
STATEMENT-CORRESPONDENCE FACE. (A refusal, not an erasure: the row stays in the ledger; what
falls is its standing to be composed over as a verified coupon - Fig 5 :52-55.)

## F2. THE REDUCTION-CHAIN FACE: EVERY LOAD-BEARING LEMMA IS AN AXIOM (branch c's pricing, carried beside the refusal)

The chain as p_equals_np actually consumes it (N_PEqualsNP.lean, read in full):
  1. tardos_strongly_polynomial (n) (hn) : QuickProtocol (LayeredPoint n) - AXIOM. The
     strongly polynomial membership protocol (the paper's own novel load, Theorem 7.5,
     O(n^14)) is NOT formalized: N_Complexity.lean's own scope line, verbatim: "The
     running-time claims themselves, and the results they cite (max-flow, Tardos), are not
     formalised here." Its theorems are arithmetic facts, verbatim:
     "theorem step1a_strongly_polynomial (n : ℕ) (_hn : 5 ≤ n) : 3 * n ^ 3 ≥ 0 := by omega";
     "theorem step1b_constant_size : 3 * 6 = 18 := by norm_num";
     "theorem step2a_complexity_bound (k : ℕ) (_hk : 5 ≤ k) :
        k ^ 4 * (k ^ 4 * k ^ 5) ≤ k ^ 13 := by ring_nf; norm_num";
     "theorem step4_MCF_combinatorial_LP (k : ℕ) (_hk : 5 ≤ k) :
        k ^ 9 * k ^ 5 = k ^ 14 := by ring";
     "theorem total_complexity_bound (n : ℕ) (hn : 5 ≤ n) : (n - 4) * n ^ 13 ≤ n ^ 14".
     The file's named corollary M3P_in_P is a restatement of a cardinality bound
     (CordinalityR) and carries no running time. (Repo issue #6, OPEN, names the same shape:
     "Most of the theorems in the file appear to be simple arithmetic facts rather than
     statements about an actual decision procedure.")
  2. membership_An_of_Pn (the projection transfer conv(Pₙ) -> conv(Aₙ)) - AXIOM; moreover
     "def An (n : ℕ) : Type := Unit  -- placeholder: ℝ^{αₙ} vectors": the projected polytope
     the Chapter 7 chain runs over is a placeholder type.
  3. maurras_separation - AXIOM over opaque predicates (QuickProtocol,
     PolynomialSeparationOracle, FullDimensional, RationalityGuaranteed, HasInteriorPoint:
     every one an "axiom ... : Prop" with no definition).
  4. gls_optimisation - AXIOM (same opaque predicates).
  5. mi_objective_solves_stsp - a "theorem" proved by "exact mi_objective_solves_stsp_ax n hn
     h_opt": an axiom-discharged lemma (the MI-formulation reduction, Chapter 3, unformalized).
  6. convAn_full_dimensional / convAn_rationality_guaranteed / convAn_has_interior_point -
     "proved" lemmas, each discharged by "exact convAn_*_ax n hn": axiom-to-axiom rewrites.
  7. karp_stsp_np_complete : STSP_in_P -> SAT_in_P - AXIOM. Karp's actual content (STSP
     DECISION NP-complete, the many-one reduction to SAT) is not stated as a hypothesis
     anywhere in the artifact; the whole reduction rides unstated inside the axiom.
  8. cook_np_completeness : SAT_in_P -> P_equals_NP - AXIOM whose CONSEQUENT IS THE
     CONCLUSION ITSELF. The top of the proof, verbatim:
     "exact cook_np_completeness (karp_stsp_np_complete h_stsp)".

What is genuinely proved in the Core (real, downstream, and NOT consumed by the P=NP chain
except through the axiom that bypasses it): the sufficiency direction of the membership
characterisation (N_Sufficiency.lean, "theorem sufficiency ... : Nonempty (ConvexWitness n
(k+1) X)"), the rigid adjacency and cardinality lemmas (N_RigidAdjacency.lean,
N_RigidCardinality.lean), the VN_* necessity work. p_equals_np never cites sufficiency: the
polynomial-time face enters directly through the tardos axiom.

VERDICT F2: the chain rests on an unbanked-in-artifact core at every link; the load-bearing
lemmas are NAMED above (eight links; every one an axiom or an axiom-discharged lemma). The
claim's real mathematical content (the strongly polynomial membership protocol) is
unformalized by the artifact's own scope line. Branch (c)'s pricing is banked beside the
refusal: the examination of that content is deferred to the core's own check, and the core is
not in the artifact.

## F3. THE KERNEL FACE: PRICED, NOT RUN; AND IT BUYS NOTHING HERE

The claimed verification is the build: the paper, verbatim: "anyone with Lean 4 installed can
clone the repository, run lake build, and verify the result in approximately 30 minutes."
HANDOVER_NOTES.md, verbatim: "Build: lake build MembershipProject.Core.N_PEqualsNP /
Result: Build completed successfully (2968 jobs) / theorem p_equals_np : P_class =
NP_class ✅ PROVED" - a process file whose statement form ("P_class = NP_class") matches the
abstract's display and matches NOTHING in the artifact's own code.

No build was run this loop (fetch-grade read). The pricing per the record's own standard: the
kernel check is a GATE, never the ground (Run 1202's provision; Fig 5 :69-72). The decisive
fact is build-independent and already banked: an OLEAN of this chain would carry P_equals_NP
as an axiom constant; a kernel pass on it verifies a two-modus-ponens composition over
axioms, one of which has the conclusion as its consequent. "Zero sorrys" (true at the sorry
level) plus a statement that is an axiom constant = the kernel has verified nothing about
P versus NP. The artifact's own axiom audit (AxiomCheck.lean, read) prints axioms for
sufficiency and the VN_* theorems only - it does NOT audit p_equals_np's dependency list: the
axiom audit is missing at the artifact's own chosen currency.

## F4. THE COMMUNITY FACE: EXAMINERS ON RECORD, NO CERTIFICATION

- Issue #1 (log2cn, OPEN): the True-proves form, quoted verbatim under F1.
- Issue #6 (LouisCaixuran, OPEN): the arithmetic-facts read of N_Complexity.lean, quoted
  verbatim under F2.
- Issue #5 (Twilight-Dream-Of-Magic, OPEN), verbatim: "I am not opening this issue merely to
  repeat the earlier criticism about placeholder definitions or opaque axioms."
- Issue #3 (space3time1, OPEN) links the same N_PEqualsNP.lean lines (older commits).
- The P-versus-NP Register (corroboration.org, Dossier 159), verbatim: "Register status:
  Unadjudicated candidate ... Unadjudicated does not mean endorsed. No refutation is recorded
  in the census data. Absence of a located response is not evidence that none exists."
- No certifying response found; the paper is v1 (never revised despite the repo changing);
  no examiner channel of the ETH pair's kind exists for this claim.

## THE ADJUDICATION

THE BRANCH FIRED: (b), with (c)'s pricing carried beside it.

THE COUPON IS REFUSED AT THE STATEMENT-CORRESPONDENCE FACE. The formalized statement is not
the claimed statement: the artifact proves an uninterpreted axiom constant (and, in its
earlier revision, literally True), while the abstract displays a class equality that exists
nowhere in the artifact. The reduction-chain face fails at every link (the eight load-bearing
lemmas named, every one an axiom or an axiom-discharged lemma over placeholder types), and
the kernel face - had it been run - would certify exactly that composition and nothing more.

THE CENSUS ROW RE-GRADED: A5 (Arthanari, arXiv:2606.03194) moves UNEXAMINED ->
REFUSED-AT-THE-STATEMENT-CORRESPONDENCE-FACE (CLAIMED; the coupon refused; the row's standing
to be composed over as a verified payment falls; the claimant's mathematics is not priced by
this read and no claim is made about it).

THE BILL'S STATUS: UNPAID IN EVERY SURVEYED CORNER, unchanged and now carried at one face
deeper: the census's only unexamined claim with a public machine-checkable artifact aimed at
the bill does not put the claimed statement in the machine. Run 210's line stands: THE
TERMINATION-CONDITION IS NOT MET.

## THE ROWS

### The landing row

BANKED: the Arthanari claim read at fetch grade (the paper's abstract and Sections 10.1-10.4,
the repo's main tree, N_PEqualsNP.lean and N_complexity.lean read in full, AxiomCheck.lean,
README, HANDOVER_NOTES, the issue tracker, the Register). THE COUPON REFUSED AT THE
STATEMENT-CORRESPONDENCE FACE (AR-F1 fired): the formalized theorem is an uninterpreted axiom
constant in the current main and was literally True in the revision the repo's own issue #1
cites; the abstract's displayed "P_class = NP_class" exists in no artifact file. THE
REDUCTION CHAIN'S LOAD-BEARING LEMMAS NAMED AND ALL UNBANKED-IN-ARTIFACT (AR-F2 fired beside):
tardos_strongly_polynomial, membership_An_of_Pn, maurras_separation, gls_optimisation,
mi_objective_solves_stsp_ax, the three convAn_*_ax discharges, karp_stsp_np_complete,
cook_np_completeness; An := Unit placeholder; N_Complexity's own scope line concedes the
running-time claims unformalised. THE KERNEL FACE PRICED-NOT-RUN and moot for the coupon; the
artifact's own AxiomCheck does not audit p_equals_np. THE COMMUNITY FACE: three substantive
open issues on the repo state the same two failures at read-grade; the Register lists the
claim unadjudicated; no certification exists. THE CLAIM'S STATUS: COUPON REFUSED at the
statement-correspondence face. No falsifier of the read fires; the read's own pre-registered
falsifiers AR-F1 and AR-F2 fired against the census's branch-(a) hope, banked as the
deliverable.

### The next move

1. MONITOR, never assert: the examiners' verdict on the ETH pair (unchanged; no verdict as of
   6 Dec 2026) - the census's standing row 1.
2. THE NEXT CHEAPEST ADJUDICABLE LEAD among the unexamined-with-artifact: Tang
   (arXiv:2510.17829, the claimed in-text Lean theorem P_ne_NP_form): one fetch, the same
   statement-correspondence test, plus the circularity risk the census already priced on that
   row. A9's Zenodo kernel (Islam) is priced beside: the acceptance layer already killed its
   shape at abstract grade (Run 1235's EDGE 2), and its interior read is the second-ranked
   fetch. A12's identity (the 2025 published claim) remains a census-side fetch row.
3. The record's course unchanged: no corridor row re-grades; no route unblocks.

### What is not known, and the closure searched

- Not known: whether the current main builds clean (the 2968/2968 claim is the claimant's and
  the process file's; unverified here; priced, not run).
- Not known: the interior of N_Sufficiency.lean and the VN_* necessity files beyond their
  stated forms (the genuinely proved downstream content; the sufficiency statement's form was
  read, its proof body was not).
- Not known: whether the book's Chapter 5/7 proofs (necessity, the O(n^14) analysis) are
  correct - this read prices no claim about that mathematics.
- Not known: whether a future revision of the paper or the repo formalizes a defined class
  equality and banks the chain (the reversal conditions are named at the top).
- Closure searched: arXiv:2606.03194 (abs + the search-indexed full text); the repository
  main tree and seven raw files read in full or in relevant part; the issue tracker (all six
  issues); the Register's Dossier 159; the record's banked rows named under SEARCHED FIRST.
  The repo's Backup/ and remaining ~50 Core/VN files were enumerated, not read (a budget
  fact, Fig 8 :40-43; the correspondence face does not wait on them: no file in the tree
  defines P_class/NP_class - the two names that would have to exist for the abstract's
  display to correspond - and SEARCHED over the fetched files returned no hits).

## THE FULL CENSUS (all fifteen referenced; each quoted verbatim and applied, or marked silent)

| Figure | Governing line (verbatim) | Application here |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The four faces are separate slots; the kernel face is never averaged into the correspondence verdict. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | The 2968/2968 clean-build count (a frame-internal aggregate) is never read as a correctness signal across files; each load-bearing file read per object. |
| Fig 1 | :23 "The ground enters as the only metric." | The ground-side quantities: the artifact's own bytes (the axiom declarations), the repo's issue tracker, the Register's status line. This read's grades range against them, never substitute for them. |
| Fig 1 | :25-26 "coverage, and compression achieved ... predicates minted, and credibility accrued ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The build-target count, the HANDOVER's "✅ PROVED", the paper's outreach plan: frame-internal quantities, banked as provenance, never as evidence. |
| Fig 1 | :28 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | Per lemma, per axiom, per file: the eight chain links are read one by one; no aggregate "axiom count" decides. |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The anchor: the claimed statement (the abstract's own display) ranged against the artifact's bytes. The artifact moved (def := True -> axiom) between revisions; the claimed statement is what the paper pins. |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | This read's F1-F3 conclusions and the repo issues' (#1, #6) conclusions agree while drawing on different evidence (this read: the current main's bytes; the issues: earlier revisions and the complexity file). Counted as two pools, priced once each. |
| Fig 2 | :33 "The anchor must not update." | The claimed statement was never softened to admit the artifact: the refusal is at the paper's own display, not at a weakened target. |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The HANDOVER_NOTES "✅ PROVED" line mirrors the abstract's display; both are the claimant's frame, banked as provenance, never as correction. |
| Fig 2 | :40-42 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool ... Buy independence in proportion to the cost of being wrong." | The cost of being wrong here is one read; the read bought the primary artifact (the raw .lean files) rather than any mirror of them. |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The correspondence face precedes the kernel face by dependency: a build of a non-corresponding statement certifies nothing; the read's order followed the dependency. |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The break is at F1: the machine never received the claimed statement. Reading the VN_* proof bodies below that break would be a reading of nothing; they were priced, not read. |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The statement-content link (constant <-> class equality) has no instrument in the artifact: the doc comment is the only carrier, and no kernel reads comments. |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The chain stops at the statement link; this read measured that stop from the artifact's bytes, it did not assume it. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What this read can hand the record is a method row (the correspondence test's finest form, run on a public artifact); never the claimant's conclusion either way. |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The reapplicable method: read the formalized statement's TYPE, not its name or comment, before reading any proof. This read is the recording of one occasion of it. |
| Fig 4 | :28-29 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | The round trip: the abstract's display carried down to the artifact's bytes and compared - the gap measured (the class equality absent; the constant present). |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The gap is banked honestly: the paper's abstract describes a verification the artifact does not perform; the gap is the finding, not something smoothed. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | This read mints no theorem into the record's grammar; its product is a refusal row. The mint guards are the census's, not this read's, concern. |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | The refusal plus its named faces costs one row and removes the standing of a false coupon: the bargain pays. |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | The A5 row stays in the ledger with the refusal attached; what falls is its standing to be composed over as a verified payment. The claimant's mathematics is not deleted and is not priced here. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | Done: F1-F4, AR-F1..F3, and the branch table were frozen before any fetch; the fired branch is the shape accruing its residual. |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient ... a library that grows is not a reach that grows." | The 2968 clean targets and zero sorrys are settlement-shaped facts that settle nothing here: the statement was never received. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | This read mints no atom: it composes the census's filter, the PT-16 lesson, and the fetched bytes. |
| Fig 6 | :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | No import taken: the claimant's claims stay third-party CLAIMED rows; the wall would move only on a defined, banked, machine-carried statement, and none was found. |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | The contact this read prices: the artifact's own bytes are a frame whose closure differs from the abstract's display; the contact produced the gap. |
| Fig 6 | :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives." | No debit taken: banking the artifact as a verified P=NP coupon would be the wrong atom; it is refused at the face instead. |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | The outward read (the artifact, the issues, the Register) ran to completion; the inward read (the record's own course) is untouched by this row. Never read against each other. |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted." | The refusal row is added; nothing deleted; compositions over A5-as-verified fall. |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms: the paper, the repo, the issues, the Register. Their agreement that the artifact exists is variation; the ground (a defined, machine-carried statement) votes and did not. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This room differs from the census's (the abstract grade) and matches its residual (the statement-correspondence face, named-not-read there). |
| Fig 7 | :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff, the ground's pressure on the room." | Fidelity: the paper's display and the artifact's bytes carried verbatim; pressure: the bytes decide the verdict, not the mirrors. |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: the claimant's public artifacts and the public issue tracker; no row authored by this read. |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The record composing over its own rows would never produce the artifact's interior; the fetch was the contact. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The P_class/NP_class absence is scoped to the fetched files and the tree enumeration; a future revision could add them (the reversal conditions name it). |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." | The unread Backup/ and VN_* interiors are unreachable-at-this-budget: fetch rows, priced. The correspondence face did not need them. |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The abstract's display and the artifact's bytes are the surplus pair; the read is their composition. |
| Fig 8 | :48-49 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus. Two frames that overlap almost completely are one frame wearing two names." | The abstract and the HANDOVER share one pool (the claimant's); they are one witness for the claimed statement. The artifact's bytes are the second pool. |
| Fig 8 | :53 "Residual first, frame second." | The residual (the correspondence question) was stated in effect terms before any file was fetched. |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | The one question split into its own two clauses (correspondence, reduction) at registration; one loop's question, one branch. |
| Fig 9 | :27-28 "describe it before you go looking, or any frame you pick will seem to fit" | Section F-pre: the faces, falsifiers, and branch table described the sought shape before the look. |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: the coupon refused. Lookup: the repo, the tracker, the Register. Elimination: the eight lemmas named, the kernel face priced. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The P_class/NP_class no-hit and the no-certification no-hit are SEARCHED results over named closures, never absences beyond them. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the artifact's axiom declarations, the issue bodies, the Register's status. The filter (the pre-registration) ranked the faces; the bytes handed the verdict. |
| Fig 10 | :24 "the ground does not decay, the channel does" | The claimed statement (the paper's own display) does not decay; the repo's revisions (def := True -> axiom) are channel movement, read fresh. |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none." | The kernel cannot verify a claim it was never given: the checker's non-access is violated in the other direction - the claim never entered the checker. The kernel face's priced outcome reflects exactly this. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world; a verdict and an atom both do." | This read's conventions: the face names, the branch labels, the grade vocabulary. None decides the bill. |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | The refusal was not handed by the branch table: the table's branch (b) fired because the bytes matched its condition, and the bytes are quoted. |
| Fig 10 | :59-61 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the census wanted branch (a) (a live lead) and the read could have fired either way; the refusal is banked as the deliverable. The claimant's interest (priority, credit) is his own and is not priced here. |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | Every quote carries its file, URL, and line form; the provenance does not assert the verdict's rightness beyond the bytes. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated: the arXiv page, the repo tree, seven raw files, the tracker, the Register, the record's banked rows. No blended super-source composed. |
| Fig 11 | :48 "You do not invent the list. You read it off the world, and what you cannot perceive or measure yet is the residual." | The list read off the artifact; the residual (the unformalized core, the unrun build) named as residual. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The artifact's build (had it run) is a harness inside the claimant's habitat: it proves the wiring of axioms, never the world's capability - and here the wiring's payload is the conclusion itself. |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The repo updates (the def -> axiom revision); the claimed statement and the record's filter do not. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Every quote carries its bond: file, revision, URL, verbatim form. The abstract's display without the artifact's statement form would be the half-recorded claim. |
| Fig 12 | :94 "The arrangement is the substance." | The substance here is the arrangement axiom -> axiom -> constant: the same named ingredients (Tardos, Maurras, GLS, Cook, Karp) arranged as uncheckable axioms are a different substance from the same names arranged as banked theorems. |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | "P_equals_NP" names a state; the artifact carries no route from defined classes to it: the name is the state, the comment is the pretend route. |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | This read paid bits (the fetch-and-read). The actions-price (a Lean build, a mathematical examination of the core) is priced and deferred, never summed into a verdict. |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | No verification score exists: the four faces' statuses stand separately (REFUSED / NAMED-UNBANKED / PRICED-NOT-RUN / EXAMINERS-ON-RECORD). |
| Fig 12 | :139-140 "Without a unary operator a system can write what a situation contains, what follows what, and how far along it is -- and it cannot write that any of those is false. A vocabulary that cannot refuse can only accumulate." | This read writes the refusal explicitly: the coupon does not cover the bill, and the artifact's statement is not the claimed statement. |
| Fig 13 | :38-39 "Which is Figure 2's condition applied to the set itself: independence is how little two frames draw on the same evidence." | The read's two pools (the artifact's bytes; the issues') kept distinct; their agreement priced at the pool count. |
| Fig 13 | :74-76 "Two states never bond directly. It is not space-time but space, a structure, time; and two structures join only through a state." | The abstract's display and the kernel's certificate do not bond directly: the joining state (a defined class equality in the artifact) is named absent - the exact gap the read measures. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The record's filter and the artifact's bytes are the closed set; the arrangement (the refusal at the named face) is this loop's output. |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | The refusal row carries its quotes, files, URLs, and branch: that record is the row, not documentation of it. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The unformalized core and the unrun build are reported as named unreachables, not smoothed into an answer either way. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The claimed machine-verified P=NP is a claim not yet made at any checkable grade: the constant carries the name, nothing carries the relation. |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The refusal is written as a negation (the coupon does not cover), never folded into a comparison of the claimant's mathematics. |
| Symbols | :53 "|phi| ... How much it costs to state phi, under a declared code." | The read's price, declared: one read-loop, eight disclosed fetch passes, zero builds, zero computes. |

No figure line was strained to fit. Silent entries: none.

NO P=NP OR P!=NP CLAIM ANYWHERE IN THIS DOCUMENT, INCLUDING ABOUT THE CLAIMANT. The verdict
is about a coupon: whether a machine-checkable artifact carries the statement its abstract
displays. It does not. What the claimant's mathematics would show, were the chain's core ever
formalized and checked, is not priced by this read and is not claimed. The WITNESS leaf stays
PRICED, never attempted. Run 210's line stands: THE TERMINATION-CONDITION IS NOT MET. Circle.
