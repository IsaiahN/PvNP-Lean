# Loop williams_sources_01: user-supplied Williams bibliography verified item by item

DECIDES: for each of the 12 user-supplied items, whether it was opened,
what it actually is, and which corrected identifier or URL replaces any
wrong supplied one; plus the exact algorithmic-method implication shape
as quoted in the opened Williams paper and survey, mapped to
BridgeInst and transfer needs.
HOURS: one verification pass over web sources and one read-only local
package check.
PRIOR CASE: loop_bridgeinst_01 (Williams skeleton section 7 in
lean/BridgeInstShadow.lean, labelled CONDITIONAL skeleton only),
loop_bridgetransfer_02 (BridgeData discharge table).
ANALOGUE: n/a (bibliographic verification; no analogue is used as
evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound claim.
Nothing below proves any external theorem; external statements are
cited only in the exact form opened.

QUESTION (effect terms): the bridge rooms need citable external inputs
(an exact ACC0 theorem statement, the fast-algorithm-to-lower-bound
implication shape, the TC0 frontier status, and the formalization
status), but the supplied bibliography contains arXiv identifiers
marked as believed, an unconfirmed Princeton URL, and several titles
with no identifier. Effect if used unverified: three wrong arXiv IDs
would silently cite unrelated papers. This pass opens every item,
records a per-item verdict, and replaces every wrong ID with the
corrected source or with a searched-not-found verdict naming the
searches tried.

DOMAIN CENSUS (actors: the 12 supplied items; currencies: opened text
only, unsummed verdicts):
- Verdict vocabulary: VERIFIED-OPENED (URL opened, 1-2 line exact
  quote), EXISTS-NOT-OPENED (existence from a search index only),
  NOT-FOUND (named searches tried, never ABSENT),
  ID-WRONG-CORRECTED (supplied ID opened and is a different paper;
  actual source named).
- BridgeInst needs: (a) exact ACC0 theorem statement as citable
  CONDITIONAL input; (b) method steps as skeleton for the transfer
  room Williams-shape conditional; (c) TC0 frontier status;
  (d) formalization buildable-steps list.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the supplied bibliography as a
description to be improved by opening, not by trusting. Fig 8 :40-42
separates the two failure kinds found here: the three wrong arXiv IDs
are unreachable-at-this-budget facts about the supplied list (the
correct sources were already in the closure of the authors pages and
were found by search, remedy more search), while the missing circuit
class definitions in the Lean skeleton are underivable-from-slot (go
outside: a real ACC0 circuit datatype is not in this file). Fig 5
:65-66 licenses binding the quoted implication shapes as ordinary
terms in lean/WilliamsSourceNotes.lean, labelled CONDITIONAL-EXTERNAL,
so the preference for the corrected identifiers is refusable by the
same opening test as everything else.

## WORLD (per-source verdicts, only text actually opened this pass)

1. Williams ACC paper. Supplied ID arXiv:1005.3052: ID-WRONG-CORRECTED.
   Opened https://arxiv.org/abs/1005.3052: title "Chandra monitoring
   of UGC 4203: the X-ray absorber" (text layer: "the structure of
   the X-ray absorber"), authors G. Risaliti, M. Elvis, S. Bianchi,
   G. Matt, astro-ph. Not Williams. Corrected source VERIFIED-OPENED
   via the authors PDF https://people.csail.mit.edu/rrw/acc-lbs.pdf
   (downloaded and text-extracted this pass): "Non-Uniform ACC Circuit
   Lower Bounds", Ryan Williams, Stanford University, July 31, 2012;
   abstract: "NEXP, the class of languages accepted in
   nondeterministic exponential time, does not have non-uniform ACC
   circuits of polynomial size." Bibliographic record opened on
   https://people.csail.mit.edu/rrw/projects.html: "In 26th IEEE
   Conference on Computational Complexity (CCC 2011). Journal of the
   ACM 61(1), Article 2 (January 2014)." Searches tried for an arXiv
   version: site:arxiv.org exact title, exact title web search;
   no arXiv identifier for this paper was returned (the related but
   different arXiv:1111.1261 "A Casual Tour Around a Circuit
   Complexity Bound" was opened and is a different paper). Verdict:
   cite CCC 2011 DOI 10.1109/CCC.2011.36 or JACM 2014 DOI
   10.1145/2559903, never 1005.3052.
2. Survey. ECCC report number: NOT-FOUND. Searches tried:
   site:eccc.weizmann.ac.il exact title; "TR14-" variant search;
   general exact-title search. No ECCC report for this title was
   returned; the authors projects page lists no ECCC link for it.
   Corrected source VERIFIED-OPENED via
   https://people.csail.mit.edu/rrw/ccc14-survey.pdf (downloaded and
   text-extracted): "Algorithms for Circuits and Circuits for
   Algorithms (Invited Paper)", Ryan Williams, Stanford University;
   projects page: "Two invited survey articles in Proceedings of the
   International Congress of Mathematicians (ICM 2014) and 29th IEEE
   Conference on Computational Complexity (CCC 2014)." CCC 2014
   version DOI 10.1109/CCC.2014.33, pages 248-261 in the search
   record.
3. Murray-Williams. Supplied ID arXiv:1711.06347: ID-WRONG-CORRECTED.
   Opened https://arxiv.org/abs/1711.06347: "Conditional Markov Chain
   Search for the Simple Plant Location Problem improves upper bounds
   on twelve Koerkel-Ghosh instances", authors Daniel Karapetyan,
   Boris Goldengorin. Not Murray-Williams. Corrected source
   VERIFIED-OPENED via the authors PDF
   https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf (downloaded
   and text-extracted): "Circuit Lower Bounds for Nondeterministic
   Quasi-Polytime: An Easy Witness Lemma for NP and NQP", Cody D.
   Murray, R. Ryan Williams; abstract ends: "we conclude that for
   every fixed k, NQP does not have n^log^k n-size ACC THR circuits"
   (composition notation in the PDF text layer). User title variant
   "Quasi-Polynomial Time" is not the paper title; actual title uses
   "Quasi-Polytime". ECCC TR17-188 and STOC 2018 (DOI
   10.1145/3188745.3188910) appear in the search record and on the
   authors projects page, which also lists the SIAM journal version
   (2020) under a title adding "from a New Easy Witness Lemma".
   Searches tried for an arXiv version: site:arxiv.org title search;
   no arXiv identifier was returned.
4. MIT page. VERIFIED-OPENED https://people.csail.mit.edu/rrw/ :
   "Ryan Williams", "Professor of Electrical Engineering and Computer
   Science", "MIT CSAIL and EECS". Research interests section asks:
   "Can the existence of an algorithm for a problem be used to prove
   that other algorithms cannot exist for other problems?"
5. Princeton addendum. FOUND, VERIFIED-OPENED via download of
   http://theory.cs.princeton.edu/uploads/Compbook/accnexp.pdf
   (7 pages, text-extracted): "Appendix B, Web addendum: NEXP not in
   ACC0" (the not-subset glyph is mangled in the PDF text layer);
   "Very recently, Williams resolved Frontier 2.1 from Chapter 14 of
   our book, by showing that NEXP is not contained in ACC0";
   "Theorem B.1 (Williams, 2010): NEXP is not contained in ACC0"
   (glyph as above). Same page states the proof uses "the
   non-deterministic time hierarchy theorem (Theorem 3.2), and via
   the easy witness method of Lemma 20.20".
6. U Toronto notes. FOUND, VERIFIED-OPENED via download of
   https://www.cs.toronto.edu/~toni/Courses/PvsNP/Lectures/lecture10.pdf
   (9 pages, text-extracted): "NEXP is not in ACC0", "Lecturer: Robert
   Robere", "26 March 2014"; "we discuss the recent exciting result
   by Williams that NEXP is not contained in ACC0. We give a sketch
   of the main ideas of the proof".
7. Simons talk. VERIFIED-OPENED
   https://simons.berkeley.edu/talks/proof-nexp-not-acc : "Proof of
   NEXP Not in ACC", "Speaker(s): Ryan Williams, Stanford
   University", "Date: Friday, Sept. 4, 2015", Fine-Grained Complexity
   and Algorithm Design Boot Camp; abstract: "we will cover a proof
   of the result that non-deterministic exponential time does not
   have ACC0 circuits of polynomial size, via an algorithm for
   solving the satisfiability problem on ACC0 circuits."
8. STOC 2026 TC0 paper. EXISTS, primary text NOT-OPENED this pass.
   Searches tried: exact title web search; site:arxiv.org title
   search. Direct fetch of https://eccc.weizmann.ac.il/report/2026/039/
   and of its download URL returned the institute maintenance page
   ("Our website is temporarily unavailable", "We are in the process
   of updating our web servers"), and the ACM DOI page returned a
   JavaScript wall; both attempts are recorded here instead of a
   snippet citation. Existence is corroborated by opened secondary
   text: the authors slides PDF
   https://wyc908.github.io/CTW26-slides.pdf (downloaded and
   text-extracted): "Super-quadratic Lower Bounds for Depth-2 Linear
   Threshold Circuits", Lijie Chen, Avishay Tal, Yichuan Wang,
   Apr 16, 2026; and the opened TCS+ talk page
   https://tcsplus.wordpress.com/2026/04/14/tcs-talk-wednesday-april-22-yichuan-wang-uc-berkeley
   carrying the abstract: "there is a function f in E^NP that
   requires n^(2.5-epsilon)-size THR THR circuits for any
   epsilon > 0" and "apply Williams' algorithmic method to obtain
   the desired lower bound". No arXiv version was returned by the
   searches tried (the top arXiv hit is the different 2016 Kane and
   Williams paper arXiv:1511.07860). User claim "not yet arXiv" is
   consistent with the searches tried, not proved by them.
9. Improved circuit lower bounds. VERIFIED-OPENED
   https://arxiv.org/abs/2408.16406 : title on the current version
   (v3, 1 Dec 2025) is "Improved Circuit Lower Bounds and
   Quantum-Classical Separations", authors Sabee Grewal, Vinayak M.
   Kumar; the supplied longer title is the v1/v2 title (ECCC
   TR24-130 in the search record). Abstract: "We also prove a similar
   result for the algorithmic method, showing that E^NP requires
   exponential-size GCC^0 circuits, extending a result of Williams
   (JACM 2014)."
10. csLib-Frontier formalization. VERIFIED-OPENED
    https://github.com/cslib-community/cslib-frontier/issues/889 :
    "Frontier track: Williams' NEXP not in ACC0 and Murray-Williams
    NQP not in ACC0 (algorithmic method)". Opened status comments:
    M1a/M1b landed (ACC0 to SYM-AND compilation); a Dec 8, 2026
    comment records PR #12779 landing the IKW easy-witness lemma and
    Williams NTIME(2^n) not in ACC0 with the NEXP corollary; a
    Dec 11, 2026 comment records PR #14732 landing the E^NP
    exponential size-depth tradeoff. Companion VERIFIED-OPENED
    https://github.com/cslib-community/cslib-frontier/issues/13025 :
    threshold clause of Murray-Williams Theorem 1.3; its Dec 12, 2026
    closing comment records PR #15860 landed, "completing the
    threshold-layer part of Murray-Williams Theorem 1.3", with the
    stronger counting theorem for the threshold-layer class still
    open. Local read-only check: lean/.lake/packages/cslib-frontier
    is present at head 3edaa3eb dated 2026-11-26, which predates
    those December landings; the local SymAnd/ACC0 folder contains
    Compile.lean, SAT.lean, WitnessVerifier.lean, and a search of
    that folder for the endpoint theorem name found no hit in the
    local snapshot. Local absence is scoped to the November snapshot
    and is not a claim about the live repository.
11. Experimental Proof Exploration. NOT-FOUND. Searches tried:
    exact title with "P != NP" and Williams framework; "Experimental
    Proof Exploration: P" NP via Williams; quoted "Proof Exploration"
    with "Williams' Framework" on GitHub; general web search. No
    repository or page with that exact title was returned. This is
    NOT-FOUND under the searches named, never ABSENT.
12. Natural Proofs. Supplied ID arXiv:1212.0953: ID-WRONG-CORRECTED.
    Opened https://arxiv.org/abs/1212.0953: "Origin of probabilities
    and their application to the multiverse", authors Andreas
    Albrecht, Daniel Phillips, gr-qc. Corrected source
    VERIFIED-OPENED https://arxiv.org/abs/1212.1891 : "Natural Proofs
    Versus Derandomization", author Ryan Williams (submitted
    9 Dec 2012); abstract: "we prove for all typical non-uniform
    circuit classes C, NEXP not in C if and only if there is a
    polynomial-time algorithm distinguishing some function from all
    functions computable by C-circuits."

## METHOD (implication shape quoted from opened text, not paraphrase)

From the opened Williams ACC paper (acc-lbs.pdf), Theorem 1.3:
"There is a k > 0 such that, if satisfiability of C-circuits with n
variables and n^c size can be solved in O(2^n/n^k) time for every c,
then NTIME[2^n] doesn't have non-uniform polysize C-circuits."
Same paper, Theorem 3.2 (sharpened form): "if C-CIRCUIT SAT instances
with at most n + c log n variables, depth at most 2 d(3n) + b, and
O(n S(2n) + S(3n)) size can be solved in O(2^n/n^c) time, then E^NP
does not have non-uniform C circuits of depth d(n) and S(n) size."
Proof shape stated in the same text: "it is shown that under the two
assumptions, every language L in NTIME[2^n] can be recognized in
NTIME[o(2^n)], which is false by the nondeterministic time hierarchy
theorem"; concretely, "every L in NTIME[2^n] can be accepted by a
nondeterministic algorithm in O(2^n n^10/n^k) time... When k > 10
this contradicts the nondeterministic time hierarchy theorem."
From the opened survey (ccc14-survey.pdf), Theorem 5.6: "There is a
c > 0 such that, if C-SAT can be solved on circuits with n inputs and
n^k size in O(2^n/n^c) time for every k, then NEXP is not contained
in C", followed by Theorem 5.7 "[Wil11]: NEXP is not contained in
ACC0". Survey abstract form: "if there is a nontrivial algorithm
(running slightly faster than exhaustive search) that can determine
if a given circuit computes a constant function, then it can be
concluded that NEXP is not contained in P/poly."
Toronto notes proof overview (opened): "assuming NEXP is contained
in ACC0 we give an algorithm A for Succinct 3-SAT which uses a
deterministic algorithm for ACC0 Circuit-SAT as a subroutine...
Finally, we give a deterministic ACC0 Circuit-SAT algorithm running
in 2^(n - n^epsilon) time for some fixed constant epsilon > 0,
contradicting Theorem 1 assuming NEXP is contained in ACC0."

## BRIDGE USE

(a) Exact ACC0 theorem statement for BridgeInst, citable as
CONDITIONAL input only. Williams ACC paper Theorem 1.1 (opened):
"NTIME[2^n] does not have non-uniform ACC circuits of polynomial
size." Theorem 1.2 (opened): "For every d and m, there is a delta > 0
and a language in E^NP that fails to have non-uniform ACC circuits of
depth d and size 2^(n^delta) with MOD_m gates." Class definition
(opened abstract): "The class ACC consists of circuit families with
constant depth over unbounded fan-in AND, OR, NOT, and MOD_m gates,
where m > 1 is an arbitrary constant." No uniformity, depth-function,
or size-function beyond the quoted forms is supplied by this record;
the instantiation room must not strengthen "polynomial size" to a
named bound without a further opening.
(b) Method steps as skeleton for the transfer room Williams-shape
conditional. Steps in quoted order: (1) a Circuit-SAT algorithm for
class C running in O(2^n/n^c) on n^k-size C-circuits for every k
(Theorem 1.3 shape); (2) assume the target class (NTIME[2^n], or
E^NP in Theorem 3.2) has small non-uniform C circuits; (3) guess
those circuits and use the fast algorithm to simulate every
NTIME[2^n] language in O(2^n n^10/n^k); (4) contradict the
nondeterministic time hierarchy (Theorem 3.2 proof text). The
existing BridgeInstShadow section 7 FastSkel (t c squared below
2^(maxInput+1)) is a weaker invented shape than the quoted
O(2^n/n^c) for every k; the transfer room should cite the quoted
shape, not the skeleton, as the external hypothesis form.
(c) TC0 frontier status, named gap only. Opened slides text:
"ACC0 is contained in TC0 is contained in NC1" (subset symbols in
the PDF text layer) and "Big Open Problem: NEXP not in TC0, or even
E^NP not in TC0 (Although we believe P is not in TC0)" (question
marks on the not-subset signs in the slides). Opened TCS+ abstract:
depth-2 THR THR is "one of the frontier questions", prior best
bounds sub-quadratic, new bound n^(2.5-epsilon) for a function in
E^NP. Named gap: no opened source in this pass states an unconditional
separation of NEXP, E^NP, or NP from TC0, and the 2026 paper text
itself was not opened (see item 8). Frontier grade would require,
beyond ACC0, a fast Circuit-SAT or CAPP algorithm for threshold
circuits at the stated size together with the same hierarchy
contradiction; this record claims neither step.
(d) Formalization buildable steps, from opened issue #889 milestones:
M1 ACC0 to SYM-AND (Yao, Beigel-Tarui); M2 fast ACC0-SAT in
2^(n - n^delta); M3 nondeterministic time hierarchy in the fine
form; M4 easy witnesses (IKW); M5 NEXP not in ACC0; M6 NQP not in
ACC0 (optional in the original milestone list). Issue #13025 adds:
ACC-THR circuit basis with real-to-integer weight reduction, native
rectangular matrix multiplication, fast ACC-THR SAT, and
non-composing witness verification (never stack a class circuit on
a class circuit; combine only by projection, negation, conjunction).
Status as opened: threshold-layer conclusion recorded landed via
PR #15860; stronger counting theorem for the threshold-layer class
recorded still open. These are issue-reported landings, not
kernel-checked in this pass.

## VERDICT

All 12 items resolved: 3 supplied arXiv IDs wrong and corrected
(items 1, 3, 12; each supplied ID opened to a different paper);
1 survey with no ECCC report found, corrected to CCC 2014/ICM 2014
(item 2); Princeton and Toronto items FOUND and opened (items 5, 6);
Simons talk verified (item 7); STOC 2026 TC0 paper exists, primary
text not opened due to the ECCC maintenance page and ACM wall,
secondary author text opened, no arXiv version found in searches
tried (item 8); Grewal-Kumar verified at arXiv:2408.16406 with a
version-dependent title (item 9); csLib-Frontier tracking verified
at issues #889 and #13025, local snapshot scoped to 2026-11-26
(item 10); exact-title GitHub item NOT-FOUND under named searches
(item 11). Reading path priority stands: Williams ACC paper (author
PDF) to CCC 2014 survey to the STOC 2026 frontier record to the
#889 formalization issue. No P=NP or P!=NP claim, no circuit lower
bound claim; sister room files were not edited.

Kernel: lean/WilliamsSourceNotes.lean (statement skeleton only,
labelled CONDITIONAL-EXTERNAL; no external theorem proved).
Closures searched: all 12 supplied items; exact-title and
site-restricted searches named per item. Not searched: print-only
sources, the STOC 2026 paper full text (blocked as recorded),
any GitHub repository outside the exact-title searches named.
