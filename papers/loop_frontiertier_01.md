# Loop frontiertier_01: frontier-tier inventory + STOC 2026 formalization skeleton

DECIDES: which fast SAT/CAPP tier each bridge verdict can honestly
cite after the user correction, with per-tier provenance after a
bounded fetch retry of the STOC 2026 paper; plus the kernel skeleton
in lean/FrontierTierShadow.lean binding those tiers as named shapes.
HOURS: one bounded fetch pass (each source fetched once), one
read-only clone read, one skeleton file with one compile pass.
PRIOR CASE: loop_williams_sources_01 (Williams skeleton, TC0 slides
quote, STOC item 8 fetch blocked), lean/WilliamsSourceNotes.lean
(FastSATShape/PolySizeShape/WilliamsTransferHyp field pattern),
lean/BridgeInstShadow.lean sec. 7 (FastSkel/LowerShapeSkel).
ANALOGUE: n/a (inventory plus shape binding; no analogue is evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound claim.
Nothing below proves any external theorem. External theorems are
named conditional hypotheses or exact quoted clone signatures only.

QUESTION (effect terms): bridge rooms carried the Chen-Tal-Wang
STOC 2026 results as a conditional-external skeleton with fetch
blocked, and the user correction states fast SAT/CAPP algorithms
beyond ACC0 exist at two tiers (ACC0-THR decision SAT formalized
in cslib-frontier; THR-THR depth-2 CAPP in the STOC 2026 paper),
while full TC0 remains open (Williams slides). Effect if unrecorded:
a bridge verdict could cite "no fast algorithm" at a tier where a
formalized decider exists, or cite the STOC theorems at a provenance
grade the fetch never earned.

DOMAIN CENSUS (actors: three tiers plus one fetch list; currencies:
opened text only, unsummed verdicts):
- Tier A ACC0-THR: clone decider statement, clone companion
  lower-bound statement, decision-vs-counting boundary.
- Tier B THR-THR depth-2: Thm 1.1 and Thm 1.2 shapes, provenance
  earned per fetch outcome below (never upgraded silently).
- Tier C full TC0: open-problem statement from Williams slides.
- Fetch list: ACM DOI landing, ACM dl page, ECCC TR26-039 page,
  Semantic Scholar API, three author homepages, author slides PDF.
  Each fetched once this pass; opened-vs-blocked recorded per item.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the user-supplied Thm 1.1/1.2
wording as a description to be improved by opening sources, which
this pass did where it could and recorded where it could not.
Fig 8 :40-42 separates the failures: the ECCC text is
unreachable-at-this-budget (institute maintenance page; remedy is
more search later, not a new atom), while a faithful THR-THR
circuit model is underivable-from-slot (go outside: the skeleton
datatype here is a minimal problem shape, not the paper's model).
Fig 5 :65-66 licenses binding each tier as an ordinary named term
in lean/FrontierTierShadow.lean, labelled by provenance, so a
transfer room can refuse or discharge each field by name.

## WORLD (fetch retry, only text actually opened this pass)

1. ACM DOI 10.1145/3798129.3800802, landing via
   https://doi.org/10.1145/3798129.3800802: OPENED, citation only.
   Exact text returned: "Chen, L., Tal, A., & Wang, Y. (2026).
   Superquadratic Lower Bounds for Depth-2 Linear Threshold
   Circuits. Proceedings of the 58th Annual ACM Symposium on
   Theory of Computing, 874-885.
   https://doi.org/10.1145/3798129.3800802". No theorem text, no
   abstract. Verdict: existence and bibliographic record opened;
   Thm 1.1/1.2 NOT opened here.
2. ACM full-text page https://dl.acm.org/doi/10.1145/3798129.3800802:
   FETCH FAILED ("Unable to fetch" returned by webfetch). Recorded
   instead of a snippet citation. Verdict: blocked this pass.
3. ECCC TR26-039, https://eccc.weizmann.ac.il/report/2026/039/:
   BLOCKED. Returned the Weizmann Institute maintenance page.
   Exact quotes: "Our website is temporarily unavailable" and
   "We are in the process of updating our web servers. This can
   take several hours." No paper text. Verdict: unreachable at
   this budget (Fig 8), retry later; nothing cited from ECCC here.
4. Semantic Scholar API (DOI lookup, fields title/abstract/
   openAccessPdf/externalIds): OPENED. Exact returns: title
   "Superquadratic Lower Bounds for Depth-2 Linear Threshold
   Circuits"; externalIds DOI 10.1145/3798129.3800802, DBLP
   conf/stoc/ChenTW26, CorpusId 287988830; abstract (text layer,
   superscripts stripped in the JSON rendering) opening "Proving
   lower bounds against depth-2 linear threshold circuits (a.k.a.
   THR-THR) is one of the frontier questions in complexity
   theory", stating "we prove that there is a function f in ENP
   that requires n2.5-eps-size THR-THR circuits for any eps > 0"
   (superscript form in source) and "designing a new
   2^(n-n^Omega(eps))-time algorithm for estimating the acceptance
   probability of an XOR of two n^2.5-eps-size THR-THR circuits,
   and apply Williams' algorithmic method to obtain the desired
   lower bound" (exponent grouping as rendered in the JSON text
   layer; the exact superscript grouping is not recoverable from
   this rendering and is not relied on). Verdict: algorithm
   overview corroborated at abstract grade; Thm 1.1/1.2 statement
   text and numbering NOT opened. Provenance of the numbered
   theorems therefore stays USER-SUPPLIED-VERBATIM; the abstract
   corroborates shape only and is not an upgrade.
5. Lijie Chen homepage https://chen-lijie.github.io/: OPENED.
   Exact quotes: "I am an Assistant Professor at the Department
   of Electrical Engineering and Computer Sciences at UC
   Berkeley" and footer "Page generated 2025-09-25". The STOC 2026
   paper does not appear in the opened publication list (page
   predates it). No theorem text on this page.
6. Avishay Tal homepage https://www.avishaytal.org/: OPENED.
   Publication item 7 exact quote: "Super-quadratic Lower Bounds
   for Depth-2 Linear Threshold Circuits [PDF]
   (https://eccc.weizmann.ac.il/report/2026/039/) joint with
   Lijie Chen and Yichuan Wang. STOC, 2026." Existence corroborated
   from the author page; the linked PDF is item 3's blocked source.
7. Yichuan Wang homepage https://wyc908.github.io/: OPENED.
   Exact quote: "Super-quadratic Lower Bounds for Depth-2 Linear
   Threshold Circuits; Lijie Chen, Avishay Tal, Yichuan Wang; In
   STOC 2026. [slides](https://wyc908.github.io/CTW26-slides.pdf)".
8. Author slides https://wyc908.github.io/CTW26-slides.pdf:
   FETCH FAILED this pass ("Unable to fetch"). Note, not relied
   on here: slides content was opened in the prior pass
   (loop_williams_sources_01 item 8 records the downloaded slides
   text, including title, authors, date Apr 16 2026); that prior
   opening is cited as prior-room record, not re-claimed as opened
   this pass.
9. Clone Tier A (read-only local read, this pass): clone dir
   C:\Users\Admin\Desktop\decode\cslib-frontier-latest at commit
   4e305867. File CslibFrontier/Computability/Circuit/Boolean/
   SymAnd/ACC0/ThrSAT.lean lines 761-771 and
   .../SymAnd/ACC0/NQuasiPNotACC0Thr.lean lines 177-204 read
   directly. Exact signatures are quoted in the lean/FrontierTierShadow.lean
   header and in Tier A below. Also corroborated by a name search:
   exists_accThrSAT_decider at ThrSAT.lean:761,
   not_forall_NQuasiP_mem_ACC0Thr at NQuasiPNotACC0Thr.lean:203,
   plus a results-entry cross-reference in
   CslibFrontierResults/Entries/WilliamsNEXPNotACC0.lean:126.

## TIER INVENTORY (verdict per tier)

Tier A, ACC0-THR decision SAT: EXISTS-FORMALIZED (clone, opened
locally this pass). Exact main signature
(exists_accThrSAT_decider (m d : Nat)):

  exists (eps delta c0 : Real), 0 < eps and eps < delta and
  delta < 1 and 0 < c0 and exists (decideSAT : (Sigma n,
  AccThrCircuit n 1) -> Bool) (T S), ComputableInOWithOutput
  decideSAT (encAccThrCircuit 1) encBool T S and (forall c,
  c.2.topDepth <= d -> encoding length <= 2^(c.1^eps) ->
  (decideSAT c = true iff exists x : BitString c.1,
  c.2.eval m x 0 = true)) and exists M, forall c, topDepth and
  size gates -> (T c : Real) <= M * 2^(c.1 - c0 * c.1^delta) + M

Clone scope note (ThrSAT.lean lines 26-36, 755-758): DECISION
form only; the counting (#SAT) theorem of Williams 2014 Thm 1.2
via 2l symmetric Bit_i circuits "remains open" upstream.
Companion lower-bound consequence in the same clone
(not_forall_NQuasiP_mem_ACC0Thr, line 203):

  not (forall L : Language Bool, L in NQuasiP encBits ->
  L in ACC0Thr)

the kappa=1 case of not_forall_NQuasiP_quasiPoly_ACC0Thr
(line 177; Murray-Williams Thm 1.3 shape). Verdict for bridges:
Tier A checker need is dischargeable in principle by porting the
clone statement; this room ports it as a kernel-clean hypothesis
shape (AccThrDeciderHyp) and does not import clone types.

Tier B, THR-THR depth-2: EXISTS-PAPER, statements carried at
USER-SUPPLIED-VERBATIM provenance (fetch outcomes items 1-8:
abstract corroborates shape; numbered theorem text not opened).
Thm 1.2 shape (user-supplied, verbatim content): deterministic
algorithm for CAPP for Phi2-THR_{O(n^2.5-eps)}-THR, error o(1),
in O(2^(n-n^O(eps))) time. Thm 1.1 shape (user-supplied): some
f in E^NP not in n^(2.5-eps) THR-THR, same for SYM-THR. Verdict:
bind as named conditional hypotheses (CappThrThrHyp,
ThrThrLowerHyp); no provenance upgrade from the abstract.

Tier C, full TC0: OPEN PROBLEM, named only. Source: opened
Williams slides text recorded in loop_williams_sources_01 (c):
"ACC0 is contained in TC0 is contained in NC1" and "Big Open
Problem: NEXP not in TC0, or even E^NP not in TC0 (Although we
believe P is not in TC0)". What does NOT exist: a full-TC0 fast
SAT/CAPP algorithm or a TC0 lower bound in any source opened to
date in these rooms. Verdict: Tc0OpenHyp named shape, no instance
claimed; any bridge verdict needing this tier stays conditional
on an open problem and must say so.

## BRIDGE MAPPING (which tier each verdict needs)

- B3 checker field: Tier A (accThr). The clone decider exists;
  porting its statement shape as a hypothesis is kernel-clean.
  Skeleton name: AccThrDeciderHyp; conditional projection
  accThr_decider_conditional.
- THR-THR depth-2 verdicts (CAPP algorithm strength, size lower
  bound): Tier B (thrThr), paper-conditional at
  USER-SUPPLIED-VERBATIM provenance. Skeleton names:
  CappThrThrHyp (estimate/err/runtime/fast/accurate fields),
  ThrThrLowerHyp.transfer; conditionals capp_runtime_conditional,
  capp_accurate_conditional, thrthr_lower_conditional,
  thrthr_combined_conditional.
- TC0-grade verdicts (NEXP-notin-TC0 / E^NP-notin-TC0 shapes):
  Tier C (tc0), OPEN. Skeleton name: Tc0OpenHyp;
  conditional tc0_open_conditional.
- bridgeTier in the lean file is injective (bridgeTier_injective):
  the three needs land on three distinct tiers, so no Tier A
  discharge settles a Tier B or Tier C need. Transfer and
  instantiation rooms cite bridgeTier plus the tier names above.

## KERNEL (lean/FrontierTierShadow.lean)

Standalone: imports SlotIIAtom only; compiled with
"lake env lean FrontierTierShadow.lean" from PvNP-Lean/lean,
EXIT=0. Axiom audit printed in file: conditional projections at
the project-standard trio [propext, Classical.choice, Quot.sound]
(inherited from SlotIIAtom/Mathlib imports, same grade as
sister shadows), tc0_open_conditional axiom-free,
bridgeTier_injective [propext] only. 0 sorryAx anywhere;
no native_decide (witness proved by kernel decide).
Contents, mirroring WilliamsSourceNotes field pattern (extend,
not duplicate: new runtime/size forms at Tier B, Tier A ported
over abstract parameters, WilliamsSourceNotes not imported):
- ThrGate/ThrThr2/XorThrThr2 minimal integer-weight datatype:
  hidden THR layer, output THR gate, XOR of two circuits;
  acceptCount (exact count over all Fin n -> Bool assignments)
  and acceptProb (= acceptCount / 2^n, real shadow).
  Proved: acceptCount_le (<= 2^n), acceptProb_nonneg,
  acceptProb_le_one. Non-vacuity witness: witnessXor (n=1,h=1)
  with witness_acceptCount = 1 and witness_acceptProb = 1/2 by
  decide. The datatype is a problem shape only: fan-in, weight
  bit-length, and the paper's size measure are NOT modelled.
- CappRuntimeShape: exists eps delta c0 real, 0<eps<delta<1,
  0<c0, exists M, t n <= M * 2^(n - c0 * n^delta) + M (real
  shadow of O(2^(n-n^O(eps))), constants suppressed, mirroring
  the clone Tier A bound form; external O-content not proved).
- ThrThrSizeShape / NoThrThrSizeShape: real-exponent shadow of
  size n^(2.5-eps) for some eps>0, and its negation (mirrors
  NoPolySizeShape at the Tier B exponent).
- AccThrDeciderHyp: Tier A port of the exact clone signature
  shape quoted in the file header, over abstract Circ/inputLen/
  evalSat; decision only, no counting field (clone #SAT open).
- CappThrThrHyp: estimator + err (Tendsto to 0, the o(1) field)
  + runtime + fast + accurate fields; all conditional on the
  named hypothesis, USER-SUPPLIED-VERBATIM provenance.
- ThrThrLowerHyp(t,s).transfer and Tc0OpenHyp.openStatement:
  named fields, not inhabited claims.
- FrontierTier/BridgeNeed/bridgeTier + injectivity.

Residues (named, not claimed): (1) ECCC/ACM full text still
blocked; retry fetch next pass before any provenance upgrade.
(2) Clone-type binding of AccThrDeciderHyp (AccThrCircuit,
encAccThrCircuit, topDepth, ComputableInOWithOutput) belongs to
the transfer room; this file deliberately does not import the
clone. (3) SYM-THR variant of Thm 1.1 not modelled (same field
shape with a SYM size shadow). (4) Faithful THR-THR circuit
model (weights bit-length, size measure) underivable-from-slot
here; the datatype is the CAPP problem shape only.
