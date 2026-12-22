# Loop frontiertier_03: Jukna textbook passages mapped to tier skeleton fields (B4 steps, B3c note)

DECIDES: what the Jukna (2011) textbook text, opened via the
main-session extraction of the user-supplied .docx, contributes
to the frontier-tier inventory: exact quoted passages for the
ACC class definition, the Williams ACC0-SAT runtime claim, the
hierarchy contradiction, the succinct 3-SAT definition, the
Yao/Beigel-Tarui simulation, and Research Problem 12.26; their
mapping onto existing skeleton fields; and whether Research
Problem 12.26 strengthens or weakens the Tier C (Tc0OpenHyp)
statement.
HOURS: one extraction read (four passage windows), one
comments-only lean append, one serialized single-file check.
PRIOR CASE: loop_frontiertier_01 (Tier A/B/C inventory,
FrontierTierShadow skeleton), loop_frontiertier_02 (Tier B2
addendum), loop_williams_sources_01 (Williams implication
shapes, TC0 slides quote).
ANALOGUE: n/a (textbook passage mapping; no analogue is evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim. Jukna statements are cited as external textbook text;
nothing in lean/FrontierTierShadow.lean proves any of them.

QUESTION (effect terms): the B4 equivalence skeleton needs its
steps (simulation, fast SAT, hierarchy contradiction) tied to
named fields. Jukna App. A.4.1 and sec. 12.7/12.7.1 state those
steps in textbook prose with named components. Effect if
unrecorded: the transfer fields (ThrThrLowerHyp.transfer,
BridgeEquivShadow WilliamsSepTransferHyp) would carry unnamed
method content; effect if over-claimed: textbook exposition
would silently become kernel content.

DOMAIN CENSUS (actors: four Jukna passage windows; currencies:
verbatim extracted prose only, formulas excluded where garbled):
- TOC Part IV window (lines 227-242): Ch. 11 contents incl.
  sec. 11.4 Majority lower bound, sec. 11.5 NP=co-NP depth-3,
  sec. 11.10 Threshold circuits (p. 328); Ch. 12 Large-Depth
  with sec. 12.1 Hastad switching lemma (TOC line 245).
- Sec. 12.7 window (lines 29285-29340 plus continuation to
  Theorem 12.27): modular gates, Williams 2010 statement,
  succinct 3-SAT definition, Research Problem 12.26,
  sec. 12.7.1 simulation opening and Theorem 12.27.
- App. A.4.1 window (lines 44877-44924): ACC definition,
  proof combination, ACC0-SAT runtime prose, hierarchy
  contradiction, succinct 3-SAT restated, explicitness caveat.
- Limit census: "TC0" string hits in full extraction: 0
  (verified this pass by count). Threshold material present as
  sec. 11.10 and symmetric/depth-2 circuits (55 hits for
  TC^0-pattern/threshold-circuit strings combined in a loose
  count; only the TC0=0 count is relied on).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies Jukna as a better instrument
than memory for the B4 step shapes: the textbook already returns
the simulation/speedup/hierarchy decomposition, and this pass
improves the skeleton by naming which field each step feeds.
Fig 8 :40-42 separates the residue kinds: a faithful ACC0 circuit
datatype is underivable-from-slot (go outside: clone/paper
types), while garbled formula exponents in the extraction are
merely unreachable-at-this-budget through this text layer
(remedy: a cleaner source later; only clean prose is quoted).
Fig 5 :65-66 licenses the comments-only mapping: the Jukna steps
stay named ordinary terms pointing at existing fields, accrual
as residuals on those fields, nothing more.

## WORLD (Jukna docx, user-supplied file, extraction method)

Source file (user-supplied, NOT committed here):
"Boolean Function Complexity_ Advances and Frontiers
(pdfgear.com).docx" in C:\Users\Admin\Downloads (6.5MB, version
July 14, 2011 per extracted front matter). Text reused from the
main-session extraction at
C:\Users\Admin\AppData\Local\Temp\opencode\jukna.txt (python
zipfile+XML, 48842 paragraphs by splitlines; TEMP file, not
committed). Extraction was present and reused as-is this pass
(1549895 bytes, 48842 lines verified). Line refs below are
1-based splitlines paragraph numbers in that extraction.
Limits: formula glyphs are frequently garbled (subset/element/
exponent symbols render as replacement characters), so only
clean prose lines are quoted verbatim; garbled spots are marked
[garbled] and no formula is relied on. The "TC0" term is absent
(0 hits): 2011 predates TC0 frontier terminology; threshold
content is sec. 11.10 and symmetric/depth-2 circuits.

Verified clean-prose quotes (line refs to extraction):

1. ACC class definition (App. A.4.1, lines 44880-44883):
   "here ACC is the class of all sequences of boolean functions
   computable by a constant-depth of polynomial size using AND,
   OR, NOT and arbitrary MODm gates, and NEXP is the class of
   all sequences of boolean functions computable by
   nondeterministic Turing machines in exponential time."
   (Adjacent glyphs for "subset" are [garbled] in extraction;
   prose as shown.)
2. Proof combination (lines 44886-44889): "The proof is a
   combination of some ideas from structural complexity (time
   hierarchies, compression by circuits, local checkability of
   computations) and algorithmic ideas (fast matrix
   multiplication, dynamic programming, table lookup)."
3. Williams SAT runtime claim (lines 44889-44892): "the
   satisfiability of ACC0 circuits (given an ACC0 circuit with
   n inputs, decide whether it accepts at least one vector) can
   be solved in time 2^(n-n^Omega(1))" where the exponent
   formula itself is [garbled] in the extraction (rendered
   "2n�^'n�,�(1)"); the prose frame is verbatim. Runtime form at
   prose level only; no exponent grouping relied on.
4. Hierarchy contradiction step (lines 44892-44895):
   "[ACC0 containing] NEXP would imply that every language in
   NEXP can be decided in subexponential nondeterministic
   time, contradicting the nondeterministic time hierarchy
   theorem. This implies that every NEXP-complete problem
   (sequence of boolean functions) requires ACC0 circuits of
   super-polynomial size." (Leading containment glyph is
   [garbled] in extraction; sentence prose verbatim.)
5. Succinct 3-SAT definition (sec. 12.7, lines 29294-29304;
   restated App. A.4.1 lines 44898-44904): "Given a binary
   string x of length n, the function interprets it as a code
   of a DeMorgan circuit C of n^(1/10) input variables"
   (superscript [garbled] in extraction). "Then the function
   uses the circuit C to produce the string of all its
   2^(n^(1/10)) possible outputs, interprets this huge string
   as a code of a (also huge) 3-CNF Fx, and accepts the initial
   string x iff the CNF F is satisfiable." (Sentences split by
   running heads/page numbers in extraction; joined here only
   across those artifacts, wording otherwise verbatim.)
6. Simulation statement (sec. 12.7.1, lines 29339-29342):
   "Based on an earlier result of Yao (1990), Beigel and Tarui
   (1994) have shown that ACC0 circuits can be quite
   efficiently simulated by symmetric depth-2 circuits."
   Theorem 12.27 (lines 29344-29347, formula exponents
   [garbled]): "For every ACC0 circuit of size M there exists
   a constant c, depending only on the depth and modes used in
   the circuit, and a symmetric (r, 2^r)-circuit ... which
   computes the same boolean function as the original circuit."
   Also (lines 29348-29349): "Allender and Gore (1994) have
   shown that the corresponding symmetric circuit can be found
   in time 2^r" (exponent [garbled]).
7. Research Problem 12.26 (lines 29313-29316): preceding prose
   "it is conjectured that even the Majority function does not
   belong to ACC0", then "Research Problem 12.26: Prove or
   disprove that Majority [member-symbol garbled] ACC0."
8. Explicitness caveat (App. A.4.1, lines 44908-44913): "we
   already know that even the Majority function requires ACC0
   circuits of exponential size if only MODm gates for prime
   numbers m are allowed, and it is conjectured that composite
   module cannot help much for this function." ("module" is
   the book's word in extraction.) Prime case also in sec. 12.7
   (lines 29285-29292): Majority not in AC0[p] for prime p,
   "Much less is known about the power of AC0[p] circuits
   where p is a composite number. In particular, even the case
   p = 6 remains unclear."

TOC corroboration (lines 227-242, 245): Part IV Bounded Depth
Circuits; Ch. 11 Depth-three Circuits with 11.4 A lower bound
for Majority, 11.5 NP = co-NP for depth-3 circuits, 11.10
Threshold circuits (p. 328); Ch. 12 Large-Depth Circuits with
12.1 Hastad switching lemma.

## MAPPING TABLE (Jukna step -> existing skeleton field)

| Jukna step (source) | Skeleton field it feeds | Status |
|---|---|---|
| Simulation ACC0 -> depth-2 symmetric, Thm 12.27 Yao/Beigel-Tarui; findable in 2^r Allender-Gore (sec. 12.7.1) | No dedicated field in frontier file; inside AccThrDeciderHyp.exists_decider proof content (clone SYM compilation) and inside ThrThrLowerHyp.transfer method content | Comments-only mapping added; B4 room may bind own simulation field later |
| Fast SAT: ACC0-SAT in 2^(n-n^Omega(1)) prose (App. A.4.1) | AccThrDeciderHyp.exists_decider (Tier A); CappRuntimeShape + CappThrThrHyp.fast (Tier B); sister BridgeEquivShadow FastSatShadow | External textbook claim; field shapes already bound; nothing proved |
| Hierarchy contradiction: NEXP in ACC0 => subexp nondet NEXP decision, contra hierarchy => superpoly ACC0 size for succinct 3-SAT (App. A.4.1) | Named transfer fields only: ThrThrLowerHyp.transfer (this file); AccThrSepTransferHyp.transfer and WilliamsSepTransferHyp.transfer (BridgeEquivShadow, read-only, not edited) | Hierarchy step not modelled; transfer remains named hypothesis |
| Succinct 3-SAT definition (sec. 12.7, App. A.4.1) | No field here; clone Tier A separation stated over NQuasiP/ACC0Thr predicates | Target-language binding left to transfer room |
| Proof combination ingredients (time hierarchies, compression, local checkability, fast matrix mult, DP, table lookup) | Method content gloss inside the transfer fields above | Ingredient list only; no ingredient formalized here |

## B3c SHAPE NOTE (Majority in ACC0 vs Tc0OpenHyp)

Verdict: NEUTRAL. Jukna Research Problem 12.26 neither
strengthens nor weakens the Tier C statement in Tc0OpenHyp.
Reasons: (i) different class: Majority-in-ACC0 (2011 textbook
open problem, composite modulus then unclear, prime case
resolved negatively in the same text) is an ACC0-side question,
whereas Tier C here is the Williams-slides TC0 frontier
statement (NEXP not in TC0 / E^NP not in TC0), a strictly wider
threshold class Jukna does not name (0 TC0 hits). (ii) The
ancestor material is sec. 11.4 (Majority depth-3 lower bound),
sec. 11.10 (threshold circuits), and Ch. 12 symmetric/depth-2
simulations: historically the path toward threshold-class
questions, but no TC0 statement, algorithm, or separation is
present in the 2011 text. Tier C shape and provenance unchanged;
recorded as ancestor/scope note only, also added as comments at
Tc0OpenHyp-adjacent section in the lean file.

## KERNEL TOUCH (comments only)

lean/FrontierTierShadow.lean: one comments-only addendum
section appended (loop_frontiertier_03 mapping above); no new
definitions, structures, or theorems; the file's existing
fields are untouched and BridgeEquivShadow was read only.
Verification mode: fleet lake/lean builds from other rooms were
running throughout (checked before build; serialized lake build
therefore not run). The edited file was checked once with the
direct lean binary, LEAN_PATH from project packages, no lake
build and no target oleans written: EXIT=0, all axiom audits
unchanged, 0 sorryAx. Residue: garbled-formula passages
(runtime exponent grouping, Thm 12.27 bounds) need a cleaner
source before any formula-level binding; faithful ACC0/TC0
circuit datatypes remain underivable-from-slot (clone types).
