# Loop frontiertier_02: tier inventory addendum from Williams Allen Lecture 2024 transcript (USER-SUPPLIED-TRANSCRIPT)

DECIDES: what the new in-session transcript material changes in the
frontier-tier inventory from loop_frontiertier_01, at what
provenance, and what (if anything) is worth binding in
lean/FrontierTierShadow.lean; plus the bounded YouTube fetch outcome.
HOURS: one fetch, one comments-plus-skeleton append, one
single-file kernel check.
PRIOR CASE: loop_frontiertier_01 (tiers A/B/C inventory, fetch
retry, FrontierTierShadow skeleton EXIT=0),
loop_williams_sources_01 items 8 and (c) (STOC fetch blocked, TC0
slides quote).
ANALOGUE: n/a (provenance addendum; no analogue is evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound claim.
The transcript is USER-SUPPLIED-TRANSCRIPT, not independently
fetched; nothing below upgrades it, and no gist below is quoted
as theorem text.

QUESTION (effect terms): the user pasted a full transcript of
Ryan Williams, Paul G. Allen Distinguished Lecture 2024 ("A Dogged
Pursuit For Satisfaction", intro by Paul Beame, incl. Q&A). It
contains a new frontier item (depth-2 sine-activation neural net
win-win, FOCS work previewed in the talk), a counting remark
mapping to the open #SAT variant, and white-box/black-box method
intuition. Effect if unrecorded: a Tier B2-shaped claim could
circulate at theorem grade when its only in-room source is a
talk gist; effect if over-recorded: the gist could silently
close or alter the Tier C TC0 open shape, which it does not.

DOMAIN CENSUS (actors: one transcript, one fetch, three addendum
items; currencies: opened text and labelled gist, unsummed):
- Fetch census: YouTube talk page (1 fetch).
- Tier B2: sine-activation depth-2 net win-win (transcript gist).
- Tier A counting remark: maps to the #SAT-open item already in
  loop_frontiertier_01 Tier A.
- Method gloss: white-box vs black-box intuition, ACC 2010 story,
  speaker beliefs (Strong ETH false / ETH unsure) as beliefs only.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the transcript as a
description to be improved by opening sources; the one fetch
available returned only page shell (below), so the description
stays at gist grade. Fig 8 :40-42 separates the items: a faithful
sine-net theorem statement is underivable-from-transcript (go
outside: needs the FOCS paper text), while the talk metadata is
unreachable-at-this-budget through this fetch path (remedy more
search later, not a new atom). Fig 5 :65-66 licenses binding the
win-win disjunction shape only, as an ordinary named term
(SineNetWinWinHyp) over abstract Props, refusable by the same
test as every other field in the file.

## WORLD (transcript provenance + fetch outcome)

1. Transcript: USER-SUPPLIED-TRANSCRIPT. Status: pasted in-session
   by the user; NOT independently fetched in this room; do not
   upgrade. All items below carry this label. Direct gist quotes
   used in this record are the user's paraphrase-gists, marked as
   such; no transcript wording is presented here as verified
   verbatim text beyond the short phrases the user supplied in
   quotation marks (counting remark, white-box weakness line).
2. YouTube fetch, https://youtu.be/qQZL-gYG7pk, fetched once:
   page shell only. The returned content was YouTube logo links
   and footer links only ("Terms", "Privacy", "About", "Press",
   "Copyright", "Contact us", "Creators", "Advertise",
   "Developers", "Policy & Safety"). No title, channel, or
   duration metadata was opened. Verdict: METADATA-NOT-OPENED
   via this fetch path; recorded verbatim above instead of any
   inferred metadata. The supplied video ID itself is
   user-supplied and unverified in-room.

## VERDICT PER ITEM

Item B2 (Tier B2, NEW): depth-2 neural nets with sine activation
(linear combination at least threshold fires), FOCS work previewed
in the talk after the STOC 2026 THR-THR result. Transcript gist:
a win-win, either a simple AND-of-ORs-type function needs
exponential-size depth-2 sine-activation nets, or deterministic
CNF-SAT in 2^(n/2) time (matching Grover, refuting SETH
strongly, per the gist); disjointness corollary gist:
subexponential depth-2 nets for disjointness give k-SAT in
2^(n/2) as stated in the talk; Sierpinski triangles mentioned as
context. Verdict: TRANSCRIPT-GIST, not theorem text. Bound in
lean/FrontierTierShadow.lean as SineNetWinWinHyp, a disjunction
over abstract lowerShape/fastShape Props only; neither disjunct
formalized, no instance claimed, disjointness corollary not
modelled. Tier C effect: NONE. Depth-2 sine nets are a subclass
pattern of threshold networks, not full TC0; Tc0OpenHyp and the
Tier C open status from loop_frontiertier_01 are unchanged
(comment updated in file to state this).

Item A-count (Tier A counting remark): Q&A gist supplied in
quotes: "if you manage to count [satisfying assignments]...
getting a counting SAT algorithm for a class would actually lift
to get you a lower bound for a larger class... counting can buy
you more". Verdict: maps exactly onto the Tier A boundary
already recorded: clone decider is decision SAT only, #SAT
counting variant still open upstream (cslib-frontier PR #15860
decision only, per loop_frontiertier_01). No new field added;
AccThrDeciderHyp stays decision-only. The "lift to a larger
class" direction is a talk remark, not a formalized transfer.

Item gloss (method intuition, talk informal): white-box vs
black-box ("cannot hide a satisfying assignment as well as a
black box can"; black-box probing always 2^n calls), ACC 2010
story (failed CNF-SAT algebraic attempt, next day ACC lower
bound), and speaker beliefs (Strong ETH false as minority view,
ETH unsure, fine-grained SETH-contrapositive hardness).
Verdict: narrative gloss recorded in file comments only;
beliefs bind nothing; no definition or theorem is taken from
this item.

## KERNEL (lean/FrontierTierShadow.lean, appended section)

Addendum section appended before the axiom prints, plus a
Tc0OpenHyp doc-comment update stating Tier B2 does not close
Tier C. New items: SineNetWinWinHyp structure (winwin field:
lowerShape or fastShape, both abstract Props) and
sineNetWinWin_conditional (projection only). Verification:
fleet lake/lean builds from other rooms were running for the
whole pass (checked repeatedly; still running at build time),
so NO lake build was run; the file was checked once with the
direct lean binary and LEAN_PATH set from the project packages
(single-file check, no project target oleans written):
EXIT=0. Axiom audit: sineNetWinWin_conditional axiom-free; all
prior theorems unchanged at project-standard trio or better;
0 sorryAx. Residue: Tier B2 theorem text remains
underivable-from-transcript; upgrade requires opening the FOCS
paper (or talk metadata) in-room later.

## BRIDGE USE

Unchanged from loop_frontiertier_01 except: a future B2-shaped
bridge need would cite SineNetWinWinHyp at TRANSCRIPT-GIST
provenance and must not be discharged from it; Tier A counting
needs cite the #SAT-open residue, not the clone decider; Tier C
needs remain open (Tc0OpenHyp), unaffected by B2.
