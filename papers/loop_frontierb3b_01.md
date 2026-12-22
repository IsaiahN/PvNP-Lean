# Loop frontierb3b_01: B3b THR-THR primary text extraction + skeleton

DECIDES: whether the Chen-Tal-Wang STOC 2026 primary text (DOI
10.1145/3798129.3800802, ECCC TR26-039) can be banked in-room by
search-text extraction after the recorded direct-fetch failures,
cross-checked against the user-supplied forms already on record,
and bound as a conditional Lean skeleton matching the paper
shapes, with no unconditional lower bound and no P vs NP claim.
HOURS: one websearch extraction pass (targeted queries, sections
below), one cross-check against loop_frontiertier_01.md lines
166-169 and loop_williams_sources_01.md item 8, one skeleton file
with one serialized compile pass.
PRIOR CASE: loop_frontiertier_01 (Tier B carried at
USER-SUPPLIED-VERBATIM provenance; ACM direct fetch FAILED, ECCC
maintenance page, Semantic Scholar abstract corroboration only),
lean/FrontierTierShadow.lean (CappThrThrHyp, ThrThrLowerHyp,
CappRuntimeShape, ThrThrSizeShape, read-only here),
lean/BridgeEquivShadow.lean transfer-field pattern (read-only).
ANALOGUE: n/a (extraction plus shape binding; no analogue is
evidence).
LIMIT: no P=NP claim, no P!=NP claim, no unconditional circuit
lower bound. The lower bound below appears only as the conclusion
of a conditional theorem from named hypothesis fields matching
the extracted Lemma 3.8 shape. No algorithm existence is claimed
beyond hypothesis fields.

HEAD at room start: cfd6062b (papers loop_pathmap_01), checked
via git log in this room before editing.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Use: Fig 6 :32 classifies the prior user-supplied wording as a
description; this room improves it with search-returned body text
where the quotes verify, and keeps the description grade where
they do not. Fig 8 :40-42 separates the two recorded failures:
the ACM direct fetch failure and the ECCC maintenance page are
unreachable-at-budget for that channel (remedy applied here: a
different acquisition channel, websearch body text), while a
faithful THR-THR circuit model (paper size measure, weight
bit-length) remains underivable-from-slot (named residue, not
modelled).

## CENSUS (per-term verdicts, tier B vs tier A shape diff)

Actors: Tier A comparator (clone ACC0-THR decider, formalized
elsewhere), Tier B subject (THR-THR depth-2 CAPP and lower bound,
paper-conditional). Currencies: opened text grade, hypothesis
field names. No sums across tiers.

Tier A shape (from loop_frontiertier_01, opened clone record):
EXISTS-FORMALIZED decision decider (exists_accThrSAT_decider) with
ComputableInOWithOutput, encoding-length gate, existential
(0 < eps < delta < 1, c0, M) runtime bound. Counting (#SAT) form
open upstream. Tier A is a kernel statement in the clone; this
room ports nothing of it.

Tier B shape (this room): EXISTS-PAPER-CONDITIONAL. The CAPP
algorithm statement is counting-flavoured approximation (error
o(1), deterministic, per-eps Omega(eps) saving), not a decision
SAT decider; no ComputableInOWithOutput-style formal statement
exists in any source opened here. The lower bound is E^NP against
n^(2.5-eps) THR-THR (same SYM-THR), obtained in the paper by the
algorithmic method (Lemma 3.8 transfer), not by a formalized
clone-style separation theorem. Binding consequence: Tier B
enters the Lean skeleton as named hypothesis fields over a
minimal datatype (FrontierTierShadow convention), never as an
existential decider claim.

Per-term verdicts for B3b (before = 3 terms):
- text-acquisition: CLOSED for the main statements (Thm 1.1,
  Thm 1.2, Lemma 3.8 head+tail, Def 3.5, Cor 5.5, Cor 6.2 below,
  all SEARCH-TEXT-OPENED). Residue sub-terms named under
  error_named (tails of Def 3.6, Thm 5.2, Thm 5.4, Thm 6.1).
- formalization: CLOSED at conditional-skeleton grade
  (lean/FrontierB3bShadow.lean, EXIT=0 reported below).
- transfer: OPEN as a named field (Lemma38TransferHyp.transfer);
  the algorithmic-method content is not proved in this room and
  the faithful paper circuit model is not bound.

## EXTRACTION RECORD (SEARCH-TEXT-OPENED quotes)

Source discipline: all quotes below are websearch-returned body
text from the indexed ACM PDF (dl.acm.org/doi/pdf/10.1145/3798129.3800802)
or the indexed ECCC download text (eccc.weizmann.ac.il/report/2026/039/download),
in this room's searches. Superscript flattening in the returned
text layer is preserved as returned (ENP = E^NP, THRO(...) =
THR_{O(...)}, 2n-n... = 2^(n-...)) and flagged where it matters.
No direct fetch is claimed for any quote.

Abstract (STOC TOC rendering, SEARCH-TEXT-OPENED):

> "In this work, we prove that there is a function f ∈ ENP that requires n2.5−ε-size THR ∘ THR circuits for any ε > 0. We obtain our new results by designing a new 2n−nΩ(ε)-time algorithm for estimating the acceptance probability of an XOR of two n2.5−ε-size THR ∘ THR circuits, and apply Williams' algorithmic method to obtain the desired lower bound."

Theorem 1.1 (ECCC text layer, SEARCH-TEXT-OPENED):

> "Theorem 1.1. For every constant ε ∈ (0, 1), there is a function f ∈ ENP that cannot be computed by n2.5−ε-size THR ◦ THR circuits. The same holds for SYM ◦ THR."

Theorem 1.2 (ECCC text layer, SEARCH-TEXT-OPENED):

> "Theorem 1.2. For every constant ε ∈ (0, 1), there is a deterministic algorithm for solving CAPP for ⊕2 ◦ THRO(n2.5−ε) ◦ THR with error o(1) that runs in O(2n−nΩ(ε)) time."

Definition 3.5 (ECCC text layer, SEARCH-TEXT-OPENED):

> "Definition 3.5. (#SAT) For any circuit class A (with binary output), A -#SAT is the following problem: given an A -circuit C on n input bits, we need to output Prx∼{0,1}n [C(x) = 1]."

Definition 3.6 (head only, SEARCH-TEXT-OPENED; continuation NOT
extracted this room, see error_named):

> "Definition 3.6. (CAPP) For any circuit class s (with binary"

Lemma 3.8 (two SEARCH-TEXT-OPENED fragments, joined here and
labelled as a join): head from the ACM text layer,

> "Lemma 3.8 ([6, TheoRem 3.7, Section 3.3]). Let 𝛼 > 1. If the"

tail from the ECCC text layer,

> "CAPP with error o(1) for O(nα)-size ⊕2 ◦ THR ◦ THR circuit can be solved in 2n/nω(1) time, then ENP does not have nα-size THR ◦ THR circuits. The same also holds if we replace THR ◦ THR by SYM ◦ THR."

Supporting algorithmic-method sentence (ECCC text layer,
SEARCH-TEXT-OPENED): "for proving circuit lower bounds, termed
the algorithmic method: a non-trivial circuit-analysis ..."

Section 5 fragments (SEARCH-TEXT-OPENED):
- Lemma 5.3 head: "Lemma 5.3. There is a deterministic O (2n−nε/50) time algorithm that, given an n-input POLYF2 [n1−ε/8] ◦" (truncated in return).
- Corollary 5.5 (complete): "Combining Theorem 5.4 and Lemma 3.8 we get: Corollary 5.5. For any constant ε > 0, ENP does not have n2.5−ε-sized SYM ◦ THR circuits."
- Requirement line: "(11) give that |˜p − p| ≤ o(1), which satisfies the requirement."
Theorem 5.2 and the full Theorem 5.4 statement were NOT extracted
this room (see error_named); no field below binds them.

Section 6 / Theorem 6.1 (SEARCH-TEXT-OPENED fragments):
- Section head: "6 CAPP Algorithm for ⊕2 ◦ THRO(n2.5−2ε) ◦ THR. Theorem 6.1. There is a deterministic algorithm for ⊕2 ◦THRO(n2.5−2ε) ◦THR-CAPPo(1) ..." (truncated in return; runtime tail not extracted).
- Corollary 6.2 (complete): "Combining with Lemma 3.8, we get: Corollary 6.2. For any constant ε > 0, ENP does not have THR ◦ THR circuits with ≤ O(n2.5−ε) gates."

Theorem 6.1 proof structure, 3 parts (each SEARCH-TEXT-OPENED;
part labels are this room's, quotes are the paper's):
1. Transform step (section 3 list fragment): "For any ε > 0, SYM ⊆ POLYF2 [O(1)] ◦ 1hotSUM, where the SYM gate on the left hand side may have poly(n) many wires to each input". The main-session summary names this the Lemma 3.4 transform to SUM∘POLY_F2[O(1)]∘1hotSUM∘THR shape; the search return this room did not carry the Lemma 3.4 label, so the label is carried as main-session record, the quote as search text.
2. Partition / good columns: "Below we present a deterministic algorithm for finding a partition where most columns are good." and "and a partition I ∈ ( [n] nε/10 ). For any z ∈ {0, 1}[n]\I, we say Column(I) z is C-good, if at most n2−ε/2 gates in C are non-constant on Column" (truncated in return).
3. Give up on bad columns: "but only for the good z's. Our algorithm would just "give up" on the bad z's. As a CAPP algorithm for the circuit C over {0, 1}n, this would incur an additive error of 1/nε/3, which is acceptable."

## CROSS-CHECK vs user-supplied forms on record

Basis on record: loop_frontiertier_01.md lines 166-169 ("Thm 1.2
shape (user-supplied, verbatim content): deterministic algorithm
for CAPP for Phi2-THR_{O(n^2.5-eps)}-THR, error o(1), in
O(2^(n-n^O(eps))) time. Thm 1.1 shape (user-supplied): some f in
E^NP not in n^(2.5-eps) THR-THR, same for SYM-THR"), the same
shapes in the lean/FrontierTierShadow.lean Tier B header, and
loop_williams_sources_01.md item 8 (abstract-grade: "there is a
function f in E^NP that requires n^(2.5-epsilon)-size THR THR
circuits for any epsilon > 0"). The task prompt's own summaries
were also used as the user-supplied basis.

- Thm 1.1: MATCH in content. Extracted text adds the explicit
  quantifier "For every constant eps in (0,1)" and the separate
  SYM sentence; the record paraphrase drops the quantifier
  range. No content conflict.
- Thm 1.2: MATCH except one glyph. Record (frontiertier_01 and
  FrontierTierShadow header): exponent saving written
  O(eps) inside the exponent. Extracted text: Omega(eps),
  i.e. 2^(n - n^{Omega(eps)}). The task prompt summary uses
  Omega(eps) and matches the extracted text. Verdict: the
  frontiertier-record O(eps) glyph is superseded by the
  extracted Omega(eps); all other content (deterministic, CAPP
  for XOR2-THR_{O(n^(2.5-eps))}-THR, error o(1)) matches.
- Thm 6.1 size parameter: extracted section head uses
  O(n^(2.5-2eps)) where Thm 1.2 uses O(n^(2.5-eps)). Internal
  parameter rescaling between the section statement and the
  introduction statement, consistent with Cor 6.2 stated at
  O(n^(2.5-eps)). No record form existed for Thm 6.1; nothing
  to mismatch.
- Lemma 3.8, Def 3.5/3.6, Thm 5.2/5.4, Lemma 5.3, Cor 5.5,
  Cor 6.2: no user-supplied form on record; extracted fragments
  only, tails marked unextracted where truncated.

## PROVENANCE TABLE

| Item | Grade this room |
|---|---|
| Abstract (STOC TOC rendering) | SEARCH-TEXT-OPENED |
| Thm 1.1 | SEARCH-TEXT-OPENED (complete) |
| Thm 1.2 | SEARCH-TEXT-OPENED (complete) |
| Def 3.5 (#SAT) | SEARCH-TEXT-OPENED (complete) |
| Def 3.6 (CAPP) | SEARCH-TEXT-OPENED head only; continuation NOT extracted |
| Lemma 3.8 | SEARCH-TEXT-OPENED head + tail (join labelled); attribution [BW24, Thm 3.7, Sec 3.3] in head |
| Lemma 5.3 | SEARCH-TEXT-OPENED head only (truncated) |
| Thm 5.2, Thm 5.4 (full statements) | NOT extracted this room; only Cor 5.5 combining line opened |
| Cor 5.5 | SEARCH-TEXT-OPENED (complete) |
| Thm 6.1 statement | SEARCH-TEXT-OPENED head only (truncated at CAPPo(1)) |
| Thm 6.1 proof structure (3 parts) | SEARCH-TEXT-OPENED fragments per part; Lemma 3.4 label is main-session record, quote is search text |
| Cor 6.2 | SEARCH-TEXT-OPENED (complete) |
| ACM direct fetch (dl.acm.org) | FETCH-FAILED (main session record; not retried as a fetch this room) |
| ECCC report page direct fetch | FETCH-FAILED prior rooms: institute maintenance page ("Our website is temporarily unavailable"); recorded in loop_frontiertier_01 item 3 |
| SYM-THR variants beyond quoted sentences | USER-SUPPLIED-only remainder: same sentences quoted; no separate SYM formalization claimed |
| Faithful paper circuit model (size measure, weights) | USER-SUPPLIED-only / not bound; minimal datatype is a problem shape |

## KERNEL SKELETON (lean/FrontierB3bShadow.lean)

Standalone: imports SlotIIAtom only (sister pattern; sister
files read-only, shapes replayed with attribution). Contents:
- ThrGate/ThrThr2/XorThrThr2 datatype replayed from
  FrontierTierShadow, acceptCount/acceptProb with proved
  acceptCount_le, acceptProb_nonneg, acceptProb_le_one, and the
  n=1,h=1 witness (acceptCount = 1, acceptProb = 1/2 by decide).
- CappRuntimeShape, ThrThrSizeShape, NoThrThrSizeShape replayed
  (names reused, no new class machinery).
- CappThrThr12Hyp (Theorem 1.2 shape): estimate, err, runtime,
  err_tendsto_zero (the o(1) field), accurate, and
  exponent_saving (for all eps in (0,1): some delta, eps < delta
  < 1, 0 < c0, M, runtime bound), the Omega(eps) saving as a
  named hypothesis field, NOT proved. No instance claimed. The
  O(n^(2.5-eps)) size gate is NOT modelled (sister convention);
  accurate is stated over the minimal datatype and discharging
  it against the paper model is a named residue.
- cappRuntimeShape_of_12: conditional derivation of the
  sister-shape CappRuntimeShape at eps = 1/2.
  capp12_accurate_conditional, capp12_err_conditional:
  projections of the named fields only.
- Lemma38TransferHyp.transfer (named field, mirroring
  ThrThrLowerHyp.transfer of FrontierTierShadow and the
  BridgeEquivShadow transfer fields) and lemma38_conditional:
  CappThrThr12Hyp + Lemma38TransferHyp give NoThrThrSizeShape
  (the E^NP statement shape at shadow grade). Hypothesis
  composition only. not_capp12_of_sizeShape records the
  contrapositive direction of the same named field.
Axiom audit printed in file (#print axioms on all conditional
theorems and the datatype lemmas); 0 sorryAx exercised in the
compile log reported by the executing room. NO algorithm
existence beyond the hypothesis fields; NO unconditional lower
bound.

## DOPPLER FIELDS

- N_before: 3 (text-acquisition, formalization, transfer).
- N_after: 2 (transfer discharge as a named field; statement-
  completion residue plus faithful-model binding, counted as
  one residue term). The text-acquisition term is CLOSED for
  the main statements by the search extraction above (quotes
  verify for Thm 1.1, Thm 1.2, Def 3.5, Cor 5.5, Cor 6.2, and
  Lemma 3.8 head+tail). Formalization term closed at
  conditional-skeleton grade.
- net shift: 3 to 2 (minus 1; text component closed, transfer
  component reclassified from unnamed blockage to a named
  field).
- depth: search-text depth 1 (indexed body text via websearch;
  no direct fetch opened this room; no PDF page opened).
- error_named: quote-level. (a) Superscript flattening in the
  returned text layer (ENP, THRO, 2n-n<Omega(eps)> forms).
  (b) Truncated returns: Def 3.6 continuation, Lemma 5.3 tail,
  Thm 6.1 runtime tail, good-column definition tail, Thm 5.2
  and Thm 5.4 full statements not extracted. (c) Lemma 3.8 is
  a labelled join of two fragments from two returns. (d) The
  Lemma 3.4 label on proof part 1 is main-session record, not
  search text. Each error is at quote level only; no quote
  above is upgraded past its return.

## RESIDUES (named, not claimed)

1. Def 3.6 continuation, Thm 5.2, Thm 5.4, Thm 6.1 runtime tail:
   re-extract by further targeted search queries next pass if
   a room needs them; not needed for the conditional skeleton.
2. Faithful THR-THR circuit model (paper size measure, weight
   bit-length, fan-in): underivable-from-slot here; the
   accurate field is stated over the minimal datatype.
3. Lemma38TransferHyp discharge (algorithmic method content:
   easy witnesses, hierarchy step): named field only, sister
   to ThrThrLowerHyp.transfer and the BridgeEquivShadow fields.
4. SYM-THR variant: same field shape with a SYM size shadow,
   not modelled (sister convention).
