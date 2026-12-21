# WATSON loop bridgespectra_02 - hygiene repair of BridgeSpectraShadow

QUESTION: The bridgecandidate room reported that
`lean/BridgeSpectraShadow.lean` (landed in loop
bridgespectra_01, commit 2f65588c) builds EXIT=1 in tree: the
`iteC` induction steps and `notChain` lemmas fail and
`consumed_separated` there carried sorryAx. Repair this file
only, kernel-side, with no verdict changes: reproduction
first, then the three bound lemmas (`queries_le_steps`,
`queries_le_size`, `steps_pos`) and the `notChain` lemmas made
robust, then whole-file verification twice with a clean axiom
audit. Effect terms: the downstream rooms (bridgecandidate,
bridgetransfer) replayed the three load-bearing facts
(branchCirc empty beta 3, oracle queries 6, fiber empty
queries at most 3) from repaired copies; if this file is
repaired in place, the landed spectra verdicts stand on their
own file again and the replays become redundant copies rather
than the only green versions.

DOMAIN CENSUS (per object, never averaged):
- D1 reported failure: actors the `iteC` branches of
  `queries_le_steps`, `queries_le_size`, `steps_pos` and the
  `sorryAx` on `consumed_separated` downstream of them;
  currency build exit code and axiom audit in the candidate
  room tree; anchors `BridgeCandidateShadow.lean` header
  lines 27 to 34 (read-only reference this loop).
- D2 reproduction in this tree: actors the same file at HEAD
  c0ccf72b, built from `lean/`; currency EXIT and `#print`
  output; anchors run logs summarized in the verdict. A
  root-directory invocation was also tested and fails for an
  unrelated reason (module search path), recorded as a
  distinct hypothesis below.
- D3 repair pattern: actors `simp only [...] at ih` plus goal,
  then `split` for the lazy branch; currency ambient-simp-set
  independence; anchors `BridgeCandidateShadow.lean` lines
  107 to 146 and the CircApp replay in
  `BridgeTransferShadow.lean` (read-only references, not
  imported).
- D4 downstream facts retained: actors `branchCirc` witness
  facts and the fiber bound; currency empty beta 3, oracle
  queries 6, empty queries at most beta; anchors
  `branchCirc_empty_steps`, `branchCirc_oracle_queries`,
  `queries_le_steps`, `consumed_separated`.
- D5 verdicts retained: actors B-size and B-steps gadget
  derivations; currency statement identity before and after
  the repair (diff touches proofs and one comment only);
  anchors `size_attainableBreaking`, `steps_attainableBreaking`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (the repaired proof is written as
an ordinary term in the file, bindable by downstream rooms)
with Fig 6 :32 and Fig 8 :40-42, as in bridgespectra_01.
TRIANGULATED. Fig 8 distinction applied here: the candidate
tree failure was unreachable-at-this-budget (proof term not
found by that simp set), not underivable; the remedy was a
more robust proof term, not a new atom or a weaker statement.

WORLD (secondary, only sources actually opened this loop):
- `lean/BridgeCandidateShadow.lean` lines 1 to 219 (read-only
  reference): header report of the spectra build failure and
  the repaired `queries_le_steps` / `steps_pos` proofs using
  `simp only ... at ih` plus goal and `split` for the lazy
  branch. Prediction: replaying that pattern in place fixes
  the fragile branches without touching statements.
  Corroborated by the two clean verification runs below.
- `lean/BridgeTransferShadow.lean` CircApp section (targeted
  reads around lines 557 and 665 to 722, read-only): the same
  bounds and `notChain` lemmas green there. Prediction:
  `notChain` needs only the unified `simp only at h` plus goal
  form. Corroborated below.
- `lean/BridgeSpectraShadow.lean` (own file, read in full
  around the three bound lemmas and `notChain`): the `iteC`
  branches used full `simp` after `by_cases` on the condition
  value, so if-reduction depended on the ambient simp set
  imported from SlotIIAtom; the composite branches unfolded
  hypotheses and goal in separate steps. This is the fragility
  removed.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (repair only, no claim changes):
- REPRODUCTION, honest split result. (a) In the
  bridgecandidate room tree the failure is on record in their
  header: build EXIT=1, `iteC` induction steps and `notChain`
  lemmas fail, `queries_le_steps` carries sorryAx there.
  (b) In this tree at HEAD c0ccf72b, built from `lean/` with
  `lake env lean BridgeSpectraShadow.lean`, the pre-repair
  file reproduced EXIT=0 with a clean axiom audit, so the
  failure did not reproduce under this tree simp/olean state.
  (c) A root-directory invocation (`lake env lean
  lean/BridgeSpectraShadow.lean` from the repo root) fails
  EXIT=1 with unknown module prefix SlotIIAtom; that is an
  invocation error, not a file error, and is recorded here so
  it is not confused with the candidate report. Hypotheses
  after investigation: the load-bearing fragility is real
  either way, because the pre-repair `iteC` branches relied
  on full `simp` reducing a by-cases hypothesis, whose
  behaviour tracks the ambient simp set; the repair removes
  that dependence, which is the correct hygiene fix under
  both reproduction outcomes.
- ERRORS FIXED (proofs only, statements unchanged):
  `queries_le_steps`, `queries_le_size`, `steps_pos`: every
  composite branch now uses `simp only [...] at ih` plus goal
  in one step, and every `iteC` branch closes with
  `split` then `omega` (candidate pattern, attribution in the
  file docstring), replacing the full-`simp` by-cases branch.
  `notChain_queries`, `notChain_steps`: unified to
  `simp only [notChain, ...] at h` plus goal. One header
  comment reworded so the file contains no native-decision
  token at all. No lemma statement was weakened; the
  downstream three facts are the original theorems.
- AXIOM STATUS, kernel-verified twice after repair
  (`lake env lean BridgeSpectraShadow.lean` from `lean/`,
  RUN1 EXIT=0 and RUN2 EXIT=0): 0 sorryAx anywhere in the
  output (grep of both run logs for sorryAx: no lines);
  file grep for sorry/native-decision tokens: 0 lines.
  Headlines: `queries_le_steps`, `queries_le_size`,
  `notChain_steps`, `consumed_separated` each
  [propext, Quot.sound]; `branchCirc_empty_steps` and
  `branchCirc_oracle_queries` depend on no axioms;
  `steps_attainableBreaking` [propext, Quot.sound];
  spectrumRich iff depends on no axioms; the replayed
  breaking iff keeps [propext, Classical.choice,
  Quot.sound]. No native chunk exists to itemize.
- VERDICTS UNCHANGED: B-size breaking-attainable not
  separated not full, B-steps derived attainable, B-consumed
  separated at (3,6) with witness `branchCirc`, all as landed
  in bridgespectra_01. The repair diff touches only the three
  bound proofs, the two `notChain` proofs, one docstring
  repair note, and one header comment.
Shadow: `lean/BridgeSpectraShadow.lean` EXIT=0 twice as
above. Sister files untouched (candidate and transfer replays
read-only). No filler claimed; no P=NP/P!=NP claim; no
circuit lower bound.

Closures searched: reproduction in this tree and from the
repo root, candidate pattern replay for all three bounds,
notChain unification, double whole-file verification with
axiom and token greps. Not searched this loop: any statement
change, any sister file edit, any new beta.
