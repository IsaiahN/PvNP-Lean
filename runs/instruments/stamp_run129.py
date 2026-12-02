from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 129 - THE LOOKUP: DESCRIBE R BEFORE GOING (2026-11-29)
Residual after run 128: a union has surplus only when a residual is described first; the atom still has
to cross back. Fig 9 (Leave/Arrive/Search) is mined as rooms for the first time. Governing lines re-opened verbatim:
 - Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the
   narrowing: which one is it?"
 - Fig 9 :13-19 "the witness: a frame whose closure differs... the edge can only be named from beyond
   it... the witness is always imported"
 - Fig 9 :21-28 "R, described / arity · symmetry · scale / the frame whose closure predicts it / one
   lookup / R's own predicates name the habitat that holds φ* / describe it before you go looking, or
   any frame you pick will seem to fit"
 - Fig 9 :29-32 "matching is a one-pass check, not a search / your words are borrowed too, so describe
   the effect rather than the cause / → you get a kind of thing, never the answer itself"
 - Fig 9 :40-43 "a wrong cut removes the answer and speeds up, so keep every cut ranked and reversible...
   The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive."
 - Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching
   and finding nothing proves nothing."
 - Fig 9 :4-5 "Disagreements that do not shrink with effort, where each rule keeps working well on a
   different subset, are not one hard question but several well-formed ones. Split it rather than search."
Derived SHAPE: describe the residual in effect terms (arity, symmetry, scale) *before* the lookup; matching
is a one-pass check, not a search, and any frame picked without a prior description will seem to fit. Four
differing rooms (census-clean) test this:
 - systematic reviews and preregistered search protocols (PICO/protocol before search; reversers post-hoc
   inclusion criteria and a query fitted to found studies);
 - clinical differential diagnosis (describe the effect/syndrome before looking; reversers premature closure,
   availability bias, and a diagnosis fitted to the first test result);
 - database information-need formulation (describe the need in effect terms before querying; reversers a
   query tuned to the answer and selectivity estimated from the result);
 - pattern matching vs search in algorithms (matching is a one-pass check, not a search; reversers a pattern
   authored from the desired answer and conflating match with exhaustive search).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 129 stamped')
