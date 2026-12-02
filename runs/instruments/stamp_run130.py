from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 130 - ELIMINATION AFTER ARRIVAL: RANKED AND REVERSIBLE CUTS (2026-11-29)
Residual after run 129: the description precedes the lookup. Fig 9's third question (elimination) has not
been mined. Governing lines re-opened verbatim:
 - Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the
   narrowing: which one is it?"
 - Fig 9 :38-42 "elimination compounds here, and only here / cheap because the new atom shrank the
   space / a wrong cut removes the answer and speeds up / so keep every cut ranked and reversible /
   → narrowing gets you close, the ground decides"
 - Fig 9 :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you
   do after you arrive."
 - Fig 9 :45 "Describing the residual is the expensive part. Leaving, looking up and recognising are one
   step each, and cheap only in that order."
 - Fig 8 :40-43 "a search that finds nothing is never a proof of absence... underivable-in-principle and
   unreachable-at-this-budget are different facts, and they issue different instructions."
Derived SHAPE: after arrival, elimination is the only place work compounds — the new atom shrank the space,
so cuts are cheap; but a wrong cut removes the answer *and* speeds up, so every cut must be ranked and
reversible, with the ground deciding. Four differing rooms (census-clean) test this:
 - model selection and information criteria (eliminating candidate models; reversers a criterion that
   removes the true model, overfitting, an irreversible choice);
 - branch-and-bound and alpha-beta pruning (eliminating branches; reversers an unsound bound that removes
   the solution, order dependence making the cut non-reproducible);
 - feature selection and ablation/knockout (eliminating variables; reversers correlated features masking
   a cause, redundancy, and a knockdown that destroys the mechanism it meant to test);
 - delta debugging and program slicing (eliminating parts of a failing input; reversers non-monotonic
   failures where the cut hides the bug).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 130 stamped')
