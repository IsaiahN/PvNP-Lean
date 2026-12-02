from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 122 - CHECKING THE DIRECTION OF THE QUESTION (2026-11-29)
Residual after run 121: barring one shape (ACH) refuted, the four premises survive as ordinary terms;
Fig 5 :67 says the mechanism cannot see the DIRECTION of the question and that this is a LIMIT, not a
step. Governing lines re-opened verbatim:
 - Fig 5 :61-64 "BUT THE TERM MOST WORTH REFUSING MAY NOT BE IN THE LIBRARY AT ALL. A frame searching
   for an answer of a particular shape holds that shape as a PREFERENCE rather than as a term. It is
   not bound, it predicts nothing, and it accrues no residual, so nothing here can see it. Every check
   above runs on the MECHANISM and none runs on the DIRECTION OF THE QUESTION — so a frame can refuse
   the right kind of thing and still aim the refusal at the outcome it did not want rather than at the
   belief it holds."
 - Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY
   TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything
   else."
 - Fig 5 :67-68 "The direction claim is a LIMIT rather than a step: a frame cannot certify its own
   completeness, so what is mechanisable is narrower than the question — enumerate the bound terms,
   rank by persistent-and-flat residual, and check the direction of the question separately, because
   this figure cannot see it."
 - Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Derived SHAPE: a frame cannot certify its own orientation; the sought-for answer-shape is invisible
until written down as a refusable term, and the direction must be checked by something outside the
mechanism. Four differing rooms (census-clean) test that shape:
 - framing effects and survey question wording (how formulation steers the answer; pre-registration
   of the research question as the precommitment remedy);
 - specification gaming, reward hacking and Goodhart's law (the optimizer hits the stated objective,
   not the intended one; the direction is invisible inside the reward signal);
 - research programmes, paradigms and axiom selection (how a field chooses which question to pursue;
   direction as preference rather than term);
 - red-teaming and adversarial question formulation (an outside checker exposing the direction; who
   checks the checker of the question).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogies are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 122 stamped')
