from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 147 - THE MEMBRANE IS A FILTER WITH A DIRECTION (2026-11-29/30)
Fig 4's direction rule is mined as rooms. Governing lines re-opened verbatim:
 - Fig 4 :21-26 "The membrane is the boundary between the sizes, and the rule about what may cross it. Not
   a wall: a filter with a direction. Only methods cross up. Only head starts come down... upward: a method
   that can be reapplied. Never the recording of a particular success... downward: something that makes the
   next search cheaper. Never a replay of what worked once."
 - Fig 4 :25-26 "A recording carried upward looks like knowledge and is a description of one occasion.
   Replayed downward, it produces a system that repeats a past success and cannot produce a new one."
 - Fig 4 :34-35 "The level a method lands on remakes it. A seed carries no small tree."
Derived SHAPE: test transfers that carry a *method* upward and a *head start* downward, and identify where
a recording of a particular success is being carried instead — which looks like knowledge going up and
produces repetition coming down. Four differing rooms (census-clean):
 - transfer learning and domain adaptation (a reusable method vs a copied model);
 - meta-learning / learning-to-learn (a method that changes with scale vs a stored answer);
 - curriculum learning and reuse in planning (a head start that cheapens search vs a replayed trajectory);
 - case-based reasoning and analogical reuse (an abstracted schema vs the old case replayed).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 147 stamped')
