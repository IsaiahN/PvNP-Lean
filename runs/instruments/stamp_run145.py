from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 145 - SPLIT IT RATHER THAN SEARCH (2026-11-29)
Fig 9's opening line is mined as rooms. Governing lines re-opened verbatim:
 - Fig 9 :3-5 "How you know to leave, where to go, and what it costs to arrive. First: is there a fact here?
   Disagreements that do not shrink with effort, where each rule keeps working well on a different subset,
   are not one hard question but several well-formed ones. Split it rather than search."
 - Fig 9 :40-44 "a wrong cut removes the answer and speeds up, so keep every cut ranked and reversible...
   narrowing gets you close, the ground decides... Only a sealed room can be searched to the end."
Derived SHAPE: a persistent disagreement is a partition signal, not a search deficit. Test where a field
splits a non-shrinking problem into well-formed subquestions, and where it keeps searching one room because
the measurements already exist there. Four differing rooms (census-clean):
 - wicked problems and problem structuring methods (a problem that cannot be stated without solving it);
 - factorial experimental design and interaction effects (a main effect that will not stabilize across subsets);
 - multi-task learning and negative transfer (one objective that cannot serve several tasks);
 - competing engineering constraints and requirement conflicts (fast, cheap, accurate — split rather than optimize).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 145 stamped')
