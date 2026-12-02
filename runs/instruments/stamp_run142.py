from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 142 - DECIDABILITY BEFORE SEARCH (2026-11-29)
Fig 6's provenance-vs-decidability lines are mined as rooms. Governing lines re-opened verbatim:
 - Fig 6 :130-133 "A term carries the atoms it was built from and the bonds that joined them. That record is
   not documentation of the term. It is the term... The first is provenance: how did this come to be, and from
   what. The second is decidability: given the library as it stands, could this have been reached at all. A system
   with a closure can answer that before it searches, and what it returns is a shape rather than a name."
 - Fig 6 :134-139 "Unreachable is a verdict here, not a silence. It cannot say which primitive is missing, because
   naming it would mean already holding it. What it can do is narrow... characterise what is missing in effect
   terms... say the answer is out of reach with the library as it stands... you get a kind of thing, never the
   answer itself, and narrowing gets you close while the ground decides."
 - Fig 6 :140-141 "what could have been concluded, and what would have had to be true for the answer to differ."
Derived SHAPE: test instruments that answer "could this have been reached at all?" before searching — returning
a shape, narrowing the question, and naming what would have had to be true for the answer to differ. Four
differing rooms (census-clean):
 - static analysis and reachability in programs (dead code, unreachable states, decidability before execution);
 - counterfactual and contrastive explanation (but-for and necessary-condition accounts of what would differ);
 - retrosynthesis and synthetic accessibility (can a target molecule be reached from available building blocks?);
 - discoverability and hindsight in law and review (could this have been known then, with the library as it stood?).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 142 stamped')
