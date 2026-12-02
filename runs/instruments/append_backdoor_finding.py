from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## WATSON ADDENDUM 5 - BACKDOORS AS A BOUNDARY CONDITION (2026-11-29)

User correction to the earlier "a later clause may force it back" description: the accurate
model is coupled constraints over shared variables with no intrinsic starting order, so
satisfiability is simultaneously a search problem, an ordering problem and an evaluation
problem. Sources opened and mapped:
 - Variable ordering is a real, studied object: VSIDS (additive bump, multiplicative decay) and
   variants VMTF and ESA; ESA ordering for bounded variable elimination won the Anniversary
   track of SAT Competition 2022 (IJCAI 2023, 5675 benchmark instances).
 - The "needle in the haystack" is the BACKDOOR SET (Williams, Gomes, Selman): variables that,
   once fixed, move the formula into a polynomial-time decidable class. Williams et al. IJCAI
   2003 reports a logistics-planning SAT encoding with a backdoor of 12 variables out of nearly
   7000; for random 3-SAT the backdoor appears to be roughly 30 percent of variables.
 - Backdoor sets are explicitly described as a "clever reasoning shortcut" through the search
   space and as "distance to triviality" relative to an "archipelago of tractability"
   (Gaspers and Szeider, arXiv:1110.6387; Ganian, Ramanujan and Szeider, SAT 2017).
 - CDCL combines conflict analysis into learned clauses, non-chronological backtracking and
   restarts; preprocessing uses bounded variable elimination, whose clause distribution can
   grow clauses exponentially if unbounded.
This is a NEW boundary condition of the same family as the four premises and the CSP
polymorphism: the boundary is the backdoor size k / distance to a tractable class. It is a
PARAMETERIZED, instance-level boundary, not a uniform polynomial algorithm: runtime is
polynomial with exponent depending on k, finding a small backdoor is itself hard in general,
and worst-case instances need not have a small backdoor. It explains empirical success; it
does not discharge a premise. No receipt. No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('addendum appended')
