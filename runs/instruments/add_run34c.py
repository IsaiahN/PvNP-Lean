from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a scheduling result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a scheduling result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Dynamical systems / catastrophe theory originals (Thom structural stability/catastrophes; Guckenheimer bifurcation; Milnor strange attractor set A; Bogdanov-Takens normal form; Sahai 2020 SAT dynamical system; Moon-Lee-Pauleve trap-space coNP/Pi_2-completeness)\",\"catastrophe/bifurcation/attractor theory is ODE singularity classification; the letter A is a phase-space subset, not an antichecker; Sahai 2020 builds a SAT dynamical system but states P!=NP only as a working assumption ('as long as P!=NP'); trap-space completeness is REPRESENTATION-RELATIVE (SAT is in P under truth-table representation), not a Boolean crossing\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P!=NP appears as premise/conjecture\",\"a dynamical-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + scheduling (hardness conditional) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + dynamical-systems (P!=NP premise; trap-space rep-relative) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 34, part 2: dynamical systems / catastrophe theory (2026-11-29)

Opened Thom's structural stability/catastrophes, Guckenheimer bifurcation, Milnor's
strange attractor, the Bogdanov-Takens normal form, Sahai's 2020 SAT dynamical
system and Moon-Lee-Pauleve's trap-space complexity. Catastrophe/bifurcation/
attractor theory is ODE singularity classification; the letter A is a phase-space
subset. Sahai builds a SAT dynamical system but states P!=NP only as a working
assumption; trap-space completeness is representation-relative (SAT is in P under
truth-table representation), not a Boolean crossing. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a dynamical-systems
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
