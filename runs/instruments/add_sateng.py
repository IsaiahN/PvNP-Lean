from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a non-naturalizing explicit SAT-specific truth-table property with NP verifier useful against P/poly, or an explicit SAT algorithm"]\n  ]));'
row = 'a non-naturalizing explicit SAT-specific truth-table property with NP verifier useful against P/poly, or an explicit SAT algorithm"],\n' + \
 '    ["SAT solver engineering (DPLL; CDCL; VSIDS; restarts; inprocessing; HordeSat parallel portfolios; SAT Competition 2026; proof-complexity link)","empirical scalability on benchmarks is explicitly distinct from unchanged exponential worst case; tree-like Resolution / Resolution lower bounds rule out efficient DPLL/CDCL families, not SAT in P","no explicit NP-verifiable A; no ell-gap; no crossing; p-boundedness would give NP=coNP and remains open","a worst-case polynomial SAT algorithm, or an explicit NP-verifiable NO-instance set A"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB originals) = no NP-verifiable A;'
if old not in v:
    old = 'optimization/counting/descriptive/parameterized = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 10, part 1: SAT solver engineering (2026-11-28)

Opened SAT problem, SAT solver, DPLL, CDCL, proof-complexity link, SAT
Competition 2026, HordeSat. Empirical scalability is explicitly distinct from
unchanged exponential worst case. Tree-like Resolution and Resolution lower
bounds rule out efficient DPLL/CDCL algorithm families, not SAT in P. No explicit
NP-verifiable NO-instance set A, no ell/polylog(ell) vs O(ell) sampling gap,
no crossing; p-boundedness would give NP=coNP and remains open.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a worst-case
polynomial SAT algorithm or an explicit NP-verifiable A. None found. Circle
unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
