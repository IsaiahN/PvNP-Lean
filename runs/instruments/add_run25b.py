from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a probability/statistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a probability/statistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Numerical analysis / optimization originals (Dantzig simplex Klee-Minty cube; Khachiyan ellipsoid LP in P; Karmarkar interior point; conjugate gradient; Newton/BFGS)\",\"LP in P (ellipsoid/interior point, polynomial in bit length L) is a positive result for a restricted continuous problem and does not put SAT in P; simplex exponential worst case is pivot-rule/family-specific; NP-mighty and PSPACE-hard attach to pivot-rule decisions; CG/Newton/BFGS are convergence/cost results\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Cook-Levin gives only the open SAT-in-P iff P=NP equivalence\",\"an optimization result showing an NP-complete problem in P or yielding an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. probability/statistics) = NO unconditional receipt;'
new = 'all imported closures (incl. probability/optimization) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 25, part 2: numerical analysis / optimization originals (2026-11-29)

Opened Dantzig simplex and the Klee-Minty cube, Khachiyan's ellipsoid method,
Karmarkar's interior-point method, conjugate gradient and Newton/BFGS. LP in P
(ellipsoid/interior point, polynomial in bit length L) is a positive result for a
restricted continuous problem and does not put SAT in P; simplex's exponential
worst case is pivot-rule/family-specific; NP-mighty and PSPACE-hard results
attach to pivot-rule decisions, not LP hardness; CG/Newton/BFGS are convergence
and per-iteration-cost results. The only SAT construction is Cook-Levin's
reduction, yielding the open equivalence SAT in P iff P=NP. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: show an NP-complete
problem in P or construct an explicit NP-verifiable A. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
