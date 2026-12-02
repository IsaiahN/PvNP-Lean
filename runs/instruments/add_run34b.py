from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a library-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a library-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Scheduling theory / operations research originals (Graham list scheduling 2-1/m bound; alpha|beta|gamma notation; Johnson rule two-stage; flowshop/jobshop NP-completeness Garey 1976; unrelated-machines 2-approx and 3/2 inapproximability; job-shop branch-and-bound)\",\"worst-case performance ratios and NP-completeness classifications; inapproximability explicitly conditional ('no polynomial algorithm ratio less than 3/2 unless P = NP'); hardness used to justify approximation/enumeration, not to resolve Boolean P vs NP\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all hardness conditional\",\"a scheduling result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + library-science (descriptive/empirical) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + scheduling (hardness conditional) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 34, part 3: scheduling theory / operations research (2026-11-29)

Opened Graham's list-scheduling bound (2-1/m) and the alpha|beta|gamma notation,
Johnson's two-stage rule, flowshop/jobshop NP-completeness (Garey 1976), unrelated-
machines approximation (2-approx, PTAS for fixed m, 3/2 inapproximability unless
P=NP) and job-shop branch-and-bound. Hardness is conditional and used to justify
approximation or enumeration; inapproximability is explicitly 'unless P=NP'. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a scheduling result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
