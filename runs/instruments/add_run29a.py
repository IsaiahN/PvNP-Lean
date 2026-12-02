from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an education result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an education result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computational astrophysics originals (Barnes-Hut octree O(n log n) vs O(n^2); N-body tree/particle-mesh; SPH Gingold-Monaghan-Lucy 1977; radiative transfer; Reif-Tate n-body reachability PSPACE; Millennium Run)\",\"SHAPE CHECK: Barnes-Hut O(n log n) vs O(n^2) is a SAME-TASK poly-time algorithmic speedup bought by octree/multipole approximation with accuracy loss (theta parameter), NOT the residual ell^{1-o(1)}-vs-O(ell) advice gap; Reif-Tate gives PSPACE reachability, not Boolean P vs NP\",\"no explicit NP-verifiable A over SAT truth tables; algorithmic gap is a DIFFERENT shape; no Boolean crossing\",\"an astrophysics result yielding the residual ell-gap or an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. GIS/finance/linguistics/education, named reversals pedagogical not complexity) = NO unconditional receipt;'
new = 'all imported closures (incl. astrophysics, Barnes-Hut gap poly-time not advice-gap) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 29, part 3: computational astrophysics (2026-11-29)

Opened Barnes-Hut simulation (O(n log n) vs direct-sum O(n^2)), N-body methods,
SPH (Gingold-Monaghan-Lucy 1977), radiative transfer, Reif-Tate n-body reachability
(PSPACE) and the Millennium Run. SHAPE CHECK: the Barnes-Hut gap is a same-task
polynomial-time algorithmic speedup bought by octree/multipole approximation with
accuracy loss (theta parameter), NOT the residual ell^{1-o(1)} vs O(ell) advice gap;
Reif-Tate gives PSPACE reachability, not Boolean P vs NP. No explicit NP-verifiable
A, no residual ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an astrophysics
result yielding the residual ell-gap or an explicit NP-verifiable A. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
