from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an astrophysics result yielding the residual ell-gap or an explicit NP-verifiable A"]\n  ]));'
newrow = '''an astrophysics result yielding the residual ell-gap or an explicit NP-verifiable A"],
    ["Transport / traffic flow theory originals (Lighthill-Whitham-Richards continuity model; Wardrop user equilibrium/system optimum; car-following models; price of anarchy Braess/Pigou; CNDP and IDE NP-hardness via 3-SAT reduction; integer TAP)\",\"NP-hardness runs ONE WAY (3-SAT reduced INTO traffic/network gadgets), never out of traffic to SAT truth tables; the only gaps are price-of-anarchy ratios (e.g. 4/3) and numerical relative-gap convergence criteria, not the ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness conditional\",\"a traffic result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. astrophysics, Barnes-Hut gap poly-time not advice-gap) = NO unconditional receipt;'
new = 'all imported closures (incl. astrophysics/traffic, gaps poly-time/ratio not advice-gap) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 29, part 2: transportation / traffic flow theory (2026-11-29)

Opened Lighthill-Whitham-Richards continuity model, Wardrop equilibrium, car-
following models, price-of-anarchy examples (Braess/Pigou), CNDP and IDE NP-hardness
(via 3-SAT to network gadgets) and integer traffic assignment. NP-hardness runs one
way: 3-SAT is reduced INTO traffic/network instances, never out of traffic to SAT
truth tables. The only gaps are price-of-anarchy/approximation ratios and numerical
relative-gap convergence criteria, not the ell-gap. All hardness is conditional.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a traffic result
yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
