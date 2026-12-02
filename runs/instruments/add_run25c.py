from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an optimization result showing an NP-complete problem in P or yielding an explicit NP-verifiable A"]\n  ]));'
newrow = '''an optimization result showing an NP-complete problem in P or yielding an explicit NP-verifiable A"],
    ["Complex systems / network science originals (Watts-Strogatz small-world; May logistic map chaos; Lorenz nonperiodic flow; Bak-Tang-Wiesenfeld self-organized criticality; KAM theorem; Barabasi-Albert scale-free)\",\"topology metrics L(p)/C(p), bifurcation/chaos, sensitive dependence, power laws and quasiperiodic-torus persistence are domain-internal dynamics; SOC page says no general agreement on abstract mechanisms; Cook-Levin gives the ordinary YES-witness verifier, not an antichecker A\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; complexity here is dynamical, not computational\",\"a complex-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. probability/optimization) = NO unconditional receipt;'
new = 'all imported closures (incl. probability/optimization/complex-systems) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 25, part 4: complex systems / network science (2026-11-29)

Opened Watts-Strogatz small-world networks, May's logistic-map chaos, Lorenz
nonperiodic flow, Bak-Tang-Wiesenfeld self-organized criticality, the KAM theorem
and Barabasi-Albert scale-free networks. Topology metrics, bifurcation/chaos,
sensitive dependence, power laws and quasiperiodic-torus persistence are domain-
internal dynamics; the SOC page notes no general agreement on abstract mechanisms.
Cook-Levin supplies the ordinary YES-witness verifier, not an antichecker A. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a complex-systems
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
