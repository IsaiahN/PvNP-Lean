from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a metaphysics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a metaphysics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Aerospace / orbital mechanics originals (Tsiolkovsky rocket equation 1903; Hohmann transfer 1925; Kepler laws 1609-21; trajectory optimization NLP/MILP; arXiv 2506.22797 MINLP NP-hard thruster scheduling; spacecraft attitude control Wahba/Kalman; Newtonian astrodynamics)\",\"ideal rocket equation and conic transfers are deterministic continuum mechanics; the only complexity statement is CONDITIONAL domain-internal MINLP NP-hardness from binary thruster discretization (arXiv 2506.22797), importing MINLP hardness, not Boolean SAT; orbital time-symmetry is physical, not a complexity reverser\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness conditional/imported\",\"an aerospace result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + theology/metaphysics/architecture/performance = NO premise discharged; modal worlds != complexity worlds; no SAT-A; no receipt;'
new = 'all closures + aerospace = NO premise discharged; MINLP hardness domain-internal; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 42, part 2: aerospace / orbital mechanics (2026-11-29)

Opened the Tsiolkovsky rocket equation (1903), Hohmann transfer (1925), Kepler's
laws, trajectory optimization, a 2025 MINLP space-object tracking paper, spacecraft
attitude control and Newtonian astrodynamics. The rocket equation and conic transfers
are deterministic continuum mechanics; the only complexity statement is conditional
domain-internal MINLP NP-hardness from binary thruster discretization, importing MINLP
hardness, not Boolean SAT; orbital time-symmetry is physical, not a complexity
reverser. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an aerospace result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
