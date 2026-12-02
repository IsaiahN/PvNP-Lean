from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a legal-philosophy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a legal-philosophy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Fluid mechanics / CFD originals (Navier-Stokes equations and smoothness Millennium problem; Reynolds number laminar-turbulent thresholds; Kolmogorov microscales 1941; Prandtl boundary layer 1904; DNS N^3 >= Re^{9/4} cost; LES Smagorinsky; RANS; finite volume method)\",\"continuum PDE mechanics; the only gap-like quantities are physical thresholds (Re < 2300 laminar, > 2900 turbulent) and engineering-cost scalings (DNS ops grow as Re^3), not the ell-advice gap; Navier-Stokes smoothness is a separate open Millennium problem, not P vs NP; 'conservative' means flux balance\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness remarks strictly conditional/physical\",\"a fluid-mechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + optics/legal-philosophy = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + optics/legal-philosophy/fluid-mechanics = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 39, part 2: fluid mechanics / CFD (2026-11-29)

Opened the Navier-Stokes equations and their smoothness Millennium problem,
Reynolds number thresholds, Kolmogorov microscales (1941), Prandtl's boundary layer
(1904), DNS cost scaling, LES (Smagorinsky), RANS and the finite volume method. These
are continuum PDE mechanics; the only gap-like quantities are physical thresholds
(Re laminar/turbulent) and engineering-cost scalings (DNS ops grow as Re^3), not the
ell-advice gap; Navier-Stokes smoothness is a separate open Millennium problem. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a fluid-mechanics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
