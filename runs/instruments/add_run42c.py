from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a refrigeration/HVAC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a refrigeration/HVAC result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Power systems / electrical engineering originals (Kirchhoff power flow; AC/DC load-flow Newton-Raphson/holomorphic embedding; smart grid state estimation; power electronics PWM/SHE; phasor Steinmetz; electric machines; unit commitment nonconvexity; arXiv 2510.15753 AC-OPF NP-hard)\",\"AC-OPF has a clean NP-hardness receipt (arXiv 2510.15753) but it is a reduction-level classification of an optimization task, NOT an antichecker construction; AC model nonconvexity is problem-structural; phasor/DC conversion/machines are domain-internal representations; smart-grid verification means state estimation/fault detection\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP-hardness conditional on P not equal NP\",\"a power-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + aerospace/HVAC = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + aerospace/HVAC/power-systems = NO premise discharged; AC-OPF NP-hard problem-level; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 42, part 1: power systems / electrical engineering (2026-11-29)

Opened Kirchhoff power flow, AC/DC load flow (Newton-Raphson, holomorphic embedding),
smart grid state estimation, power electronics (PWM/SHE), phasors (Steinmetz), electric
machines, unit-commitment nonconvexity and arXiv 2510.15753 (AC-OPF NP-hard). AC-OPF
has a clean NP-hardness receipt, but it is a reduction-level classification of an
optimization task, not an antichecker construction; AC model nonconvexity is problem-
structural; phasor/DC conversion and machines are domain-internal representations;
smart-grid verification means state estimation/fault detection. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a power-systems result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
