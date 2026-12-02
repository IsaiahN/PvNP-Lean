from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a food-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a food-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Geology / seismology originals (Gutenberg-Richter frequency-magnitude law 1944; Richter scale 1935; moment magnitude Hanks-Kanamori 1979; seismic tomography inverse problems; Wegener continental drift 1912/1915; geodynamics numerical mantle convection)\",\"empirical magnitude laws and physical inverse problems; seismic tomography's 'verification' is model fit to data, not NP verification over SAT assignments; geodynamics 'computational' means physics-parameter simulation; no ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; empirical/inverse-problem methods\",\"a geology/seismology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + optics/legal-philosophy/fluid-mechanics/food-science = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + geology/seismology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 40, part 1: geology / seismology (2026-11-29)

Opened the Gutenberg-Richter frequency-magnitude law (1944), Richter scale (1935),
moment magnitude (Hanks-Kanamori 1979), seismic tomography, Wegener's continental
drift (1912/1915) and geodynamics numerical modeling. These are empirical magnitude
laws and physical inverse problems; seismic tomography's "verification" is model fit
to data, not NP verification over SAT assignments; geodynamics "computational" means
physics-parameter simulation. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a geology/seismology
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
