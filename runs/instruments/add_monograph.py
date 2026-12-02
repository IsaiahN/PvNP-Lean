p = r'C:\Users\Admin\Desktop\decode\literature_graph.html'
s = open(p, encoding='utf-8').read()
old = 'checker receipt for exact Boolean P vs NP with zero sorries/axioms, plus each of the four premises separately discharged"]\n  ]));'
new = 'checker receipt for exact Boolean P vs NP with zero sorries/axioms, plus each of the four premises separately discharged"],\n    ["Proof-complexity monographs (Cook-Nguyen; Arora-Barak; Krajicek feasible interpolation and tau-formulas; Grochow-Pitassi IPS; Pich-Santhanam Prop 1; iEF; quantified C-Frege)","no unconditional proof-to-unrestricted-Boolean-circuit implication; bridges point circuit-to-proof, land at algebraic circuits, or are conditional","ruled for the asked direction","a concrete Cook-Reckhow system S with a proved unconditional S not p-bounded implies Boolean circuit lower bound, which by Pich-Santhanam also requires NEXP not in P/poly"]\n  ]));'
print('found', old in s)
s = s.replace(old, new, 1)
open(p, 'w', encoding='utf-8', newline='').write(s)
