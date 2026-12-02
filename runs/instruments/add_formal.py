p = r'C:\Users\Admin\Desktop\decode\literature_graph.html'
s = open(p, encoding='utf-8').read()
old = 'a single proof system with polynomial-size receipts for all UNSAT (Cook-Reckhow p-boundedness) plus feasible interpolation"]\n  ]));'
new = 'a single proof system with polynomial-size receipts for all UNSAT (Cook-Reckhow p-boundedness) plus feasible interpolation"],\n    ["Formalization libraries (cslib-frontier MCSP/NP, Complexitylib magnification, Mathlib formal-conjectures, Isabelle AFP Cook-Levin, Coq ITP 2021, DeepMind formal-conjectures)","STATEMENTS formalized: P/NP/coNP/BPP, Cook-Levin, MCSP in NP, conditional magnification; none of the four residual premises formalized","statement-level ground receipts only; EF not p-bounded, feasible antichecker, E hard subexp, adaptive ell-gap, half-Levin witness, EF bridge NOT formalized","checker receipt for exact Boolean P vs NP with zero sorries/axioms, plus each of the four premises separately discharged"]\n  ]));'
print('found', old in s)
s = s.replace(old, new, 1)
open(p, 'w', encoding='utf-8', newline='').write(s)
