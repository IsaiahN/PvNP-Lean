from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a natural logic for PTIME on unordered structures, or a constructive order-independent characterization yielding A"]\n  ]));'
row = 'a natural logic for PTIME on unordered structures, or a constructive order-independent characterization yielding A"],\n' + \
 '    ["Parameterized complexity originals (Downey-Fellows W hierarchy; Downey-Rogan parameterised circuit complexity; k-Clique hypothesis refutation Vassilevska Williams-Zamir 2026; k x k Clique hypothesis; sampling protocol; Ben Daniel relativized SAT exponent)","FPT not equal W[1] is the untouched analogy of P not equal NP; fine-grained k-Clique hypothesis REFUTED (unrefereed preprint), distinct k x k Clique hypothesis STILL STANDS; Gap-MCSP[s,s log n] is exactly ell/polylog ell vs O ell but remains an assumption","no explicit NP-verifiable A; no crossing; antichecker direction is lower bound -> A, not A -> separation; sampling regimes give hierarchy collapses only conditionally","a ground receipt inverting A -> separation, or an unrefereed refutation independently verified"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'optimization/counting/descriptive = no NP-verifiable A;'
if old not in v:
    old = 'optimization/counting = no NP-verifiable A;'
new = 'optimization/counting/descriptive/parameterized = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 8, part 3: parameterized complexity (2026-11-28)

Opened Downey-Fellows W hierarchy, Downey-Rogan parameterized circuit
complexity, Pich-Santhanam, a magnification survey, the 2026 k-Clique
refutation, the distinct k x k Clique hypothesis, a sampling protocol paper,
and a relativized SAT-exponent result. FPT != W[1] remains the untouched
parameterized analogue of P != NP. The fine-grained k-Clique hypothesis was
refuted in an unrefereed November 2026 preprint; the distinct k x k Clique
hypothesis still stands. Gap-MCSP[s, s log n] is exactly the
ell/polylog(ell) vs O(ell) assumption, not a realized gap. Anticheckers run
lower bound -> A; inverting them is conditional and self-defeating under
Pich-Santhanam Proposition 1.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a verified
inversion receipt or independent verification of the refutation. None found.
Circle unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
