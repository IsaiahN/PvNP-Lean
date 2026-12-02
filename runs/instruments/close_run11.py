from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground-certified physical argument exporting a Boolean separation or explicit NP-verifiable A"]\n  ]));'
rows = 'a ground-certified physical argument exporting a Boolean separation or explicit NP-verifiable A"],\n' + \
 '    ["Automated reasoning originals (Robinson resolution 1965; SLD/Prolog Kowalski; tableaux; DPLL; SMT/DPLL(T); Cook 1971; magnification OPS/Chen et al; Pich-Santhanam; Atserias STACS 2025)","resolution/tableaux/DPLL are complete refutation procedures with exponential worst case; AH collection is a hypothesis and REFUTED by locality (ITCS 2020 Cor 62); witnessing formulas are conditional; short-proof vs SAT question explicitly open","no explicit NP-verifiable A over SAT truth tables; no realized ell-gap; no crossing; the only ground receipt here is AH = false","a reverse construction from SAT truth tables to an explicit NP-verifiable A with EF-proved transformation, or a verified unconditional lower bound"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 11, part 4: automated reasoning (2026-11-28)

Opened Robinson resolution 1965, SLD/Prolog, tableaux, DPLL, SMT/DPLL(T),
Cook 1971, magnification (OPS, Chen et al), Pich-Santhanam and Atserias STACS
2025. Resolution/tableaux/DPLL are complete refutation procedures with
exponential worst case; the only ground receipt here is that the Anti-Checker
Hypothesis is FALSE (ITCS 2020 Corollary 62, locality barrier). Witnessing
formulas and magnification remain conditional; the short-proof vs SAT question
is explicitly open. No explicit NP-verifiable A, no realized ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a reverse
construction to an explicit NP-verifiable A with EF-proved transformation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
