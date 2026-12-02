from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a molecular construction yielding an explicit NP-verifiable A or realized sampling gap"]\n  ]));'
rows = 'a molecular construction yielding an explicit NP-verifiable A or realized sampling gap"],\n' + \
 '    ["Neuroscience / cognitive architectures (Franco et al neural complexity; Aimone-Parekh; Kwisthout-van Rooij Bayesian brain; Cogitate adversarial collaboration; Wendin biological quantum; Assembly Calculus; tractable cognition; Bruck-Goodman)","P vs NP enters as conjecture, working assumption, or conditional implication; NP-hardness with FPT escapes; adversarial collaboration is a METHOD analogy; no verifier set","no explicit NP-verifiable A; no crossing; complexity vocabulary licenses analogy/mechanism only","a neural architecture constructing an NP-verifiable A with EF bridge or a receipted Boolean separation"],\n' + \
 '    ["Robotics / control originals (Wiener cybernetics; Wiener filter; Kalman-Bucy; LQG separation; Pontryagin; H-infinity; motion planning)","feedback/estimation/optimization in continuous spaces; separation principle is structural, not half-Levin; motion-planning hardness is imported INTO configuration spaces, never inverted to SAT","no explicit NP-verifiable A; no ell-gap; no crossing; gap metric here is plant distance, not sampling advice","a control/robotics original yielding an explicit NP-verifiable A or receipted Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed/molecular) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed/molecular/neuroscience/robotics) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 14: molecular, neuroscience, robotics (2026-11-28)

Molecular/DNA: Adleman 1994 needs exponential molecules and was abandoned for
scaling; P systems, CRN and self-assembly give conditional frontiers and OPEN
gaps; no NP-verifiable A, no crossing.

Neuroscience: P vs NP appears as conjecture, working assumption or conditional
implication; NP-hardness with FPT escapes; adversarial collaboration is a method
analogy. Complexity vocabulary licenses analogy/mechanism only; no A, no crossing.

Robotics/control: feedback, estimation and continuous optimization; separation
principle is structural, not half-Levin; motion-planning hardness is imported
INTO configuration spaces, never inverted to SAT. No A, no ell-gap, no crossing.

All three: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
