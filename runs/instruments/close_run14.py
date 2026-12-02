from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a control/robotics original yielding an explicit NP-verifiable A or receipted Boolean separation"]\n  ]));'
row = 'a control/robotics original yielding an explicit NP-verifiable A or receipted Boolean separation"],\n' + \
 '    ["Analog / continuous computation (Vergis-Steiglitz-Dickinson 1986; BSS machines; GPAC; computable analysis; real RAM; hardness magnification Lemma 27)","IMPORTANT: Lemma 27 of arXiv:1911.08297 constructs an explicit NP-verifiable antichecker set A = {(y_i, f(y_i))} CONDITIONAL on NP subset of NC1; existence is by counting. Vergis-Steiglitz-Dickinson assume P != NP; BSS NP-completeness is an analogue with no transfer theorem","conditional A only; NP subset of NC1 unproved; no crossing to P vs NP; earlier label Vergis-Chen unattested","an unconditional discharge of NP subset of NC1, or an EF-proved set A with the four premises discharged"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed/molecular/neuroscience/robotics) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory/distributed/molecular/neuroscience) = no NP-verifiable A;'
new = 'all imported closures = NO unconditional NP-verifiable A; only conditional A under NP subset of NC1 (Lemma 27); no crossing; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 14, part 4: analog / continuous computation (2026-11-28)

Opened Vergis-Steiglitz-Dickinson 1986 (correcting an earlier "Vergis-Chen"
label), BSS machines, GPAC, computable analysis, real RAM, hardness magnification.
IMPORTANT: Lemma 27 of arXiv:1911.08297 constructs an explicit NP-verifiable
antichecker set A = {(y_i, f(y_i))} CONDITIONAL on NP subset of NC1; existence
is by counting. This is the closest any import has come to constructing A, but
the premise is unproved and the implication does not yield P vs NP. Vergis-
Steiglitz-Dickinson assume P != NP; BSS NP-completeness is an analogue with no
transfer theorem. No unconditional receipt, no crossing.

Reverser: an unconditional discharge of NP subset of NC1, or an EF-proved set A
with the four premises discharged. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
