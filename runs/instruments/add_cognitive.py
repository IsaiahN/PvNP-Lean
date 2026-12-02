from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground-certified bridge from a topological invariant to Boolean certificate complexity"]\n  ]));'
# this anchor was already replaced by later rows; find the last import row instead
last = 'a reverse construction from SAT truth tables to an explicit NP-verifiable A with EF-proved transformation, or a verified unconditional lower bound"]\n  ]));'
row = 'a reverse construction from SAT truth tables to an explicit NP-verifiable A with EF-proved transformation, or a verified unconditional lower bound"],\n' + \
 '    ["Cognitive science / analogy (METHOD/07; Gentner 1983 structure-mapping; Hofstadter 2001; WATSON GPT charter; Wikipedia analogy)","analogy transfers RELATIONS, form, method and research programs as named reversible hypotheses; it never transfers truth, identity or ground; a gate/criterion/barrier is not the ground","no crossing; no explicit NP-verifiable A; analogy licenses the residual SHAPE and import choice, not the answer","an exact checked Boolean receipt, or construction of the input-dependent NP-verifiable A with EF bridge"]\n  ]));'
print('html', last in s)
s = s.replace(last, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 12, part 1: cognitive science / analogy (2026-11-28)

Opened METHOD/07-WATSON_ANALOGUES.md, ANALOGUE_TRAVERSE_RECORD.md, the local
transfer record, METHOD/03, Gentner 1983 structure-mapping, Hofstadter 2001,
the WATSON GPT charter and Wikipedia on analogy. Analogy transfers relations,
form, method and research programs as named reversible hypotheses; it does not
transfer truth, identity or ground. A gate, criterion or barrier is not the
ground. No crossing, no explicit NP-verifiable A; analogy licenses the residual
shape and the choice of import, not the answer.

Reverser: an exact checked Boolean receipt or construction of the input-dependent
NP-verifiable A with EF bridge. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
