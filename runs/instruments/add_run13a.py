from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a verifier/checker receipt against an independently fixed relation, or a Lakatosian counterexample"]\n  ]));'
row = 'a verifier/checker receipt against an independently fixed relation, or a Lakatosian counterexample"],\n' + \
 '    ["Automata / formal languages originals (Kleene regex; Chomsky hierarchy; Myhill-Nerode; pumping lemma; finite automata; Turing 1936; Cook-Levin)","regular-language characterizations and grammar hierarchies; regex-to-DFA exponential blowup is representational, not the ell-gap; Cook-Levin gives the ordinary SAT verifier and explicitly says P vs NP is unsolved","no explicit NP-verifiable antichecker set A over SAT truth tables; no sampling gap; no crossing","an automata original constructing an input-dependent NP-verifiable A or a Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 13, part 1: automata / formal languages (2026-11-28)

Opened Kleene regex, Chomsky hierarchy, Myhill-Nerode, pumping lemma, finite
automata, Turing 1936 and Cook-Levin. Regular-language characterizations and
grammar hierarchies; regex-to-DFA exponential blowup is representational, not
the ell-gap. Cook-Levin gives the ordinary polynomial-time SAT verifier and
explicitly says P vs NP is unsolved. No explicit NP-verifiable antichecker set
A over SAT truth tables, no sampling gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an automata
original constructing an input-dependent NP-verifiable A. None found. Circle
unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
