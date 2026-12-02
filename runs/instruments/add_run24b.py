from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a number-theory result yielding an explicit NP-verifiable A over SAT or showing an NP-complete problem in P"]\n  ]));'
newrow = '''a number-theory result yielding an explicit NP-verifiable A over SAT or showing an NP-complete problem in P"],
    ["Model theory originals (compactness theorem; Löwenheim-Skolem; quantifier elimination Presburger/RCF; stability theory; o-minimality; model completeness Robinson)\",\"compactness model construction is explicitly non-effective; Lowsenheim-Skolem controls cardinality, not complexity; quantifier elimination gives decidability of tame theories; stability and o-minimality classify infinite structures by type counts and definable-set tameness\",\"complexity here is combinatorial/cardinal, not computational; no explicit NP-verifiable A over SAT; no ell-gap; no Boolean crossing\",\"a model-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. number-theory) = NO unconditional receipt;'
new = 'all imported closures (incl. number-theory/model-theory) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 24, part 2: model theory (2026-11-29)

Opened the compactness theorem, Löwenheim-Skolem, quantifier elimination
(Presburger/RCF), stability theory, o-minimality and model completeness (Robinson).
Compactness model construction is explicitly non-effective; Löwenheim-Skolem
controls cardinality, not complexity; quantifier elimination gives decidability
of tame theories; stability and o-minimality classify infinite structures by type
counts and definable-set tameness. Complexity here is combinatorial/cardinal, not
computational. No explicit NP-verifiable A, no ell-gap, no Boolean crossing;
descriptive-complexity reformulations belong to a separate closure.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a model-theoretic
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
