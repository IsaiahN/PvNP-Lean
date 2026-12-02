from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a causal-inference result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
newrow = '''a causal-inference result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["Library / information science originals (Dewey decimal 1876; Library of Congress classification; MARC metadata ISO 2709; Ranganathan colon classification PMEST; Lotka/Bradford/Zipf bibliometric laws; subject indexing)\",\"hierarchical/enumerative/faceted shelf classification and metadata standards; bibliometric power laws (Y prop X^-k, 1:n:n^2, rank-frequency) are empirical regularities; no SAT truth tables or verifier objects\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; classification notation is not complexity encoding\",\"a library-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + causal-inference (counterfactuals statistical; CNF advice gap encoding-size) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + library-science (descriptive/empirical) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 34, part 4: library / information science (2026-11-29)

Opened Dewey Decimal Classification, Library of Congress Classification, MARC
standards, Ranganathan's colon classification (PMEST), Lotka/Bradford/Zipf
bibliometric laws and subject indexing. These are hierarchical/enumerative/faceted
shelf classification, metadata standards and empirical power laws; no SAT truth
tables or verifier objects. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a library-science
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
