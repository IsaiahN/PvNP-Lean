from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a legal-informatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a legal-informatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Decision theory / behavioral economics originals (von Neumann-Morgenstern expected utility; Savage SEU; Allais paradox; Ellsberg ambiguity; Kahneman-Tversky prospect theory; Ham Boolean-CSP gap; Pich-Santhanam)\",\"representation theorems over lotteries/acts; paradoxes are empirical/axiomatic preference inconsistencies or dominance cycles, not verifiers; Ellsberg's info-gap is a robustness model, not the ell-gap; the only SAT antichecker source (Pich-Santhanam) leaves feasible anticheckers open\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; attempts to read paradoxes as verifiers are a category error\",\"a decision-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. belief-revision/computational-law, PH-level and oracle-relative only) = NO unconditional receipt;'
new = 'all imported closures (incl. belief-revision/computational-law/decision-theory, PH-level and oracle-relative only) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 26, part 2: decision theory / behavioral economics (2026-11-29)

Opened von Neumann-Morgenstern expected utility, Savage SEU, Allais and Ellsberg
paradoxes, Kahneman-Tversky prospect theory, Ham's Boolean-CSP gap trichotomy and
Pich-Santhanam. Representation theorems and paradoxes are empirical/axiomatic
inconsistencies or preference intransitivities, not verifiers; Ellsberg's info-gap
is a robustness model, not the ell-advice gap; the only SAT antichecker source
(Pich-Santhanam) leaves feasible anticheckers open and is conditional. No explicit
NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
