from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an algebraic-number-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an algebraic-number-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Ergodic theory originals (Birkhoff pointwise ergodic theorem 1931; von Neumann mean ergodic theorem 1932; Poincare recurrence; strong mixing; Kolmogorov-Sinai metric entropy Sinai 1959; Bernoulli schemes Ornstein isomorphism)\",\"measure-preserving dynamical systems and time/space averages; the only set A is an arbitrary positive-measure measurable set (Poincare/mixing) and entropy is a supremum over finite measurable partitions, not Boolean complexity; 2-vs-3 mixing open as of 2020 is a dynamics question\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; measure-theoretic objects only\",\"an ergodic-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + diff-geometry/algebraic-NT = NO premise discharged; ell-gap Pessiland-scoped revised; no SAT-A; no receipt;'
new = 'all closures + diff-geometry/algebraic-NT/ergodic = NO premise discharged; ell-gap Pessiland-scoped revised; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 38, part 3: ergodic theory (2026-11-29)

Opened Birkhoff's pointwise ergodic theorem (1931), von Neumann's mean ergodic
theorem (1932), Poincare recurrence, strong mixing, Kolmogorov-Sinai metric entropy
(Sinai 1959) and Bernoulli schemes (Ornstein isomorphism). These are measure-
preserving dynamical systems and time/space averages; the only set A is an arbitrary
positive-measure measurable set and entropy is a supremum over finite measurable
partitions, not Boolean complexity; the 2-vs-3 mixing question (open as of 2020) is
a dynamics question. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an ergodic-theory
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
