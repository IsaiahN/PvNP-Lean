from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an unconditional discharged bridge, or an explicit NP-verifiable A with EF lower bound"]\n  ]));'
newrow = '''an unconditional discharged bridge, or an explicit NP-verifiable A with EF lower bound"],
    ["Probability theory / statistics originals (Kolmogorov axioms 1933 Zenodo; law of large numbers; CLT De Moivre to modern; Doob martingale; Fisher maximum likelihood 1922; Neyman-Pearson lemma; Bayes theorem)\",\"measure-theoretic limit theorems and estimation foundations; the only set A is Neyman-Pearson's measure-zero ignorable set in a likelihood-ratio test, not an NP-verifiable antichecker; a teaching note measures a 2^n truth table without complexity content\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; A token is measure-zero exception\",\"a probability/statistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. TDA unvetted claims) = NO unconditional receipt;'
new = 'all imported closures (incl. probability/statistics) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 25, part 3: probability theory / statistics (2026-11-29)

Opened Kolmogorov axioms (1933), law of large numbers, central limit theorems,
Doob martingale, Fisher maximum likelihood (1922), Neyman-Pearson lemma and
Bayes' theorem. These are measure-theoretic limit theorems and estimation
foundations; the only set A is Neyman-Pearson's measure-zero ignorable set in a
likelihood-ratio test, not an NP-verifiable antichecker. No explicit NP-verifiable
A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a probability/
statistics result yielding an explicit NP-verifiable A over SAT or a receipted
separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
