from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an accounting/auditing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an accounting/auditing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Demography / population dynamics originals (Malthus 1798 population principle and 'checks'; Verhulst logistic equation 1838; Leslie matrix eigenvalue projection; life table survivorship ell_x; Euler-Lotka equation; OPS Lemma 17 conditional antichecker)\",\"exponential/logistic population ODEs and age-structured spectral projection; false friends: Malthus's 'check' is demographic necessity and ell_x in life tables is a survivor headcount, not the ell-advice gap; the only antichecker (OPS Lemma 17) is CONDITIONAL on NP subset P/poly and over arbitrary f truth tables\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; continuous/discrete population mathematics\",\"a demography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + aesthetics/accounting (verification vocabulary domain-internal) = NO premise discharged; quantum-MCSP/withdrawn-P!=NP claims not receipts; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + demography (Malthus check/ell_x false friends) = NO premise discharged; OPS antichecker conditional; withdrawn claims not receipts; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 35, part 3: demography / population dynamics (2026-11-29)

Opened Malthus's 1798 population principle and "checks", Verhulst's logistic
equation, Leslie matrix projection, life-table survivorship, the Euler-Lotka
equation and OPS Lemma 17. These are exponential/logistic ODEs and age-structured
spectral projection; false friends are recorded: Malthus's "check" is demographic
necessity and ell_x in life tables is a survivor headcount, not the ell-advice gap.
The only antichecker (OPS Lemma 17) is conditional on NP subset P/poly over arbitrary
f truth tables. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a demography result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
