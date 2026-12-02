from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a GIS/cartography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a GIS/cartography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Mathematical finance / actuarial originals (Black-Scholes 1973 no-arbitrage; Markowitz mean-variance 1952; Merton rational option pricing; Harrison-Kreps fundamental theorem; Cramer-Lundberg ruin theory; Gerber-Shiu)\",\"derives valuation formulas and mean-variance/ruin probabilities from no-arbitrage and compound-Poisson risk; finite-state probability geometry only; the only ell-gap source (Hirahara-Nanashima TR26-052) is OUTSIDE the closure and conditional on NP not subset coAM\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap within closure; no Boolean crossing; P vs NP open\",\"a finance/actuarial result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. GIS/cartography, TSP note a boundary marker) = NO unconditional receipt;'
new = 'all imported closures (incl. GIS/finance) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 28, part 1: mathematical finance / actuarial science (2026-11-29)

Opened Black-Scholes (1973) no-arbitrage option pricing, Markowitz mean-variance
portfolio theory (1952), Merton rational option pricing, Harrison-Kreps fundamental
theorem of asset pricing and Cramer-Lundberg ruin theory. These derive valuation
formulas and risk probabilities from no-arbitrage and compound-Poisson processes;
finite-state probability geometry only. The only ell-gap source (Hirahara-
Nanashima TR26-052) is outside the closure and conditional (unless NP subset
coAM). No explicit NP-verifiable A, no ell-gap within closure, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a finance/actuarial
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
