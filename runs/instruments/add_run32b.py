from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an experimental-math result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
newrow = '''an experimental-math result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["Verified numerics / interval arithmetic originals (Moore interval analysis; interval Newton/Krawczyk; certified Grothendieck constant Fourier rounding; Smale-style limits on spectral types; arXiv 2511.14665 Solver's Paradox RETRACTED in v2; Pich-Santhanam; communication-complexity NP-hardness)\",\"interval certificates are rigorous enclosures over real matrices/ODE solutions, not SAT truth-table anticheckers; IMPORTANT: arXiv 2511.14665v2 (23 Nov 2026) WITHDRAWS v1's claimed P vs NP structural obstruction, construction RELATIVIZES, separates evaluation from its own expressions; feasible anticheckers remain conditional\",\"no explicit NP-verifiable A; no ell-gap; no Boolean crossing; a claimed Boolean obstruction was retracted\",\"a verified-numerics result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean receipt\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + experimental-math (A=PSLQ vector) = NO premise discharged; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
new = 'all closures + verified-numerics = NO premise discharged; Solver-Paradox v1 P-vs-NP claim RETRACTED in v2 (relativizes); Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 32, part 2: verified numerics / interval arithmetic (2026-11-29)

Opened Moore interval analysis, interval Newton/Krawczyk, certified Grothendieck
constant Fourier rounding, Smale-style limits on spectral types, arXiv 2511.14665
(Solver's Paradox), Pich-Santhanam and communication-complexity NP-hardness.
Interval certificates are rigorous enclosures over real matrices and ODE solutions,
not SAT truth-table anticheckers. IMPORTANT: arXiv:2511.14665v2 (23 Nov 2026)
WITHDRAWS v1's claimed P vs NP structural obstruction; the construction relativizes
and separates evaluation of a language from its own expressions, not SAT from a
resource-bounded class. Feasible anticheckers remain conditional. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A or an unrelativized Boolean receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
