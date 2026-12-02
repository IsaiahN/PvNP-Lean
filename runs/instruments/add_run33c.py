from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an immunology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an immunology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Ecology / evolutionary biology originals (Darwin natural selection; Wright fitness landscape; MacArthur-Wilson island biogeography; Hutchinson niche hypervolume; Maynard Smith evolutionary game theory ESS; adaptive dynamics; Kaznatcheev 2019 NK-model PLS-completeness)\",\"the only biology-to-complexity bridge runs TCS INTO biology: Weighted 2SAT reduced INTO an NK fitness landscape, yielding PLS-completeness with FP!=PLS left explicitly open; 'fitness/search/landscape/strategy' are domain-internal metaphors or imported GA engineering language\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap (the s-optimality gap is over fitness values); one-way TCS-to-biology; no Boolean crossing\",\"an ecology/evolution result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + philosophy/immunology (search domain-internal) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + philosophy/immunology/ecology (search domain-internal; TCS-to-biology one-way) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 33, part 3: ecology / evolutionary biology (2026-11-29)

Opened Darwin's natural selection, Wright's fitness landscape, MacArthur-Wilson
island biogeography, Hutchinson's niche hypervolume, Maynard Smith's evolutionary
game theory, adaptive dynamics and Kaznatcheev's 2019 NK-model PLS-completeness.
The only biology-to-complexity bridge runs theoretical computer science INTO
biology: Weighted 2SAT is reduced into an NK fitness landscape, yielding PLS-
completeness with the FP!=PLS conjecture explicitly open; "fitness/search/landscape/
strategy" are domain-internal metaphors or imported engineering language. No
explicit NP-verifiable A, no ell-gap (the s-optimality gap is over fitness values),
one-way TCS-to-biology, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an ecology result
yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
