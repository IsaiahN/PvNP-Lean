from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a traffic result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
newrow = '''a traffic result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["Social network analysis originals (Granovetter strength of weak ties; Freeman betweenness centrality; McPherson homophily/assortativity; Rogers diffusion of innovations; Burt structural holes)\",\"empirical social-graph constructs over observed people/ties: tie-strength combinations, shortest-path centrality indices, assortativity coefficients, adopter categories, effective-size/constraint measures; Burt's 'gap' is between non-redundant contacts, not an ell-gap; only complexity remark is Shapley-value polynomial-time centrality\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; importing these as complexity receipts is a category error\",\"a social-network result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. astrophysics/traffic, gaps poly-time/ratio not advice-gap) = NO unconditional receipt;'
new = 'all imported closures (incl. astrophysics/traffic/social-networks, gaps poly-time/ratio/structural not advice-gap) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 29, part 4: sociology / social network analysis (2026-11-29)

Opened Granovetter's strength of weak ties, Freeman centrality, homophily
(McPherson-Smith-Lovin-Cook), Rogers' diffusion of innovations and Burt's
structural holes. These are empirical social-graph constructs over observed people
and ties: tie-strength combinations, shortest-path centrality indices,
assortativity coefficients, adopter categories and effective-size/constraint
measures. Burt's 'gap' is between non-redundant contacts, not an ell-gap; the only
complexity remark is Shapley-value polynomial-time centrality. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a social-network
result yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
