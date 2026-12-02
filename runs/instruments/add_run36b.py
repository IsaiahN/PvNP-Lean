from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a representation-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a representation-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Functional analysis / operator theory originals (Hahn-Banach extension; spectral theorem von Neumann; Gelfand representation; Gelfand-Naimark C*-embedding; Banach/Hilbert spaces; C*- and von Neumann algebras)\",\"bounded linear functionals on normed spaces, diagonalization/multiplication operators, isometric *-isomorphisms and double-commutant projection theory; the closure contains no Boolean truth-table object, no NP verifier or antichecker; application lists (PDE, QFT, free probability) omit complexity theory\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Tether Fig 6 :23 no frame escapes its own closure\",\"a functional-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + representation/Lie/analysis/number-theory = NO premise discharged; pure-math closures algebraic; no receipt;'
new = 'all closures + rep/Lie/functional-analysis/analysis/number-theory = NO premise discharged; pure-math closures no Boolean object; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 36, part 2: functional analysis / operator theory (2026-11-29)

Opened Hahn-Banach, the spectral theorem (von Neumann), Gelfand representation,
Gelfand-Naimark, Banach/Hilbert spaces and C*- and von Neumann algebras. These are
bounded linear functionals, diagonalization/multiplication operators, isometric
*-isomorphisms and double-commutant projection theory; the closure contains no
Boolean truth-table object, no NP verifier or antichecker set, and no ell-gap;
application lists omit computational complexity. Tether Fig 6 :23: no frame escapes
its own closure. No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a functional-analysis
result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
