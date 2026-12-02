from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a public-choice result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a public-choice result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Representation theory / Lie theory originals (Maschke complete reducibility; Schur lemma; Weyl character formula; Lie algebra bracket/Jacobi; finite-group representations; Cartan-Killing-Weyl classification and Dynkin diagrams; character theory)\",\"semisimplicity of finite-group representations, intertwiners between irreducibles, closed alternating-sum character formulas and root-system classification are purely algebraic; no Boolean SAT or complexity content\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; algebraic/geometric structure only\",\"a representation-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + public-choice/aesthetics/accounting/demography = NO premise discharged; all verification/check language domain-internal; OPS quantum anticheckers conditional; no receipt;'
new = 'all closures + representation/Lie/analysis/number-theory = NO premise discharged; pure-math closures algebraic; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 36, part 3: representation theory / Lie theory (2026-11-29)

Opened Maschke's theorem (complete reducibility), Schur's lemma, the Weyl character
formula, Lie algebra foundations, finite-group representation theory, Cartan-Killing-
Weyl classification via Dynkin diagrams and character theory. Semisimplicity,
intertwiners between irreducibles, closed character formulas and root-system
classification are purely algebraic; no Boolean SAT or complexity content. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a representation-theory
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
