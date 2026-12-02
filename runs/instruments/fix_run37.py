from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a numerical-linear-algebra result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a numerical-linear-algebra result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Differential / Riemannian geometry originals (Gauss Theorema Egregium 1827; Riemann curvature tensor; Levi-Civita connection 1917; Ricci flow Hamilton-Perelman; geodesics; Riemann 1854 lecture; P vs NP status receipt)\",\"Gaussian curvature, curvature tensor, metric-compatible torsion-free connection and Ricci-flow PDE are differential-geometric; geodesic solvers (MMP O(n^2 log n), fast marching) are geometry algorithms; Riemann's 1854 lecture stops at physics; the P-vs-NP source only labels the question unsolved\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no finite Boolean truth-table model\",\"a differential-geometry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Algebraic number theory / class field theory originals (Dedekind ideals 1871; Dirichlet unit theorem 1846; class number formula; Artin reciprocity 1924-30; Hilbert 9th/12th problems; ECCC TR26-052 ell-gap; TR23-199 anticheckers)\",\"ideals, unit groups, class-number special values and ray-class/Galois isomorphisms are algebraic/analytic invariants; Hilbert 12th is an explicitness gap, not the complexity sampling gap; the ell-gap (TR26-052) is Pessiland-scoped and revised after a Lemma 5.10 flaw (downgraded to large constant ell); SAT anticheckers remain open/conditional (TR23-199)\",\"no explicit NP-verifiable A over SAT truth tables; ell-gap Pessiland-scoped, not Boolean; no Boolean crossing\",\"an algebraic-number-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
i = v.find('IMPORTS:')
print('svg current:', v[i:i+500])
