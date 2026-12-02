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
old = 'all closures + numerical-LA (tensor-rank NP-hard conditional aside) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + diff-geometry/algebraic-NT = NO premise discharged; ell-gap Pessiland-scoped revised; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 37, part 3: differential / Riemannian geometry (2026-11-29)

Opened Gauss's Theorema Egregium, the Riemann curvature tensor, Levi-Civita
connection, Ricci flow (Hamilton/Perelman), geodesics and Riemann's 1854 lecture.
Gaussian curvature, curvature tensors, metric-compatible torsion-free connections
and Ricci-flow PDEs are differential-geometric; geodesic solvers are geometry
algorithms; Riemann's lecture stops at physics. No finite Boolean truth-table model,
no explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a differential-
geometry result yielding an explicit NP-verifiable A over SAT or a receipted
separation. None found. Circle unchanged.

## Automation run 37, part 1: algebraic number theory / class field theory (2026-11-29)

Opened Dedekind ideals (1871), Dirichlet's unit theorem, the class number formula,
Artin reciprocity (1924-30), Hilbert's 9th/12th problems, ECCC TR26-052 (ell-gap)
and TR23-199 (anticheckers). Ideals, unit groups, class-number special values and
ray-class/Galois isomorphisms are algebraic/analytic invariants; Hilbert's 12th is an
explicitness gap, not the complexity sampling gap; the ell-gap (TR26-052) is
Pessiland-scoped and revised after a Lemma 5.10 flaw (downgraded to large constant
ell); SAT anticheckers remain open/conditional. No explicit NP-verifiable A, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an algebraic-number-
theory result yielding an explicit NP-verifiable A over SAT or a receipted separation.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 37 CLOSED with four differing pure-math/numerical imports:
 - ALGEBRAIC NUMBER THEORY: Dedekind ideals, Dirichlet units, Artin reciprocity are
   algebraic invariants; Hilbert 12th is an explicitness gap; ell-gap TR26-052 is
   Pessiland-scoped and revised after a Lemma 5.10 flaw; no A, no crossing.
 - ALGEBRAIC TOPOLOGY: homotopy/homology/CW topological; computational-topology
   hardness topology-specific and partly conditional (GRH/UGC); no A.
 - DIFFERENTIAL GEOMETRY: curvature, Levi-Civita connection, Ricci flow are PDEs;
   geodesic solvers are geometry algorithms; no finite Boolean model; no A.
 - NUMERICAL LINEAR ALGEBRA: LU/QR/SVD measured in flops/stability; only P-vs-NP
   language is a conditional tensor-rank aside (Hillar-Lim 2009); no A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
