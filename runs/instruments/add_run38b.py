from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an ergodic-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an ergodic-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Graph theory originals (Ramsey theorem lower-bound gap; Robertson-Seymour graph minors obstruction sets non-constructive; four color Coq verification; Turan theorem; Erdos-Renyi typical vs worst case; Hamiltonian path NP-complete; Euler bridges; Cook-Levin)\",\"Ramsey exponential lower bounds explicitly non-constructive (SAT+CAS verifications of small R values are certificate proofs for specific numbers); Robertson-Seymour obstruction sets asserted but not provided; NP-completeness of 3-coloring/Hamiltonian/max-clique conditional; Cook-Levin gives only the conditional SAT-in-P iff P=NP equivalence\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional hardness only\",\"a graph-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + diff-geometry/algebraic-NT/ergodic = NO premise discharged; ell-gap Pessiland-scoped revised; no SAT-A; no receipt;'
new = 'all closures + graph-theory (Ramsey/minors non-constructive) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 38, part 2: graph theory originals (2026-11-29)

Opened Ramsey's theorem, Robertson-Seymour graph minors, the four color theorem,
Turan's theorem, the Erdos-Renyi model, Hamiltonian path, Euler's bridges and Cook-
Levin. Ramsey exponential lower bounds are explicitly non-constructive (SAT+CAS
verifications of small Ramsey numbers are certificate proofs for specific values);
Robertson-Seymour obstruction sets are asserted but not provided; NP-completeness of
3-coloring, Hamiltonian path and max clique is conditional; Cook-Levin gives only the
conditional SAT-in-P iff P=NP equivalence. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a graph-theory result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
