from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an opened checker receipt, a proof crossing the gate, or an outside frame reporting a shape failure"]\n  ]));'
rows = 'an opened checker receipt, a proof crossing the gate, or an outside frame reporting a shape failure"],\n' + \
 '    ["Algorithms / data structures originals (Knuth TAOCP; union-find Galler-Fischer/Tarjan; DFS Tarjan; Fibonacci heaps Fredman-Tarjan; CLRS; Hopcroft-Karp; dynamic shortest paths; ECCC TR26-052)","efficient amortized/linear/polynomial algorithms for partition, traversal, matching, heaps, paths; the ell-gap cited is outside this closure and conditional unless NP subset coAM","no explicit NP-verifiable A over SAT truth tables; no crossing","an algorithms original constructing an input-dependent NP-verifiable A or an unrelativized Boolean crossing"],\n' + \
 '    ["Category / topology / topos / HoTT originals (Lawvere 1963; Mac Lane; Grothendieck topoi; Lurie Higher Topos; HoTT Book/Voevodsky; nLab effective homology)","foundational and homotopical structures; effective/persistent homology computes chain complexes, not SAT certificates; the rejected Betti claimant finds NO support","no explicit NP-verifiable A; no crossing; homology-to-P-vs-NP step is a category error","a ground-certified bridge from a topological invariant to Boolean certificate complexity"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 11: algorithms/DS and category/topology (2026-11-28)

Algorithms/data structures originals (Knuth, union-find, DFS, Fibonacci heaps,
CLRS, Hopcroft-Karp, dynamic shortest paths) give efficient polynomial/almost-
linear algorithms and conditional fine-grained lower bounds. No NP-verifiable
antichecker set over SAT truth tables, no crossing.

Category/topology/HoTT originals (Lawvere, Mac Lane, Grothendieck topoi,
Lurie, HoTT Book, Voevodsky, effective homology) are foundational/homotopical.
Effective homology computes chain complexes; it does not certify SAT instances.
The rejected homology/Betti claimant finds no legitimate support; the claimed
step is a category error, not a theorem.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
