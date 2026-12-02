from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a real/complex-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a real/complex-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Algebraic topology / homotopy theory originals (fundamental group; covering spaces; homology chain complexes Smith normal form; homotopy groups; CW complexes; Perelman Ricci flow entropy/surgery; computational topology 3-sphere recognition NP)\",\"homotopy/homology/CW constructions are topological; computational-topology hardness is TOPOLOGY-SPECIFIC and partly conditional (3-sphere recognition in NP, coNP modulo GRH, knot genus NP-complete in 3-manifolds, UGC-equivalent cohomology localization); no SAT truth-table antichecker or ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; topology-specific conditional hardness only\",\"an algebraic-topology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + real/complex-analysis (#P conformal radius not Boolean) = NO premise discharged; GCT-RH a program not proof; no receipt;'
new = 'all closures + algebraic-topology (topology-specific conditional hardness) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 37, part 2: algebraic topology / homotopy theory (2026-11-29)

Opened the fundamental group, covering spaces, homology (chain complexes, Smith
normal form), homotopy groups, CW complexes, Perelman's Ricci flow entropy/surgery
and computational topology. Homotopy/homology/CW constructions are topological;
computational-topology hardness is topology-specific and partly conditional (3-sphere
recognition in NP, coNP modulo GRH, knot genus NP-complete in 3-manifolds, UGC-
equivalent cohomology localization), not SAT truth tables. No explicit NP-verifiable
A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an algebraic-topology
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
