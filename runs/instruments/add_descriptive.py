from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground receipt reversing a containment/completeness fact into an explicit A, a sampling-gap realization, or a Boolean separation"]\n  ]));'
row = 'a ground receipt reversing a containment/completeness fact into an explicit A, a sampling-gap realization, or a Boolean separation"],\n' + \
 '    ["Descriptive complexity / finite model theory (Fagin 1974 NP=ESO; Immerman-Vardi P=FO[LFP] on ordered structures; Immerman-Szelepcsenyi NL=coNL; graph canonization; order-independent queries)","logical characterizations are reformulations: P=NP iff FO(LFP)=ESO on ordered structures; order-independent P logic still open; space complement result explicitly does not transfer to time","no explicit NP-verifiable A; no ell-gap; no crossing; open equivalence is not a proof","a natural logic for PTIME on unordered structures, or a constructive order-independent characterization yielding A"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'optimization/counting = no NP-verifiable A;'
if old not in v:
    old = 'optimization = no NP-verifiable A;'
new = 'optimization/counting/descriptive = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 8, part 2: descriptive complexity (2026-11-28)

Opened Fagin 1974 (NP = ESO), Immerman-Vardi (P = FO[LFP] on ordered
structures), Immerman-Szelepcsenyi (NL = coNL, explicitly not transferable to
time), graph canonization and order-independent query results. The logical link
P = NP iff FO(LFP) = ESO is an equivalent reformulation of an OPEN problem, not
a proof. Order-independent P logic remains open; graph canonization is
quasipolynomial. No explicit NP-verifiable A and no ell/polylog(ell) vs O(ell)
sampling gap appears in this closure.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a natural logic
for PTIME on unordered structures yielding A, or a constructive order-independent
characterization. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
