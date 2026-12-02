from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an explicit poly(n) A satisfying Condition 2 with an NP verifier, or a realized sampling gap"]\n  ]));'
row = 'an explicit poly(n) A satisfying Condition 2 with an NP verifier, or a realized sampling gap"],\n' + \
 '    ["Counting complexity originals (Valiant 1979 #P/permanent; Toda PH containment; Fortnow simple Toda; #SAT completeness; FP=FNP iff P=NP; approximate counting)","#P counts YES certificates; PH is contained in P^#P; #SAT/permanent are #P-complete; all are containments/completeness, not separations or explicit NO-instances","no explicit NP-verifiable A; no ell-gap; no crossing; collapse if #P subset FP remains conditional","a ground receipt reversing a containment/completeness fact into an explicit A, a sampling-gap realization, or a Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'pseudorandomness/coding/quantum/communication/computability/learning/crypto/info/optimization = no NP-verifiable A;'
if old not in v:
    old = 'pseudorandomness/coding/quantum/communication/computability/learning/crypto/info/optimization = no NP-verifiable A;'
new = 'pseudorandomness/coding/quantum/communication/computability/learning/crypto/info/optimization/counting = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 8, part 1: counting complexity (2026-11-28)

Opened Valiant 1979 (#P, permanent completeness), Toda's theorem and Fortnow's
simple proof (PH contained in BPP^oplus P contained in P^#P), #SAT completeness,
FP=FNP iff P=NP, approximate counting. These are containments, completeness and
conditional equivalences — not separations, not explicit NO-instance sets, and
not the ell/polylog(ell) vs O(ell) sampling gap.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground receipt
turning a containment/completeness fact into an explicit NP-verifiable A, a
realized sampling gap, or a Boolean separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
