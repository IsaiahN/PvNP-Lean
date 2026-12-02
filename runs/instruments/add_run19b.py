from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a computer-algebra result yielding an explicit NP-verifiable A over SAT with EF bridge"]\n  ]));'
row = 'a computer-algebra result yielding an explicit NP-verifiable A over SAT with EF bridge"],\n' + \
 '    ["Approximation / inapproximability originals (Arora PCP survey; Goemans-Williamson SDP 0.87856 max-cut; ALMSS PCP/MAX-SNP; Christofides 3/2 TSP; PCP theorem PCP[O(log n),O(1)]=NP; PTAS/FPTAS/APX hierarchy; UGC-based hardness)\",\"PCP verifiers check encoded proofs by low-degree/long-code spot checks; every hardness threshold has one-way form P != NP (or UGC, or a stronger assumption) IMPLIES no PTAS; the 0.87856 and 3/2 gaps are SDP/algorithm upper bounds\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean separation; PCP is an equality for NP, not P vs NP\",\"an approximation result yielding an explicit NP-verifiable A or an unconditional Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing/symbolic-CA) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing/symbolic-CA/approximation) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 19, parts 2-3: approximation / inapproximability (2026-11-28)

Opened Arora's PCP survey, Goemans-Williamson SDP (0.87856 max-cut), ALMSS
PCP/MAX-SNP, Christofides 3/2 metric TSP, the PCP theorem PCP[O(log n),O(1)]
= NP, the PTAS/FPTAS/APX hierarchy and UGC-based hardness. PCP verifiers check
encoded proofs by random spot-checks; every hardness/threshold has the one-way
form P != NP (or UGC, or a stronger assumption) IMPLIES no PTAS. The 0.87856
and 3/2 gaps are algorithm upper bounds. The completeness/soundness and SDP
integrality gaps live inside conditional reductions; none is an explicit
NP-verifiable A over SAT truth tables and none reverses to a Boolean separation.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A or an unconditional Boolean separation. None found. Circle
unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
