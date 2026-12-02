from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an unconditional chain-rule separation, an explicit NP-verifiable A, or a realized sampling gap"]\n  ]));'
row = 'an unconditional chain-rule separation, an explicit NP-verifiable A, or a realized sampling gap"],\n' + \
 '    ["Independence / set-theoretic logic (Cohen forcing; PA/ZFC independence; Razborov-Rudich conditional barrier; BGS both-ways oracle; Aaronson survey; ZFC-independence list)","no proved independence of P vs NP; independence only suggested by barriers; PA/ZFC independence via current methods would already yield near-polynomial NP algorithms; natural proofs conditional on PRFs; BGS realizes both oracle outcomes","no crossing; no receipt; standard ZFC-independence catalogue omits P vs NP","a proved theorem that P vs NP is independent of PA/ZFC, or an exact checked Boolean proof"],\n' + \
 '    ["Classical circuit lower bound originals (Shannon 1949; Lupanov; Razborov-Smolensky; Hastad switching lemma; Furst-Saxe-Sipser; Ajtai; Karp-Lipton/Kannan)","counting gives almost-all functions, non-explicit; explicit lower bounds are for restricted classes AC0/ACC0/monotone, not P/poly; natural proofs blocks the SAT-discrepancy strategy under PRFs; only crossing criterion is SAT not in P/poly (conditional)","no explicit NP-verifiable A over SAT truth tables; no crossing; F-S-S resolves an earlier mislabel","a non-naturalizing explicit SAT-specific truth-table property with NP verifier useful against P/poly, or an explicit SAT algorithm"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'optimization/counting/descriptive/parameterized/AIT = no NP-verifiable A;'
if old not in v:
    old = 'optimization/counting/descriptive/parameterized = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB originals) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 9: independence, AIT, classical circuit originals (2026-11-28)

Independence / set-theoretic logic: no proved independence of P vs NP from PA
or ZFC; independence is only suggested by barriers. A technique-level result
says PA/ZFC independence by current methods would already yield near-polynomial
NP algorithms. The standard ZFC-independence catalogue omits P vs NP.

Algorithmic information theory originals: K, Kt, Omega and universal search;
chain-rule equivalence depends on GapMcKtP NP-hardness and E not in
io-SIZE[2^o(n)]; anti-checkers constructive only under NP contained in
Circuit[poly]. Penalty ell*O(log t), not the sampling gap.

Classical circuit lower bound originals: Shannon/Lupanov counting is
non-explicit; Furst-Saxe-Sipser (correcting the earlier "Frazier-Stan-Sachs"
label), Ajtai, Hastad and Razborov-Smolensky prove restricted-class bounds, not
P/poly; natural proofs blocks the SAT-discrepancy strategy under PRFs; only
crossing criterion (SAT not in P/poly) is conditional.

All three: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
