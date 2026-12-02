from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a revision/nonmonotonic result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean receipt"]\n  ]));'
newrow = '''a revision/nonmonotonic result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean receipt"],
    ["Computational law / legal informatics originals (Stanford computational law definition; legal datasets/ontologies survey; defeasible legal reasoning SAT/SMT/ASP; computational argumentation NP/coNP-hard; Buss-Hay truth-table reducibility to SAT; statutory reasoning SARA)\",\"SAT/SMT/ASP are solver backends for legal rule sets; NP-/coNP-hardness of argumentation is hedged 'under certain complexity assumptions'; the dossier explicitly refuses universal verdicts and scopes complexity to the formal system; Buss-Hay gives SAT reducibility equivalences and an ORACLE-RELATIVE separation\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no unrelativized Boolean crossing; hardness conditional\",\"a legal-informatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. belief-revision/nonmonotonic, PH-level only) = NO unconditional receipt;'
new = 'all imported closures (incl. belief-revision/computational-law, PH-level and oracle-relative only) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 26, part 4: computational law / legal informatics (2026-11-29)

Opened Stanford's computational-law definition, legal datasets/ontologies survey,
defeasible legal reasoning via SAT/SMT/ASP, computational argumentation (NP/coNP-
hard), Buss-Hay truth-table reducibility to SAT and statutory reasoning (SARA).
SAT/SMT/ASP are solver backends; argumentation hardness is hedged under complexity
assumptions; the dossier explicitly refuses universal verdicts and scopes
complexity to the chosen formal system; Buss-Hay gives reducibility equivalences
and an oracle-relative separation. No explicit NP-verifiable A, no ell-gap, no
unrelativized Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
