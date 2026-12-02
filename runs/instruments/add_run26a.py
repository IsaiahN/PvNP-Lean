from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a set-theoretic result yielding an unrelativized Boolean receipt or explicit NP-verifiable A"]\n  ]));'
newrow = '''a set-theoretic result yielding an unrelativized Boolean receipt or explicit NP-verifiable A"],
    ["Belief revision / nonmonotonic reasoning originals (AGM revision postulates; Reiter default logic Sigma_2^P-complete; McCarthy circumscription Pi_2^P-complete; Moore autoepistemic; Dung argumentation frameworks; Karp-Lipton PH collapse)\",\"query answering/model checking at Sigma_2/Pi_2 of PH; Dung reinstatement labellings and Spohn non-restorable orderings are epistemic-level 'reversers', not complexity anticheckers; translations to classical logic non-polynomial unless PH collapses; Karp-Lipton NP subset P/poly implies PH = Sigma_2 is conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; reversal here is epistemic reinstatement\",\"a revision/nonmonotonic result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean receipt\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. set-theory/forcing, oracle-relative independence only) = NO unconditional receipt;'
new = 'all imported closures (incl. belief-revision/nonmonotonic, PH-level only) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 26, part 1: belief revision / nonmonotonic reasoning (2026-11-29)

Opened AGM belief revision postulates, Reiter default logic (Sigma_2^P-complete),
McCarthy circumscription (Pi_2^P-complete), Moore autoepistemic logic, Dung
argumentation frameworks and the Karp-Lipton theorem. Query answering and model
checking sit at Sigma_2/Pi_2 of PH; Dung reinstatement labellings and Spohn non-
restorable orderings are epistemic-level 'reversers', not complexity anticheckers;
translations to classical logic are non-polynomial unless PH collapses; Karp-
Lipton (NP subset P/poly implies PH = Sigma_2) is conditional. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an unrelativized receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
