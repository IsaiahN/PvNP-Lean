from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an anthropology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an anthropology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Non-classical logics as formal systems originals (Lukasiewicz/Post many-valued matrices; da Costa/Belnap paraconsistent LFIs; Zadeh/Hajek fuzzy t-norm semantics; Anderson-Belnap relevance logics E/R; Brouwer/Heyting intuitionistic logic)\",\"matrix/truth-table formal systems over non-Boolean truth values; validity complexity statements are DOMAIN-INTERNAL/conditional (Lukasiewicz and Godel-Dummett propositional validity coNP-complete; MTL decidable complexity undetermined; first-order fuzzy logics Sigma_2-complete or true-arithmetic complexity); double-negation translation is provability embedding, not antichecker A\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; non-Boolean truth values\",\"a non-classical logic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + anthropology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + anthropology/non-classical-logics = NO premise discharged; validity coNP/Sigma_2 domain-internal; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 43, part 4: non-classical logics as formal systems (2026-11-29)

Opened Lukasiewicz/Post many-valued matrices, da Costa/Belnap paraconsistent logics,
Zadeh/Hajek fuzzy logic, Anderson-Belnap relevance logics and Brouwer/Heyting
intuitionistic logic. These are matrix/truth-table formal systems over non-Boolean
truth values; validity complexity statements are domain-internal/conditional
(Lukasiewicz and Godel-Dummett propositional validity coNP-complete; MTL decidable
with complexity undetermined; first-order fuzzy logics Sigma_2-complete or true-
arithmetic complexity); double-negation translation is a provability embedding, not
an antichecker set A. No explicit NP-verifiable A over SAT truth tables, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a non-classical-logic
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
