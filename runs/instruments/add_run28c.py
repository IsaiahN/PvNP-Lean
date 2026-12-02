from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a finance/actuarial result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a finance/actuarial result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Theoretical linguistics / formal semantics originals (Montague grammar and semantics; type-logical/categorial grammar Moortgat; Grail parsing-as-deduction; minimalist syntax Chomsky; Sound Pattern of English phonology; Moot extended Lambek complexity)\",\"four false friends: Moot's NP/PSPACE entries are parsing/universal-recognition completeness for grammar formalisms (NL parsed in P); 'polynomial parsability' is a parsing result; Montague {0,1} are semantic truth values under interpretations, not SAT certificates; Moortgat's antitone maps are order-reversing, not NP anticheckers; Chomsky's computational system is Merge/Move/Agree\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; parsing completeness is not SAT-based P vs NP\",\"a linguistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. GIS/finance) = NO unconditional receipt;'
new = 'all imported closures (incl. GIS/finance/linguistics, parsing NP not SAT NP) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 28, part 2: theoretical linguistics / formal semantics (2026-11-29)

Opened Montague grammar/semantics, type-logical and categorial grammar (Moortgat),
Grail parsing-as-deduction, minimalist syntax (Chomsky), The Sound Pattern of
English phonology and Moot's extended Lambek complexity scorecard. Four false
friends are recorded: Moot's NP/PSPACE entries are parsing/universal-recognition
completeness for grammar formalisms (NL parsed in P), not SAT-based P vs NP;
'polynomial parsability' is a parsing result; Montague's {0,1} are semantic truth
values under interpretations, not SAT certificates; Moortgat's antitone maps are
order-reversing, not NP anticheckers; Chomsky's computational system is
Merge/Move/Agree. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a linguistics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
