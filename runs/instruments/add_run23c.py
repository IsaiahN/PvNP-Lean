from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a deep-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a deep-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Data mining / knowledge discovery originals (Apriori association rules; k-means clustering; ID3 decision trees; anomaly detection; frequent itemsets downward closure; OLAP cube)\",\"Apriori/association-rule downward closure (anti-monotonicity) is the literal closure of the domain, not a complexity boundary; k-means NP-hardness is a conditional classification; ID3 and TDIDT are greedy heuristics with no optimality guarantee\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P vs NP open\",\"a data-mining result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. speech/audio/deep-learning) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. speech/audio/deep-learning/data-mining) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 23, part 4: data mining / knowledge discovery (2026-11-29)

Opened Apriori association rules, k-means clustering, ID3 decision trees,
anomaly detection, frequent itemsets and OLAP cubes. Apriori/association-rule
downward closure (anti-monotonicity) is the literal closure of the domain, not a
complexity boundary; k-means NP-hardness is a conditional classification; ID3 and
TDIDT are greedy heuristics with no optimality guarantee. No explicit NP-
verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
