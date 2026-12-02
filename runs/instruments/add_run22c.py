from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a networks result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a networks result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computational linguistics / NLP originals (Charniak statistical parsing; Collins lexicalized PCFG; Sawaf-Schutz-Ney grammar-based SMT; Melamed translation by parsing; Mikolov word2vec; Bengio neural LM; Pich-Santhanam; Efficient Adversaries CCC 2026)\",\"treebank-induced parsing, generative lexicalized PCFGs and word embeddings are empirical/optimization methods; the only SAT antichecker sets are conditional proof-complexity results (S^1_2-provability plus EF not p-bounded; Condition 2 positing poly-size A and breaking EF's canonical pair)\",\"no explicit NP-verifiable A within closure; no ell-gap; no Boolean crossing; all SAT-A implications conditional\",\"an NLP result yielding an explicit NP-verifiable A over SAT or an unconditional receipt\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. PL-semantics/networks) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. PL-semantics/networks/NLP) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 22, part 3: computational linguistics / NLP (2026-11-29)

Opened Charniak statistical parsing, Collins lexicalized PCFG, grammar-based SMT
(Sawaf-Schutz-Ney), translation by parsing (Melamed), word2vec (Mikolov), Bengio
neural language model, Pich-Santhanam and Efficient Adversaries. Treebank-induced
parsing, generative lexicalized PCFGs and word embeddings are empirical/
optimization methods. The only SAT antichecker sets are conditional proof-
complexity results (S^1_2-provability + EF not p-bounded; Condition 2 positing
poly-size A and breaking EF's canonical pair). No explicit NP-verifiable A within
the closure, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an unconditional receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
