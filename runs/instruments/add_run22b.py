from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a semantics/type-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a semantics/type-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computer networks / internet protocols originals (RFC 791 IP; RFC 5681 TCP congestion control; Jacobson AIMD; Bellman-Ford/Dijkstra/OSPF/BGP routing; queueing theory; ALOHA random access; Ahlswede network coding; Li undecidability TIT 2023)\",\"protocol specs, AIMD convergence and shortest-path routing are polynomial or stochastic-control results; network coding hardness is imported INTO the network domain and is NP-hard/undecidable; Li proves network coding and conditional information inequalities undecidable\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; undecidability stays domain-internal\",\"a networks result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. PL-semantics/type-theory) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. PL-semantics/networks) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 22, part 2: computer networks / internet protocols (2026-11-29)

Opened RFC 791 IP, RFC 5681 TCP congestion control, Jacobson/AIMD convergence,
Bellman-Ford/Dijkstra/OSPF/BGP routing, queueing theory, ALOHA random access,
network coding (Ahlswede et al.) and Li's undecidability result (IEEE TIT 2023).
Protocol specs, AIMD convergence and shortest-path routing are polynomial or
stochastic-control results; network coding hardness is imported INTO the network
domain, and Li's genuine undecidability receipts stay domain-internal. No
explicit NP-verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a networks result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
