from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an interactive-proof result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean separation"]\n  ]));'
newrow = '''an interactive-proof result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean separation"],
    ["Social choice / computational voting originals (Arrow impossibility; Condorcet paradox; Kemeny and Dodgson winner determination; Hemaspaandra-Hemaspaandra-Rothe Theta_2^p-completeness; approval voting)","Arrow's A is a set of alternatives, not an antichecker set; Dodgson's only NP-verifiable witness is a list of k adjacent swaps certifying a Condorcet winner; hardness by X3C reduction is conditional; Dodgson is Theta_2^p-complete and not NP-complete unless PH collapses","no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP-hardness kept conditional","a voting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]
  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. interactive-proofs/ZK) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. interactive-proofs/ZK/social-choice) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 20, part 3: social choice / computational voting (2026-11-29)

Opened Arrow's impossibility theorem, Condorcet paradox, Kemeny/Dodgson winner
determination, Hemaspaandra-Hemaspaandra-Rothe Theta_2^p-completeness and
approval voting. Arrow's A is a set of social alternatives, not an antichecker
set; Dodgson's only NP-verifiable witness is a list of k adjacent swaps
certifying a Condorcet winner. Hardness is by X3C reduction and kept conditional;
Dodgson is Theta_2^p-complete and not NP-complete unless PH collapses. No
explicit NP-verifiable A over SAT truth tables, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
