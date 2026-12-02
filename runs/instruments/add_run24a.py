from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a chemistry/materials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a chemistry/materials result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computational number theory originals (AKS PRIMES in P 2004; Miller-Rabin strong liars; quadratic sieve GF(2); general number field sieve L_n[1/3]; Lenstra ECM; Pollard rho heuristic)\",\"AKS puts PRIMES in P unconditionally, but PRIMES is not NP-complete; factoring is in NP intersect co-NP (UP intersect co-UP) and suspected NP-intermediate, so even poly-time factoring would not give P=NP; sieve witnesses are modular bases or parity vectors, not SAT anticheckers\",\"decisive blocker to primality/factoring-to-Boolean transfer; no explicit NP-verifiable A over SAT; no ell-gap; no crossing\",\"a number-theory result yielding an explicit NP-verifiable A over SAT or showing an NP-complete problem in P\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. speech/deep-learning/data-mining/chemistry) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. number-theory) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; PRIMES in P not NP-complete; factoring NP-intermediate; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 24, part 3: computational number theory (2026-11-29)

Opened AKS PRIMES-in-P (2004), Miller-Rabin strong liars, quadratic sieve GF(2)
parity vectors, general number field sieve (L_n[1/3]), Lenstra ECM and Pollard
rho. AKS puts PRIMES in P unconditionally, but PRIMES is not NP-complete;
factoring is in NP intersect co-NP (indeed UP intersect co-UP), suspected
NP-intermediate, so even polynomial-time factoring would not give P=NP. Sieve
witnesses are modular bases or parity vectors, not SAT anticheckers. This is a
decisive blocker to primality/factoring-to-Boolean transfer: no explicit NP-
verifiable A, no ell-gap, no crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: show an NP-
complete problem in P, or construct an explicit NP-verifiable A over SAT. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
