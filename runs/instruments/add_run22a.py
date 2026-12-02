from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ranking solves too-many-hits, not a decision reduction"]\n  ]));'
newrow = '''no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ranking solves too-many-hits, not a decision reduction"],
    ["Programming language semantics / type theory originals (Church lambda calculus; Curry-Howard proofs-as-programs; Scott-Strachey denotational semantics; Plotkin/Kahn operational semantics; Hoare logic 1969; Reynolds/O'Hearn separation logic; Girard/Walker linear types)\",\"these define computation, proof and program correctness; untyped lambda calculus is Turing-complete, which is exactly why expressiveness cannot separate P from NP; separation-logic satisfiability is PSPACE-complete; linear types are resource disciplines\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; Turing-completeness cuts the other way\",\"a semantics/type-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. architecture/parallel/IR-search) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. PL-semantics/type-theory) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 22, part 1: programming language semantics / type theory (2026-11-29)

Opened Church's lambda calculus, Curry-Howard proofs-as-programs, Scott-Strachey
denotational semantics, Plotkin/Kahn operational semantics, Hoare logic (1969),
Reynolds/O'Hearn separation logic and Girard/Walker linear types. These define
computation, proof and program correctness; untyped lambda calculus is
Turing-complete, which is exactly why expressiveness cannot separate P from NP.
The only complexity result is PSPACE-completeness of a separation-logic
satisfiability fragment. No explicit NP-verifiable A over SAT truth tables, no
advice gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a semantics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
