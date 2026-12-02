from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a geometry result yielding an explicit NP-verifiable A over SAT or an ell-gap realization"]\n  ]));'
newrow = '''a geometry result yielding an explicit NP-verifiable A over SAT or an ell-gap realization"],
    ["Reversible computing / thermodynamics originals (Landauer 1961 erasure cost; Bennett 1973 compute/copy/retrace; Bennett 2003 Landauer principle and Maxwell demon; Fredkin-Toffoli conservative logic; Lloyd physical limits; reversible space = deterministic space)\",\"logical irreversibility tied to kT heat; Bennett simulates any TM by a reversible TM saving intermediates; conservative logic gives zero internal dissipation; the only nearby class result is reversible space = deterministic space, a space equality; the cslib anti-checkers are outside the closure and conditional on Gap-MCSP hardness\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; Bennett is the literal reverser of the closure, not of P vs NP\",\"a thermodynamics/reversibility result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry/reversible-computing) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 20, part 4: reversible computing / thermodynamics (2026-11-29)

Opened Landauer 1961 erasure cost (kT per irreversible function), Bennett 1973
compute/copy-output/retrace reversible TM simulation, Bennett 2003 Landauer
principle and Maxwell demon, Fredkin-Toffoli conservative logic, Lloyd physical
limits and the reversible-space = deterministic-space equality. Logical
irreversibility is tied to heat; Bennett is the literal reverser of the closure,
not of P vs NPC. The only nearby class result is a space equality; cslib
anticheckers are outside the closure and conditional on Gap-MCSP hardness.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
