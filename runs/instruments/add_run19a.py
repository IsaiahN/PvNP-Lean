from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a sparse-recovery result yielding an explicit NP-verifiable A over SAT or an ell^{1-o(1)} advice gap"]\n  ]));'
row = 'a sparse-recovery result yielding an explicit NP-verifiable A over SAT or an ell^{1-o(1)} advice gap"],\n' + \
 '    ["Symbolic computation / computer algebra originals (Buchberger Grobner bases; Collins CAD quantifier elimination; Risch integration; LLL factorization; Schwartz-Zippel PIT; Grochow-Pitassi IPS; Khaniki-Pich-Sokolov; Pich-Santhanam)\",\"CAS algorithms are symbolic/algebraic; the constant problem blocks Risch; PIT is co-RP but not known in P; the Grochow-Pitassi bridge is algebraic (IPS lower bounds imply VP != VNP, not Boolean), EF-equivalence to IPS conditional on PIT axioms; the adversary-to-algorithm reversal (natural proofs) gives algorithms, not separations\",\"no explicit NP-verifiable A over SAT truth tables; ell-gap conditional; no Boolean crossing; A remains an assumption\",\"a computer-algebra result yielding an explicit NP-verifiable A over SAT with EF bridge\"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database/streaming/learning-augmented/DP/compressed-sensing/symbolic-CA) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 19, part 4: symbolic computation / computer algebra (2026-11-28)

Opened Buchberger Grobner bases, Collins CAD quantifier elimination, the Risch
algorithm (blocked by the undecidable constant problem), LLL polynomial
factorization, Schwartz-Zippel PIT (co-RP, not known in P), Grochow-Pitassi IPS,
Efficient Adversaries and Pich-Santhanam. CAS results are symbolic/algebraic.
The closest bridge is algebraic: IPS lower bounds imply VP != VNP, not Boolean
P != NP, and EF-equivalence to IPS is conditional on PIT axioms. The adversary-
to-algorithm reversal follows the natural-proofs paradigm and yields algorithms
breaking EF's canonical pair, not separations; anticheckers remain an assumption.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT with EF bridge. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
