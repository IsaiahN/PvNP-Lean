from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an unconditional natural-proofs-avoiding circuit lower bound for E or an explicit NP-verifiable A"]\n  ]));'
newrow = '''an unconditional natural-proofs-avoiding circuit lower bound for E or an explicit NP-verifiable A"],
    ["Experimental mathematics originals (BBP digit-extraction formula 1997; PSLQ integer relation Ferguson; inverse symbolic calculator Bailey-Plouffe; Broadhurst polylog ladders O(d log^3 d) time/O(log d) space; computer-assisted proof checkers)\",\"SHAPE CHECK: the symbol A in P(s,b,m,A) is a PSLQ integer coefficient vector, not an antichecker set; the only complexity language is domain-internal digit-extraction cost and a heuristic 'exponential explosion' of PSLQ candidate terms; proof-checker/SAT passages sit outside the closure and are non-separating\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certificates are domain-internal\",\"an experimental-math result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + meta-complexity/worlds/natural-proofs/derandomization = NO premise discharged; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; SoS/AC0 barriers scoped; no receipt;'
new = 'all closures + experimental-math (A=PSLQ vector) = NO premise discharged; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 32, part 3: experimental mathematics (2026-11-29)

Opened the BBP digit-extraction formula, PSLQ integer relation finding, the inverse
symbolic calculator, Broadhurst's polylog ladders (O(d log^3 d) time / O(log d)
space digit extraction) and computer-assisted proof checkers. SHAPE CHECK: the
symbol A in P(s,b,m,A) is a PSLQ integer coefficient vector, not an NP-verifiable
antichecker set; the only complexity language is domain-internal digit-extraction
cost and a heuristic warning about PSLQ candidate enumeration; proof-checker and
SAT passages sit outside the closure. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an experimental-math
result yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
