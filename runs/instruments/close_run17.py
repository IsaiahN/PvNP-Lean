from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'a QEC/physical result with a ground-certified classical Boolean separation or explicit A"]\n  ]));'
rows = anchor.rstrip()[:-5] + '],\n' + \
 '    ["Program synthesis (SKETCH; SyGuS; enumerative/superoptimizer; Sigma^0_3-completeness; second-order SAT; MCSP; Muller-Pich)","synthesis classified at Sigma^0_3/EXPTIME/NEXPTIME and CEGIS heuristics; MCSP not known NP-hard; the explicit NP-verifiable A and ell machinery live in proof complexity and are conditional","no explicit A within closure; no ell-gap; no crossing; direction opposite to claimed crossing","a synthesis result constructing an unconditional NP-verifiable A with EF bridge"],\n' + \
 '    ["Database theory / query algorithms (conjunctive queries CSP equivalence; Datalog; CSP dichotomy Bulatov-Zhuk; worst-case optimal joins ell_1 to ell_infinity)","complexity classifications (NP-complete combined, AC0 data, P/EXPTIME-complete); CSP dichotomy presupposes P != NP for NP-intermediate cases; the ell_1-to-ell_infinity join gap is an input-statistic runtime parameter, not the sampling ell-gap","no explicit NP-verifiable A; no ell-gap; no crossing; P vs NP open","a database result yielding an explicit NP-verifiable A or a receipted Boolean separation"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. obfuscation and QEC) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
if old not in v:
    old = 'all imported closures (incl. obfuscation and QEC) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
new = 'all imported closures (incl. obfuscation/QEC/synthesis/database) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 17, parts 2-3: program synthesis and database theory (2026-11-28)

Program synthesis: SKETCH/SyGuS/enumerative/deductive synthesis classified at
Sigma^0_3, EXPTIME and NEXPTIME; MCSP not known NP-hard. The NP-verifiable
antichecker set A and ell machinery live in proof complexity and imply circuit
lower bounds only conditionally. No A, no ell-gap, no crossing.

Database theory: conjunctive queries (NP-complete combined, AC0 data, CSP
equivalence), Datalog (P/EXPTIME-complete), CSP dichotomy presupposing P != NP
for NP-intermediate cases, and worst-case optimal joins with an ell_1-to-ell_infinity
input-statistic runtime parameter — not the sampling ell-gap. No A, no crossing.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
