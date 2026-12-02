from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a verified-numerics result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean receipt"]\n  ]));'
newrow = '''a verified-numerics result yielding an explicit NP-verifiable A over SAT or an unrelativized Boolean receipt"],
    ["Proof-carrying code / certified computation originals (Necula PCC; Keel verified in-kernel proof checker for PCC BPF 2026; certificate-carrying event-driven block transformations 2026; typed smart-contract fallbacks; certificate-enhanced data-flow analysis; ECCC TR26-345 targeted samplers; TR26-328 Ultimate Karp-Lipton)\",\"producer/checker split is VERIFIER-LIKE IN SHAPE but domain-internal: untrusted safety/behavior-preservation proofs checked by a small trusted fail-closed checker over bit-vector/data-flow/smart-contract predicates; checking speedup empirical; targeted samplers and generator/tester/decoder advice models give conditional collapses only\",\"no explicit NP-verifiable A over SAT truth tables; no ell^{1-o(1)}-vs-O(ell) gap; no Boolean crossing; tester-of-advice is verifier-like not SAT-verifier\",\"a PCC/certificate result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + verified-numerics = NO premise discharged; Solver-Paradox v1 P-vs-NP claim RETRACTED in v2 (relativizes); Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
new = 'all closures + PCC (producer/checker verifier-shape but domain-internal) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 32, part 1: proof-carrying code / certified computation (2026-11-29)

Opened Necula's PCC, Keel (verified in-kernel proof checker for PCC BPF, 2026),
certificate-carrying block transformations (2026), typed smart-contract fallbacks,
certificate-enhanced data-flow analysis, ECCC TR26-345 targeted samplers and TR26-328
Ultimate Karp-Lipton. The producer/checker split is verifier-like in shape but
domain-internal: untrusted safety/behavior-preservation proofs checked by a small
trusted fail-closed checker over bit-vector/data-flow/smart-contract predicates;
checking speedup is empirical. Targeted samplers and generator/tester/decoder advice
models give conditional collapses only. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a PCC result yielding
an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
