from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'a Zenodo record with a checked exact P vs NP proof plus independent semantic review"]\n  ]));'
rows = 'a Zenodo record with a checked exact P vs NP proof plus independent semantic review"],\n' + \
 '    ["Hardware / compiler verification (CompCert; seL4; formal equivalence checking BDD/SAT; formal verification survey; Clay status)","machine-checked semantic preservation and spec-relative OS proofs; EDA equivalence checking is per-instance Boolean reasoning; guarantees are relative to spec and assumptions","no explicit NP-verifiable A; no ell-gap; no crossing; even flagship proofs are partial","a hardware/compiler proof yielding an explicit NP-verifiable A or a ground-certified class separation"],\n' + \
 '    ["Software testing / fuzzing (libFuzzer; AFL whitepaper; symbolic/concolic execution; Hypothesis; fuzzing survey; SAT/P-vs-NP)","coverage-guided mutation and solver-backed test-input generation are heuristic; absence of a bug is not correctness; SAT/SMT is an oracle, never a site for constructing A","no explicit NP-verifiable A; no ell-gap; no crossing; AFL explicitly disclaims theory proof","a fuzzing/testing result yielding an explicit NP-verifiable A with EF bridge"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'AI catalogs certify statements, not English class claims; ECCC 2026 sweep, proof benchmarks and late Zenodo claims have no receipt;'
if old not in v:
    old = 'ECCC 2026 sweep, proof benchmarks and late Zenodo claims have no receipt;'
new = 'AI catalogs, ECCC sweep, benchmarks, late Zenodo, hardware/compiler and fuzzing = no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 16: hardware/compiler verification and software fuzzing (2026-11-28)

Hardware/compiler: CompCert proves source-to-target semantic preservation;
seL4 guarantees are spec-relative and partial; EDA equivalence checking is
per-instance Boolean reasoning. No NP-verifiable antichecker set, no ell-gap,
no Boolean class crossing.

Software testing/fuzzing: coverage-guided mutation (AFL, libFuzzer), symbolic
and concolic execution, property-based testing are heuristic or solver-backed
test-input generators; no bug found is not correctness; SAT/SMT is an oracle.
No A, no ell-gap, no crossing.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
