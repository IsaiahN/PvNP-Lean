from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'a benchmark entry carrying a checked exact P vs NP proof with semantic review"]\n  ]));'
row = 'a benchmark entry carrying a checked exact P vs NP proof with semantic review"],\n' + \
 '    ["Zenodo late-claim sweep (28-29 Nov 2026: operator geometry, inevitable appearance, OHSS-17, barrier formalization, no-master-key, Vesper, DPLL, 3SAT threshold audit, photonic solver, conceptual models)","13 records: two outright proof claims are self-asserted; others give per-instance/barrier/benchmark results or explicit non-claims; machine-checked sub-claims and comparator receipts never cover the exact Boolean statement","no terminal receipt; no explicit NP-verifiable A; no crossing","a Zenodo record with a checked exact P vs NP proof plus independent semantic review"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'ECCC 2026 sweep and proof benchmarks have no receipt;'
if old not in v:
    old = 'AI catalogs certify statements, not English class claims;'
new = 'ECCC 2026 sweep, proof benchmarks and late Zenodo claims have no receipt;'
if old in v and 'ECCC 2026 sweep and proof benchmarks' in v:
    v = v.replace(old, 'ECCC 2026 sweep, proof benchmarks and late Zenodo claims have no receipt;', 1)
elif old in v:
    v = v.replace(old, 'AI catalogs certify statements, not English class claims; ECCC 2026 sweep, proof benchmarks and late Zenodo claims have no receipt;', 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 15, part 4: Zenodo late-claim sweep (2026-11-28)

Thirteen Zenodo records dated 28-29 Nov 2026. Two claim outright proofs by
self-assertion; the rest give per-instance certificates, barrier formalizations,
benchmark speedups, or explicit non-claims. Machine-checked sub-claims and
comparator receipts never cover the exact Boolean P vs NP statement. No terminal
receipt, no explicit NP-verifiable A, no crossing.

Reverser: a checked exact P vs NP proof with independent semantic review. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
