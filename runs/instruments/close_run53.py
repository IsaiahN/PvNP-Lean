from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an unrelativized Boolean receipt from the diagonal/certification hierarchy"]\n  ]));'
newrow = '''an unrelativized Boolean receipt from the diagonal/certification hierarchy"],
    ["ZOOM AUDIT - AASC SAT-endpoint Lean/Zenodo archive (unvetted self-audit; GitHub somamaley-ux 0 stars/forks/unsigned commits; Zenodo 20673105 md5-only/2 downloads; companion manuscript Zenodo 20612496)\",\"NON-RECEIPT CONFIRMED: README header says P!=NP while companion manuscript claims P=NP via Cook-Levin/Karp; CnfSATInPolyTime is a self-defined abbrev over a bounded carrier, not the official statement; endpoint theorem CONDITIONAL on supplied A+ certificate/no-independent-discriminator hypotheses, proof by by_cases + False.elim (no algorithm); no SHA-256 binding, no named independent checker, validation string contains unexpanded PowerShell variable; Cook-Levin/Karp explicitly OUTSIDE Lean; no NP/Cook-Levin formalized; 0 citations\",\"no ground-certified receipt; only a self-audited conditional surrogate formalization; all reversers unfired\",\"an independently hashed official statement with named checker and independent rerun\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'ZOOM AUDITS: homological P!=NP preprint REFUTED (Baez); Solver-Paradox v1 WITHDRAWN; premise sweep discharges NOTHING; no receipt;'
new = 'ZOOM AUDITS: AASC SAT-endpoint NON-RECEIPT (surrogate/conditional/no independent rerun); homological REFUTED; Solver v1 WITHDRAWN; no premise discharged; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 53, METHOD/13 ZOOM - AASC SAT-endpoint audit (2026-11-29)

The AASC P vs NP SAT Endpoint Lean/Zenodo archive (v1.0.8, Zenodo 20673105 / concept
20593794, DOI 10.5281/zenodo.20673105) is confirmed a NON-RECEIPT under the grounding
rule. The README header says P!=NP while the companion manuscript (Zenodo 20612496) claims
P=NP via an external Cook-Levin/Karp step; CnfSATInPolyTime is a self-defined abbrev over
a bounded CnfFormula carrier, not the official statement; the endpoint theorem is
conditional on supplied A+ certificate and no-independent-discriminator hypotheses, with
proof by classical by_cases + False.elim (no algorithm constructed); the same archive also
proves Not CnfSATInPolyTime under other assumed packages, confirming all directions are
conditional. There is no SHA-256 binding the official statement or the Lean build, no
named independent checker, the published "validation" text has an unexpanded PowerShell
variable and a manual workaround, and the 100% closure values are #eval'd strings. GitHub:
0 stars, 0 forks, 0 issues, no CI, 16 unsigned commits by the claimant; Zenodo: 2 downloads,
0 citations; the only SHA-256 (dd8ab43...) hashes a manuscript PDF on an author-linked
aggregator with no checker/command/result/scope. All reversers unfired.

constructs_set_A = false, crosses_to_P_vs_NP = false. Non-receipt stands. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 53 CLOSED - METHOD/13 ZOOM auditing the recurring pseudo-receipts (saturation signal).
All four audited; NONE is a ground-certified Boolean receipt:
 - PREMISE SWEEP: nothing discharged in fresh 2026 ECCC/arXiv. EF lower bounds only for
   weaker semantic/tree-like systems; circuit bounds only for larger classes (NE,
   E^prMA/1) or win-win; ell-gap open characterization with a Lemma 5.10 flaw; Pich-
   Santhanam (JACM 2026) treats E-hardness as assumption, "very far from establishing."
 - HOMOLOGICAL P!=NP (arXiv 2510.17829): v2 silently dropped the Lean-verification claim;
   no repo/code; named expert refutation (Baez) of load-bearing theorems; 0 citations.
 - SOLVER'S PARADOX (arXiv 2511.14665): author's v2 WITHDRAWS v1's P-vs-NP obstruction,
   construction relativizes; Rocq receipts certify only diagonal/certification statements.
 - AASC SAT-ENDPOINT: NON-RECEIPT. README says P!=NP, manuscript says P=NP; surrogate
   CnfSATInPolyTime abbrev; conditional endpoint theorem by False.elim, no algorithm; no
   SHA-256 of official statement, no named independent checker, no independent rerun;
   0 stars/forks/citations; Cook-Levin/Karp explicitly outside Lean.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers unfired.
ZOOM finding: the closest things to receipts in the entire lineage are all demoted on
inspection — withdrawn, refuted, conditional, or self-audited surrogates. No P vs NP claim.
Circle unchanged: one composition, eight rules, four open premises, no receipt.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
