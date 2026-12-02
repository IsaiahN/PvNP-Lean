from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = 'independent semantic review of the terminal proposition + an explicit NP-verifiable A + EF lower bound"]\n  ]));'
rows = anchor.rstrip()[:-5] + '],\n' + \
 '    ["ECCC 2026 report sweep (TR26-347 ETH; TR26-344 Gap Hamming; TR26-341 common information NP-hard; TR26-340 LogCFL; TR26-339 MST; TR26-332 Tseitin resolution; TR26-331 sorting; TR26-325 PSM)","eight real abstracts after 20 Nov 2026; zero construct explicit NP-verifiable A or ell-gap; the 1-o(1) terms are sorting/PSM parameters, not sampling advice; TR26-341 is conditional on P vs NP","no set A; no ell-gap; no receipt; ETH refutation only","a report with an explicit NP-verifiable A or a receipted Boolean separation"],\n' + \
 '    ["Proof benchmark libraries (TPTP; SMT-LIB; Mizar; Isabelle AFP; Cook-Levin tracker; Fortnow vacuous-proof post)","ATP/SMT benchmarks and proof libraries; Cook-Levin formalized in Coq 2021 and Isabelle 2023, Lean incomplete; the advertised Coq P!=NP proof was vacuous trivial Qed","no terminal receipt; no explicit NP-verifiable A; formalizations cover SAT NP-completeness and P subset NP only","a benchmark entry carrying a checked exact P vs NP proof with semantic review"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
p.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'AI catalogs certify statements, not English class claims; ECCC 2026 sweep has no receipt;'
if old not in v:
    old = 'AI catalogs certify statements, not English class claims;'
new = 'AI catalogs certify statements, not English class claims; ECCC 2026 sweep and proof benchmarks have no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 15, parts 2-3: ECCC sweep and proof benchmarks (2026-11-28)

ECCC 2026 reports after 20 Nov (TR26-347, -344, -341, -340, -339, -332, -331,
-325): zero receipts; ETH refutation only; the 1-o(1) terms are sorting/PSM
parameters, not the ell-gap; common-information NP-hardness is conditional.

Proof benchmark libraries (TPTP, SMT-LIB, Mizar, Isabelle AFP, Cook-Levin
tracker, Fortnow's vacuous-proof post): Cook-Levin formalized in Coq and
Isabelle; Lean incomplete; the advertised Coq P!=NP proof was vacuous. No
terminal receipt, no explicit NP-verifiable A.

Both: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
