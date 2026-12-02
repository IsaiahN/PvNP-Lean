from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
old = '"an opened original reversing any correction, e.g. Feige-Kilian authoring the antichecker theorem or AW stating a VP!=VNP transfer"]\n  ]));'
new = '"an opened original reversing any correction, e.g. Feige-Kilian authoring the antichecker theorem or AW stating a VP!=VNP transfer"],\n    ["Pseudorandomness / extractors (Trevisan weak designs; Guruswami-Umans-Vadhan condensers; Reingold-Shaltiel-Wigderson; Umans hitting sets; Vadhan survey; Lipton-Young original; Pich 2022)","explicit extractors, condensers and hitting-set generators; closest polylog-vs-linear is a seed/output tradeoff, not the ell-gap; Lipton-Young antichecker verification is Sigma_2^P, not NP","no explicit NP-verifiable set A; no ell/polylog ell vs O ell realization","an explicit extractor/condenser construction that is NP-verifiable as an antichecker set A or realizes the sampling gap"],\n    ["Coding / LTC / PCP closure (Annals 2026 c^3-LTC; left-right Cayley complexes; Error Correction Zoo; univariate sumcheck; Thaler sum-check; PCP soundness)","explicit constant-rate/distance/locality LTCs exist; local self-correction and witness-preserving reductions are generic extraction patterns","no explicit NO-instance set A; witness step is codeword recovery, not residual-specific","a residual-specific witness-extraction step converting LTC self-correction into the half-Levin antichecker extraction"],\n    ["Quantum complexity (MIP*=RE; Raz-Tal oracle BQP not in PH; quantum PCP; QCPH random-oracle separations; Aaronson-WoT commentary)","non-relativizing at computability level (RE) or oracle-relative; quantum PCP open; target is halting/correlation sets, not SAT","no crossing to classical Boolean P vs NP; no explicit antichecker","an unrelativized classical consequence or conversion of a quantum separation into an NP-verifiable NO-instance"]\n  ]));'
print('html ledger', old in s)
s = s.replace(old, new, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old2 = 'IMPORTS: SAT certificates are per-instance receipts; formalization libraries hold STATEMENTS, not the four premises; monographs give no unconditional proof-to-Boolean-circuit implication (IPS lands at VP!=VNP). Fig 2 :31 — receipts cover arrangement only.'
new2 = 'IMPORTS: SAT certs = per-instance; formalization = statements only; monographs = no proof-to-Boolean bridge; refereeing = no claim survives; pseudorandomness/coding/quantum = no explicit NP-verifiable A and no classical crossing. Fig 2 :31 — receipts cover arrangement only.'
print('svg footer', old2 in v)
v = v.replace(old2, new2, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 5: three constructive closures (2026-11-28)

Opened because they could plausibly construct the explicit NO-instance A or
realize the sampling gap:

- **Pseudorandomness / extractors** — Trevisan weak designs, Guruswami-Umans-
  Vadhan condensers, Reingold-Shaltiel-Wigderson, Umans hitting sets, Vadhan
  survey, Lipton-Young original, Pich 2022. Explicit extractors and condensers
  exist; the closest polylog-vs-linear phenomenon is a seed/output tradeoff,
  not the ell/polylog(ell) vs O(ell) sampling gap. Lipton-Young antichecker
  verification is Sigma_2^P, not NP. No explicit NP-verifiable A.
- **Coding / LTC / PCP** — Annals 2026 c^3-LTC, left-right Cayley complexes,
  Error Correction Zoo, univariate sumcheck, Thaler sum-check, PCP soundness.
  Explicit locally testable codes exist; local self-correction and witness-
  preserving reductions are generic extraction patterns, not a residual-specific
  half-Levin extraction and not an explicit NO-instance set A.
- **Quantum complexity** — MIP*=RE, Raz-Tal oracle BQP not in PH, quantum PCP,
  QCPH random-oracle separations. Results are computability-level (RE) or
  oracle-relative; quantum PCP is open; targets are halting and correlation
  sets, not SAT. No crossing to classical Boolean P vs NP.

Reversers: an explicit NP-verifiable antichecker construction from any of these
closures; a residual-specific witness step; or an unrelativized classical
consequence. None found. Circle unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
