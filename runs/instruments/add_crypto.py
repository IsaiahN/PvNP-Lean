from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = '"an actual adaptive NP/gap-to-GapLearn reduction evading coAM, or an NP-verifiable A derived from hard-core sets"]\n  ]));'
row = '"an actual adaptive NP/gap-to-GapLearn reduction evading coAM, or an NP-verifiable A derived from hard-core sets"],\n' + \
 '    ["Cryptography originals (Goldreich-Levin 1989; Goldwasser-Micali; GMR 1989 / GMW 1991 ZK; GGSW witness encryption 2013 ePrint 258; Gentry-Lewko-Waters 2014; BGIRSVY obfuscation 2001)","GL decodes a full witness from a 1/2+epsilon inner-product predictor (not a half-Levin step); WE promises correctness with a witness and security only for x NOT in L, and is explicitly SILENT for x in L without a witness; obfuscation/ZK are hiding/impossibility results","no witness-extraction step for the residual; no NP-verifiable A; no P vs NP crossing; WE candidate rests on multilinear maps, not a separation","an actual witness-extraction algorithm for x in L without a witness, or an NP-verifiable A derived from a cryptographic primitive with a receipt"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability/learning originals = no NP-verifiable A; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
new = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability/learning/crypto originals = no NP-verifiable A; WE silent on x in L without witness; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 7, part 3: cryptography originals (2026-11-28)

Opened Goldreich-Levin 1989, Goldwasser-Micali, GMR/GMW zero knowledge,
GGSW witness encryption (ePrint 2013/258 full paper), Gentry-Lewko-Waters
2014, and BGIRSVY obfuscation. GL decodes a full witness from a 1/2+epsilon
inner-product predictor, presuming the predictor — not a half-Levin step for
the residual. Witness encryption promises correctness given a witness and
semantic security ONLY when x is NOT in L; the definition is explicitly silent
when x is in L but the decrypter knows no witness — exactly the residual case.
Obfuscation and ZK are hiding/impossibility results. No source supplies an
NP-verifiable antichecker set A, a witness-extraction step, or a P vs NP crossing.

supplies_witness_step = false, constructs_set_A = false. Reverser: an actual
extraction algorithm for x in L without a witness, or an NP-verifiable A from a
primitive with a receipt. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
