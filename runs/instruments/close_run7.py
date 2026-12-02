from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
old = 'an actual witness-extraction algorithm for x in L without a witness, or an NP-verifiable A derived from a cryptographic primitive with a receipt"]\n  ]));'
new = 'an actual witness-extraction algorithm for x in L without a witness, or an NP-verifiable A derived from a cryptographic primitive with a receipt"],\n' + \
 '    ["Information theory / statistics (Shannon rate-distortion; property testing; Stein/Chernoff-Stein; O2P range avoidance; ECCC TR26-052; Pich-Santhanam; Topological Collapse claim)","rate/distortion and hypothesis-testing exponents are statistical machinery; property testing is a query tradeoff, not the ell-gap; O2P witness is input-oblivious and lands in P/poly; the Topological Collapse claim has no validated dichotomy","no set A; no ell-gap realization; no validated crossing","an explicit input-dependent NP-verifiable A, an adaptive reduction closing the gap, or an unrelativized crossing"],\n' + \
 '    ["Optimization / convex geometry (Lipton-Young min-max; Barak-Steurer SOS/SDP; Efficient Adversaries CCC 2026; OPS magnification; Chen et al locality; Karmarkar interior point; Lovasz theta)","min-max/LP gives existence with Sigma_2^P verification; SOS/SDP gives PSD Gram certificates with proof degree l, not sample size; LP/SDP solve over reals, not finite NP-verifiable Boolean sets","no NP-verifiable A; no ell-gap; no crossing; Condition 2 remains an assumption","an explicit poly(n) A satisfying Condition 2 with an NP verifier, or a realized sampling gap"]\n  ]));'
print('html', old in s)
s = s.replace(old, new, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old2 = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability/learning/crypto originals = no NP-verifiable A; WE silent on x in L without witness; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
new2 = 'IMPORTS: certs per-instance; formalization statements only; no Boolean bridge; no claim survives; pseudorandomness/coding/quantum/communication/computability/learning/crypto/info/optimization = no NP-verifiable A; WE silent on x in L without witness; GCT occurrence CLOSED, multiplicity OPEN. Fig 2 :31 — receipts cover arrangement only.'
print('svg', old2 in v)
v = v.replace(old2, new2, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 7: cryptography, information theory, optimization (2026-11-28)

Cryptography originals: Goldreich-Levin decodes a full witness from a
1/2+epsilon inner-product predictor (not a half-Levin step); witness encryption
is explicitly silent for x in L without a witness — the residual case.
Obfuscation/ZK are hiding or impossibility results. No A, no crossing.

Information theory / statistics: rate-distortion, property testing and
hypothesis-testing exponents are statistical/query machinery; the O2P range-
avoidance witness is input-oblivious and lands in P/poly; the Topological
Collapse claim lacks a validated dichotomy. No A, no ell-gap, no crossing.

Optimization / convex geometry: Lipton-Young min-max gives existence with
Sigma_2^P verification; SOS/SDP gives PSD Gram certificates with proof degree,
not sample size; LP/SDP solve over reals, not finite NP-verifiable sets.
Efficient Adversaries Condition 2 remains an assumption. No A, no crossing.

Reversers named for each; none found. Circle unchanged; no receipt.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
