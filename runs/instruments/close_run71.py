from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a music-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2  # after closing quote and ]
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Horology / timekeeping closure (agent returned FRONTIER sources, not horology originals: Pich-Santhanam feasible anticheckers assumption and MinMax/APC_1 counting; BPP/samp proper subset P/poly; quantum sampled-advice error gap O(sqrt(log m/m)) arXiv 2610.03377; SampBPP/poly not equal SampBPP/rpoly 2302.10332; quantale-weakness P!=NP claim 2510.08814 unvetted; SAT-exhaustive-search flaw 2312.02071; constructive separations 2203.14379)',
        'agent returned frontier sources rather than pendulum/quartz/atomic-clock originals; the only P!=NP claim (quantale-weakness 2510.08814) is an unvetted preprint with no explicit NP-verifiable A and no ell-gap — DEMOTED as pseudo-receipt per run 53; a second claimed proof is documented as flawed; advice separations are BPP/samp vs P/poly or quantum/classical, not the ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frontier sources conditional/unvetted',
        'a horology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Perfumery / fragrance chemistry originals (IFRA Standards limit calculations/certificate of conformity; top/middle/base notes by volatility/evaporation; olfactory receptor combinatorial coding ~400 GPCRs Nature 2023; GC-MS gold-standard substance identification; essential-oil steam distillation/cold pressing; Stevens power law smell exponent 0.6; IFRA safe-use risk-management limits)',
        'identification/testing = analytical-chemistry substance identification, sensory threshold/intensity measurement and IFRA conformity limit calculations; combinatorial odor coding (combinations/permutations of receptors) is descriptive and conditional, not SAT truth tables; no set A, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; odor combinatorics are descriptive only',
        'a perfumery result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Physical security / locksmithing originals (pin tumbler shear-line key fit; rekeying reverses accepted key; combination dial codes; biometric one-to-one template matching with FAR/FRR/EER statistical rates; tamper-evident security seals with empirical defeat rates; ISO/IEC 27001:2022 Annex A 93 controls; master keying Generic-Type to bitting reverse derivation; MKS NP-hardness and P-to-NP transition between variants; SAT/CNF master-key encodings)',
        'sharpest false friend: a genuine P-to-NP transition BETWEEN MASTER-KEY-SYSTEM VARIANTS and MKS NP-hardness — domain-internal variant classification, not Boolean P vs NP; SAT/CNF encodings are solver inputs, not an antichecker A; FAR/FRR/EER statistical rates are not verifier soundness/completeness; in-domain reversers (rekeying, Generic-Type to bitting) are physical workflows',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MKS transition is between locksmithing variants',
        'a physical-security result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Fire protection / fire safety engineering originals (NIST Advanced Fire Modeling AHJ performance-based code approval with FDS/Smokeview; confluent-flow evacuation in polygons NP-complete; building evacuation with shared information BEPSI NP-hard arXiv; voxel egress NP-hard; FDS Technical Reference Guide V&V under ASTM E1355; verification = correctness of solution of governing equations, not equation appropriateness; NIST fire-model V&V/uncertainty QA)',
        'genuine domain-internal NP-hardness (egress/confluent flow, BEPSI, voxel guidance) runs FORWARD from engineering optimization into NP-hard and is conditional on model assumptions; verification/design = AHJ code compliance and ASTM E1355 numerical V&V, not formal Cook-NP verification; no reverse reduction or set A',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; engineering NP-hardness is domain-internal',
        'a fire-protection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + organic-chem/fluid-dynamics/geology/music-theory = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + horology/perfume/physical-security/fire-protection = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 71: four metrology/sensory/security/safety false-friend closures (2026-11-29)

 - Horology: agent returned frontier sources; quantale-weakness P!=NP preprint 2510.08814
   unvetted and DEMOTED as pseudo-receipt (run 53 rule); another claimed proof flawed;
   advice separations not the ell-gap. No A.
 - Perfumery: IFRA conformity, GC-MS identification, combinatorial odor coding descriptive.
   No A.
 - Physical security: MKS NP-hardness and P-to-NP transition BETWEEN LOCKSMITHING VARIANTS,
   not Boolean P vs NP; SAT/CNF encodings solver inputs; FAR/FRR statistical rates; in-domain
   reversers (rekeying, Generic-Type to bitting) physical workflows. No A.
 - Fire protection: egress/BEPSI NP-hardness domain-internal and forward; verification ASTM
   E1355 numerical V&V, not formal verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 71 CLOSED with four differing imports (metrology/sensory/security/safety false friends):
 - HOROLOGY: frontier sources; quantale-weakness P!=NP claim 2510.08814 unvetted, DEMOTED
   as pseudo-receipt per run 53; advice separations not ell-gap. No A.
 - PERFUMERY: IFRA conformity, GC-MS identification, odor combinatorics descriptive. No A.
 - PHYSICAL SECURITY: MKS NP-hardness/P-to-NP transition between locksmithing variants, not
   Boolean P vs NP; SAT/CNF encodings solver inputs; rekeying physical reverser. No A.
 - FIRE PROTECTION: egress/BEPSI NP-hardness domain-internal forward; ASTM E1355 V&V, not
   formal verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
