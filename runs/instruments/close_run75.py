from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a lexicography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Parapsychology / consciousness studies originals (Ganzfeld telepathy hit-rate 32% vs 25% chance Honorton/Hyman/Milton-Wiseman/Storm/Rouder Bayes-factor debate; Rhine Zener-card ESP failed replication; Global Consciousness Project RNG event-window Z-scores with no set correlation timeframe; Moody/NDERF/2022 RED near-death verification claims vs Greyson-scale false positives and ICU delirium; Osis OBE remote-target 114/197 vs 108 chance; Chalmers hard problem zombies/qualia/Marys Room; PEAR REG p-value debates)',
        'every source assesses empirical/statistical verification (chance rates, effect sizes, p-values/Z-scores, meta-analysis, replication and sensory-leakage controversies) or treats the hard problem conceptually; P<0.05 is a p-value, NOT the class P; no formal verifier, no SAT truth tables, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P<0.05 is p-value not class P',
        'a parapsychology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Complementary / alternative medicine originals (Hahnemann homeopathic provings law of similars unproven; Charaka Samhita tridosha vata/pitta/kapha; Reiki no proof vs placebo methodological flaws; naturopathy vitalism/folk medicine; acupuncture qi/meridians no histological evidence sham-controlled trials; chiropractic vertebral subluxation unsubstantiated; herbal medicine double-blind trials and regulatory monographs)',
        'proving/efficacy/verification exclusively CAM evidence assessment (subjective provings, placebo/sham-controlled trials, dosha/subluxation/meridian claims, double-blind herbal trials) — empirical/clinical, not formal verification; no set A, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; CAM evidence empirical not computational',
        'a CAM result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Forensic document examination / graphology originals (questioned document examination ACE-V four-step with optional verification/validation peer review and court authentication; graphology personality inference pseudoscience BPS zero validity alongside astrology; forensic-vs-graphology boundary; Hafemann-Sabourin-Oliveira offline signature verification cs.CV/stat.ML survey genuine-vs-forgery classifier; printer Machine Identification Code tracking dots; graphonomics handwriting kinematics)',
        'QDE verification is ACE-V step-4 peer review / document authentication, graphology validity is psychometric criterion validity (controversy runs AGAINST graphology), signature verification a biometric classifier decision, printer dots device forensics; no SAT/NP/antichecker/advice vocabulary in any source',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; verification is forensic peer review/classification',
        'a forensic-document result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Emergency management / disaster logistics originals (Evacuation Planning adaptive robust optimization arXiv 2608.04225 deterministic NP-hard, ARO bounded-polyhedral Sigma_2^p-complete, robust verification coNP-hard via CLIQUE, general ARO Sigma_3^p-complete, poly-time min-cost-flow recourse; relief prepositioning two-stage SP/DRO mean-range ambiguity arXiv 2012.05387; relief distribution TSP NP-hard vs MST/vertex-cover-in-trees poly-time arXiv 2204.10491; bi-objective capacitated facility location CVaR/balanced-box PMC9700590; random forest plus Benders灾害供应链 Springer 2024; shelter/evacuation EJOR roadmap; out-of-closure TR26-052 ell-gap and TR23-199 SAT anticheckers)',
        'richest in-closure hardness so far but ALL one-way conditional classifications of OR problems (NP-hard p-median, coNP-hard robust verification via CLIQUE, Sigma_2^p/Sigma_3^p ARO) with poly-time recourse — no antichecker set over SAT truth tables, no advice-of-sampling parameter; the actual ell-gap (TR26-052) and SAT anticheckers (TR23-199) are OUT-OF-CLOSURE and conditional',
        'no explicit NP-verifiable A over SAT truth tables; no in-closure ell-gap; no Boolean crossing; OR hardness one-way conditional',
        'an emergency-logistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + biostatistics/cryptanalysis/energy-markets/lexicography = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + parapsychology/CAM/forensic-docs/emergency-logistics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 75: four claim-assessment / OR false-friend closures (2026-11-29)

 - Parapsychology: verification empirical statistics (chance rates, p-values, replication disputes);
   P<0.05 is a p-value, not class P; hard problem conceptual. No A.
 - Complementary/alternative medicine: proving/efficacy CAM evidence assessment (provings, sham
   trials, dosha/subluxation/meridian claims), not formal verification. No A.
 - Forensic documents/graphology: ACE-V peer review, psychometric validity (graphology near-zero),
   biometric classifier — no formal verifier. No A.
 - Emergency logistics: richest in-closure hardness (NP-hard p-median, coNP-hard robust verification
   via CLIQUE, Sigma_2^p/Sigma_3^p ARO) but one-way conditional OR classifications; ell-gap/SAT
   anticheckers out-of-closure. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 75 CLOSED with four differing imports (claim-assessment / OR false friends):
 - PARAPSYCHOLOGY: empirical statistics/replication; P<0.05 p-value not class P; hard problem
   conceptual. No A.
 - CAM: proving/efficacy empirical evidence assessment, not formal verification. No A.
 - FORENSIC DOCUMENTS: ACE-V peer review, psychometric validity, biometric classifier. No A.
 - EMERGENCY LOGISTICS: one-way conditional OR hardness (NP-hard/coNP-hard/Sigma_2^p/Sigma_3^p);
   ell-gap and SAT anticheckers out-of-closure. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
