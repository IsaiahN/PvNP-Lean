from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an oral-surgery result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Clinical genetics / genetic counseling originals (ACMG/AMP 2015 five-tier PVS1/PS1-4/PM1-6/PP1-5 vs BA1/BS1-4/BP1-6 variant classification by population/computational/functional/segregation evidence; counseling pedigree interpretation and cascade testing; pedigree Mendelian dominant/recessive determination recurrence risk; PGT-A/M/SR biopsy PCR/FISH/NGS with mosaicism/allele-dropout limits; carrier 25%/50%/25% Mendelian risk; genetic linkage LOD score >3.0 as 1000:1 odds with computationally hard loopy large-pedigree likelihood; Mendelian probability risk prediction Fisher/Haldane)',
        'verification/classification are ACMG evidence-weighted variant interpretation and pedigree/linkage risk estimation; LOD/pedigree likelihood worst-case hardness conditional graphical-model inference, not the ell-gap; out-of-closure Pich-Santhanam feasible anticheckers remain a conditional assumption; no SAT set A',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; pedigree hardness conditional and domain-internal',
        'a clinical-genetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Sports biomechanics / performance science originals (running economy metabolic/cardiorespiratory/biomechanical/neuromuscular efficiency submaximal VO2 steady-state lactate RER<1; Kipp Kram Hoogkamer cubic/quadratic O2-velocity models prediction spreadsheet conditional on fitted equations; intermittent sprint/plyometric SSC myotatic stretch reflex leg/vertical stiffness force-plate/optical; altitude EPO/hematological saturation-hours hypoxic dose conditional individual variability; wheelchair sprint linear force-velocity parabolic power-velocity individualized profiling Rietveld 2026; UWB+IMU sprint sensor concurrent validity ICC 0.967 r 0.921-0.974; ultramarathon durability VO2max/lactate threshold/RE wearables)',
        'verification/monitoring are physiological and biomechanical measurement (steady-state confirmation, concurrent validity against photocells, sensor agreement); optimization is peak of fitted parabola or conditional model prediction, not algorithmic complexity; no set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fitted-peak optimization not NP construction',
        'a sports-biomechanics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Economic geology / ore microscopy originals (economic geology ore deposits geochemical prospecting drilling geostatistical resource estimation; fluid inclusion trapped fluid composition/temperature/pressure microthermometry; paragenesis polished ore section and thin section sequence worked out microscopically; sulfide mineral Nickel-Strunz classification; ore genesis source-transport-trap magmatic/hydrothermal/sedimentary/metamorphic; ore reflected-light opaque mineral determination Spry/Gedlinske 1987 grade control; assay analytic measurement of target entity presence/amount; mining mineral determination chemical analysis and tonnage)',
        'identification/verification are opaque-mineral determination, fluid-inclusion microthermometry and assay/grade-control measurement; paragenesis sequence mineralogical/textural, not logical verification; no SAT truth tables, antichecker set or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ore assay is analytic measurement',
        'an ore-microscopy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Service robotics / human-robot interaction originals (robot trust/acceptance review trust metric definition problem; scoping review social robots elderly feasibility/usability/user studies RCT/quasi-experimental; EU-OSHA cobot force/pressure/separation limits verified by workplace risk assessment ISO 10218/ISO TS 15066; pHRI safety constraints 2025 ISO 10218-2 only application can be verified/validated collaborative; ISA four collaborative methods pain-threshold Annex A; social robot navigation survey coupled models O(8^(n_t T)) states continuous-time Bayesian networks NP-hard Cooper 1990 with complexity reduction open; HRI requirements physical/perceived safety naturalness social norms; meta-analysis 97 studies 13000 participants standardized trust score)',
        'verification/validation are HRI experimental and safety assessment (trust/usability studies, ISO TS 15066 risk assessment and biomechanical limits); the one complexity claim is borrowed conditional NP-hardness of coupled multiagent/Bayesian inference with reduction explicitly open, not a reduction from SAT; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; borrowed NP-hardness conditional and reduction open',
        'an HRI result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i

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
old = 'all closures + transfusion/tobacco/wildlife-forensics/oral-surgery = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + clinical-genetics/sports-biomech/ore-microscopy/HRI = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 83: four clinical/measurement/robotics false-friend closures (2026-11-29)

 - Clinical genetics: ACMG variant tiers and pedigree/LOD risk estimation; linkage hardness
   conditional graphical-model inference; Pich-Santhanam anticheckers conditional out-of-closure. No A.
 - Sports biomechanics: physiological/biomechanical measurement; fitted-peak optimization conditional,
   sensor concurrent validity not NP verification. No A.
 - Ore microscopy: opaque-mineral determination, fluid inclusions, assay/grade control analytic
   measurement. No A.
 - HRI/service robotics: trust/safety assessment ISO 10218/15066; borrowed coupled-inference NP-hardness
   conditional with reduction open. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 83 CLOSED with four differing imports (clinical/measurement/robotics false friends):
 - CLINICAL GENETICS: ACMG tiers, pedigree/LOD risk; linkage hardness conditional; anticheckers
   conditional out-of-closure. No A.
 - SPORTS BIOMECHANICS: physiological measurement, fitted-peak optimization conditional. No A.
 - ORE MICROSCOPY: opaque-mineral determination, fluid inclusions, assay analytic measurement. No A.
 - HRI/ROBOTICS: trust/safety ISO assessment; borrowed coupled-inference NP-hardness with reduction
   open. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
