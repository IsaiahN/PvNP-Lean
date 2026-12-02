from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a technical-communication result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Intellectual property / patent law originals (MPEP 2141 Graham/PHOSITA/KSR obviousness 2024; 89 FR 14449 burden allocation preponderance; MPEP 2121 prior-art operability presumption; USPTO 103 rejection guidelines step backward into person of ordinary skill; WIPO Alice v CLS Bank 2014 abstract-idea two-step; Markman v Westview 1996 claim construction question of law for judge; ETSI IPR policy FRAND/SEP essentiality database; WIPO PCT ISPE Ch 12 novelty explicit or inherent disclosure no probability)',
        'verification is administrative prior-art/claim assessment with a legal burden standard; PHOSITA is a hypothetical legal person, not a verifier; Alice algorithm is claim subject matter; ETSI declines essentiality verification; literal reverser is procedural (burden shift/examiner steps into PHOSITA shoes), not hardness-to-antichecker-to-separation; no SAT, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; patent reverser procedural not complexity',
        'a patent-law result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Gemology / gemstone science originals (GIA 4Cs International Diamond Grading System color/clarity/cut/carat masterstones 1953; USGS Mohs scratch hardness 1822/specific gravity 16 gem groups; GIA fluorescence/phosphorescence N3 H3 NV SiV defect spectroscopy Winter 2024; lab-grown diamond HPHT/CVD identification with no single cost-effective rapid screen Summer 2024; GIA treatments disclosure bleaching/coating/dyeing/fracture filling/heat/HPHT/irradiation; visible absorption N3 415nm H4 496nm H3 503nm Spring 2015; blue sapphire origin determination inclusions + UV-Vis-NIR + LA-ICP-MS with k-NN selective plotting and inconclusive calls)',
        'identification/verification is gemological laboratory grading/spectroscopy/treatment/origin testing against reference stones; screeners return pass/refer, not a poly-time decision procedure; k-NN statistical classification over reference stones is not an NP verifier; no set A, no ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; gem testing is physical/statistical identification',
        'a gemology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Glaciology / cryosphere originals (Community Firn Model v1.0 2020 firn compaction and gas-age ice-age Delta-age; ice-dammed outburst floods mass/momentum/energy subglacial drainage 2022; Paleochrono-1.1 probabilistic common age model linearized Bayesian least squares near-Gaussian near-linear 2024; Greenland/Antarctic mass balance 1979-2023 11309 Gt 84 percent dynamical 2026; AICC2012 inverse dating Datice 4 ice cores 50 ka; basal sliding surface meltwater 2023; Qinghai-Xizang permafrost active layer 6.3 cm/yr 2012; Arctic sea ice passive microwave -54300 km2/yr 2022)',
        'dating/verification is geochronological and paleoclimate proxy assessment (tie points, Delta-age, layer counting, Datice inverse dating); inverse-modeling difficulty conditional on near-Gaussian PDFs and near-linear least squares, never claimed NP-hard; no set A, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ice-core dating is geochronology not NP verification',
        'a glaciology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Soil science / pedology originals (OSU ANR-81 CEC base saturation summed base+acid cations buffer pH 17.2 meq/100g; FAO WRB 32 Reference Soil Groups 185 qualifiers diagnostic horizons verified by field/lab data; water retention curve theta vs psi van Genuchten/Brooks-Corey/Gaussian process regression Buckingham 1907; SSSA glossary USDA textural triangle texture classes; soils report CEC/pH/organic matter/nutrients agronomic assessment; Hans Jenny 1941 factors of soil formation climate/organisms/relief/parent material/time; Utah State calcareous soil pH buffering vinegar test 15-40 percent lime)',
        'classification is soil taxonomy not complexity class; testing/report is agronomic laboratory assessment; field/lab verification of diagnostic horizons is physical measurement; moisture curve fitting empirical, not the ell advice gap; pedogenesis state-factor model no NO-instance construction; no set A',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; soil taxonomy is not a complexity class',
        'a soil-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d: %s' % (i, f[:80])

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
old = 'all closures + photography/animation/tourism/tech-comm = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + patent-law/gemology/glaciology/soil-science = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 77: four law/mineral/ice/soil false-friend closures (2026-11-29)

 - Patent law: examination prior-art/claim assessment with legal burden shift; PHOSITA hypothetical
   legal person; reverser procedural, not complexity. No A.
 - Gemology: laboratory grading/spectroscopy/treatment/origin testing; k-NN reference classification;
   screeners pass/refer. No A.
 - Glaciology: ice-core dating geochronology; inverse modeling conditional near-Gaussian/near-linear.
   No A.
 - Soil science: WRB taxonomy not complexity class; CEC/pH/fertility agronomic; pedogenesis state
   factors. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 77 CLOSED with four differing imports (law/mineral/ice/soil false friends):
 - PATENT LAW: administrative prior-art/claim assessment; burden-shift reverser procedural. No A.
 - GEMOLOGY: laboratory grading/spectroscopy/origin testing; k-NN classification. No A.
 - GLACIOLOGY: ice-core dating geochronology; inverse modeling conditional. No A.
 - SOIL SCIENCE: WRB taxonomy not complexity class; CEC/pH/pedogenesis agronomic. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text) and L2 index at 11 chips.
Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
""", encoding='utf-8')
print('record appended')
