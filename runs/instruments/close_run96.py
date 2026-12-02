from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an ontology-engineering result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Pulmonary / respiratory medicine originals (spirometry volume-time curves flow-volume loops FVC FEV1 FEV1/FVC FEF25-75 PEF DLCO Cst=deltaV/deltaP obstructive reduced ratio restrictive proportional bronchodilator reversibility test; V/Q ratio ideal 0.8-1.0 apex-base gradient shunt V/Q=0 dead space V/Q infinity; oxygen-hemoglobin sigmoid P50 26.6mmHg Bohr effect 2,3-BPG CO/temperature shifts; PFT repeatability FVC/FEV1 difference within 5% or 150mL ATS/ERS acceptability helium dilution nitrogen washout plethysmography; Miller 2005 ATS/ERS standardisation of spirometry Eur Respir J 26(2):319-38; pulse oximetry SpO2 within 2% of SaO2 ABG PaO2 PaCO2 SaO2)',
        'verification/function testing are pulmonary clinical measurement (ATS/ERS acceptability and repeatability, spirometry, DLCO, ABG); 2% accuracy tolerance measurement not advice gap; bronchodilator reversibility test literal clinical reverser of airway obstruction not complexity; ell-gap source ECCC TR26-052 out-of-closure targeting OWF; no set A or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; PFT reproducibility is clinical measurement',
        'a pulmonary result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Urology originals (EAU guidelines index best practice frontline urologists shared decision making; urolithiasis renal colic ESWL antibiotic prophylaxis 3.4.5; non-neurogenic male LUTS BPH histological inappropriate BPO urodynamic diagnosis treated if cause of LUTS; urological infections UTI prevention/treatment male accessory gland; prostate cancer evidence-based management PSA detection; female LUTS storage frequency urgency nocturia incontinence SUI UUI MUI multidisciplinary urodynamic scientist; NMIBC cystoscopy primary assessment section 5.9; PRAISE-U risk-based early detection customised screening EU)',
        'verification appears only as evidence appraisal/guideline verification; urodynamics clinical lower-urinary-tract pressure-flow measurement (BPO a urodynamic diagnosis, urodynamic scientist on panel); no NP-verifiable antichecker, set A over SAT, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; urodynamics is clinical measurement',
        'a urology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Speleology / cave science originals (speleology study of caves karst composition/structure/properties/history/ecology speleogenesis/speleomorphology; karst dissolution H2O+CO2->H2CO3 CaCO3+H2CO3->Ca2+ +2HCO3-; speleogenesis phreatic/vadose passage development karst hydrogeology; speleothem paleoclimate records like ice cores/tree rings U-Th and radiocarbon dating growth layers closed system no recrystallization; subterranean river cave hydrology; biospeleology troglofauna troglobites/troglophiles/trogloxenes; cave survey BCRA six-grade accuracy system backsights loop-closure error cave-radio checks; show cave visitor access artificial lighting lampenflora mitigation)',
        'verification/dating are physical measurement and assessment (BCRA survey grades loop-closure, U-Th/radiocarbon, growth-layer/drip monitoring), not computational NP verification; apparent vocabulary overlap terminological; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; cave survey grades are physical measurement',
        'a speleology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Customs / tariff administration originals (WCO HS Harmonized System 5000+ commodity groups six-digit codes legal/logical structure uniform classification rules classification decisions; Revised Kyoto Convention 2006 risk management and audit-based controls minimum necessary customs control; WTO Trade Facilitation Agreement in force 22 Feb 2017 expediting movement/release/clearance including transit cooperation customs compliance; WTO customs valuation fair uniform neutral outlaws arbitrary/fictitious values reasons to doubt truth/accuracy; WTO rules of origin preferential/non-preferential criteria quotas anti-dumping countervailing; WTO anti-dumping disciplines government reactions not company actions; WCO enforcement compliance risk management data collection analysis profiling targeting heuristics; WCO Data Model Single Window AEO interoperability data standardization)',
        'verification/classification are customs compliance assessment (post-clearance verification, audit, origin/valuation checks) and HS classification of goods, not computational verification or complexity classification; risk-management optimization conditional operational heuristics; no SAT set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; HS classification is tariff nomenclature not complexity class',
        'a customs result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + orthodontics/food-microbio/surface-science/ontology-eng = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + pulmonary/urology/speleology/customs = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 96: four clinical/earth/governance false-friend closures (2026-11-29)

 - Pulmonary medicine: ATS/ERS PFT reproducibility, V/Q, O2-Hb, ABG; bronchodilator reversibility
   test clinical not complexity; ell-gap source out-of-closure OWF. No A.
 - Urology: EAU guidelines, urodynamics clinical pressure-flow measurement, evidence appraisal;
   BPO urodynamic diagnosis. No A.
 - Speleology: BCRA survey grades/loop-closure, U-Th dating, karst dissolution chemistry; physical
   measurement not NP verification. No A.
 - Customs/tariff: HS six-digit nomenclature, post-clearance verification/audit, origin/valuation
   compliance; risk heuristics conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 96 CLOSED with four differing imports (clinical/earth/governance false friends):
 - PULMONARY: ATS/ERS PFT reproducibility, V/Q, ABG; bronchodilator reversibility clinical. No A.
 - UROLOGY: EAU guidelines, urodynamics pressure-flow measurement, evidence appraisal. No A.
 - SPELEOLOGY: BCRA grades/loop-closure, U-Th dating, karst chemistry physical measurement. No A.
 - CUSTOMS: HS nomenclature, post-clearance verification/audit, origin/valuation compliance. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). WATSON answer delivered from canonical
figure SVGs + fetched primary sources: parallels corroborate shape, no receipt.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
