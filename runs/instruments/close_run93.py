from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a sonar result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Nuclear medicine / radiopharmaceuticals originals (radiopharmaceutical diagnostic/therapeutic tracers Tc-99m SPECT F-18 PET; PET beta-plus decay positron-electron annihilation coincidence detection two opposite gamma rays; gamma camera NaI(Tl)/PMT/collimator count-density image formation; SPECT OSEM/MLEM/CT attenuation correction Jaszczak phantom QA; Sgouros MIRD dosimetry D(rT<-rS)=A(rS)S(rT<-rS) time-integrated activity; Tc-99m generator Mo-99/molybdate alumina column elution radiolabeling; Luo Zhou superiorization EM SPECT constrained optimization no efficient algorithm due to large scale no NP-completeness receipt conditional; Stephan 2026 Ga-68/Lu-177 FAPi validation RCP>95% RCY>80% radio-HPLC dual TLC endotoxin filter integrity ICH Q2/EANM)',
        'verification/quality control are radiopharmaceutical release QA (radiochemical purity, TLC/HPLC, endotoxin, phantom tests), not polynomial-time witness checking; SPECT/PET reconstruction inverse-problem intractability conditional with no NP-hardness receipt; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; tomographic inverse hardness conditional without receipt',
        'a nuclear-medicine result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Forensic linguistics / authorship attribution originals (stylometry literature review authorship identification vs verification same-source question no coherent probabilistic procedure for probative value Daubert falsifiability/known error rate; text-linguistic authorship verification validate match not identify author short extortion letters; PLOS 2013 function-word MDA/SVM leave-one-out Federalist Papers/Hebrews limitations collaboration small corpora corpus-dependent features; Because the computer said so computational AA critique black box unable to deliver viable forensic evidence; Karvounakis domestic terrorism Specific Impostors n-gram variation of General Impostors; Barcelona-Cambrils attack recordings pragmatic/discourse analysis no linguistic expert at trial; Delta vs n-gram tracing very short texts robustness; Halle lone-actor manifesto qualitative forensic text analysis)',
        'verification/attribution are same-source authorship determination (questioned vs known text) with likelihood ratios/error-rate/admissibility debates; empirical stylometry not NP certificate verification; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; stylometric verification is forensic not complexity',
        'a forensic-linguistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Waste management / circular economy originals (waste hierarchy five-step priority prevention/reuse/recycling; materials recovery facility MRF magnets eddy-current separators optical/infrared polymer ID robots; anaerobic digestion microorganisms absence oxygen biogas/digestate process complexity temperature OLR pH SRT single vs multi-stage engineering; life cycle assessment ISO 14040/14044 dataset optimization/parametric sensitivity scenario optimization not SAT; extended producer responsibility full lifecycle environmental cost internalization take-back; leachate landfill contaminated liquid groundwater protection leachate unrelated to ell advice symbol; incineration waste-to-energy 850C/2s flue gas rule thermal engineering; waste characterisation waste audit EWC codes sample quartering tonne to 250kg empirical physical sampling)',
        'verification/recovery are waste-stream measurement/audit and material/energy recovery; leachate unrelated to ell; LCA/MRF optimization engineering decision-support not over Boolean truth tables; no SAT/NP/advice terms in sources',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; waste audit sampling is physical not advice-of-sampling',
        'a waste-management result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Controlled-environment agriculture / hydroponics originals (NFT nutrient film technique EC/pH/dissolved oxygen/temperature crop monitoring conditional on crop/growth stage/system; vertical farming dynamic setpoint optimization light intensity/spectrum/pattern/daylength CO2/temp/humidity airflow water/nutrients 12% lighting saving modelled not measured canopy gain; hydroponic multi-element sensors ML interpretation realtime solution composition conditional precipitation/complexation equilibria; soilless DWC/NFT substrates sensors automation outperforms manual conditional system scale; plant factories LED spectra photoperiod CO2 humidity fertigation multi-objective energy-yield models future; VF photobiology demand-side energy management conditional crop lighting regimes; nutrient sensing monitoring control delivered-dose verification sensor validation sensing-monitoring-decision-actuation-verification loop conditional calibration/drift/matrix effects; VF warns sensor reliance misses microclimates)',
        'verification/monitoring are crop-system measurement (EC/pH/DO/ISE sensing, calibration, delivered-dose feedback, environmental monitoring) not NP witness verification; optimization conditional on crop models/sensor validity/energy prices; no SAT truth tables or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; crop feedback verification is not NP verification',
        'a hydroponics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + toxicology/pesticides/molecular-diagnostics/sonar = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + nuclear-medicine/forensic-linguistics/waste/CEA-hydroponics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 93: four medical/forensic/environment/agriculture false-friend closures (2026-11-29)

 - Nuclear medicine: radiopharmaceutical release QA and tomographic inverse reconstruction; intractability
   conditional without NP receipt. No A.
 - Forensic linguistics: same-source authorship determination with Daubert/error-rate debates; stylometry
   empirical not NP certificate checking. No A.
 - Waste management: waste audit/material recovery; leachate unrelated to ell, LCA/MRF optimization
   engineering not SAT. No A.
 - CEA/hydroponics: EC/pH/DO crop feedback, delivered-dose verification; optimization conditional crop
   models/sensors/energy prices. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 93 CLOSED with four differing imports (medical/forensic/environment/agriculture false friends):
 - NUCLEAR MEDICINE: radiopharmaceutical QA, tomographic inverse reconstruction conditional no NP receipt.
   No A.
 - FORENSIC LINGUISTICS: same-source authorship determination, stylometry empirical. No A.
 - WASTE MANAGEMENT: waste audit/material recovery; leachate not ell, optimization engineering. No A.
 - CEA/HYDROPONICS: crop feedback/delivered-dose verification, conditional optimization. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
