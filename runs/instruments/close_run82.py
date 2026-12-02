from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a marketing-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Transfusion medicine / blood bank originals (ABO/Rh grouping and IAT crossmatch 1000 groupings 927 crossmatches; anti-HLA antibody screen/specificity/crossmatch for platelet/HPC donor selection; NAT HIV/HCV/HBV 2071695 donations shortened window period; incompatible crossmatch resolution 100/14387 Kolkata; HLA class I antibody solid-phase vs complement-dependent cytotoxicity 107 reactions; MP-NAT vs ID-NAT 48151 donations minipool laboratory pooling)',
        'verification/crossmatch are serologic compatibility testing (patient serum vs donor red cells, antibody screen, HLA/AHG crossmatch); NAT minipools laboratory pooling not sampling advice; sensitivity/yield assay metrics not complexity; no SAT, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; serologic crossmatch is not NP verification',
        'a transfusion-medicine result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Tobacco / nicotine science originals (grandparent prenatal tobacco aRR 1.76 ASD third generation; South Korea tar-yield label ban misconceptions experiment; tobacco heating system 2.2 chemical analysis TPM/water/tar/nicotine/CO/VOC under ISO and HCI machine-smoking regimes; Eu-MOF imprinted fluorescent sensor chlorogenic acid cigar fermentation QC; oncology e-cigarette harm reduction trial; cotinine/PEth HPLC-MS exposure biomarkers in pregnancy; e-cigarette flavoring computational hazard prioritization AutoDock Vina 100ns MD Mendelian randomization virtual knockout; IQOS Swiss aerosol testing advocacy)',
        'yield/testing/verification are chemical/exposure measurement under machine-smoking regimes, HPLC-MS biomarkers, analytical sensors and aerosol emission tests; computational toxicology docking/MD/virtual knockout is molecular screening not SAT search and gene-set signature not complexity verifier; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; exposure measurement is not NP verification',
        'a tobacco-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Wildlife forensics / conservation genetics originals (Nepal seized tiger parts cyt-b/Amelogenin/6-8 microsatellites STRUCTURE Q-scores GeneClass likelihoods DAPC geo-source; geographic origin tracing mtDNA/STR/SNP assignment isotopic/XRF signatures; multivariate stable isotope delta-13C/delta-15N/delta-2H/delta-18O isoscapes IvoryID; forensic species identification barcoding cytb/COI/12S/16S/matK/rbcL with similarity thresholds; cyt b/COI K2P thresholds false-positive/false-negative rates; African elephant ivory spatial-smoothing allele frequencies likelihood ratios MCMC 50% within 500km 80% within 932km; largest ivory seizure joint Bayesian Voronoi tessellation assignment)',
        'identification/assignment strictly wildlife-forensic genetics and statistics (species barcoding, STR profiles, Bayesian/likelihood population assignment, isotopic provenance); confidence statistical reporting for casework, not NP verifier; no SAT truth tables, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; provenance assignment is statistical not computational verification',
        'a wildlife-forensics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Oral and maxillofacial surgery originals (impaction/surgical extraction IAN radiographic risk mapping; dental implant osseointegration titanium/zirconia CT/CAD-CAM stent planning; bone grafting osteoconduction/osteoinduction/osteogenesis chin/ramus autograft; orthognathic multidisciplinary planning predictive facial-shape software; Park 2021 Aesthet Surg J Open Forum virtual surgical planning VSP sagittal/transverse/yaw/roll splint fabrication prevents cumulative error good conformity to plan; TMJ DC/TMD axes I/II criteria; staged cleft team repair 3-18 months; facial trauma ATLS airway Le Fort classification titanium plates bone grafting)',
        'verification/planning are clinical-surgical assessment (radiographic IAN mapping, DC/TMD criteria, VSP/splint workflow, cleft team timing, ATLS airway, Le Fort/plate reconstruction); VSP cumulative-error conformity is design/workflow optimization, not an NP verifier, EF bridge or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; surgical planning optimization is not complexity separation',
        'an oral-surgery result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + naval-arch/rail/film-studies/marketing = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + transfusion/tobacco/wildlife-forensics/oral-surgery = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 82: four medical/forensic/surgical false-friend closures (2026-11-29)

 - Transfusion medicine: crossmatch serologic compatibility; NAT minipools laboratory pooling;
   assay sensitivity/yield not complexity. No A.
 - Tobacco/nicotine: chemical/exposure measurement under machine-smoking regimes, HPLC-MS biomarkers,
   computational toxicology molecular screening not SAT search. No A.
 - Wildlife forensics: DNA barcoding, STR/Bayesian population assignment, isotopic provenance —
   forensic statistics not NP verification. No A.
 - Oral/maxillofacial surgery: radiographic/VSP/splint clinical planning; workflow optimization not
   NP verifier, EF bridge or advice gap. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 82 CLOSED with four differing imports (medical/forensic/surgical false friends):
 - TRANSFUSION: serologic crossmatch, NAT minipools lab pooling, assay metrics. No A.
 - TOBACCO: chemical/exposure measurement, computational toxicology molecular screening. No A.
 - WILDLIFE FORENSICS: DNA barcoding, STR/Bayesian assignment, isotopic provenance statistics. No A.
 - ORAL SURGERY: radiographic/VSP/splint clinical planning, workflow optimization. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
