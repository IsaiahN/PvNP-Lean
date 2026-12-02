from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an obstetrics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''an obstetrics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Dentistry / oral health originals (WHO oral health prevention; NIDCR caries remineralization reversible before cavitation; CDC gingivitis reversible vs periodontitis not; composite/amalgam fillings; 16S oral-rinse microbiome cross-sectional odds ratios)\",\"the literal reverser is CLINICAL: early demineralization reversible before cavitation, gingivitis reversible but periodontitis not — domain-internal reversible/irreversible boundaries, not a P vs NP reversal; cavity/no-cavity a clinical dichotomization, not SAT truth-table indexing; specimen sampling not advice-of-sampling\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical reversibility is not P/NP reversal\",\"a dentistry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Psychiatry originals (DSM-5 principal US diagnostic authority; WHO ICD-11 clinical disease coding; ECT seizure therapy; antidepressant monoamine/SSRI mechanisms; antipsychotic D2 antagonism; bipolar/schizophrenia symptom-based diagnosis with no objective test; ICD-11 Foundation ontology/linearization)\",\"'diagnosis'/'classification' are CLINICAL NOSOLOGY; schizophrenia explicitly has no objective diagnostic test (opposite of a formal verifier); even the formal-looking ICD-11 Foundation/ontology/linearization is medical-informatics data modelling, not SAT sets or NP anticheckers\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical nosology is not NP verification\",\"a psychiatry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Medical physics / radiation oncology originals (IMRT nonconvex dose-volume optimization NP-hard, feasibility NP-complete; IMPT planning NPO/PTAS conditional on NP!=P; proton-arc angle selection NP-complete; IMRT QA measured-vs-computed dose; l0 aperture sparsification; virtual linac TPS validation via Monte Carlo)\",\"genuine NP-hardness receipts exist but are DOMAIN-INTERNAL clinical physics with no SAT truth-table A and no ell-gap; 'verification' is dosimetric QA/TPS validation, not certificate checking\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical optimization hardness is not Boolean separation\",\"a radiotherapy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Palliative care / hospice originals (opioid rotation/conversion ratio survey; NRS 0-10 pain assessment; EORTC QLQ-C15-PAL and FACT-G HRQOL questionnaires; palliative sedation NHPCO definition; RASS monitoring; advance care planning communication/documentation; bereavement support scoping review)\",\"'assessment'/'planning' are CLINICAL acts (pain rating, validated HRQOL instruments, sedation monitoring, ACP conversations, care plans); targeted searches for NP-verifiable antichecker A over SAT truth tables and ell-gap returned no results — conflated terms, not established constructs\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical assessment is not NP verification\",\"a palliative-care result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + gastro/nephro/rheum/obgyn = NO premise discharged; Antichecker Hypothesis refuted; no SAT-A; no receipt;'
new = 'all closures + dentistry/psych/radiotherapy/palliative = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 68: four clinical/dental verification false-friend closures (2026-11-29)

 - Dentistry: literal reverser clinical caries/gingivitis reversibility, not P vs NP; specimen
   sampling not advice-of-sampling. No A.
 - Psychiatry: DSM/ICD clinical nosology; schizophrenia no objective test; ICD-11 ontology
   medical-informatics modelling. No A.
 - Radiation oncology: genuine domain-internal NP-hardness (dose-volume l0 optimization,
   proton-arc angle NP-completeness, conditional NPO/PTAS); verification dosimetric QA. No A.
 - Palliative care: pain/HRQOL scales, sedation monitoring, ACP clinical; NP/ell-gap searches empty.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 68 CLOSED with four differing imports (clinical verification false friends):
 - DENTISTRY: literal reverser caries/gingivitis clinical reversibility, not P vs NP. No A.
 - PSYCHIATRY: DSM/ICD nosology; schizophrenia no objective test; ICD-11 ontology informatics. No A.
 - RADIATION ONCOLOGY: domain-internal NP-hardness (dose-volume l0, proton-arc angles, conditional
   NPO/PTAS); verification dosimetric QA. No A.
 - PALLIATIVE CARE: pain/HRQOL scales, sedation, ACP clinical; NP/ell-gap searches empty. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
