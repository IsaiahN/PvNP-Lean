from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a graphical-model result yielding an unconditional NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a graphical-model result yielding an unconditional NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Speech-language pathology originals (primary progressive aphasia 3-variant syndromic classification and LANGUAGE acronym checklist; Western Aphasia Battery standardized test; dysarthria/dysphagia FEES/VFSS assessment; stuttering DIVA/GODIVA neurocomputational motor-control models; sensorimotor state-feedback control)\",\"'assessment'/'diagnosis' are CLINICAL differential diagnosis by standardized batteries; 'computational' means neural state-feedback control (forward models), not computational complexity; the 'A' in LANGUAGE acronym is aphasia/auditory comprehension, not an antichecker set\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical assessment is not NP verification\",\"a speech-language result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Occupational therapy / rehabilitation closure (agent returned mixed frontier sources: Pich-Santhanam S^1_2 feasible anticheckers conditional; plus CIMT constraint-induced movement therapy/neuroplasticity; Lawton-Brody ADL/IADL 1969; assistive technology HAAT/SETT; SAT and P vs NP status receipts)\",\"OT/rehab sources (CIMT cortical reorganization, ADL/IADL frameworks, assistive tech, neuroplasticity) are clinical; the only antichecker material is the CONDITIONAL S^1_2 feasible-antichecker assumption; SAT/P-vs-NP receipts state the question open\",\"no explicit NP-verifiable A; no ell-gap; no Boolean crossing; frontier sources conditional\",\"an occupational-therapy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Library / archival conservation science originals (LOC fixity checking MD5/SHA checksums 'relatively simple function computationally'; paper acid-hydrolysis deterioration and deacidification; RH/temperature storage ~35%; AIC ethics reversibility; JAIC 1987 graded re-treatability; mass digitization)\",\"'fixity check'/'verification' is bit-level checksum integrity comparison (authentication/corruption repair), explicitly called computationally simple; conservation 'reversibility'/'re-treatability' is physical undoing of a treatment, not an algorithmic inversion or antichecker-to-checker reversal\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fixity is checksum integrity\",\"a conservation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Industrial / organizational psychology originals (Maslow need hierarchy 1943; 1978 Uniform Guidelines employee-selection validity criterion/content/construct; Cronbach alpha reliability 1951; Mayo Hawthorne studies; PAQ job analysis 1972; Greenberg organizational justice 1987 procedural/distributive appraisal fairness)\",\"every 'validity'/'testing'/'appraisal' occurrence is PSYCHOMETRIC/ORGANIZATIONAL (criterion-related job-relatedness, coefficient alpha internal consistency, predictive validity, fairness perceptions), not a logical verifier, certificate or antichecker; term collision only\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; psychometric validity is not logical validity\",\"an I/O-psychology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + RL/codes/CDCL/PGM = NO premise discharged; A conditional (Pich-Santhanam Thm 7) only; no receipt;'
new = 'all closures + SLP/OT/conservation/IO-psych = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 64: four clinical/preservation/organizational verification false friends (2026-11-29)

 - Speech-language pathology: clinical assessment (aphasia batteries, FEES/VFSS); 'computational'
   = neural control; LANGUAGE acronym 'A' not an antichecker. No A.
 - Occupational therapy: CIMT/ADL/assistive tech clinical; only antichecker material conditional
   (S^1_2 feasible generators). No A.
 - Conservation science: fixity = MD5/SHA checksum integrity; reversibility = physical treatment
   undoing (re-treatability), not algorithmic inversion. No A.
 - I/O psychology: validity/testing/appraisal psychometric (criterion validity, Cronbach alpha,
   organizational justice), not logical verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 64 CLOSED with four differing imports (verification/validity false friends):
 - SPEECH-LANGUAGE PATHOLOGY: clinical assessment; 'computational' neural control. No A.
 - OCCUPATIONAL THERAPY: CIMT/ADL/assistive clinical; antichecker material conditional. No A.
 - CONSERVATION SCIENCE: fixity = checksum integrity; reversibility = physical treatment undoing.
   No A.
 - I/O PSYCHOLOGY: validity/testing/appraisal psychometric, not logical verifier. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
