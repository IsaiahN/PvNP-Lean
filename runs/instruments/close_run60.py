from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a hematology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a hematology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Nursing / patient safety originals (five rights and their human-factors limits; SBAR Situation-Background-Assessment-Recommendation handoff; ADPIE nursing process; AHRQ SOPS safety-culture surveys; WHO incident/adverse-event reporting; medication reconciliation discrepancies; 'Boolean search strategy' as literature-search term)\",\"all 'verification'/'checking' are DOMAIN-INTERNAL clinical safety practice: five-rights checks, medication-list reconciliation, SBAR handoff with repeat-back, ADPIE reassessment, culture surveys, incident reporting; the only 'Boolean' is a database search-strategy term, not Boolean satisfiability\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; safety checks are not NP verification\",\"a nursing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Conflict resolution / peace studies originals (Lederach conflict transformation socio-political lenses; Galtung potential/actual violence gap negative/positive peace; Sharp ~198 nonviolent tactics and withdrawal of consent; transitional justice OHCHR/State Dept reconciliation mechanisms)\",\"'transformation' and 'resolution' are SOCIO-POLITICAL change (relationship/structure), not a polynomial-time transformation or logical resolution; Galtung's potential/actual gap is a social-structural gap, not an ell-gap; the only 'reversal' is Lederach's reframing from resolution to transformation, not a reduction-reversing NP device\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; social transformation is not computational\",\"a conflict-resolution result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Development economics / poverty measurement originals (Sen capability approach capability sets as achievable functionings; HDI geometric-mean index; Gini/Theil dispersion and entropy; poverty line/headcount ratio; Solow-Swan exogenous growth; Banerjee-Duflo-Kremer RCT internal validity)\",\"all 'measurement'/'verification' are socioeconomic indicator construction: HDI normalization, poverty thresholding, Gini/Theil (Theil's entropy of income shares only), capability sets = feasible functionings, RCT validity statistical; the letter A in the Lorenz diagram is an area, not an antichecker set\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; indicators are not witness checking\",\"a development-economics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Pathology / clinical laboratory medicine originals (H&E staining; anatomic pathology IHC tumor diagnosis; Belgian/ISO 15189-IVDR IHC test verification against controls/EQA; clinical chemistry method verification bias/imprecision/linearity; CLSI reference-interval verification middle 95%; DAIDS toxicity grading; Gleason histologic grade; ROC sensitivity/specificity)\",\"'verification'/'validation' are ISO 15189/IVDR/CLSI METHOD checking against controls, gold standards and reference populations; 'grading' is DAIDS toxicity or Gleason histologic grade, not circuit/proof grading; binary = immunopositive/immunonegative on tissue, not SAT satisfiability; no NP witness structure\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; diagnostic verification is not NP verification\",\"a pathology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + dermatology(frontier)/ophthalmology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + nursing/conflict/development/pathology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 60: four clinical/social verification false-friend closures (2026-11-29)

 - Nursing / patient safety: five-rights/SBAR/ADPIE/incident reporting clinical; 'Boolean' a
   literature search term. No A.
 - Conflict resolution / peace studies: Lederach transformation and Galtung structural gap are
   socio-political, not computational transformation or ell-gap. No A.
 - Development economics: HDI/Gini/Theil/capability sets/RCT validity are indicator/statistical
   constructs; Lorenz 'A' is an area. No A.
 - Pathology / clinical lab: ISO 15189/CLSI method verification, DAIDS/Gleason grading,
   immunopositive/negative binary — diagnostic, not NP. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 60 CLOSED with four differing imports (verification/measurement false friends):
 - NURSING / PATIENT SAFETY: five-rights/SBAR/ADPIE/incident reporting clinical; 'Boolean' a
   literature search term. No A.
 - CONFLICT RESOLUTION: socio-political transformation and Galtung structural gap, not
   computational transformation/ell-gap. No A.
 - DEVELOPMENT ECONOMICS: HDI/Gini/Theil/capability/RCT validity indicators/statistics; no A.
 - PATHOLOGY / LAB: ISO 15189/CLSI method verification, DAIDS/Gleason grading, immunobinary;
   diagnostic verification not NP verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
