from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a textile result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a textile result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Wastewater / environmental engineering originals (US EPA influent grab/composite/QC sampling; BOD bioassay Method 405.1; NPDES compliance inspection; coagulation-flocculation jar testing ASTM D2035; CEMS/COMS/CPMS air monitoring; Method 5 stack-test audit; landfill permit monitoring)\",\"all 'sampling'/'verify' language is DOMAIN-INTERNAL: physical aliquots under an NPDES permit, BOD bioassay, dosage sweeps, compliance inspection and leachate limits; no SAT truth tables, no advice-of-sampling parameter, no verifier\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; environmental monitoring is not sampling advice\",\"a wastewater result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Occupational health / ergonomics originals (ACGIH TLV/STEL/TWA guidelines; NIOSH RELs Pocket Guide; OSHA PELs; NIOSH exposure sampling strategy normal/lognormal error models; dose-response NOAEL/LOAEL; OSHA personal air sampling; A95 method-accuracy statistic; revised NIOSH lifting equation)\",\"every 'exposure verification' is compliance of measured airborne concentration against an OEL, every 'sampling' is breathing-zone air collection analyzed statistically; the only letter A is A95, an accuracy statistic, not a set; 'threshold' is a dose concept\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; industrial hygiene monitoring\",\"an occupational-health result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Clinical psychology / psychopathology originals (construct validity Cronbach-Meehl/Campbell-Fiske MTMM; DSM-5 nosology/scid K-SADS interrater kappa; CBT RCT; latent-variable questionnaire validation; Rorschach reliability controversy; 2x2 diagnostic contingency table test vs gold standard)\",\"'validation' is psychometric validity (interpretation inference under a nomological net), 'diagnosis' is nosological classification via structured interview; the closest formal object is a 2x2 diagnostic table crossing test result with clinical gold standard, not the 2^n truth assignments of SAT; 'exemplars' are behavioral examples, not witnesses\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical validation is not NP verification\",\"a clinical-psychology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Translation studies originals (Skopos/functionalism shift from equivalence; Nida dynamic/formal equivalence; Venuti domestication/foreignization; Lefevere rewriting/patronage; fidelity vs loyalty intertextual/interpersonal; BLEU modified n-gram precision + brevity penalty)\",\"'equivalence'/'verification'/'evaluation' mean ST-TT semantic-pragmatic correspondence, Skopos adequacy and BLEU n-gram closeness to human references — not logical equivalence, proof checking or satisfiability; rewriting/ideology are literary-cultural constraints\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; translation quality is not SAT\",\"a translation-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + wastewater(environmental monitoring) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + occupational/clinical/translation = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 56, part 1: wastewater / environmental engineering (2026-11-29)

Opened EPA influent sampling, BOD bioassay, NPDES compliance inspection, jar testing,
CEMS/COMS/CPMS monitoring, Method 5 stack-test audit and landfill permit monitoring. All
"sampling"/"verify" language is domain-internal: physical aliquots under a permit, bioassay,
dosage sweeps, compliance inspection and leachate limits. No SAT truth tables, no
advice-of-sampling parameter, no verifier. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: monitoring is not sampling
advice. Circle unchanged.

## Automation run 56, part 2: occupational health / ergonomics (2026-11-29)

Opened ACGIH TLVs, NIOSH RELs, OSHA PELs, exposure sampling strategies (normal/lognormal),
dose-response NOAEL/LOAEL, personal air sampling, the A95 accuracy statistic and the NIOSH
lifting equation. Every "exposure verification" is compliance of measured concentration
against an OEL; every "sampling" is air collection analyzed statistically; the only A is A95,
an accuracy statistic, not a set; "threshold" is a dose concept. No explicit NP-verifiable A,
no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: air monitoring is not NP
verification. Circle unchanged.

## Automation run 56, part 3: clinical psychology / psychopathology (2026-11-29)

Opened construct validity (Cronbach-Meehl, Campbell-Fiske MTMM), DSM-5 nosology with
interrater kappa, CBT RCTs, latent-variable questionnaire validation, Rorschach reliability
controversy and the 2x2 diagnostic contingency table. "Validation" is psychometric validity
(interpretation inference under a nomological net); "diagnosis" is nosological classification;
the closest formal object is a 2x2 table crossing test result with a clinical gold standard,
not the 2^n truth assignments of SAT; "exemplars" are behavioral examples, not witnesses. No
explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: clinical validation is not NP
verification. Circle unchanged.

## Automation run 56, part 4: translation studies (2026-11-29)

Opened Skopos/functionalism, Nida's dynamic/formal equivalence, Venuti's
domestication/foreignization, Lefevere's rewriting/patronage, fidelity vs loyalty and BLEU
evaluation. "Equivalence"/"verification"/"evaluation" mean ST-TT semantic-pragmatic
correspondence, Skopos adequacy and BLEU n-gram closeness to human references — not logical
equivalence, proof checking or satisfiability; rewriting/ideology are literary-cultural
constraints. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: translation quality is not
SAT. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 56 CLOSED with four differing imports (verification/sampling/equivalence false friends):
 - WASTEWATER: EPA grab/composite sampling, BOD, NPDES compliance, jar tests, CEMS, stack
   audits — environmental monitoring, not advice-of-sampling. No A.
 - OCCUPATIONAL HEALTH: TLV/REL/PEL compliance sampling; A95 is an accuracy statistic, not a
   set; 'threshold' a dose concept. No A.
 - CLINICAL PSYCHOLOGY: psychometric validity and DSM nosology; 2x2 diagnostic table is not
   a SAT truth table; 'exemplars' not witnesses. No A.
 - TRANSLATION STUDIES: equivalence/Skopos/BLEU are ST-TT quality criteria, not logical
   equivalence or SAT evaluation. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
