from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a leather result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Interpreting studies originals (simultaneous SI and consecutive CI conference interpreting working-memory cognitive-load review Cambridge Handbook 2022 covering 1970s-2010s; lexical decisions spoken vs ASL interpreting effort rises with source-target structural distance Obama inaugural case study 2016; remote vs face-to-face simulated police interviews no significant difference face-to-face/video but audio-remote decrements 2022; remote setting objective accuracy NASA-TLX eye tracking lowest in not co-located 2025; healthcare telephone/video quality framework measures user satisfaction rather than quality 2020; Federal Court Interpreter Certification Examination sight translation/simultaneous/consecutive correct form and content; Frontiers 2023 defines fidelity as source-target equivalence; Nature 2026 automated BLEU/METEOR and neural embeddings correlations about 0.40-0.55 explicitly not near-perfect)',
        'verification/fidelity here is interpreting quality assessment by raters rubrics error/omission microanalysis BLEU/METEOR or neural/LLM metrics, not formal proof verification or witness checking; cognitive-load and accuracy scores are empirical measurements, not SAT truth tables or advice-of-sampling bounds',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fidelity is source-target equivalence scoring',
        'an interpreting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Court reporting / stenography originals (stenotype chorded keyboard roughly phonetic theories StenEd Phoenix Magnum dictionaries scopists/proofreaders realtime verbatim; US House History 1950s stenotype captures sounds not letters translated into Congressional Record; NCRA certification since 1937 test-development validity verifying results of skills exams; NCRA COPE guidelines uncertified transcript may contain errors changing accuracy or meaning backup audio remote reporting; Certified Realtime Captioner 180 wpm 96 percent accuracy no editing; NCRA court reporters certify and testify to accuracy and integrity of record; Registered Professional Reporter 180/200/225 wpm 95 percent accuracy each leg scaled-score WKT; Pitman phonetic shorthand Tironian Notes Bartholomew 1877 Ireland Stenotype CART)',
        'verification/certification here is transcript-accuracy and legal-record assessment (95-96 percent skills-test thresholds, certified vs uncertified drafts, sworn attestation to record integrity, scopist error detection); closest analogue is error detection in a legal transcript, not an NP verifier or antichecker set',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certification is a graded accuracy threshold',
        'a court-reporting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Admiralty / maritime law originals (COLREGs 1972 in force 1977 Part F verification of compliance periodic IMO audits 2013; general average York-Antwerp Rules pro rata loss apportionment after voluntary sacrifice; maritime lien inchoate claim against ship until writ; bill of lading conclusive receipt contract of carriage document of title nemo dat Hague-Visby/Hamburg prima facie evidence; marine insurance hull and machinery total loss only several not joint liability deductibles average adjustment; law of salvage 1989 Convention burden of proof on salvor court determines real danger subjective and objective tests as every situation differs; port state control PSCO inspection against SOLAS/MARPOL/STCW/MLC; LMAA arbitration Lloyds Open Form)',
        'verification/liability here is administrative audit inspection or case-by-case judicial and arbitral fact-finding; salvage explicitly says as every situation differs, the opposite of a uniform truth-table verifier; burden-of-proof and conclusive-evidence are legal categories not computational certificates',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; marine assessment is legal determination',
        'an admiralty result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cryonics / suspended animation / therapeutic hypothermia originals (post cardiac arrest targeted temperature management core temperature probe pulmonary artery catheter gold standard oesophageal/bladder less precise 32-34 C for 24 h passive rewarming about 8 h HACA trial; H2S hydrogen sulfide induced suspended animation mice respiration 120 to under 10 per minute core temperature 37 to 11 C assessed by CBT and behavioral tests; cryopreservation directional freezing and vitrification Rall and Fahy 1985 mouse embryos cooling rate about 100 degrees per second Luyet; VS55 cryoprotectant nanowarming magnetic nanoparticles verified by micro-CT SWIFT GRE MRI Hounsfield units plus alamarBlue histology viability; vitrification and nanowarming rat kidney transplant after up to 100 days at -150 C mean radiodensity 507 HU versus fat 267 HU controlled cooling and warming rates; Mazur two-factor hypothesis 1972 intermediate cooling rates highest survival optimum differs per cell and salt concentration; rewarming rate 0.15 versus 0.25 C per hour guidelines 0.25-0.5 C per hour cerebral performance category)',
        'verification/viability here is physical measurement and imaging-based preservation-quality assessment (core-temperature probing, cooling/warming rates, micro-CT radiodensity, alamarBlue and histology, transplant function); RF nanowarming and controlled rewarming are physical reversals of cooling or vitrification, not complexity-theoretic reversals',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; viability is organismal and physical',
        'a cryonics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + hydraulics/engines/recommenders/leather = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + hydraulics/engines/recommenders/leather + interpreting/court-reporting/admiralty/cryonics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 99: four differing false-friend closures (2026-11-29)

 - Interpreting studies: SI/CI cognitive load, fidelity as source-target equivalence scored by
   raters or BLEU/METEOR/neural metrics, accuracy 0.40-0.55 explicitly not near-perfect. No A.
 - Court reporting / stenography: chorded stenotype, verbatim record, 95-96 percent skills-test
   accuracy, sworn attestation; verification is transcript-accuracy assessment. No A.
 - Admiralty / maritime law: COLREGs Part F audit, general average, salvage burden of proof with
   as every situation differs explicitly case-by-case fact-finding. No A.
 - Cryonics / therapeutic hypothermia: core-temperature probing, controlled-rate cooling,
   vitrification and nanowarming verified by micro-CT radiodensity and viability assays; physical
   reversal not a complexity reversal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 99 CLOSED with four differing imports (interpreting/court-reporting/admiralty/cryonics false friends):
  - INTERPRETING: fidelity is source-target equivalence; automated metrics 0.40-0.55 explicitly
    not near-perfect; cognitive-load empirical measurement. No A.
  - COURT REPORTING: stenotype chords, verbatim record, 95-96 percent accuracy thresholds,
    sworn attestation; verification is transcript-accuracy assessment. No A.
  - ADMIRALTY: COLREGs audit, general average, salvage as every situation differs case-by-case
    fact-finding; the opposite of a uniform truth-table verifier. No A.
  - CRYONICS: core-temperature probing, vitrification/nanowarming verified by micro-CT radiodensity
    and viability; physical reversal of cooling, not a complexity reversal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Integrated into L2 import ledger and static SVG footer. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
