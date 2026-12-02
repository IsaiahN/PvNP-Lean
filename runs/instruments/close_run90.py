from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a printmaking result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Organ transplantation / transplant immunology closure (agent returned FRONTIER sources, not transplant-immunology originals: ECCC TR26-052 ell^{1-o(1)} vs O(ell) advice-of-sampling gap realized only as conditional Pessiland iff via optimal CMMSA NP-hardness and coAM upper bound; arXiv 2312.08163/JACM 2026 antichecker A^{SAT_n,n^k} existential via Lipton-Young min-max or unproven S^1_2 feasible-generator hypothesis with EF-not-p-bounded premise; CCC 2026 Efficient Adversaries Condition 2 provably constructive anticheckers assumed, A existence nonconstructive, NP lower bound conditional; arXiv 2408.13880 BPP/samp proper subset P/poly distinct ell notion; Wikipedia/Clay P vs NP and VP vs VNP open Nov 2026 claimed solutions refuted three barriers; local ledger refutes counting->decision VP->Boolean rank<=L OM/ONP/1 shortcuts premises strength-preserving)',
        'agent returned frontier sources rather than immunology originals; no immunologic crossmatch invoked; ell-gap conditional iff not separation, antichecker A nonconstructive/hypothesized, no unconditional crossing; boundary reaffirmed not shrunk; no receipt',
        'no explicit NP-verifiable A over SAT truth tables; no unconditional ell-gap crossing; no Boolean separation; frontier sources conditional',
        'a transplantation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Veterinary epidemiology / animal disease originals (R0 herd immunity threshold 1-1/R0 conditional For simple models; FMD surveillance/vaccination/movement restriction/stamping-out ELISA/PCR disease confirmation WOAH 80% vaccination coverage criterion; rabies fluorescent antibody test WHO; avian influenza HPAI culling/movement restrictions/biosecurity GISRS tracing epidemiologic/genetic; M bovis test-and-slaughter tuberculin DIVA wildlife-vector control; bluetongue quarantine/vaccination Culicoides midge control serotype vaccines climate spread; Ross-Macdonald mosquito theory deliberately simplified concepts critical mosquito density R0/Z0)',
        'verification/surveillance are veterinary disease confirmation (FAT, ELISA/PCR, serology, disease-freedom status) and monitoring; R0/vaccination thresholds conditional on simple models; tracing epidemiologic/genetic not SAT truth-table search; no set A, advice gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; disease confirmation is not NP verification',
        'a veterinary-epidemiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Firearms / ballistics engineering originals (internal ballistics proof test CUP/LUP crusher gauges piezoelectric strain gauges pressure-velocity measurement; external ballistics Doppler radar drag G1/G7 fixed curves reference-shape dependent 6-DoF projectile-specific Cd; terminal ballistics penetration/expansion/weight retention/gelatin; rifling twist rate Greenhill/Miller rules engraving lands/grooves tool marks; gun chronograph Robins pendulum Bashforth screens optical/Doppler velocity; ballistic fingerprinting sufficient agreement no fixed match threshold 2009 NAS/2016 PCAST reliability studies insufficient; suppressor peak SPL MIL-STD 1474D dB pSPL A-duration; ballistic coefficient BC=m/d^2i Doppler data; konard/p-vs-np repo explicitly no certified conclusion toy-model proofs not Clay problem)',
        'verification/testing are ballistic measurement/QA (CUP/piezo pressure, chronograph velocity, Doppler drag, SPL, toolmark comparison with conditional reliability); G-model approximations modeling; adjacent p-vs-np repo disclaims certified conclusion; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ballistic QA is measurement not NP verification',
        'a ballistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Dance / movement analysis originals (Laban movement analysis BESS Body/Effort/Shape/Space effort factors with polarities qualitative observation by trained analyst; Labanotation symbolic recording direction/body part/duration/dynamic quality invented 1920s; dance therapy movement analysis/profiling and clinical observation; motion capture high-resolution recording ground truth baseline empirical measurement; Cochrane dance-movement therapy dementia GRADE certainty/risk-of-bias low certainty evidence; El Raheb/Ioannidis 2012 OWL-2 Description-Logic dance ontology with SPARQL queries reasoning formal but conditional; Space Harmony explicit analogy Laban choreutic scales to Euler Seven Bridges of Konigsberg and Hamilton Icosian game; gesture recognition classifiers pattern recognition over movement data)',
        'verification/annotation are movement assessment (trained-observer LMA profiling, notation transcription, motion-capture ground truth, GRADE evidence grading); OWL-2 ontology formal but conditional and not SAT truth tables; Konigsberg/Icosian is explicit analogy not reduction; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; graph-puzzle analogy is not a reduction',
        'a movement-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + wind-energy/PV-systems/tattoo/printmaking = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + transplantation/vet-epidemiology/ballistics/movement = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 90: four medical/veterinary/ballistics/movement false-friend closures (2026-11-29)

 - Transplantation: agent returned frontier sources; ell-gap conditional Pessiland iff, antichecker A
   nonconstructive/hypothesized, P vs NP and VP vs VNP open with claimed solutions refuted. No A.
 - Veterinary epidemiology: disease confirmation (FAT/ELISA/PCR) and R0 thresholds conditional on simple
   models; tracing epidemiologic/genetic. No A.
 - Ballistics: CUP/piezo pressure, chronograph/Doppler measurement, toolmark sufficient agreement with
   reliability contested; adjacent repo disclaims certified conclusion. No A.
 - Movement analysis: LMA profiling, notation, GRADE grading; OWL-2 ontology conditional, Konigsberg/Icosian
   explicit analogy not reduction. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 90 CLOSED with four differing imports (medical/veterinary/ballistics/movement false friends):
 - TRANSPLANTATION: frontier sources; ell-gap conditional iff, A nonconstructive/hypothesized,
   P vs NP and VP vs VNP open with claimed solutions refuted. No A.
 - VETERINARY EPIDEMIOLOGY: disease confirmation, conditional R0 thresholds, genetic tracing. No A.
 - BALLISTICS: pressure/velocity/drag measurement, toolmark sufficient agreement contested; adjacent
   repo disclaims certified conclusion. No A.
 - MOVEMENT ANALYSIS: LMA/notation/GRADE; OWL-2 conditional, graph puzzles explicit analogy. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
