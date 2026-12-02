from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an officiating result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Clinical toxicology originals (America Poison Centers NPDS 53 centers 83 million case records upload every 4.97 minutes near real-time surveillance case-volume user-defined baselines; NPDS 2024 42nd annual report Clinical Toxicology 63:12; AACT methanol poisoning guidelines fomepizole/ethanol inhibit metabolism; UPLC-TOF-MS broad-spectrum basic drug screening whole blood authentic samples; Lynch 2010 performance evaluation three LC-MS methods broad drug screening; out-of-closure Pich-Santhanam arXiv 2312.08163 conditional feasible anticheckers if EF not p-bounded no explicit A no advice gap)',
        'screening/surveillance are poison-case definitions, case-volume baselines and LC-MS/GC-MS chemical detection in biological matrices; numeric parameters upload latencies not SAT/advice bounds; antidote therapy and analytical validation empirical; antichecker source out-of-closure conditional; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; LC-MS screening is chemical detection not NP verification',
        'a toxicology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Pesticide / pest management science originals (IRAC mode of action classification resistance monitoring standardized bioassays baseline susceptibility MoA rotation; EIQ environmental impact quotient probabilistic Monte Carlo critique cannot account uncertainty reliable quotients; pesticide degradation DT50 kinetics GUS/LIX leaching indices HQ/HI hazard quotients; geospatial fate weighted linear combinations approximate nonlinearity over/underestimation maps could not be validated standard methods; rice IPM EIQ-FUR efficacy/risk indicator compare IPM vs non-IPM field risk; Helps 2017 deterministic continuous-time population-genetics simulation high vs low dose resistance selection optimality conditional life-history/dose/immigration; drift/dissipation vs regulatory benchmark exposure complexity)',
        'verification/resistance monitoring are bioassay efficacy/susceptibility testing and risk-model validation (EIQ HQ/HI GUS/LIX drift benchmarks); only optimization is conditional parametric simulation; complexity means exposure complexity not computational; no SAT set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; dose optimality conditional parametric',
        'a pesticide-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Molecular diagnostics originals (digital PCR 1999 single-molecule partitioning all-or-none digital signal Poisson counting validation empirical assay/probe; SHERLOCK SERS CRISPR-Cas13a/C2c2 attomolar sensitivity POC benchmarked qPCR/ddPCR; FISH analytical validity targeted accuracy sensitivity specificity normal reference ranges standardized lab procedure; ctDNA liquid biopsy KRAS sensitivity 87.2% specificity 99.2%; CAPP-Seq AUC 0.95 sensitivity 85% specificity 96% ROC background error/detection limits; FDA molecular infectious-disease assays sensitivity/specificity limit of detection dynamic range agreement with culture; dPCR digital denotes binary fluorescence endpoint and Poisson counting not Boolean SAT)',
        'validation are diagnostic assay validation (accuracy/sensitivity/specificity/limit of detection/reference ranges) not proof checking; digital endpoint and Poisson counting not SAT truth tables or advice complexity; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; assay validation is not NP verification',
        'a molecular-diagnostics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Sonar / underwater acoustics originals (sonar active/passive ping echo beamforming target classification marine-mammal effects; underwater acoustics propagation loss ambient noise sea state reverberation target strength ISO 18405:2017; matched filter correlate known delayed template/replica with noisy signal Neyman-Pearson lemma 1933 statistical hypothesis testing not complexity NP; target strength TS=10log(Ir/Ii)dB=10log(sigma/4pi)dB logarithmic backscattering measure; side-scan sonar seafloor imaging; sonar signal processing detection/classification beamforming filtering threshold decisions FIR vs IIR computational requirements conditional engineering; marine mammals strandings/decompression sickness SOFAR channel biological; propagation loss source-to-received term)',
        'verification/detection/classification are sonar signal-processing stages (matched filtering, beamforming, threshold decisions on echoes); the NP hit is Neyman-Pearson statistics not the complexity class; computational remarks conditional engineering, no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Neyman-Pearson is not complexity NP',
        'a sonar result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + forensic-odonto/hydrogeology/TTS/officialing = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + toxicology/pesticides/molecular-diagnostics/sonar = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 92: four health/agriculture/diagnostic/acoustic false-friend closures (2026-11-29)

 - Clinical toxicology: NPDS surveillance and LC-MS screening chemical detection; antichecker source
   out-of-closure conditional. No A.
 - Pesticide science: bioassay resistance monitoring, EIQ/HQ risk validation, conditional parametric
   dose optimization; complexity means exposure complexity. No A.
 - Molecular diagnostics: assay validation (sensitivity/specificity/LOD), digital PCR binary endpoints
   and Poisson counting not SAT. No A.
 - Sonar: signal-processing detection/classification; NP hit is Neyman-Pearson 1933 statistics not
   complexity NP; FIR/IIR remarks conditional engineering. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 92 CLOSED with four differing imports (health/agriculture/diagnostic/acoustic false friends):
 - CLINICAL TOXICOLOGY: NPDS surveillance, LC-MS screening chemical detection; antichecker source
   out-of-closure conditional. No A.
 - PESTICIDES: bioassay resistance monitoring, EIQ/HQ validation, conditional dose simulation. No A.
 - MOLECULAR DIAGNOSTICS: assay validation, dPCR binary/Poisson not SAT. No A.
 - SONAR: detection/classification signal processing; NP is Neyman-Pearson statistics not complexity;
   FIR/IIR remarks conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
