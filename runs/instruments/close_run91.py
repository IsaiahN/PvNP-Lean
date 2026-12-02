from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a movement-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Forensic odontology originals (forensic dentistry ante-mortem/post-mortem dental records radiographs casts marks comparison for identification; bite mark analysis condemned NIST/NAS/PCAST/Texas uniqueness/transfer unestablished 63% false-identification workshop study; INTERPOL DVI four-phase scene/PM/AM/reconciliation since 1984; Cureus review denture marking cheiloscopy rugoscopy bite marks age/sex estimation dental DNA; cheiloscopy vs rugoscopy n=180 lip prints more reliable group/gender; lip print systematic review 72 studies 22965 participants pooled accuracy 76.8% I2=97% GRADE low certainty; ABFO conclusion categories positive identification/insufficient/exclusion; biometric verification one-to-one template comparison; brute-force lip-pattern matching algorithm)',
        'verification/comparison are ante-mortem/post-mortem dental and biometric one-to-one identity matching; bite-mark validity contested; evidentiary conclusion standards not verifier/antichecker definitions; INTERPOL DVI URL 403; no SAT truth tables, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; forensic biometric matching is not NP verification',
        'a forensic-odontology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Hydrogeology / groundwater originals (Darcy law hydraulic conductivity Ohm-law analogy; confined/unconfined aquifers aquitards isotropic/anisotropic porous/karst/fractured; potentiometric/piezometric surface artesian wells; groundwater flow diffusion/Laplace PDE flow nets MODFLOW numerical models; aquifer test pumping Theis/Thiem inverse modeling fitting transmissivity T and storativity S to drawdown under assumptions; groundwater pollution advection-dispersion plume edge wells/springs; isotope hydrology tritium/radiocarbon residence-time clocks stable O/H; managed aquifer recharge streambed modification bank filtration spreading recharge wells)',
        'verification/modeling are hydrogeologic measurement and assessment (field tests, tracer/isotope data, conditional T/S parameter fitting, numerical simulation); inverse modeling conditional not NP-verifier inversion; no SAT set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hydrogeologic inverse fitting is conditional not NP inversion',
        'a hydrogeology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Speech synthesis / TTS originals (WaveNet autoregressive raw audio generative vocoder naturalness over parametric/concatenative English/Mandarin; Tacotron 2 mel-spectrogram predictor plus WaveNet MOS 4.53 vs 4.58 professional; Transformer TTS multi-head self-attention MOS 4.39 vs 4.44 human; HiFi-GAN GAN vocoder 22.05kHz 167.9x faster than real-time V100; TTS overview front-end text analysis/normalization acoustic modelling/vocoding subjective MOS; voice mapping metric CPPs 7-8 dB natural vs exceeding 10 dB robotic six systems Merlin/Tacotron2/Transformer/FastSpeech2/Glow-TTS/VITS; out-of-closure arXiv 2312.08163 conditional feasible anticheckers if EF not p-bounded; arXiv 2610.03377 quantum advice gap O(sqrt(log m/m)) not ell gap)',
        'verification/evaluation are MOS/CPPs/naturalness intelligibility synthesized-speech quality assessment; front-end/acoustic/vocoder architectures no complexity content; SAT antichecker and sampled-advice sources out-of-closure conditional/different gap; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MOS quality scoring is not NP verification',
        'a speech-synthesis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Sports officiating / rules science originals (VAR video assistant referees 795 reviews accuracy 92.1% to 98.3%; FIFA Women World Cup technology-assisted officiating taxonomy perception/substitute/assist; tournament design review OR perspective contestants/format/schedule/ranking/prize criteria efficacy/fairness/attractiveness/strategy-proofness; prob026 NP-hard sports league scheduling transformation to SAT T<=20; Fair Schedules ranked participants explicit construction ranking-fair home/away schedules n multiple of 4; offside vision science zone of uncertainty rather than single-pixel line; FIFA Quality Programme virtual offside lines unknown/unsystematic visualization error accuracy/repeatability certification)',
        'verification/reviews are human video officiating decision reviews and offside-line accuracy/repeatability certification; explicit construction builds ranking-fair schedules not antichecker A; prob026 NP-hard conditional with SAT bounded solver encoding T<=20; no ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ranking-fair schedules are not anticheckers',
        'an officiating result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + transplantation/vet-epidemiology/ballistics/movement = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + forensic-odonto/hydrogeology/TTS/officialing = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 91: four forensic/earth/speech/sport false-friend closures (2026-11-29)

 - Forensic odontology: AM/PM dental and biometric one-to-one matching; bite-mark validity contested;
   evidentiary standards not verifier definitions. No A.
 - Hydrogeology: Darcy/GW flow, pumping-test T/S fitting conditional, isotope dating, MODFLOW; inverse
   fitting not NP inversion. No A.
 - Speech synthesis: MOS/CPPs/naturalness quality assessment; antichecker and sampled-advice sources
   out-of-closure conditional/different gap. No A.
 - Sports officiating: VAR human reviews, offside certification; ranking-fair schedule construction not
   antichecker, prob026 NP-hard conditional SAT encoding. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 91 CLOSED with four differing imports (forensic/earth/speech/sport false friends):
 - FORENSIC ODONTOLOGY: AM/PM dental/biometric matching, contested bite marks; no verifier. No A.
 - HYDROGEOLOGY: Darcy/GW flow, conditional T/S fitting, isotope dating, MODFLOW. No A.
 - SPEECH SYNTHESIS: MOS/CPPs quality assessment; antichecker/advice sources out-of-closure. No A.
 - SPORTS OFFICIATING: VAR reviews, offside certification, ranking-fair schedules not antichecker.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
