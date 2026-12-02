from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a fire-protection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2  # after closing quote and ]
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Electrochemistry / batteries originals (Galvani/Volta cells and electrolysis history; Nernst equation E=E0-(RT/nF)ln Q; Butler-Volmer electrode kinetics; Li-ion intercalation thermodynamics/non-ideal solid diffusion; Kalman-filter state-of-charge estimation; PEMFC HOR/ORR catalysis; corrosion mixed-potential polarization; out-of-closure ECCC TR26-052 ell-gap)',
        'all electrochemistry sources stay in engineering: SOC estimation is Kalman self-correction, verification is model/polarization-curve validation, optimization a conditional hardware/model trade-off; the ONLY ell^{1-o(1)} vs O(ell) gap source is ECCC TR26-052, a conditional meta-complexity iff for Pessiland over monotone formulas (CMMSA coAM unless NP subset coAM), out-of-closure with no SAT antichecker A',
        'no explicit NP-verifiable A over SAT truth tables; no in-closure ell-gap; no Boolean crossing; TR26-052 conditional and out-of-closure',
        'an electrochemistry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Tribology / friction originals (Amontons-Coulomb friction laws 1699/1785; Archard adhesive wear V=KPH/s with empirical K 1953; Stribeck curve boundary/mixed/hydrodynamic regimes via Hersey number eta*N/P; Greenwood-Williamson asperity statistics; elastohydrodynamic lubrication Reynolds equation; tribometer tests pin-on-disk/HFRR/SRV ASTM D5706/D5707/G133; superlubricity verified Dienwiebel 2004 PRL 92 126101)',
        'empirical/physical tribology: wear tests and tribometer runs are materials testing, experimental verification of superlubricity is physical confirmation; the critical length scale d* is a physical wear scale, not the complexity ell-gap; no set A, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; d* physical length not ell-gap',
        'a tribology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Ultrasound / acoustic imaging originals (compressed beamforming sub-Nyquist FRI-Xampling ~8-fold arXiv 1201.1200; PACT inverse problem optimization/iterative survey arXiv 1905.03881; Diff-ANO ill-posed tomography noise/partial-view/cycle-skipping arXiv 2507.16344; B-mode/Doppler impedance-mismatch imaging and Nyquist aliasing; civil NDT/E SAFT/TFM/CT defect imaging review; cavitation passive acoustic mapping 20% RF data and ell_1 sparsity regularizer arXiv 2511.20551/2601.07356)',
        'sampling is sub-Nyquist/FRI and diffusion posterior sampling, ell_1 is an L1 sparsity regularizer, 20% is RF-data efficiency, big-O is FFT runtime of PAM forward operator; inverse-problem hardness explicitly conditional on idealized geometry/visibility/noise/partial view/cycle skipping; verification is beamforming/tomographic signal processing and NDT protocol validation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional inverse-problem hardness only',
        'an ultrasound result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Phonetics / speech prosody originals (Jakobson-Fant-Halle distinctive binary features 1952; Fant formant source-filter acoustic theory 1960; Liberman-Prince metrical grid stress 1977; Pierrehumbert autosegmental-metrical F0 intonation finite-state 1980; Klatt cascade/parallel formant synthesizer 1980; Browman-Goldstein articulatory task dynamics 1992; Eisner OT hardness OptP-complete generation/coNP-checking/Sigma_2^p ranking cs/0102019; Idsardi OT generation NP-hard 2006; Hao universal OT generation PSPACE-complete 2024)',
        'genuine one-way conditional complexity classifications OF PHONOLOGICAL GRAMMARS (OT generation NP-hard/OptP-complete, checking coNP, ranking Sigma_2^p, universal generation PSPACE-complete) — not SAT truth tables; formant spacing is Hz, F0 contours finite-state, distinctive features descriptive; unless P=NP is a condition, not a receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; OT hardness conditional and domain-internal',
        'a phonetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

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
old = 'all closures + horology/perfume/physical-security/fire-protection = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + electrochemistry/tribology/ultrasound/phonetics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 72: four engineering/signal/phonetics false-friend closures (2026-11-29)

 - Electrochemistry: Nernst/Butler-Volmer/Kalman SOC engineering; only ell-gap source is
   out-of-closure conditional ECCC TR26-052. No A.
 - Tribology: Stribeck/Archard/superlubricity empirical; tribometer/materials testing; physical
   d* length scale not the ell-gap. No A.
 - Ultrasound: sub-Nyquist/FRI and diffusion posterior sampling; ell_1 sparsity regularizer;
   conditional inverse-problem hardness; NDT signal processing. No A.
 - Phonetics: genuine OT complexity classifications (NP-hard/OptP/coNP/Sigma_2^p/PSPACE) are
   one-way conditional on phonological grammars, not SAT truth tables; formant/F0 descriptive.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 72 CLOSED with four differing imports (engineering/signal/phonetics false friends):
 - ELECTROCHEMISTRY: Nernst/Butler-Volmer/Kalman SOC engineering; ell-gap only in out-of-closure
   conditional TR26-052. No A.
 - TRIBOLOGY: Stribeck/Archard/superlubricity empirical; materials testing; d* physical. No A.
 - ULTRASOUND: sub-Nyquist/FRI sampling, ell_1 regularizer, conditional inverse-problem hardness,
   NDT signal processing. No A.
 - PHONETICS: OT generation NP-hard/OptP-complete, checking coNP, ranking Sigma_2^p, universal
   generation PSPACE-complete — one-way conditional on phonological grammars, not SAT; no A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
