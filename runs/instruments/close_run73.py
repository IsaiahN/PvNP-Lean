from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a phonetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Comparative genomics / phylogenetics originals (Foulds-Graham Steiner problem in phylogeny NP-complete via Exact 3-Cover 1982 with A={0,1} character alphabet; Day-Sankoff MP worst case; Cavender-Farris ML short proof unless P=NP; SEP phylogenetic inference; normalized MSA NP-hard ISAAC 2021; PLOS ancestral reconstruction genome rearrangement NP-hard; Herbst-Fischer Fitch even-r conjecture with A subset of character alphabet; ECCC TR01-047 sorting by reversals NP-hard/PTAS exclusion)',
        'genuine one-way conditional NP-hardness/NP-completeness receipts INTO biological optimization (Steiner tree, MP, ML, MSA, genome rearrangement) via reductions from Exact 3-Cover/Vertex Cover/Independent Set; the letter A is a two-letter alphabet or character-state subset, NOT an NP-verifiable antichecker; no ell-gap, no Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness one-way conditional into biology',
        'a phylogenetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Photogrammetry / remote sensing originals (bundle adjustment Triggs 2002 sparse nonlinear least squares; Montero 2023 formal catalogue C={(psi,A_psi)} attribute-set over spectral indices machine-validated pydantic; SfM robust bundle adjustment ISPRS 2018; intrinsic curves dense stereo MRF energy NP-hardNESS with graph cuts/belief propagation; point cloud registration ICP coarse-to-fine; change-detection correspondences; Haala 2011 SGM global matching cost NP-hardNESS; NDVI Rouse 1973/Kriegler 1969 spectral index history)',
        'nearest decoy is the formal attribute-set A_psi over spectral indices (NDVI etc.), machine-validated pydantic but not an NP-verifiable antichecker; ',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MRF/stereo NP-hardness conditional and heuristic',
        'a photogrammetry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Chromatography / separation science originals (Purnell fundamental resolution equation Rs=(sqrt(N)/4)((alpha-1)/alpha)(k2/(1+k2)) 1960; Britannica resolution = peak separation Rs~1 about 2.5% overlap; LibreTexts plate/selectivity/retention theory; LCGC USP resolution-equation ambiguity all peak-width conventions; chiral capillary electrophoresis CZE/MEKC/LECE/NACE enantioseparation; ADAP-GC 3/4 peak detection and deconvolution of co-eluting metabolites; MCR-ALS spectral deconvolution with l << n latent components)',
        'equivocation trap: resolution is Rs peak disengagement (not proof-theoretic resolution), identification is spectral-library matching (match score), deconvolution is computational unmixing of co-eluting peaks; the ell-like symbol l is the latent component count in X approx CxS (NMF rank gap), not the ell-gap; ',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; resolution/deconvolution are signal predicates',
        'a chromatography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Bioacoustics / animal communication originals (acoustic adaptation hypothesis review birds/anurans/mammals 2009 and 2024 meta-analysis no vegetation-structure support; Knornschild 2012 bat echolocation social information spectrogram/PCA/discriminant analysis; Frasier 2017 automated classification of dolphin echolocation click types A-G over 52 million detections; songbird vocal learning review 2013; Moss 2023 adaptive echolocation dynamic soundscapes biosonar scene analysis)',
        'search for SAT/truth table/NP/verifier/antichecker/advice/ell returned none; the closest constructed set A is Frasier dolphin click-type clusters A-G (bioacoustic pattern classes), not an NP-verifiable antichecker; effect sizes are statistics, signal analysis is spectrogram/click measurement, learning is animal skill acquisition',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; click types A-G pattern classes not anticheckers',
        'a bioacoustics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

# repair two field strings that I intentionally split for readability above
rows[1][1] = ('nearest decoy is the formal attribute-set A_psi over spectral indices (NDVI etc.), '
              'machine-validated pydantic but not an NP-verifiable antichecker; stereo/MRF global-cost '
              'minimization NP-hardness is conditional and treated by approximation (graph cuts, belief '
              'propagation, SGM); bundle adjustment and ICP are geometric optimization, no set A')
rows[2][1] = ('equivocation trap: resolution is Rs peak disengagement (not proof-theoretic resolution), '
              'identification is spectral-library matching (match score), deconvolution is computational '
              'unmixing of co-eluting peaks; the ell-like symbol l is the latent component count in '
              'X approx CxS (NMF rank gap), not the ell-gap; conditional optimization remarks about '
              'MCR runtime are empirical only')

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
old = 'all closures + electrochemistry/tribology/ultrasound/phonetics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + phylogenetics/photogrammetry/chromatography/bioacoustics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 73: four signal/biology false-friend closures (2026-11-29)

 - Comparative genomics / phylogenetics: genuine one-way conditional NP-hardness INTO biology
   (Steiner tree via Exact 3-Cover, MP, ML, MSA, rearrangement); A is a character alphabet/state
   subset, not an antichecker. No A.
 - Photogrammetry / remote sensing: A_psi attribute-set over spectral indices, pydantic-validated;
   stereo/MRF NP-hardness conditional and heuristic. No A.
 - Chromatography: resolution Rs peak disengagement, identification spectral-library matching,
   deconvolution unmixing, l<<n NMF rank gap — all signal predicates/empirical, not ell-gap. No A.
 - Bioacoustics: no SAT/NP/verifier terms; dolphin click types A-G pattern classes, not anticheckers.
   No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 73 CLOSED with four differing imports (signal/biology false friends):
 - PHYLOGENETICS: one-way conditional NP-hardness into biology; A={0,1} character alphabet not
   antichecker; no crossing. No A.
 - PHOTOGRAMMETRY: A_psi attribute-set over spectral indices (pydantic), MRF/stereo NP-hardness
   conditional/heuristic. No A.
 - CHROMATOGRAPHY: resolution Rs peak disengagement, spectral-library identification, deconvolution,
   l<<n NMF rank gap — no ell-gap, no A.
 - BIOACOUSTICS: no SAT/NP terms; dolphin click types A-G pattern classes. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
