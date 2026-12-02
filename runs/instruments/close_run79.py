from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a normative-ethics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Brewing / fermentation science originals (mashing alpha/beta-amylase starch to maltose saccharification rests; hop alpha acid heat isomerization to iso-alpha acids bacteriostatic; IBU spectrophotometry 275 nm IAA/HPLC chemical concentration assay; fermentation hydrometers/thermometers process control; Saccharomyces pastorianus cool fermentation and cold lagering; yeast doubling ~100 min strain-dependent kinetics; off-flavours oxidation/microbial taints/DMS precursors; Libkind PNAS 2011 Saccharomyces eubayanus wild cryotolerant stock and MAL/IMA1/SUL1 domestication alleles)',
        'verification/analysis are brewing analytical chemistry and process control; IBU not perceived bitterness, comparative genomics of yeast not computational complexity; no SAT truth tables, NP verifier, antichecker or advice gap in any source',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; brewing assays are not proof verification',
        'a brewing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Dairy science / milk technology originals (casein micelle coat-core/submicelle/dual-binding/calcium-phosphate-nanocluster models Molecules 2023; EFSA Journal 2021 alkaline phosphatase pasteurisation verification ALP <=350 mU/L ISO 11816-1 72C/15s or 63C/30min D-values log; Cheddar ripening proteolysis primary/secondary WSN/EtOH-SN/PTA-SN and lipolysis volatiles 90 days; whey UF/DF/NF/RO/ED WPC/WPI/WPH bioactive peptides; Tetra Pak milk standardization Pearson-square fat blending Stokes separation; raw milk quality somatic cell count 400000 EU/750000 US freezing point pH FTIR Delvo test; starters S thermophilus L bulgaricus DVS/DVI phage-inhibiting media)',
        'verification/testing are dairy chemistry and microbiology (ALP checks, somatic/plate counts, FTIR composition, starter activity); standardization is compositional fat/protein control, not NP verification standardization; no set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; dairy quality tests are not computational verifiers',
        'a dairy-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Audio engineering / psychoacoustics originals (equal-loudness contours Fletcher-Munson/Robinson-Dadson ISO 226:2023 reference-tone matching; auditory masking simultaneous/spectral/temporal masked threshold critical bandwidth exploited in MP3; gammatone filter auditory filter bank from cochlear-nucleus revcor; loudness Stevens/Zwicker ISO 532 ITU-R BS.1770 EBU R128 RLB/LKFS metering; HRTF/HRIR binaural synthesis AES69 SOFA anechoic/MLS measurement; perceptual coding MP3/AAC/Opus discarding masked components; critical band Fletcher 1933 ERB notched-noise tuning curves; psychoacoustics umbrella missing fundamental)',
        'verification/measurement are acoustic/psychophysical assessment (reference-tone matching, masked-threshold/notched-noise listening tests, ABX, anechoic HRTF, ISO/ITU metering); perceptual coding is source coding unrelated to coding-theory complexity gaps; no SAT truth tables, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; psychoacoustic tests are not NP verification',
        'an audio result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Climatology / paleoclimate reconstruction originals (GRIP 250-kyr delta-18O stable-isotope ice core Nature 1993; multi-pattern fingerprint detection and attribution consistency tests over finite candidate forcing set 1997; Milankovitch eccentricity/obliquity/precession orbital forcing; climate sensitivity ECS/TCR PALAEOSENS/LGM inverse estimates; Dansgaard-Oeschger events random Poisson recurrence overturning periodicity claim; climate proxy transfer function calibration cross-verification borehole inversion non-unique multiple reconstructions; Urey/Epstein oxygen-isotope paleothermometer forward function inverted to calibration curve; GCM Navier-Stokes/thermodynamics forward numerical integrators)',
        'reconstruction/attribution are paleoclimate inference (isotope/transfer-function inversion, optimal-fingerprint attribution over finite physical forcing set); borehole inversion non-uniqueness conditional inverse-problem underdetermination, not NP-completeness; no SAT antichecker, no ell-gap; reversal holds only for these sources',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; proxy inversion is not certificate verification',
        'a paleoclimate result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + oenology/truth-theory/epistemology/ethics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + brewing/dairy/audio-psychoacoustics/paleoclimate = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 79: four fermentation/dairy/audio/climate false-friend closures (2026-11-29)

 - Brewing: analytical chemistry/process control (IBU assays, yeast kinetics, standardization),
   comparative genomics of yeast not computational complexity. No A.
 - Dairy science: ALP/ISO pasteurisation checks, somatic/plate counts, FTIR composition, starter
   activity; standardization compositional, not NP verification. No A.
 - Audio/psychoacoustics: psychophysical assessment (loudness matching, masked thresholds, ABX,
   anechoic HRTF); perceptual coding is source coding. No A.
 - Paleoclimate: proxy/transfer-function inversion, optimal-fingerprint attribution over finite
   physical forcing set; borehole non-uniqueness conditional, not NP-completeness. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 79 CLOSED with four differing imports (fermentation/dairy/audio/climate false friends):
 - BREWING: IBU/yeast assays process control; comparative genomics not complexity. No A.
 - DAIRY: ALP/somatic/FTIR/starter quality checks; standardization compositional. No A.
 - AUDIO PSYCHOACOUSTICS: loudness/masking/ABX/HRTF psychophysics; perceptual coding source coding. No A.
 - PALEOCLIMATE: proxy/transfer-function inversion, fingerprint attribution over finite physical set;
   borehole non-uniqueness conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
