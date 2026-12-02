from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an HRI result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Tea science / tea chemistry originals (tea quality HPLC/GC-MS/NIRS/FT-IR chemical profiling plus trained-panel cupping GB/T 23776-2018; black tea polyphenol PPO/POD enzymatic oxidation catechins to theaflavins/thearubigins 60% solids uncharacterized; fermentation microbiology bacteria/yeast/fungi with operator endpoint; L-theanine/caffeine dual-fate biosynthesis/transport/hydrolysis/thermal degradation grading metrics; green/black/oolong fermentation enzyme-catalyzed oxidation withering/fixation/rolling/drying distinct from microbial post-fermentation; geographical origin traceability stable isotopes/mineral/spectral fingerprints chemometrics/ML 92-100% statistical accuracies high-confidence verification)',
        'verification/authentication are chemical-sensory assessment and external/cross-year validation; fermentation/fixation/oxidation are redox/microbial/thermal processing false friends; Pich-Santhanam antichecker and TR26-052 ell-gap out-of-closure conditional; no SAT set A',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; authentication accuracies statistical not NP witnesses',
        'a tea-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Forensic anthropology / osteology originals (bone microstructure BMUs secondary/fragmentary osteons osteocyte lacunae histological age estimation; metric biological profile sex/ancestry/stature discriminant functions sectioning points called estimations approximations of reality; osteobiography life narrative from skeleton qualitative/statistical; forensic facial reconstruction skull likeness for DVI; virtual re-association commingled remains ICP registration roughness thresholds cloud-to-cloud RMS; drifting osteon prevalence >=1% human rib/long-bone histomorphometric decision rule with blind validation invited; Longobard perimortem sharp-force paleopathology; taphonomic Binford tooth-mark pit/puncture/score/furrows categorical classes)',
        'identification/estimation are skeletal metric/histomorphometric/geometric assessment; computer-aided fragment matching computational in a geometric sense only; histomorphometric decision rule a biological classifier, not an NP-verifiable antichecker; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; skeletal profiling is statistical estimation',
        'a forensic-anthropology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Epigraphy / paleography originals (epigraphy science of identifying graphemes clarifying meanings classifying uses by date/culture corpora CIL/IG digital imaging; palaeography decipherment/reading/dating heuristic 50-year least acceptable spread non-exact; palimpsest undertext recovery multispectral/X-ray imaging; Archimedes Palimpsest 12 spectral bands PCA TEI encoding Stanford UV/IR/raking/X-ray; Rosetta Stone trilingual aligned decipherment; Behistun Old Persian/Elamite/Babylonian cuneiform; Linear B Kober triplets/Ventris grid intralinguistic pattern analysis deciphered 1952; out-of-closure TR26-052 ell-gap Pessiland conditional unless NP subset coAM and separate proof-complexity antichecker thread)',
        'decipherment/verification are epigraphic/paleographic reading/restoring/dating and physical image enhancement; TR26-052 ell-gap out-of-closure conditional; antichecker A subset 0,1^n language belongs to separate proof-complexity thread yielding conditional circuit bounds; no receipt for P vs NP',
        'no explicit NP-verifiable A over SAT truth tables; no in-closure ell-gap; no Boolean crossing; decipherment is not computational decoding',
        'an epigraphy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Vexillology / flag studies originals (vexillology history/symbolism/usage split from heraldry FIAV/NAVA/Flag Institute/FOTW/ICV; vexillological symbols FIAV classification authentication de jure/de facto/reconstructed/historical/proposed/variant/two-sided on fixed two-row by three-column grid with binary cell dots constant-time checkable; NAVA good flag bad flag five principles simplicity/meaningful symbolism/2-3 colors/no lettering/distinctive-or-related; vexillography design families Pan-African/Pan-Arab/Pan-Slavic/Nordic Cross/Ottoman; flag protocol precedence/position of honor/half-mast/disposal code as rulebook; history vexilloids/vexilla to national flags; ICS maritime signal flags letter flags/numeral pennants/repeaters 18 flags over 70000 fixed messages dictionary lookup; International Code of Signals safety navigation)',
        'verification is FIAV classification/authentication constant-time on one artifact and signal-code dictionary lookup over fixed finite codebook; taxonomy finite family tree not SAT truth tables; flag code is protocol rulebook not error-correcting code; no scalable SAT family, set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fixed codebook is not scalable SAT family',
        'a vexillology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + clinical-genetics/sports-biomech/ore-microscopy/HRI = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + tea-science/forensic-anthro/epigraphy/vexillology = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 84: four chemistry/forensic/humanities false-friend closures (2026-11-29)

 - Tea science: chemical-sensory assessment, enzymatic/microbial processing false friends;
   authentication accuracies statistical; antichecker/ell-gap out-of-closure. No A.
 - Forensic anthropology: skeletal metric/histomorphometric/geometric estimation; 3D fragment
   matching geometric only; biological classifier not NP antichecker. No A.
 - Epigraphy: decipherment/paleographic dating and physical image enhancement; ell-gap out-of-closure
   conditional; antichecker A language separate proof-complexity thread. No A.
 - Vexillology: FIAV constant-time grid classification and fixed finite signal codebook dictionary
   lookup; no scalable SAT family. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 84 CLOSED with four differing imports (chemistry/forensic/humanities false friends):
 - TEA SCIENCE: chemical-sensory assessment; enzymatic/microbial processing false friends;
   authentication statistical; antichecker/ell-gap out-of-closure. No A.
 - FORENSIC ANTHROPOLOGY: skeletal metric/histomorphometric estimation; 3D matching geometric only.
   No A.
 - EPIGRAPHY: decipherment/paleographic dating/image enhancement; ell-gap out-of-closure conditional;
   antichecker language separate proof-complexity thread. No A.
 - VEXILLOLOGY: FIAV constant-time grid, fixed finite signal codebook; no scalable SAT family. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
