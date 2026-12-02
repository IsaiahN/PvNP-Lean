from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a customs result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Sign language linguistics / deaf studies originals (Napoli Ferrara handshape-movement correlations across 34 sign languages phonological parameters analogous to phonemes; ELAN linguistic annotator EAF validation comparing annotators annotation reliability; Stokoe notation SignWriting HamNoSys finite graphic inventories location/handshape/orientation/movement no commonly accepted IPA equivalent; fingerspelling translanguaging cognitive-orthographic bridge deaf children; CHAT CLAN transcription longitudinal video coding bilingual-bicultural acquisition; Lillo-Martin Meier agreement directionality marks person referential loci potentially infinite loci gestural/lexical interface not Boolean domain; bilingual-bicultural trilingual deaf education oralist vs bilingual controversy)',
        'verification/transcription are linguistic documentation and assessment (EAF validation, annotator comparison, corpus coding, phonetic notation); HamNoSys 200 symbols readable for avatars not SAT encoding; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; transcription notation is not SAT verification',
        'a sign-language result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Marine / underwater archaeology originals (UNESCO 2001 Convention preservation in situ first option regulated survey/excavation conservation standards verifiable link cultural/historical/archaeological for State consultation legal-archaeological standard; WWII Pacific sites photogrammetry point-cloud deviation analysis 2017-2023 change detection wreck attribution subchaser/Daihatsu/LVT(A)-4; Ses Fontanelles Late Roman harbour uncertainty only systematic geomorphological/geophysical/archaeological survey can put matter to rest; Baltic Stone Age Blinkerwall 21m depth multibeam side-scan backscatter sediment echosounder cores AUV hydroacoustic cm resolution diver ground-truthing natural vs anthropogenic; underwater geoarchaeology remote sensing acoustic seafloor sub-seafloor Lidar electric/magnetic coring ROVs; waterlogged wood MRI/micro-CT shrinkage anti-shrink efficiency ASE Vasa PEG cell-wall stiffness/hardness/creep; Doggerland oil-industry seismic data speculative to data-based palaeogeography)',
        'verification/identification are archaeological survey, target ground-truthing, conservation assessment (MRI/micro-CT ASE) and UNESCO verifiable link legal standard; matter-settling hypothesis testing not computational verification; no SAT, set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ground-truthing is not NP verification',
        'a marine-archaeology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Paleobotany / fossil plants originals (leaf physiognomy paleothermometry tested with phylogenetic comparative methods GLS vs pGLS present-day correlations shape/size to climate; Sequoia jeholensis Middle Jurassic Daohugou cuticle first description compression/impression morphotaxon diagnosis oldest Sequoia; leaf size/shape climate reconstruction digital leaf physiognomy MAT/MAP proxies ±4-5C uncertainty; Miocene Cupressinoxylon Gokceada Protophytobia cambium mining xylotomy macrofossil assignment climate optimum hotspot; Piedra Chamana Eocene fossil woods leaves MAT 31C n=19 100% entire-margined MAP 1290mm; Jurassic Asturias palynology 62 morphospecies 49 morphogenera pollen spores algae fungi dinoflagellates foraminifera scolecodonts; Wuda Early Permian coal-forming floras compressions peat communities)',
        'reconstruction/identification are paleobotanical inference (taxonomic assignment, phylogenetic comparative climate inference, palynostratigraphy, xylotomy) with stated uncertainty; no SAT truth tables, antichecker A or advice-of-sampling gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fossil identification is taxonomic assessment',
        'a paleobotany result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Aerostatics / ballooning originals (Montgolfier 1783 Versailles cotton canvas paper glued 18.47m tall 13.28m wide 400kg heat straw lift hot air less dense rises aeronauts fed fire gain lift reduced flame descend; Santos-Dumont hydrogen airship 108 feet 12hp; UCAR weather balloon expands 2m to 8m at 35km -90C pressure drop; NWS radiosonde flight deemed failure and second released if balloon bursts before 400 hPa or more than 6 minutes pressure/temp data missing; NOAA IGRA 2800 stations pressure/temp/geopotential/humidity/dew point/wind; UCSB Archimedes PV=nRT one-liter helium lifts (1.18-0.164)=1.02g Hindenburg; NASA Glenn lift check 1200m3 x1.3=1560kg minus 80 minus 216 =1264kg F=12487N; controlled ascents/descents helium valving at preset pressure carrier/parachute balloons)',
        'verification/lift check are aerostatic measurement (net lift L > W, radiosonde acceptance criteria) and gap reverses to density difference Delta rho = rho_air - rho_gas, not a complexity ell-gap; all sources physics/history/sounding practice; no set A or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; buoyant lift gap is density difference',
        'an aerostatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + pulmonary/urology/speleology/customs = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + sign-language/marine-arch/paleobotany/aerostatics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 97: four language/archaeology/fossil/flight false-friend closures (2026-11-29)

 - Sign language linguistics: documentation/annotation (EAF, CHAT/CLAN, HamNoSys); loci gestural not
   Boolean; transcription notation not SAT verification. No A.
 - Marine archaeology: survey ground-truthing, conservation MRI/micro-CT ASE, UNESCO verifiable link
   legal standard; no SAT. No A.
 - Paleobotany: taxonomic assignment, phylogenetic climate inference, palynostratigraphy, xylotomy;
   stated uncertainty not ell-gap. No A.
 - Aerostatics: net lift L>W, radiosonde acceptance criteria; gap reverses to density difference
   Delta rho = 1.02 g/L not complexity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 97 CLOSED with four differing imports (language/archaeology/fossil/flight false friends):
 - SIGN LANGUAGE: EAF/CHAT-CLAN/HamNoSys documentation; loci gestural not Boolean. No A.
 - MARINE ARCHAEOLOGY: ground-truthing, ASE conservation, UNESCO verifiable link. No A.
 - PALEOBOTANY: taxonomy, phylogenetic climate inference, palynostratigraphy. No A.
 - AEROSTATICS: net lift check, radiosonde criteria, density-difference gap not ell. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
