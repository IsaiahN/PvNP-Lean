from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a vexillology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Coffee science / roasting chemistry originals (espresso crema CO2/surfactants/melanoidin-protein foaming fractions FFA/FFB arabica vs robusta; electronic nose A-NOSE gas-sensor array PCA/backpropagation MLP Excelso vs Pasillas vinegar/reposed/fermented defects 100%/92.5% leave-one-out; working gases foam index/VOCs/TDS/caffeine/chlorogenic acids PCA; HS-SPME-MS-Enose chemometrics PLS-DA 9 SCA attributes 150 train + 34 test ±1/±2 error limits; authentication review IR/FTIR/chromatography/NMR/DNA standardization limits; roast/colour curves 140-300C L*a*b* roast loss normalization; phenolic characterization melanoidins Maillard chlorogenic acid degradation antioxidant correlation)',
        'verification/authentication are cupping defect classification, origin/adulteration assessment and roast colorimetry; analytical decision maker industrial QC screening, ML classification statistical, not NP verifier; no SAT set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; QC classification is not NP verification',
        'a coffee-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Astrology / divination systems originals (Nature 1985 double-blind natal chart CPI matching chance-level; astrology and science falsifiability Popper/Kuhn/Thagard Carlson test Mars effect meta-analyses vague unfalsifiable statements; Vedic dashas 94 deterministic planetary/sign period systems Vimshottari 120-year cycle finite rule tables; milfoil/yarrow stalk cleromancy arithmetic sorting numeric line values 4-9 trigram/hexagram; divination anthropology Sperber/Evans-Pritchard/Horton/Holbraad truth beyond doubt; SEP Chinese philosophy of Change self-reflection decision ritual; Ertel 2009 JSE reanalysis p=.054 forced choice p=.04 rating reverses Carlson verdict; cartomancy Barnum/Forer effect finite card configurations)',
        'verification is statistical assessment of divinatory claims; the only reversal is Ertel/Currey re-assessing Carlson astrology verdict, a divinatory-claim reassessment not a complexity construction; dashas/cleromancy fixed finite procedures; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; divination verdict reversal not complexity reversal',
        'an astrology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Lichenology / phycology originals (lichen mycobiont/photobiont symbiosis thallus morphogenesis >1000 secondary metabolites; British Lichen Society species ID morphology/chemistry/culture/molecular; lichenometric dating science or pseudoscience growth curves/mortality/largest-lichen assumption folly of numerical ages; lichenometry Rhizocarpon LL/5LL/FALL size-frequency sampling site-specific calibration QA; harmful algal blooms nutrient/warming/hydrodynamic drivers 44% frequency rise 2000s to 2010s monitoring networks; seaweed bioactive polysaccharides/phlorotannins/phycobiliproteins nutraceutical; plastid endosymbiotic origin primary/secondary/tertiary glaucophytes/red/green algae; lichens air-quality bioindicators floristics/transplants/IAP/elemental accumulation)',
        'identification/bioindication are cryptogam biology assessment; lichenometry sampling field thallus measurement, not advice-of-sampling; bioindication environmental bioassay not NP verifier; any anti-checker/BPP-samp receipts lie in separate complexity literature out-of-closure',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; bioindication is environmental assay',
        'a lichenology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Taxidermy / specimen preparation closure (agent returned FRONTIER sources, not specimen-preparation originals: Pich-Santhanam ECCC TR23-199 feasible anticheckers assumption with conditional P not equal NP if EF not p-bounded; arXiv 2212.09285 localizability efficient antichecker generation under OWF/E-hardness with unconditional constructivity open; Efficient Adversaries CCC 2026 Condition 2 A existence unconditional but efficient EF provability assumed, NP not in Circuit[n^ell] conditional; ECCC TR17-144 succinct circuit lower bounds via anticheckers/partial truth tables PV_1 open; Buss-Hay 1991 truth-table reducibility to SAT; Wikipedia P vs NP unsolved Millennium Prize)',
        'agent returned frontier complexity sources rather than taxidermy originals; all are conditional non-receipts (A existence nonconstructive, feasible generation assumption/open, ell-gap conditional implication, P vs NP open); verification/preservation in actual taxidermy practice is specimen preparation, not NP checking — terminology must not be conflated; no receipt',
        'no explicit NP-verifiable A over SAT truth tables; no realized ell-gap; no Boolean crossing; frontier sources conditional/non-receipts',
        'a specimen-preparation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + tea-science/forensic-anthro/epigraphy/vexillology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + coffee/astrology/cryptogams/taxidermy = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 85: four chemistry/divination/biology specimens false-friend closures (2026-11-29)

 - Coffee science: cupping defect classification, origin/adulteration, roast colorimetry — coffee
   chemistry/QC statistical, not NP verification. No A.
 - Astrology/divination: verification statistical claim assessment; Ertel/Currey verdict reversal
   divinatory not complexity; dashas/cleromancy fixed finite. No A.
 - Lichenology/phycology: cryptogam species ID and bioindication environmental assay; lichenometry
   field sampling not advice-of-sampling. No A.
 - Taxidermy/specimen prep: agent returned frontier sources (all conditional non-receipts) rather
   than preparation originals; terminology conflation flagged. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 85 CLOSED with four differing imports (chemistry/divination/biology/specimens false friends):
 - COFFEE SCIENCE: cupping/origin/adulteration/roast QC statistical, not NP verification. No A.
 - ASTROLOGY: divinatory claim assessment; verdict reversal not complexity; finite procedures. No A.
 - LICHENOLOGY/PHYCOLOGY: cryptogam ID/bioindication assay; field sampling not advice. No A.
 - TAXIDERMY: agent returned frontier non-receipts (conditional) not preparation originals; term
   conflation flagged. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
