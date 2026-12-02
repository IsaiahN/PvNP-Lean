from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a specimen-preparation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Spice / flavor chemistry originals (ginger rhizome thermal processing gingerols to shogaols and terpene changes; spice volatilomic HS-SPME/GC-MS fingerprinting PCA/PLS-DA fraud authentication; novel capsaicinoids rTRPV1 activation single hydroxylation >100-fold potency reduction; piperine alkaloid pungency/isomer stability green extraction; dried Australian ginger 100 volatiles 54 terpenoids 35 gingerol derivatives; bell pepper geographical discrimination HS-SPME/GC-MS chemometrics 30/30 test samples 100% external validation; spice microbiology Salmonella/E.coli/Clostridium/Cronobacter/Bacillus/mycotoxins risk analysis)',
        'authentication/validation are HS-SPME/GC-MS fingerprinting and chemometric origin classification with external validation, chemistry/sensory not logical verification; TRPV1 receptor activation chemical pharmacology; microbiology risk framework; no SAT truth tables, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; chemometric classification is not NP verification',
        'a spice-chemistry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Wildland fire / fire behavior science originals (Rothermel 1972 mathematical rate-of-spread/intensity model fuel models and moisture/extinction inputs; Byram fireline intensity kW/m = heat of combustion x fuel consumed x spread rate 1959; Rothermel 50-year milestone embedded in dozens of computerized fire behavior systems; FARSITE Finney 1998 surface/crown/spotting/point-source/fuel-moisture simulation; FARSITE limits plume-dominated fires/whorls/mass fires cannot be reliably modeled and crown/spotting could not be verified under restricted test conditions; sagebrush steppe FARSITE Sorensen coefficient up to 0.70 Cohen kappa 0.68 crosswalk 0.80/0.79; Byram 1957 combustion principles crown/spot fires)',
        'prediction/verification are fire-behavior modeling and empirical accuracy assessment (Sorensen/kappa); FARSITE explicitly could not verify crown/spotting submodels under test conditions; no computational hardness, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fire-model verification empirical not NP',
        'a wildland-fire result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Electrostatics / ESD originals (Coulomb inverse-square infinite-range force and permittivity; dielectrics polarization reduces effective field and multiplies capacitance by k; ESD HBM 100pF/1.5kohm and CDM sensitivity classification ANSI/ESDA/JEDEC JS-001/JS-002 MM deprecated; IEC 61000-4-2:2025 immunity test discharge waveform test levels setup calibration measurement uncertainty; JEDEC JS-002 field-induced CDM device qualification; Murata JESD22-A114/A115/C101 and IEC 61000-4-2 TVS 2/4/6/8kV 150pF/330ohm; powder coating electrostatic charging deposition grounding HSE; triboelectric charging spark/brush/cone/propagating-brush discharges and MIE ASTM E2019)',
        'testing/verification are device qualification withstand-voltage classification and field/measurement calibration; Coulomb/dielectrics physical electrostatics; powder-coating charging hazards industrial practice; no SAT truth tables, antichecker set or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ESD qualification is not NP verification',
        'an electrostatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Olfactory display / smell interface originals (Smelling Screen four-fan airflow collision localized virtual odor on 2D screen sensory localization tests; VR glasses wearable odor device 32-user case study Likert p=6.70e-7 floral odor detection; Tokyo Tech 20 odor components from mass spectra of 185 essential oils blended by microdispensers/SAW atomization no significant difference original vs replicated; SmellOdi eNose fingerprint target vs reproduced stochastic recipe improvement human resemblance verification; Nature 2024 DNN mass spectra to 39-dimensional binary odor-descriptor vector gradient descent over 20 mixing ratios 2AFC chi-square p=0.0258; VR olfaction review bidirectional recognition plus generation; Science Tokyo 8-channel wearable microdispenser/SAW/electroosmotic presence reporting; digital scent review triangle/duo-trio tests inverse mapping descriptors to mass spectrum to recipe to display)',
        'verification/recognition strictly perceptual assessment (2AFC, triangle/duo-trio, chi-square, sensory resemblance, eNose fingerprint, presence questionnaires); binary odor descriptors not SAT truth tables, 20-channel recipes not antichecker A; the in-domain reverser is inverse scent creation not hardness-to-antichecker-to-separation; no ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; inverse scent mapping is domain-internal reverser',
        'an olfactory-display result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + coffee/astrology/cryptogams/taxidermy = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + spice/wildland-fire/electrostatics/olfactory-display = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 86: four chemistry/physics/perception false-friend closures (2026-11-29)

 - Spice chemistry: HS-SPME/GC-MS authentication and chemometric origin classification with external
   validation; receptor pharmacology; no SAT set A. No A.
 - Wildland fire: Rothermel/Byram physical models and FARSITE empirical accuracy (Sorensen/kappa);
   crown/spotting verification explicitly unachieved under tests. No A.
 - Electrostatics/ESD: HBM/CDM qualification, IEC 61000-4-2 calibration, powder-coating hazards;
   Coulomb/dielectrics physical. No A.
 - Olfactory display: perceptual 2AFC/triangle/duo-trio assessment; binary odor descriptors not SAT;
   inverse scent mapping domain-internal reverser. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 86 CLOSED with four differing imports (chemistry/physics/perception false friends):
 - SPICE CHEMISTRY: GC-MS authentication, chemometric classification, receptor pharmacology. No A.
 - WILDLAND FIRE: Rothermel/Byram physical models, FARSITE empirical accuracy; verification
   unachieved under tests. No A.
 - ELECTROSTATICS/ESD: HBM/CDM qualification, IEC 61000-4-2 calibration, Coulomb/dielectrics. No A.
 - OLFACTORY DISPLAY: perceptual tests, binary odor descriptors not SAT, inverse scent reverser. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
