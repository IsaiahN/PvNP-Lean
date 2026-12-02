from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an olfactory-display result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Clinical nutrition / dietetics originals (NIH DRI RDA/EAR/AI/UL reference values for intake planning/assessment; nitrogen-balance metabolic-ward protein requirements critically ill older patients; MNA-LF cross-cultural psychometric AUC/reliability not a diagnostic tool; simplified SGA at hemodialysis initiation 2-year mortality/hospitalization; EDEN trial incretins GIP predicted heterogeneity of treatment effect adjusted interaction P=.01; LLM therapeutic PKU diet plans independent nutrient verification BIAYS recalculation + blinded dietitian checklist; supplemental parenteral nutrition ICU survey heterogeneous not protocol-driven; micronutrient deficiency meta-analysis vitamin D OR 1.84 95% CI 1.46-2.32)',
        'verification/assessment are nutritional status assessment (MNA/SGA/NRS-2002, anthropometry, biochemical deficiency) and independent nutrient verification of diet plans, clinical not proof verification; statistical HTE/meta-analysis not advice complexity; no SAT set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; nutrient verification is clinical not NP',
        'a nutrition result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Vacuum technology / thin-film deposition originals (ALD sequential self-limiting gas-solid reactions angstrom thickness control growth-per-cycle conformality; rough vacuum regime 759 Torr to 1 millitorr positive-displacement pumps gauges pump-down/leak diagnosis; Pfeiffer helium mass-spectrometer leak detection selective turbopump filter detection limit <5e-13 Pa m3/s; curvature-based film residual stress via Stoney formula vs nonlinear FE; magnetron sputtering dc/rf working-gas pressure ExB confinement target utilization; reactive ion etching RuO2 OES/QMS/XPS etch-rate ion flux/energy; ALD chemistry perspective precursor surface reactions; Nat Rev Methods Primers ALD figures of merit reproducibility high-volume manufacturing)',
        'verification/measurement are thin-film and vacuum metrology (curvature/stress, conformality, pressure/leak rate); ell_ts target-substrate distance and RIE-lag aspect-ratio etch-rate lag are physical quantities, not complexity ell-gap; outside-closure complexity papers no receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; metrology is not NP verification',
        'a vacuum-deposition result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Ornithology / bird migration originals (avian sun/star/skylight-polarization/geomagnetic compass orientation; light-level geolocators 309 male golden-cheeked warblers 2017-2020; strontium/hydrogen isotope isoscapes maximum-likelihood assignment less than 40% single isotope to 74% both; route simulations magnetoclinic up to 73% vs sun compass 50%; stopover strategy energetics and remaining distance data-driven paradigm reverses data-first vs question-first; feather delta2Hf and morphometrics Blackpoll Warbler migratory connectivity; avian aerodynamics power curve induced/parasite/profile power flight-range equation)',
        'navigation biological orientation, tracking telemetry, isotope assignment probabilistic statistics; the reverses language epistemic (data-first vs question-first) or seasonal compass favorability, not an implication reversal; no SAT/NP/antichecker/advice terms in sources',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; epistemic reversal not complexity reversal',
        'an ornithology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Glass art / art glass originals (glassblowing inflating molten parison with blowpipe and lehr controlled cooling; annealing slow cooling to relieve residual internal stress viscosity/annealing point/strain point; lampworking torch COE compatibility stress-relief point; stained glass metallic oxide colorants leading/cames painting firing; kiln casting plaster/refractory mould pate-de-verre sand/graphite; glass art technique census blowing/kiln-casting/fusing/slumping/pate-de-verre/flame-working/hot-sculpting/cold-working; glass etching acidic/caustic/abrasive surface decoration; conservation-restoration condition and agent-of-deterioration assessment preserving without permanent alteration)',
        'verification/annealing are craft stress relief, quality assessment and conservation condition assessment, not certificate verification; COE compatibility/strain point physical; no SAT truth tables, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; craft annealing is not NP verification',
        'a glass-art result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + spice/wildland-fire/electrostatics/olfactory-display = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + clinical-nutrition/vacuum-thinfilm/ornithology/glass-art = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 87: four clinical/vacuum/biology/craft false-friend closures (2026-11-29)

 - Clinical nutrition: MNA/SGA/DRI nutritional status assessment, nutrient verification of diet plans;
   clinical statistics not NP verification. No A.
 - Vacuum/thin film: ALD/sputtering/leak/stress metrology; ell_ts target-substrate distance and RIE-lag
   physical, not complexity. No A.
 - Ornithology: compass orientation, geolocator telemetry, isotope assignment; epistemic/seasonal
   reverses not implication reversal. No A.
 - Glass art: annealing stress relief, COE compatibility, conservation condition assessment; not
   certificate verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 87 CLOSED with four differing imports (clinical/vacuum/biology/craft false friends):
 - CLINICAL NUTRITION: MNA/SGA/DRI assessment, nutrient verification of diet plans; clinical. No A.
 - VACUUM/THIN FILM: ALD/sputtering/leak/stress metrology; ell_ts physical, RIE-lag etch lag. No A.
 - ORNITHOLOGY: compass orientation, telemetry, isotope assignment; reverses epistemic/seasonal. No A.
 - GLASS ART: annealing/COE/conservation craft assessment, not certificate verification. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
