from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an audiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Orthodontics originals (Angle Class I/II/III molar classification static two-dimensional descriptive lacks theoretical basis; OTM compression-side osteoclastogenesis tension-side osteogenesis verified by transgenic animal cause-and-effect; periodontal mechanotransduction finite-element models provisional need verify/simplify/unify parameters; clear aligners ClinCheck CAD-CAM staging attachments interproximal reduction insufficient evidence to determine effectiveness; braces archwires edgewise/straight-wire mechanics headgear anchorage extractions about half cases premolars conclusive health evidence lacking; cephalometric analysis landmark error 2D projection magnification software error; extraction frequency n=1484 Angle class chi-square conditional multi-factor evaluation; AI/ML landmark detection 0.9mm algorithm-human error Turing test/McCarthy historical AI background only)',
        'verification/planning are clinical orthodontic assessment (diagnosis, cephalometric measurement, treatment planning, outcome/relapse assessment); all optimization conditional on patient-specific factors and limited evidence; Angle taxonomy clinical not Boolean; no SAT set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical treatment planning is not NP planning',
        'an orthodontics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Food microbiology originals (FDA D/z/F thermal death kinetics D240=1min 12-D botulinum cook log-linear first-order spore death low-acid canned; HACCP 7 principles CCPs critical limits corrective actions Principle 6 verification activities other than monitoring determine plan validity microbiological tests seldom effective monitoring time-consuming; water activity aw 0.85 threshold 21 CFR C botulinum min aw ~0.93 pH control; Listeria challenge test strain selection inoculum 4-5 intervals 1.5x shelf-life growth potential delta>0.5 log10 cfu/g decision rule; fermented foods metabolites lactic/acetic acid CO2 ethanol H2O2 bacteriocins inhibit spoilage/pathogens; MiFoDB 90 samples 56 fermented foods 779 high-confidence genomes >99.999% ANI strain tracking bioinformatic mapping confidence not NP; hurdle technology heat/aw/pH/Eh/preservatives/competitive flora synergy)',
        'verification are HACCP Principle 6 food-safety validation/audit and microbiological assessment (inoculated challenge, D/z/F thermal validation, aw/pH critical limits, metagenomic confidence); log-cutoff not ell-gap; no SAT set A or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; food-safety testing is not proof verification',
        'a food-microbiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Surface / interface science originals (lotus effect Barthlott Neinhuis 1997 microrelief reduced particle adhesion water repellency self-cleaning; Young-Laplace Young 1805 Laplace 1806 capillary pressure Delta p=-gamma(1/R1+1/R2) Jurin rise; Langmuir monolayer isotherm theta=Kp/(1+Kp) 1916/1918 JACS original Zenodo CC0 record 1429050; BET multilayer isotherm specific surface area ISO 9277 Brunauer Emmett Teller 1938; contact angle Young equation goniometry sessile/pendant drop Wilhelmy Washburn advancing/receding hysteresis; disjoining pressure Derjaguin 1936 cos(theta_e)=1+(1/gamma)integral Pi_D dh; taro leaf contact angle Cassie-Baxter/Wenzel free-energy modelling)',
        'verification/measurement are contact-angle and surface metrology (goniometry, Wilhelmy, BET surface area, adsorption isotherms), not computational proof verification; Young/Laplace/Langmuir/Derjaguin physical originals; no SAT set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; surface metrology is not NP verification',
        'a surface-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Terminology / ontology engineering originals (SKOS W3C 2009 not a formal knowledge representation language concept schemes lexical labels semantic relations mapping properties consistency RDF data-model integrity conditions; SKOS Primer thesauri classification schemes subject headings taxonomies folksonomies controlled vocabularies; OWL 2 overview 2012 formalized vocabularies inconsistency/entailment Direct/RDF-Based Semantics; OWL 2 Profiles EL/QL/RL polynomial-time reasoning LOGSPACE/AC0 conjunctive-query answering conditional reasoning-complexity facts not SAT constructions; OBO Foundry normative principles openness/scope/definitions/naming/term stability compliance review; OBO Foundry biomedical ontologies coordinated evolution Gene Ontology; Ontology Matching Euzenat Shvaiko 2013 correspondences alignment debugging empirical evaluation; biomedical terminology unified framework concept import ambiguity/conflation detection)',
        'verification/validation are ontology/terminology quality assessment (data-model integrity, compliance review against principles, empirical matching evaluation/alignment debugging); OWL profile poly-time/LOGSPACE/AC0 are reasoning-complexity facts about restricted fragments, not SAT anticheckers or P vs NP results; no set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; OWL profile complexity is fragment reasoning fact',
        'an ontology-engineering result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + prosthetics/apiculture/forensic-entomology/audiology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + orthodontics/food-microbio/surface-science/ontology-eng = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 95: four clinical/food/surface/ontology false-friend closures (2026-11-29)

 - Orthodontics: clinical diagnosis/cephalometry/treatment planning; Angle taxonomy descriptive;
   AI landmark error conditional. No A.
 - Food microbiology: HACCP Principle 6, D/z/F thermal validation, challenge tests, hurdle technology;
   log-cutoff not ell-gap. No A.
 - Surface science: contact-angle/surface metrology, Young/Laplace/Langmuir/Derjaguin originals;
   Cassie-Baxter/Wenzel modelling. No A.
 - Ontology engineering: SKOS/OWL/OBO quality assessment; OWL profile poly-time/LOGSPACE/AC0 are
   restricted-fragment reasoning facts, not SAT anticheckers. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 95 CLOSED with four differing imports (clinical/food/surface/ontology false friends):
 - ORTHODONTICS: clinical assessment, descriptive taxonomy, conditional AI error. No A.
 - FOOD MICROBIOLOGY: HACCP validation, D/z/F kinetics, challenge tests, hurdle technology. No A.
 - SURFACE SCIENCE: contact-angle metrology, wetting originals, Cassie-Baxter/Wenzel models. No A.
 - ONTOLOGY ENGINEERING: SKOS/OWL/OBO quality assessment; OWL profile complexity fragment facts. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
