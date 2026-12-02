from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a glass-art result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Welding / joining science originals (friction stir welding TWI 1991 solid-phase below melting non-consumable rotating tool nugget/thermomechanically affected zone; US5460317A FSW probe/tool patent priority 1991-12-06; Goldak double-ellipsoid Gaussian heat source FEM 1984; Grade 92 steel HAZ CGHAZ/FGHAZ/ICHAZ/SCHAZ and type-IV creep failure dilatometry EBSD/TEM; NDE VT/RT/MT/PT/UT against AWS D1.1 acceptance criteria cannot by itself measure serviceability; AWS D1.1/D1.5/D1.8 ASNT SNT-TC-1A/CP-189 UT/PAUT detection false-call overall-rating scores; ASME BPVC 1911/1915 Section V NDE Section IX welding qualification; Masubuchi residual stress/distortion/buckling/friction stir tool retraction reversal)',
        'verification/inspection are weld QA pass/fail and inspection-performance statistics; HAZ regions physical zones by peak temperature, NDE measurement truth tables good/bad weld classes not SAT truth tables; no verifier soundness/completeness, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; weld QA is not NP verification',
        'a welding result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Adhesive bonding originals (five adhesion mechanisms mechanical interlocking/ionic-covalent-hydrogen/dispersive van der Waals/electrostatic/diffusive surface energy Young-Dupre wetting; surface prep plasma/flame/wet chemistry priming failure modes cohesive/adhesive/interfacial Mode I/II/III electrically-debondable; epoxy amine/anhydride/phenol/thiol hardeners stoichiometric mixing Tg exothermic cure aerospace; cyanoacrylate moisture-initiated anionic chain-growth thin bond line low shear; accelerated testing temperature/moisture/vibration/voltage/UV chemiluminescence oxidation statistical lifetime; ASTM D1002 lap-shear comparative explicitly not design-allowable; ASTM D903 peel/strip destructive joint test peel literal reverse-of-bonding; DIN 2304-1/EN 923 quality chain)',
        'verification/testing are bond-strength, durability and environmental-aging assessment (lap-shear, peel, accelerated aging, verifiable engineering requirements); debond/peel reversals domain-internal not implication reversals; no SAT set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; peel is physical reversal not logical',
        'an adhesive-bonding result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Snow / avalanche science originals (snowpack evolution computer models validate numerical snow-cover simulation; EAWS operational forecasting/warning prevent loss of life; avalanche danger scale 5 levels very high/high/considerable/moderate/low function of snowpack stability/frequency distribution/avalanche size; snowpack stability local propensity to avalanche Reuter/Schweizer 2018; stability test propagation saw test/rutschblock field tests giving local stability class frequency distribution over terrain; expert workflow stability/frequency/size matrix to danger class; SNOWPACK/CROCUS/SNOWMODEL degree-day conditional physical models; slab avalanche brittle fracture Griffith criterion stress concentration 1969; crack propagation propensity interplay slab/weak layer The Cryosphere 2016)',
        'forecasting/stability tests are hazard assessment and field snowpack tests; danger levels ordinal classes not Boolean decision classes; complex physical multi-property interaction not complexity; computational models conditional physical simulations; no set A, advice gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hazard assessment is not NP verification',
        'a snow-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Chocolate / confectionery science originals (cocoa butter Forms I-VI polymorphs tempering to Form V gloss/snap/bloom resistance WAXS/DSC/SAXS; cocoa fermentation/drying/roasting flavor aromatics/tastants/chemical feeling trained panel GC-O/sensomics Boolean search as database query operator; conching time/temperature/shear six odorants SIDA/GC-MS complex viscosity aroma retention/flow; hard candy glassy state kinetic stability/restricted molecular mobility sucrose recrystallization graining stickiness shelf life; sweetened condensed milk lactose seeding max 10um crystal first grade avoids sandiness; emulsifiers caramel/toffee fat globule dispersion viscosity/bloom inhibition; FTIR PLS-DA fat/sugar bloom 100% sensitivity/specificity empirical chemometric result; filled chocolate storage 6/12/20/30C 2-26 weeks trained panel ISO 8586 hardness L*/b* color)',
        'quality verification confectionery chemistry/sensory assessment (polymorph/tempering, GC-O, DSC/XRD/SAXS, FTIR-chemometrics, crystal size, trained panels); Boolean search is database query not Boolean formula; 100% sensitivity measured classification not complexity reduction; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Boolean query is not SAT logic',
        'a confectionery result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + clinical-nutrition/vacuum-thinfilm/ornithology/glass-art = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + welding/adhesives/snow-avalanche/chocolate = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 88: four engineering/snow/confectionery false-friend closures (2026-11-29)

 - Welding: NDE QA pass/fail and AWS/ASME qualification; good/bad weld classes not SAT truth tables.
   No A.
 - Adhesive bonding: lap-shear/peel/accelerated-aging assessment; peel debonding domain-internal reversal.
   No A.
 - Snow/avalanche: EAWS ordinal danger scale, field stability tests, conditional physical models;
   complex physical interaction not complexity. No A.
 - Chocolate/confectionery: polymorph/tempering/conching/sugar glass/FTIR chemometrics; Boolean search
   a database query operator. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 88 CLOSED with four differing imports (engineering/snow/confectionery false friends):
 - WELDING: NDE QA pass/fail, AWS/ASME qualification; weld classes not SAT tables. No A.
 - ADHESIVES: lap-shear/peel/aging assessment; peel debond domain-internal reversal. No A.
 - SNOW/AVALANCHE: EAWS ordinal danger scale, field stability tests, conditional physical models. No A.
 - CHOCOLATE: polymorph/conching/sugar glass/chemometrics; Boolean search database operator. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
