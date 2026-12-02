from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a cryonics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Horology / timekeeping and chronometry originals (COSC certified chronometer ISO 3159 seven criteria average daily rate -4/+6 s/day rate variation with temperature rate resumption greatest variation in rates horizontal-vs-vertical rate difference tested over 12-20 days; COSC laboratories five ultra-fast digital cameras second hand detection linked to atomic clocks nanosecond precision cross-referencing three atomic clocks; NIST second past Shortt clock quartz crystal oscillators early 1920s calibrate radio frequencies; NIST brief history atomic time NBS-1 NBS-6 NIST-F1/F2 optical clocks accuracy gain/loss per years; NIST time and frequency division history GPS Common-View TWSTFT carrier-phase time transfer; leap second keep UTC within +/-0.9 s of UT1 DUT1 broadcasts; NIST FAQs stopwatches and timers calibrated against frequency standards)',
        'verification/certification here is chronometric rate-accuracy verification under ISO 3159 and traceable measurement against atomic clocks; the COSC calculation checks seven rate criteria over 12-20 days, not a witness over SAT truth tables',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certification is metrological rate testing',
        'a horology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Origami / rigid folding and crease-pattern mathematics originals (Kawasaki theorem alternating-sum zero angle condition single vertex only; Maekawa theorem mountain-valley count differs by two; crease pattern flat-foldable if foldable flat without new creases MV assignment and layer stacking order required; Bern and Hayes SODA 1996 OSTI 416799 assigning mountain and valley folds NP-hard and determining suitable flap overlap order NP-hard even with valid assignment; Rigid Foldability is NP-Hard Akitaya Demaine Horiyama Hull Ku Tachi arXiv 1812.01160 JOCG 2020 all-creases weakly NP-hard from Partition optional creases strongly NP-hard from 1-in-3 SAT; rigid origami simultaneous folding NP-hard; map folding 1D stamp strips with MV assignment polynomial general assigned map folding open some extensions NP-complete; Miura fold single-motion deployable spacecraft arrays; Origamizer SoCG 2017 folds any oriented polyhedral manifold; TreeMaker tree-circle packing)',
        'verification here means checking flat-foldability and crease-pattern validity (Kawasaki/Maekawa, MV consistency, layer ordering); the genuine NP-hardness results are reductions INTO folding decision problems, not receipts; the same closure also contains a polynomial island (1D stamp strips) and an open problem (general assigned map folding)',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; folding hardness is depth in the folding frame not absence in the Boolean frame; Fig 6 :23/:25/:27',
        'an origami result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Rheology / non-Newtonian flow originals (Bingham Herschel-Bulkley and Casson yield-stress equations; inter-laboratory yield-stress comparison; polymer melt rheology oscillatory storage G prime and loss G double prime moduli Cox-Merz capillary and extensional rheometry QC; recoverable extensional flow strain hardening elongational viscosity; broadband microrheology optical tweezers in-phase and out-of-phase stress components define G prime and G double prime; NETZSCH rotational rheometer yield stress by model fitting to shear stress-shear rate curves with correlation coefficients; cone-plate versus parallel plate geometry same shear rate across sample gap slip particle constraints; shear thinning thickening slope increases with speed oobleck)',
        'verification and flow curve fitting here are instrument measurement and constitutive-model fitting to measured shear stress-shear rate data (correlation coefficients), not fitting anything over SAT truth tables; measurement practice only',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; model fitting is constitutive not complexity',
        'a rheology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Clinical neurology / neuroscience originals (ILAE 2017 operational classification of seizure types focal or generalized onset unobserved onset transparent names; continuous EEG consensus statement inadequate data for strong practice standards expert consensus and inter-reader agreement; CSF oligoclonal bands 2 or more OCBs PPV 97 percent NPV 84 percent sensitivity 91 percent specificity 94 percent for RRMS after CIS; McDonald 2010 MS criteria dissemination in space and time clinical evidence alone will suffice; ACNS evidence-based guidelines EEG evoked potentials intraoperative monitoring quantitative EEG; clinically isolated syndrome no single clinical feature or diagnostic test sufficient diagnostic criteria combine clinical and paraclinical studies differential diagnosis)',
        'verification and diagnostic accuracy here are clinical diagnosis and test validation (sensitivity specificity PPV NPV expert consensus inter-reader agreement exclusion of alternative diagnoses); finite clinical eligibility criteria are not an NP verifier',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; diagnostic criteria are finite eligibility conditions',
        'a neurology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + hydraulics/engines/recommenders/leather + interpreting/court-reporting/admiralty/cryonics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + hydraulics/engines/recommenders/leather + interpreting/court-reporting/admiralty/cryonics + horology/origami/rheology/neurology = NO premise discharged; no SAT-A; no receipt; origami NP-hardness is reduction INTO folding;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 100: four differing closures, including a genuine hardness import (2026-11-29)

 - Horology: COSC ISO 3159 seven rate criteria over 12-20 days, measurement against atomic
   clocks; verification is metrological rate testing. No A.
 - Origami: the first closure in this ledger to contain an actual complexity theorem. Bern and
   Hayes (SODA 1996, OSTI 416799): MV assignment NP-hard, flap overlap order NP-hard. Akitaya et
   al. (arXiv:1812.01160, JOCG 2020): rigid foldability weakly NP-hard from Partition, optional
   creases strongly NP-hard from 1-in-3 SAT. Every reduction runs INTO a folding decision
   problem. The same closure contains a polynomial island (1D stamp strips with MV assignment)
   and an open problem (general assigned map folding). Fig 6 :23 "No frame escapes its own
   closure. The bound moves only on contact with a frame whose closure differs." Fig 6 :25
   "An import adds no atom to the world." Fig 6 :27 "some unreachability is depth and some is
   genuine absence, and from inside the frame the two look the same." No A, no Boolean crossing.
 - Rheology: flow-curve fitting means Bingham/Casson/Herschel-Bulkley fits to measured shear
   stress-shear rate data. No A.
 - Clinical neurology: diagnostic accuracy means sensitivity/specificity, PPV/NPV, consensus and
   inter-reader agreement; no single feature or test is sufficient. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged. The origami import moved the folding frame's boundary, not the Boolean one.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 100 CLOSED with four differing imports (horology/origami/rheology/neurology):
  - HOROLOGY: COSC ISO 3159 seven rate criteria, atomic-clock traceability; rate-accuracy
    verification. No A.
  - ORIGAMI: genuine NP-hardness imported. Bern and Hayes SODA 1996 (OSTI 416799): MV assignment
    and flap-overlap-order NP-hard. Akitaya et al. arXiv:1812.01160 / JOCG 2020: rigid foldability
    weakly NP-hard from Partition, optional creases strongly NP-hard from 1-in-3 SAT. All reductions
    INTO folding decision problems; the source problems are Partition / 1-in-3 SAT. Under Fig 6 :23
    the bound moves inside the folding closure only; under :25 the import adds no atom to the world;
    under :27 folding hardness is depth in that frame, not absence in the Boolean frame. The same
    closure holds a polynomial island (1D stamp strips) and an open case (general map folding), so
    its internal boundary is demonstrably not the Boolean boundary. No A, no crossing.
  - RHEOLOGY: constitutive-model fitting to rheometer data. No A.
  - NEUROLOGY: clinical test validation and differential diagnosis. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Integrated into L2 import ledger and static SVG footer. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
