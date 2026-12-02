from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a paleoclimate result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Pyrotechnics / fireworks originals (black powder sulfur/charcoal/potassium nitrate oxidizer-fuel basis; pyrotechnic composition non-detonative self-sustaining exothermic reactions 0.1-10 mJ spark sensitivity friction/impact/static tests; fireworks stars fuel/oxidizer/colorant/binder Sr red Ba green Cu blue shell burst dynamics; delay composition slow constant burn-rate dependencies on fuel/oxidizer/ratio/particle size; pyrotechnic colorant BaCl 511-533nm SrCl 617-646nm CuCl 403-456nm flame test atomic emission potassium ionization suppression; out-of-closure TR23-199 feasible anticheckers meta-mathematical question and CCC 2019 Gap-MCSP magnification conditional implications)',
        'pyrotechnic sources supply fuel/oxidizer mixtures, burn rates and sensitivity tests, encoding no Boolean formula and giving no reduction into SAT; treating mixture ratios as Boolean vectors is a stipulated encoding, not a theorem; the only antichecker sources are out-of-closure and conditional; no set A, no ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; mixture-as-Boolean encoding stipulated not proved',
        'a pyrotechnics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cosmetic science / cosmetology originals (SCCS 12th revision NAM in vitro/in silico IATA NGRA safety evaluation PBTK parameter verification; preservative challenge test GMP/raw-material control preservative-effect verification shelf-life O/W W/O stability; 21 CFR 201.327 in vivo SPF MED solar simulator erythema action spectrum plus in vitro critical wavelength 370nm and HPLC verify padimate O/oxybenzone; AOCS emulsions O/W W/O HLB scale 0-20 HLD coalescence; moisturizer humectants/emollients/occlusives surfactants patch testing tolerability; FDA GRASE final formulation testing UVA I/UV ratio 0.7; oxidative hair dyes cuticle beta/delta layer polymerization transition metals)',
        'verification resolves to preservative challenge tests, HPLC assays, in vivo/in vitro SPF, PBTK parameter verification, clinical patch testing and final formulation testing; cosmetic testing implying NP verification is a category error with no receipt; no set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; formulation/safety tests not NP verification',
        'a cosmetic-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Mortuary science / thanatochemistry originals (PMI estimation systematic review thanatological signs vitreous humor chemistry forensic entomology thanatomicrobiome omics; Frontiers 2025 thanatochemistry electrolyte shifts protein degradation metabolite accumulation evidence-based validation; embalming formaldehyde arterial/cavity sanitization/presentation/preservation verifying family permissions and body identity; cremation 871-982C furnace ash composition standards; rigor mortis ATP-depletion actin-myosin stiffness for time of death; post-mortem chemistry necrochemistry vitreous/CSF biochemical PMI and toxicology sample preservation; body donation AATB/AMERA/HTA accreditation standards)',
        'verification/preservation denote mortuary practice (verifying identity/permissions, sanitization-presentation-preservation, forensic PMI method validation) not NP verification; adjacent SAT-sampling/BPP^NP slides give no construction and explicitly decline to assert P not equal NP; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; mortuary verification is practice not computation',
        'a mortuary-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Additive manufacturing / 3D printing originals (SFCDecomp minimum turn cost 3D printing NP-hard via grid-graph Hamiltonian circuit Itai and 9-cluster gadgets binary turn indicator A_ijk in MTZ/MIP; PC-MPC equivalent PC-TSP NP-hard linear reduction beam search no global optimum; build-orientation page explicitly cites no NP-hardness for general multi-objective polynomial arrangement single criteria; support structure Steiner tree analogy with no reduction claimed; B-rep slicing support from normals/hanging edges discretization error; AM metrology tolerance/qualification XCT optical inspection; MajhiSoCG1998 polynomial O(n^2)/O(n^3) geometric build-direction algorithms)',
        'genuine conditional NP-hardness imported by reduction from pre-existing NP-hard problems (grid Hamiltonicity, PC-TSP); A_ijk is a binary turn-cost parameter, not an antichecker; support hardness only an analogy, build orientation explicitly not claimed NP-hard; dimensional QA is physical inspection; no SAT set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; AM hardness imported by reduction, A_ijk turn-cost parameter',
        'an additive-manufacturing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + brewing/dairy/audio-psychoacoustics/paleoclimate = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + pyrotechnics/cosmetics/mortuary/AM-3Dprinting = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 80: four chemistry/practice/manufacturing false-friend closures (2026-11-29)

 - Pyrotechnics: fuel/oxidizer/burn-rate/sensitivity chemistry; mixture-as-Boolean is stipulated;
   antichecker sources out-of-closure conditional. No A.
 - Cosmetic science: challenge tests, HPLC/SPF assays, PBTK verification, patch testing — formulation
   and safety science, not NP verification. No A.
 - Mortuary science: embalming/PMI/identity verification mortuary practice; adjacent BPP^NP slides
   decline to assert P not equal NP. No A.
 - Additive manufacturing: conditional NP-hardness imported by reduction (grid Hamiltonicity, PC-TSP);
   A_ijk turn-cost parameter not antichecker; support hardness analogy only. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 80 CLOSED with four differing imports (chemistry/practice/manufacturing false friends):
 - PYROTECHNICS: fuel/oxidizer chemistry; mixture-as-Boolean stipulated; antichecker sources
   out-of-closure conditional. No A.
 - COSMETIC SCIENCE: challenge/HPLC/SPF/PBTK/patch tests formulation-safety. No A.
 - MORTUARY SCIENCE: embalming/PMI/identity verification practice; BPP^NP slides decline claim. No A.
 - ADDITIVE MANUFACTURING: conditional NP-hardness by reduction; A_ijk turn-cost not antichecker;
   support hardness analogy only. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
