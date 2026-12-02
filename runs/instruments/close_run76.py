from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an emergency-logistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Photography / photographic imaging science originals (Gurney-Mott 1938 latent image silver speck >=4 atoms developability; photochemical development with pre-exposed control strips/densitometry; Adams zone system sensitometry N+/- development ETTR histogram; aperture f-stop sqrt2 diameter/2x light; pinned photodiode CMOS Teranishi 1980; Bayer CFA patent US3971065A 1976 spatial color sampling matched to acuity; demosaicing reconstruction and forgery artifact clues; ICC color management PCS CIELAB soft proofing; photographic conservation technical examination; film preservation generations)',
        'verification is photographic assessment only: sensitometry, zone placement, processing control strips, histogram/ETTR, demosaicing/forgery clues, ICC soft proofing and physical print examination; Bayer "sampling" is spatial color sampling, not advice-of-sampling; no set A, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; photographic verification is not SAT checking',
        'a photography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Animation / visual effects originals (Thomas-Johnston twelve basic principles squash/stretch timing arcs 1981; Fleischer rotoscoping 1915 wiggle rework visual QA; stop-motion incremental manipulation; procedural animation particle/cloth/rigid-body/hair; compositing registration/halo single-pixel matte QA; Appel 1968/Whitted 1980 ray tracing cost/fidelity tradeoff; optical motion capture millimeter ground-truth tracking for validation; physics-based VFX fluid simulation survey scalability/computational efficiency)',
        'rendering verification/simulation validation are graphics production QA (visual fidelity, registration artifacts, ground-truth tracking, timestep stability); ray-tracing cost/fidelity and VFX efficiency claims conditional on scene/model assumptions, not unrelativized P vs NP; no A, no ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; rendering QA is not proof verification',
        'an animation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Tourism / hospitality management originals (Melbourne short-break destination choice nested logit discrete choice modelling; SVR-GA hotel occupancy tuning Cost/Epsilon/Gamma RMSE 0.0186; Zenodo 14579730 SERVQUAL 22-item 1988 four-sample psychometric validation; heritage tourism TCC physical/real/effective/social capacity thresholds; SES/XGBoost daily occupancy 1-90 day horizons; TSA/IO Italian economic impact Leontief inverses/backward-forward linkages; VR heritage authenticity PLS satisfaction constructs)',
        'verification/forecasting are tourism economics and service research: destination-choice model validation, SERVQUAL gap scores, occupancy RMSE, carrying-capacity visitor thresholds, TSA-IO multipliers; complexity appears only socially (Morin, QCA, nonlinear systems); GA/XGBoost/PCA/Leontief optimizations dataset-local and conditional, no worst-case claim',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; tourism capacity is visitor numbers not advice length',
        'a tourism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Technical communication / documentation science originals (OASIS DITA 1.3 topic types/specialization constraining document types XML; ASD-STE100 Simplified Technical English controlled language one-word-one-meaning 1986/2025; Carroll minimalist instruction/error diagnosis recovery 2014; Smith peer review flawed weak at detecting inserted errors 2006; Tenbrink-Maas operating instructions ambiguity/misinterpretation 2015; Ganier text-and-picture format location-time experiment 2009; OpenALG usability testing proofreading/checklist/real users real tasks; Tang API tutorials vs crowd documentation consistency QA 2021)',
        'verification/validation are editorial proofreading, checklist review, human usability testing with real users/tasks, psychometric/empirical documentation studies and peer scrutiny; DITA "constraining document types" is XML specialization, not NP constraints; no SAT truth tables, set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; documentation QA is not NP verification',
        'a technical-communication result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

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
old = 'all closures + parapsychology/CAM/forensic-docs/emergency-logistics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + photography/animation/tourism/tech-comm = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 76: four imaging/production/service/documentation false-friend closures (2026-11-29)

 - Photography: verification sensitometry/zone/control strips/ICC soft proofing/physical exam;
   Bayer sampling spatial, not advice-of-sampling. No A.
 - Animation / VFX: rendering verification production QA (fidelity, registration, ground-truth);
   ray-tracing cost/fidelity conditional. No A.
 - Tourism: SERVQUAL/occupancy RMSE/TCC visitor capacity/TSA-IO multipliers; GA/XGBoost tuning
   dataset-local; complexity only social-science sense. No A.
 - Technical communication: editorial proofreading, usability testing, peer review, DITA XML
   specialization constraints — not NP constraints. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 76 CLOSED with four differing imports (imaging/production/service/documentation false friends):
 - PHOTOGRAPHY: sensitometry/zone/control strips/ICC/physical exam; Bayer sampling spatial. No A.
 - ANIMATION: rendering verification production QA; ray-tracing cost/fidelity conditional. No A.
 - TOURISM: SERVQUAL/occupancy RMSE/TCC visitor capacity/TSA-IO; GA/XGBoost dataset-local. No A.
 - TECHNICAL COMMUNICATION: proofreading/usability/peer review/DITA XML specialization. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). L2 index dashboard also added
this interval (11 chips, zero console errors). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
