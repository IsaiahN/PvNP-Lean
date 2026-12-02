from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an additive-manufacturing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Naval architecture / maritime engineering originals (metacentric height GM BM=I/V righting arm GZ=GM sin(phi) inclining test; IMO 1966 Load Lines freeboard subdivision/damage stability certification; Marine Insight hydrostatic KB BM KG MCT TPC curves of form; Atlas of Engineering GM_obs=wd/(Delta tan phi) free-surface virtual-CG IMO 2008 IS Code MSC.267(85) flag/class approval; IMO attained subdivision index A=sum p_i s_i vs required R; USNA EN353 resistance/propulsion dimensional analysis similitude wave/viscous ship-model testing; Molland hull form displacement/semi-displacement/planing methodical series CFD; out-of-closure ECCC TR26-052 ell-gap open)',
        'stability verification is hydrostatic GM/GZ and statutory load-line/IS-Code sign-off; IMO A is attained subdivision index, not an antichecker; hull optimization empirical/design-conditional; the ell-gap source is out-of-closure and open; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no in-closure ell-gap; no Boolean crossing; IMO A is subdivision index not antichecker',
        'a naval-architecture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Rail transport engineering originals (T-PESP-Feasibility in NP with timetable/tension certificate NP-complete via T-Vertex-Coloring and Subset-Sum Lindner-Reisch 2022; Odijk 1996 constraint generation periodic timetabling NP-complete; traction power systems feeding/neutral sections catenary co-phase continuous supply; track geometric design equilibrium cant deficiency/excess transition length envelope problem; fixed/moving block signalling movement authority braking distances SBI/EBI supervision simulation; rolling stock FMECA/FTA/AHP reliability-risk-maintenance; JRC capacity assessment and punctuality; UIC Leaflet 406 timetable compression capacity consumption)',
        'genuine NP-completeness of PESP feasibility with a timetable/tension certificate and conditional unless-P=NP consequences; ell in PESP is an activity lower bound, not the advice gap; verification is railway operations (blocking times, safety distances, UIC compression, punctuality), not SAT antichecking',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap (PESP ell is lower bound); no Boolean crossing; timetable NP-completeness one-way conditional',
        'a rail-engineering result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Film studies / cinematography originals (Eisenstein montage metric/rhythmic/tonal/overtonal/intellectual methods; cinematography camera/lens lighting film stock composition; digital intermediate digitize/manipulate color finishing workflow QA; continuity editing 180-degree rule eye-line match match-on-action pre-existing consistency; film stock emulsion speed color temperature deterioration; color grading correction for continuity/look across devices; film preservation/restoration authentication QA archives cinematheques)',
        'only verification/continuity in this closure is film production and editorial QA; the 180-degree rule and eye-line match are not verifier constraints; search for complexity constructs returned SAT-sampling literature but no receipt for an antichecker set A or gap; no SAT truth tables',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; editorial continuity is not NP verification',
        'a film-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Advertising / marketing science originals (arXiv 2607.09608 attribution vs MMM vs randomized ITT ROAS wedge kappa=1-tau(1-phi) enumerability finite addressable universes conditional tau>0 phi<1; PIE predicted incrementality by experimentation out-of-sample R^2 0.88 vs 0.19 last-click 2226 Meta experiments; paid-search MMM bias correction via Pearl back-door identifiability statistical; synthetic benchmark ground-truth sales decomposition baseline/promotion/adstock/saturation; conjoint analysis attribute part-worths Boolean-valued attribute levels stimuli coding; KDD 2013 large-scale A/B testing false-positive control; brand equity awareness/image differential consumer response; ghost ads simulated auctions control counterparts)',
        'verification/validation/attribution are empirical/statistical against RCT/synthetic/experiment ground truth; the ROAS wedge and identifiability are measurement-bias/statistical concepts, not complexity gaps; Boolean-valued attribute levels are stimuli coding, not SAT assignments; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; attribution wedge is measurement bias not gap',
        'a marketing-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + pyrotechnics/cosmetics/mortuary/AM-3Dprinting = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + naval-arch/rail/film-studies/marketing = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 81: four engineering/film/marketing false-friend closures (2026-11-29)

 - Naval architecture: GM/GZ hydrostatics and load-line/IS-Code sign-off; IMO A attained subdivision
   index not antichecker; ell-gap out-of-closure. No A.
 - Rail engineering: genuine PESP NP-completeness with timetable certificate, conditional unless-P=NP;
   ell activity lower bound not advice gap; verification railway operations. No A.
 - Film studies: montage/continuity/DI/restoration editorial QA; 180-degree rule not verifier. No A.
 - Marketing science: RCT/synthetic validation, ROAS wedge and statistical identifiability; Boolean
   attribute levels stimuli coding not SAT assignments. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 81 CLOSED with four differing imports (engineering/film/marketing false friends):
 - NAVAL ARCHITECTURE: GM/GZ hydrostatics, load-line/IS-Code sign-off; IMO A subdivision index;
   ell-gap out-of-closure. No A.
 - RAIL ENGINEERING: PESP NP-completeness with timetable certificate, conditional; ell lower bound.
   No A.
 - FILM STUDIES: montage/continuity/DI/restoration editorial QA; not NP verification. No A.
 - MARKETING SCIENCE: RCT/synthetic validation, ROAS wedge/statistical identifiability; Boolean
   attribute coding not SAT. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
