from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a hydroponics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Prosthetics / orthotics originals (mechanical testing transtibial sockets worst-case configuration ISO 10328 engineering verification; body-powered harness/Bowden cable vs myoelectric residual-limb EMG control; osseointegration postoperative rehab surgery to gradual weight bearing independent ambulation; out-of-closure TR26-052 ell-gap Pessiland iff average-case hardness agnostic learning OWF no explicit antichecker A no Boolean crossing; dynamic alignment sequence transverse/sagittal/coronal via socket reaction moments; socket-pressure/alignment systematic review clinical fit; out-of-closure TR23-199 feasibly constructible anticheckers A^{SAT}_{n,n^k} conditional bounded-arithmetic implications no receipt)',
        'verification/fit check are clinical socket-fit and alignment assessment (observation, alignment jigs, reaction moments, gait analysis) and ISO 10328 worst-case device testing, not computational verification; complexity items out-of-closure conditional with no explicit A; no ell-gap crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; fit-check verification is clinical/device QA',
        'a prosthetics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Apiculture / beekeeping originals (IPM Varroa destructor economic/injury thresholds mite sampling swarm control block vertical transmission cultural/mechanical/biological/chemical controls; honey authenticity opacity IRMS/NMR/HRMS pollen analysis sophisticated adulteration; honeybee venom 12 WHO/IUIS allergens anaphylaxis CCD cross-reactivity diagnostic false positives venom immunotherapy; queen mandibular pheromone QMP grafting age worker retinue decentralized colony organization; seasonal management queen pheromone decline queen rearing swarming honey harvest; pollen nutrition monofloral vs polyfloral nurse physiology Nosema tolerance; three pillars Varroa apitechnical/chemical/resistant stocks acaricide resistance honey MRLs; capped-frame moisture 17-21% extraction breakeven)',
        'verification/authentication are honey adulteration testing and bee-health assessment, not computational verification; decentralized organization biological not NP-verifier notion; varroa treatment thresholds mite density not complexity-gap parameters; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; honey authentication is analytical chemistry',
        'an apiculture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Forensic entomology originals (mPMI Phormia regina 16.05mm larval length ADD base 10C 9 days confirmed by confession; Lucilia sericata simulation nonlinear exponential stage model Monte-Carlo error propagation temperature uncertainty up to 65% stage progress up to 75% error; development modeling 11 temperatures 7.5-32.5C degree-day runs testing curvilinear models developmental minima; body mass/clothing pig carcass 24 factorial succession blowfly then Necrodes littoralis then Piophilidae; entomotoxicology 18 cases GC/MS qualitative reliable quantitative unreliable post-feeding metabolism; Chrysomya albiceps Andean Amazon two oviposition events ADH threshold 10C 7893 ADH egg-to-adult mPMI 229h; larvae toxicological medium five drugs; Phormia regina lower developmental threshold x-intercept degree-day assumptions invalidated PMI)',
        'verification/estimation are forensic entomological assessment (mPMI via ADD/ADH, degree-day model validation, confession/ADH cross-check, larvae toxicology) corroborated by case facts; targeted complexity-term searches returned no results; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; mPMI estimation is forensic biology',
        'a forensic-entomology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Speech perception / audiology originals (auditory-visual speech perception 3-AFC percent identification phoneme boundaries normal-hearing sharp auditory reliance CI listeners weaker categorical stronger visual; CI phoneme cues CID W-22 50 monosyllabic word recognition; home-based speech perception monitoring phoneme ID digits-in-noise sentence-in-noise information transmission test-retest measurement error; QuickSIN vs word recognition quiet 5808 patients sensitivity/specificity ROC predicted classes WRQ score bands; PSAP vs hearing aid audiograms WRS K-HINT real-ear fitting verification; ASSR pediatric frequency-specific thresholds Pearson/Kappa agreement ABR acoustic reflex; spatial hearing bilateral CI localization RMS error BKB-SIN SRT head-shadow/squelch/summation; chronic otitis media air/bone conduction speech comprehension)',
        'verification/testing are audiometric/clinical assessment (word recognition, QuickSIN, ASSR thresholds, hearing-aid fitting, test-retest error, diagnostic sensitivity/specificity), not computational proof checking; spatial separation acoustic azimuth not complexity separation; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; audiometric verification is clinical measurement',
        'an audiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + nuclear-medicine/forensic-linguistics/waste/CEA-hydroponics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + prosthetics/apiculture/forensic-entomology/audiology = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 94: four rehabilitation/biological/forensic/clinical false-friend closures (2026-11-29)

 - Prosthetics/orthotics: clinical socket-fit/alignment and ISO 10328 device testing; complexity items
   out-of-closure conditional. No A.
 - Apiculture: honey authenticity chemistry and bee-health assessment; decentralized organization
   biological. No A.
 - Forensic entomology: mPMI via ADD/ADH and degree-day validation corroborated by case facts;
   complexity-term searches empty. No A.
 - Audiology: audiometric/clinical assessment (word recognition, QuickSIN, ASSR, test-retest error,
   diagnostic accuracy); spatial separation acoustic. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 94 CLOSED with four differing imports (rehabilitation/biological/forensic/clinical false friends):
 - PROSTHETICS: clinical socket-fit/alignment, ISO device testing; complexity items out-of-closure. No A.
 - APICULTURE: honey authenticity chemistry, bee-health assessment; decentralized biology. No A.
 - FORENSIC ENTOMOLOGY: mPMI ADD/ADH, degree-day validation, case corroboration; no complexity terms.
   No A.
 - AUDIOLOGY: audiometric/clinical assessment, diagnostic accuracy; spatial separation acoustic. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
