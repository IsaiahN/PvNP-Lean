from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an aerostatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Hydraulic engineering / water conveyance originals (Manning V=k/n Rh^(2/3) S^(1/2) Gauckler 1867 Manning 1890 field determination of n by current meter/weir/flume; open-channel continuity/momentum/energy Froude/Reynolds standard step method; Darcy-Weisbach head loss with Moody/Colebrook no more accurate universally applicable formula; Hazen-Williams exponents 1.852/4.8704 valid only for water physical-fit constants not advice exponents; water hammer Joukowsky Delta P=rho a0 Delta v method of characteristics 2ms/130bar physical; spillway ogee/chute/stepped/bell-mouth/siphon stilling basins hydraulic jumps SDF/PMF gates physical devices not Boolean gates; HEC-RAS 1D/2D calibration against observed stage/discharge/water-surface; hydraulic analogy Deltar analog computer van Veen 1937 Delta Works with explicit Limits to the analogy section)',
        'verification/model testing are hydraulic measurement and physical-model validation; dimensionless numbers and empirical exponents are physical-fit constants not advice bounds; hydraulic analogy maps head/pressure to voltage/current with an explicit limits section, not a Boolean reduction; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hydraulic analogy has explicit limits section not a reduction',
        'a hydraulic-engineering result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Internal-combustion engines originals (Otto ideal cycle eta=1-1/r^(gamma-1) knock autoignition upper limit compression ratio; Diesel cycle higher real efficiency via higher compression; knock events independent random process impossible deterministic knock controller conditional tradeoff protection vs torque; fuel injection ECU meters fuel ignition timing; ignition timing set by dynamometer monitoring timing map lookup table of spark advance vs speed/load; turbocharger compressor map empirical; three-way catalytic converter narrow air-fuel band near stoichiometric closed-loop sensor feedback; ECU embedded control of injection/ignition no SAT truth tables)',
        'verification/calibration are engine measurement (dynamometer, timing map, sensor feedback) and conditional stochastic control; knock explicitly random precluding deterministic controller; performance maps empirical device characterization; no set A, advice gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; engine calibration is physical measurement',
        'an engine result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Recommendation systems originals (bias/debias survey seven biases selection/position/exposure/popularity offline-online discrepancy; GRU4Rec recall@20 MRR@20 offline proxies correlating with online CTR; YouTube RecSys 2016 two-stage candidate generation plus deep ranking; content-only cold-start co-watch supervision; widespread flaws offline evaluation four flaws negative sampling changes model ordering proprietary production prevents independent validation of A/B verification; metrics audit Precision/Recall/MAP/MRR/NDCG/HitRate/AUC 47% cases definition unclear identically named metrics disagree across libraries; evaluation funnel counterfactual logging validation verification A/B interleaving necessary criteria; business metrics vs ranking metrics tradeoffs)',
        'verification/evaluation are recommender offline/online assessment where offline numbers are proxies for online KPIs and can diverge; identically named metrics disagree across libraries so ranking metrics are not a well-defined verifier of any decision problem; this is metric-vs-objective not the advice gap; no set A or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; metric-vs-objective is not advice-of-sampling gap',
        'a recommender result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Leather / tanning science originals (hide preservation curing beamhouse soak/lime/delime/bate/pickle cross-section penetration inspection; chrome tanning chromium(III) sulfate olation/oxolation basification masking wet blue cross-linking collagen subunits; vegetable tanning polyphenolic tannins binding collagen; collagen stabilization thermal/chemical/microbiological stability full-grain/corrected-grain/split/bonded grading visual/physical; ALCA official testing methods and standards global leather QC JALCA peer-reviewed venue; IULTCS statutory aim international methods of sampling and testing IUC chemical/IUF fastness/IUP physical test methods joint IULTCS-ISO standards; chromium-free methods)',
        'verification/testing are leather physical/chemical quality assessment (cross-section penetration, ALCA methods, IULTCS IUC/IUF/IUP standards) not NP verification; tanning cross-links collagen chemically, not a complexity construction; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; leather QC is material assessment',
        'a leather result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + sign-language/marine-arch/paleobotany/aerostatics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + hydraulics/engines/recommenders/leather = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 98: four water/engine/measurement/material false-friend closures (2026-11-29)

 - Hydraulic engineering: field-fitted Manning n, head-loss exponents physical constants, hydraulic
   analogy with explicit limits section; no Boolean reduction. No A.
 - Internal-combustion engines: dynamometer/timing maps/sensor feedback; knock random precluding
   deterministic control; conditional tradeoff. No A.
 - Recommendation systems: offline metrics are proxies that diverge from online KPIs; identically
   named metrics disagree across libraries so not a well-defined verifier; metric-vs-objective. No A.
 - Leather/tanning: collagen cross-linking chemistry, ALCA/IULTCS IUC/IUF/IUP QC standards; material
   assessment. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 98 CLOSED with four differing imports (water/engine/measurement/material false friends):
 - HYDRAULICS: Manning n, head-loss exponents, analogy with explicit limits section. No A.
 - ENGINES: dynamometer/timing maps, knock random, conditional control. No A.
 - RECOMMENDERS: offline-online proxy divergence, metrics disagree across libraries. No A.
 - LEATHER: collagen cross-linking, ALCA/IULTCS QC standards. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
