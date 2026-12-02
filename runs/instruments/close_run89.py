from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a confectionery result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Wind energy / turbine engineering originals (Betz law CP=16/27 59.3% actuator-disk limit with dual-actuator/GGS exceptions; blade element momentum Rankine/Froude/Betz/Glauert annular induction factors a/a-prime iterated; wind farm wake effects minimum spacing ~3.5 rotor diameters met-tower screening; IEC 61400-12-1:2022 measured power curve AEP uncertainty assessment type/acceptance testing; IEC 61400-1 design load cases tropical cyclone/high turbulence Weibull NTM; offshore layout optimization non-convex MINLP computationally time-consuming AEP numerically intractable greedy/local-search heuristic no formal NP proof; wind resource met masts/SODAR/LiDAR long-term correlation wake loss; SCADA normal-behavior condition monitoring anomaly scores)',
        'verification/power curve is IEC 61400 performance measurement and certification, not a complexity verifier; layout hardness conditional non-convex MINLP with no SAT reduction; meteorological sampling site measurement not advice-of-sampling; no set A or ell-gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MINLP hardness conditional and unformalized',
        'a wind-energy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Photovoltaic / solar systems originals (Shockley-Queisser radiative/detailed-balance limit single p-n junction radiative recombination only; MPPT perturb-and-observe/incremental conductance/constant voltage operating-point optimization; fill factor IV sweep 50-82% IEC 61215 STC rating; IEC 61724-1 monitoring accuracy classes A/B/C performance ratio total losses; soiling ratio SR actual/expected clean power IEC 61724-1; module/string/microinverter topology grid-tie anti-islanding; PV station median degradation 0.5%/year 2010; electroluminescence correlated with open-circuit voltage CdTe characterization)',
        'testing is module/system performance assessment (I-V/flash, EL imaging, IEC 61724-1 monitoring, performance/soiling ratio, degradation/yield); the letter A is a monitoring accuracy class, not an antichecker; no set A, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; IEC class A is sensor accuracy not antichecker',
        'a photovoltaic result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Tattoo / permanent-makeup science originals (EU REACH 2020/2081 Annex XVII entry 75 needle/microblading skin-barrier injury ink absorption composition limits; Marini 2021 Q-switched MaQX burst 500-600ps micropulses 5ns superpulse 4.85 sessions clearance; Barua 2015 TRT epidermis 1-10ms ink particles 0.1-10ns or 10-100ps phagosome/foreign-body granuloma; Miranda 2019 forensic tattoo-ink trace evidence visualization/chemical analysis; Holz 2022 AM/PM tattoo-motif classification DVI secondary identifiers; Curtis 2017 XRF/ATR-FTIR/SEM-EDS ink composition decomposed remains; Serup 2025 REACH golden benchmark granuloma/sarcoidosis carbon black; Cain 2016 IR visualization latent Aum symbol identification)',
        'verification/identification are tattoo-ink/forensic assessment (AM/PM motif matching, IR/latent visualization, chemical ink composition, REACH compliance); Q-switched kinetics and granuloma biology; no SAT truth tables, NP verifier/antichecker, ell-gap or Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; forensic motif matching is not NP verification',
        'a tattoo-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Printmaking / fine-art print closure (agent returned print originals plus FRONTIER sources: Pich-Santhanam arXiv 2312.08163 Lipton-Young A^{f,s}_n subset 0,1^n anticheckers existential/nonuniform feasible anticheckers S^1_2 assumption P not equal NP conditional on EF not p-bounded we do not yet know unconditional answer; arXiv 2111.10626 provable learning/automatability membership queries no antichecker ell-gap or Boolean result; print originals relief/intaglio/lithography/screen edition impressions not copies matrix signed/numbered; catalogue raisonne expert attribution/provenance; artists proof bon a tirer plate state; edition lifetime vs late impressions paper/watermark/plate wear difficult area)',
        'printmaking verification is attribution/condition assessment of physical matrix and impression; frontier antichecker sources all conditional non-receipts with existential A and unproved feasibility; no explicit NP-verifiable set A, ell-gap or unconditional Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; frontier sources conditional/unproved',
        'a printmaking result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'all closures + welding/adhesives/snow-avalanche/chocolate = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + wind-energy/PV-systems/tattoo/printmaking = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 89: four energy/body/art false-friend closures (2026-11-29)

 - Wind energy: IEC 61400 power-curve/AEP certification; layout MINLP hardness conditional without
   SAT reduction; met sampling site measurement. No A.
 - PV systems: I-V/flash/EL/IEC 61724-1 monitoring; class A sensor accuracy not antichecker;
   performance/soiling ratios measurement. No A.
 - Tattoo science: AM/PM motif matching, IR visualization, ink chemistry, REACH compliance; forensic
   identification not NP verification. No A.
 - Printmaking: attribution/condition assessment; frontier antichecker sources conditional existential
   A with feasibility unproved. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 89 CLOSED with four differing imports (energy/body/art false friends):
 - WIND ENERGY: IEC 61400 power curve/AEP certification; layout MINLP conditional, no SAT. No A.
 - PV SYSTEMS: I-V/EL/IEC 61724-1 monitoring; class A accuracy, ratios measurement. No A.
 - TATTOO SCIENCE: AM/PM motif matching, IR visualization, ink chemistry, REACH. No A.
 - PRINTMAKING: attribution/condition; frontier antichecker sources conditional existential A. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
