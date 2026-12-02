from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a leading-indicator result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Persistent flaky test failures originals (Micco Google 2016 flaky 1.5 percent run rate 16 percent tests 84 percent pass to fail transitions flaky human nature ignore alarms history false signals quarantine automatically could easily mask real race condition 3 consecutive failures lowers false positives delays discovery real break persistently failing test clear signal fix test even if bug succeeds 4 of 5 pass not evidence residual vanished; Luo 2014 FSE 201 flaky fix commits 51 projects non deterministic undermines regression can hide real bugs should not simply removed disabled; Thummalapenta Microsoft 2022 closes bug removes quarantine further failures block validation only suppress results 49K flaky 160K rescued sessions auto unquarantine time window; Gruber Fraser 2022 335 developers loss trust pass means no regression fail means rerun auto report disable rerun disable delays loses feedback; FlakeFlagger Zenodo 5014076 rerun 24 projects 10000 times some still undetected precision 11 to 60; Saffron 2019 run until passes boy who cried wolf retry count 2 or 10 delete forget; pytest xfail strict false manual quarantine dangerous permanent)',
        'persistent residual not single red run nor aggregate rate residual indexed slot stays flat non shrinking after repeated chances noise trends down reruns effort quarantine aims refusal instrument not term mechanism checks green build pass direction wrong reversers rerun until pass quarantine classifier trained desired outcome threshold trends effort',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; local transfer record Boolean transfer unestablished',
        'a persistent-test-failure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Recurring incidents and bug reopen originals (normalization deviance 2010 persistent chronic deviations standards rule violations rationalization if disaster hasnt occurred by now it never will; NASA TM 2020 220573 recurring human spaceflight causes failures organizations learn inadequate schedule controls task analyses design processes organizational safety culture specific fixes minimal effect frequency severity; CIRS review 2022 weak actions failed prevent recurrence 8 year study direct cure identified issue visible sharp end follow up never reported; reopened bugs 2202.08701 94 percent reopened due patch issues incorrect patch identified before reopening; non reproducible bugs 2108.05316 intermittent marked low priority closed after 12 weeks quiet lack cooperation removes report; residual defects 2604.26667 residual faults do not manifest outliers metric space ranking salience fails locate; psychological safety 2026 dissent attenuated hierarchical boundaries term removed agenda not residual decline; NASA PD AP 1305 risk rating symptomatic treatment without overall correction basic cause residual risk)',
        'candidate set bound prediction generating terms each repair report one emission fix targets last report while term diffuse no owner flat recurrence means generator live loop rewards closures not shrinkage reversers tickets resolved flat recurrence counts fixes rather recurrence patch counts leaky last status term pruned for lack attention absence looking mistaken vanishing residual',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; misdirected repair examples filters',
        'a recurring-incident result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Residual diagnostics and model criticism originals (Gelman Meng Stern 1996 posterior predictive assess fitness single model discrepancies including patterns residuals chi2 min 80 3 SD lack fit under chi2 50 versus no surprise under chi2 250 minus chi2 200 same mean 50 wider SD 30 no multiple comparison adjustment d infinite; Cook 1977 D_i t_i squared over p times h_ii over 1 minus h_ii splits outlier y from leverage X equal D different wrong terms outlier need not influential influence invisible usual residual plot; Ramsey RESET 1969 finite powers yhat squared cubed k F test omitted nonlinearity term outside span invisible specification errors leave residuals normal nonzero means persistence not size; model adequacy 1996 curvature missing squared term funnel variance standardized residual greater 3 flag not refusal; residuals II 2001 outliers not necessarily bad points inconsistent model valuable info partial component residual plots added variable plots Bonferroni; Gelman Shalizi 2013 model checking error probes with enough data any analyst reject any model rejection gives no address; Anscombe quartet identical mean variance correlation regression R2 different structure',
        'candidate set enumerable p columns RESET powers discrepancies persistent nonzero mean omitted variable curvature missing term refusal residual persists does not trend re fitting replication reparameterization reversers diagnostic only liked terms RESET blind outside span residual shrinks yardstick change GMS same mean chi2 50 versus 250 minus 200 Anscombe identical summaries non enumerable continuous image d infinite wholesale rejection no term to point',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; statistical filters',
        'a residual-diagnostics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Scientific anomaly persistence originals (Crivellin Mellado 2024 anomalies particle physics signature include more than single channel or measured independent experiments systematic uncertainty difficult human error not in significance X17 above 6 sigma across setups detectors beam energies angles targets multi lepton confirmed Run2; Lyons 2021 type 1 prime errors non replications never reach 5 sigma 750 GeV diphoton about 500 papers vanished six more months; 5 sigma origin 2013 3 4 sigma effects gone more data look elsewhere factor two systematics v c requires above 8 sigma prior points refusal measuring frame not term Jeffreys Lindley fixed p flips data grow; CERN Courier 2023 g minus 2 4.2 to 1.5 under lattice R K returned SM overlooked background 5.1 versus 4.9 unreasonable unknown unknowns; pseudoreplication 2020 measured values exceed genuine replicates wrong N p 0.024 correct N 0.12 doubling does not sharpen; OPERA 2012 60 ns two GPS timing errors faulty fibre plus master clock flaw reconstruct early arrival removed frame corrected; canals Mars resolution limit illusion dissolved Mariner 4 1965)',
        'persistent non trending cross frame licenses refusal held term trending down single instrument threshold only refuse measurement or frame not term anomaly artifact calibration resolution N counting Fig 5 :61 64 term most worth refusing may not in library point at unmodelled frame missing term reversers tuned free parameters single instrument threshold alone 5 sigma convention',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physics analogues filters',
        'an anomaly-persistence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'instrument the middle link, not the link with the most measurements, a reading below the break is of nothing, local optimization is a mirage; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'instrument the middle link, not the link with the most measurements, a reading below the break is of nothing, local optimization is a mirage; + persistent-test/recurring-incident/residual-diagnostics/anomaly-persistence: refuse the enumerable bound term with a persistent non-trending residual, not the instrument or the last report; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 138: which term is wrong — persistent and flat residual (WATSON derived) (2026-11-29)
Fig 5 :57-68 mined: candidates enumerable, refusal points at the term whose residual persists and does not
trend down (shrinking test read with opposite sign). Four differing rooms all close negative.
 - Persistent tests: a persistently failing test is a clear signal; quarantine aims refusal at the instrument,
   not the term it tests; rerun-until-pass, classifiers and effort-linked thresholds silence the residual.
 - Recurring incidents: tickets-resolved rises while the term's residual stays flat; fixes target the last
   report; absence of attention is mistaken for a vanishing residual.
 - Residual diagnostics: enumerable candidate terms (columns, RESET powers, discrepancies); persistence,
   not size, is the signal; with enough data any model can be rejected, which gives no address.
 - Anomaly persistence: persistent + non-trending + cross-frame licenses refusal; trending or single-instrument
   anomalies point at the measuring frame, not a term (OPERA, canals, pseudoreplication).
Derived: refuse an enumerable bound term by persistent residual and check the direction separately.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 138 CLOSED with four WATSON-derived refusal-selection rooms (persistent tests / recurring incidents / residual diagnostics / anomaly persistence):
  - PERSISTENT TESTS: "a persistently failing test is giving a clear signal" — a flat, non-shrinking residual
    indexed by slot, not a single red run or aggregate rate. Quarantine aims the refusal at the instrument
    instead of the term it tests (Google: could mask a real race condition; Microsoft: only suppress results;
    pytest: dangerous permanently). Reversers rerun-until-pass (10,000 reruns still missed flakes), outcome-trained
    flakiness classifiers, and thresholds that trend with effort.
  - RECURRING INCIDENTS: each repair acts on a report, not the term; tickets-resolved rises while the term's
    residual stays flat (94% of reopened bugs follow an incorrect patch; intermittent bugs closed after 12 quiet
    weeks; normalization of deviance turns a persistent anomaly into an accepted baseline). "Voice fails to scale"
    removes a term from the agenda because attention declined, not the residual. Absence of looking is not absence
    of a prediction-generating term.
  - RESIDUAL DIAGNOSTICS: candidates are enumerable — p columns of X (Cook's D_i splits outlier from leverage),
    RESET powers, posterior predictive discrepancies. Persistence, not size, is the signal (specification errors
    leave residuals normal with nonzero means). "With enough data any analyst can reject any model" — rejection
    gives no address. Reversers liked-term-only diagnostics, yardstick change (chi2_50 vs chi2_250-chi2_200 with
    same mean; Anscombe), non-enumerable models (d infinite).
  - ANOMALY PERSISTENCE: persistent + non-trending + cross-frame licenses refusal of a held term (X17 above 6 sigma
    across setups); trending-down or single-instrument or threshold-only points at the measuring frame (750 GeV,
    g-2, OPERA's 60 ns timing artifact, canals of Mars, pseudoreplication p=0.024 vs 0.12). Fig 5 :61-64: the term
    most worth refusing may not be in the library — point at the unmodelled frame or missing term.
Derived: enumerate bound terms, rank by persistent non-trending residual, refuse that term, and check the question's
direction separately. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
