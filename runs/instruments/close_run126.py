from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an information-retrieval result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Multi messenger astronomy originals (GW170817 PRL 119 161101 LIGO Virgo first binary neutron star inspiral combined SNR 32.4 false alarm less than one per 8.0x10^4 years association GRB 170817A corroborates; ApJL 848 L13 Fermi GBM and INTEGRAL anticoincidence shield observed gamma ray independently chance coincidence 5.0x10^-8 1.74 s delay physical bound; ApJL 848 L12 about 70 EM and neutrino collaborations optical transient independently detected multiple teams within hour no neutrino candidates distinct physical emission mechanisms alert driven follow up is reverser; SSS17a Science 10.9 hours after GW trigger coincident optical source; ANTARES IceCube Pierre Auger disjoint detector media search window and direction set by earlier frames null filters models not cleared detection; standard siren Nature H0 completely independent electromagnetic distance ladder; Holz Hughes independent localization increases confidence not negotiation lensing common mode; Riess LMC Cepheids masers parallaxes H0 74.03 plus minus 1.42 removing any anchor changes less than 0.7 percent Planck tension mirror refuses correction)',
        'agreement clears only when frames have disjoint evidence pools and disjoint error mechanisms and each retains power to disagree standard sirens absolutely calibrated by GR complement not joint fit anchor deletion test practical anticheck; reversers shared calibration reference common clock sky tile zero point template prior common mode lensing alert driven downstream follow up cannot clear localization anchor updating post hoc joint fit null forced to agree',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; analogues and filters only',
        'a multi-messenger result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Inter laboratory metrology originals (IOP 2023 regional metrology organization key comparison CIPM KCRV unique non altered for whole family linkage only extends equivalence matrix altering values after results revealed inconsistent with MRA; linking lab values correlated common reference standard same instrument rho 0.8 most CCs regard degrees of equivalence non physical statistical; IOP 2004 consistency tests assumption all laboratories estimating same unknown common circulating artefact mutually consistent; Wright 2016 transfer standard uncertainty inconclusive comparisons unrecognized laboratory effects versus instability transfer standard |En| less than 1 pass by coincidence thresholds subjective evolving; NIST Rukhin independence modelled assumption consensus KCRV constructed estimate differing lab quality Pyroceram; BIPM CIPM MRA three elements participation reviewed comparisons quality management peer review CMCs declared capabilities not raw ground; KCDB EM K10 degree Di equals xi minus xR expanded uncertainty nV all labs range against one anchor; Bosse 2015 distributed linking would change KCRV of finished comparison systematic deviations correlations conformity q^2 less than N-2; Kacker NIST JRES degrees of equivalence estimates of zero versus systematic laboratory effects model bias against measurand)',
        'anchor does not update CIPM KCRV fixed labs range against ground not each other calibration against another participant is mirror equivalence bias against measurand not convention; triangulation tested not assumed consistency precondition transfer uncertainty bounded covariance declared effective sample size; reversers shared reference rho 0.8 large uTS coincidence distributed linking updates anchor DOE estimate of zero',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; metrology analogy filter',
        'an inter-laboratory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cross validation and holdout originals (Bates Hastie Tibshirani arXiv 2104.00673 cross validation estimates average prediction error models fit other unseen training sets same population fold accuracies correlated because each point training and testing usual variance too small nested CV; Arlot Celisse survey 0907.4728 no universally independent CV frame split match dependence structure; DAmour underspecification 2011.03395 many predictors equivalently strong held out training domain behave differently deployment underspecified pipelines; Cawley Talbot JMLR 2010 overfitting model selection selection bias performance evaluation comparable magnitude algorithm differences unreliable; Irrmann IRM 1907.02893 invariance across training distributions enable OOD generalization; Demsar JMLR 2006 Friedman Wilcoxon post hoc multiple data set comparisons; Ojala JMLR 2010 permutation tests label shuffle within class feature shuffle re range against broken ground; Kaufman 2011 KDD leakage target information should not legitimately available rains on rainy days learn predict separation; arXiv 1911.08297 Lemma 27 explicit A conditional NP subset NC1 Lipton Young nonconstructive min max)',
        'held out frame independent only if evidence building selecting preprocessing tuning disjoint from scoring different rows times sites instruments no target info no selection crossing split; CV folds one pool reused correlated variance understated nested CV needed; same distribution holdout blind to shift IRM needs multiple distributions leakage maximal collapse test is target reading itself; reversers target leakage tuning on test uncorrected multiple testing baseline selected using test correlated folds both selection and evaluation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; A in Lemma 27 conditional NP subset NC1 filter',
        'a cross-validation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Independent replication originals (OSC Science 2015 100 studies high powered original materials replication effects half magnitude 97 percent original significant 36 percent replications significant success predicted original evidence strength not team characteristics; Many Labs 2 2018 preregistered 28 findings peer reviewed protocols 125 samples 15305 participants 36 countries 54 percent same direction median d 0.60 original 0.15 replication variability attributable effect not sample setting; Ego depletion registered replication report 2016 23 labs N 2141 d 0.04 CI minus 0.07 to 0.15 encompasses zero shared protocol null permitting; Ioannidis PLoS Medicine 2005 selective reporting suppression prestigious investigators perpetuate false dogma; Button Nature Reviews Neuroscience 2013 median power 8 to 31 percent low power winner curse; Dwan PLoS ONE 2008 significant results more likely published significant outcomes higher odds fully reported; Clay P vs NP unsolved no one proved any really hard no feasible way generate answer; arXiv 2610.19162 meta complexity Gap MINpKT with PH oracle in prBPP Mild Gap not in prBPP conditional relativization)',
        'replication independent only with new evidence generating instrument different lab analysts new data preregistered analysis fixed before data published nulls adequate power swapping staff same protocol materials analyst positive only literature same frame; success tracks original evidence strength not team; reversers shared protocol materials same lab reanalysis publication bias suppressing nulls low power method restatement',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; meta complexity ell gap conditional relativization filter',
        'a replication result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = '+ similarity/graph/analogy/retrieval: match by effect signature and second-order isomorphism returning candidates, never names; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = '+ similarity/graph/analogy/retrieval: match by effect signature and second-order isomorphism returning candidates, never names; + multi-messenger/metrology/holdout/replication: clearing requires disjoint evidence, disjoint error, immovable anchor and power to disagree; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 126: clearing a matched candidate by independent evidence (WATSON derived) (2026-11-29)
Fig 2 :31-47 governs: a candidate is cleared only by agreement between frames drawing on different
evidence, against an anchor that does not move. Four differing rooms all close negative.
 - Multi-messenger: LIGO/Virgo plus Fermi/INTEGRAL, disjoint noise and error mechanisms; standard sirens
   independent of the distance ladder; alert-driven follow-up is downstream and cannot clear localization.
 - Metrology: CIPM KCRV fixed and non-updating; labs range against the ground, not each other; shared
   reference (rho=0.8), transfer-standard uncertainty and distributed linking are reversers.
 - Holdout: CV folds are one pool reused; leakage is the maximal collapse; IRM needs multiple
   distributions; permutation tests re-range against a deliberately broken ground.
 - Replication: only a new evidence-generating instrument makes an independent frame; OSC effects halved
   and success tracked original evidence strength, not team; low power and null suppression are reversers.
Derived: independence is disjoint evidence + disjoint error + immovable anchor + corrected inference +
power to disagree. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 126 CLOSED with four WATSON-derived independence rooms (multi-messenger / metrology / holdout / replication):
  - MULTI-MESSENGER: agreement clears only with disjoint evidence pools and disjoint error mechanisms and
    power to disagree. LIGO/Virgo false alarm under one per 8.0x10^4 years; Fermi-GBM and INTEGRAL observed
    GRB 170817A independently with chance coincidence 5.0x10^-8. Standard sirens are absolutely calibrated
    by GR and independent of the distance ladder; Riess anchor-deletion changes H0 by <0.7%. Reversers
    shared calibration, common-mode lensing, alert-driven follow-up (optical at 10.9 h downstream of GW),
    and an anchor that updates through a post-hoc joint fit.
  - METROLOGY: the CIPM KCRV remains unique and non-altered for the whole family; labs range against the
    ground, not each other, and a lab calibrating against another participant is a mirror. Degrees of
    equivalence must be a bias against the measurand, not an estimate-of-zero convention. Triangulation is
    tested via consistency of labs. Reversers shared reference/instrument (rho=0.8), large transfer-standard
    uncertainty making |En|<=1 pass by coincidence, distributed linking that updates the anchor.
  - HOLDOUT: k-fold estimates error on other training sets from the same population; fold accuracies are
    correlated and variance understated, so nested CV is needed. A same-distribution holdout is the same
    pool under a new name (underspecification); IRM needs multiple training distributions. Leakage is the
    maximal collapse (target in features: it rains on rainy days). Reversers tuning on test, uncorrected
    multiple testing, baseline selected using test, correlated folds used for selection and evaluation.
  - REPLICATION: independent only with a new evidence-generating instrument — different lab, new data,
    preregistered analysis, published nulls, adequate power. OSC 2015 halved effects and success tracked
    original evidence strength rather than team; Many Labs 2 and ego-depletion RRR shrank effects toward
    zero. Reversers shared protocol/materials, same-lab reanalysis, publication bias, low power, restatement.
Derived: clearing requires disjoint evidence + disjoint error + immovable anchor + corrected inference +
power to disagree. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
