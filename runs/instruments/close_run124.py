from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a reversible-computing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Super resolution and instrument sharpening originals (Nobel chemistry 2014 Abbe 1873 diffraction limit Abbe equation still holds but bypassed STED quenches all molecules except nanometre volume PALM activates sparse subset superimposes frames; STED 1994 stimulated emission inhibits fluorescence outer regions excitation point spread function keeps existing spot depletes outer region; STORM 2006 fraction fluorophores turned on positions nanometer accuracy accumulated over cycles; Deep Burst Super Resolution arXiv 2101.10997 single image limited to learned priors high frequency multi frame reconstructs from multiple shifted images measured signal; POLISH arXiv 2111.03249 dirty image is ill posed deconvolution residual neural network maps dirty image to true sky prior over skies; SRGAN arXiv 1609.04802 adversarial loss pushes solution natural image manifold texture imported measurement lacks; perception distortion tradeoff arXiv 1711.06077 distortion and perceptual quality at odds lower distortion worse perceptual quality; confocal Raman adaptive optics arXiv 2409.08725 sensorless derives aberrations degraded image itself 3.5 fold signal)',
        'sharper instrument is operation on residual deplete gate align fuse learn deconvolution correct wavefront not fresh description; recovered is what already encoded centroids subpixel shifts sampled frequencies aberration modes checkable against independent ground; supplied by prior natural image manifold MAP regularization synthetic training selects among underdetermined; reversers prior driven detail never measured deconvolution ringing overshoot resolution only re description upsampling',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; analogues and filters only',
        'a super-resolution result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Null and negative results as readings originals (Michelson Morley 1887 no significant difference found velocity probably less than one sixth certainly less than one fourth earth orbital velocity first strong evidence against aether theories; publication bias significant results three times more likely published negative filed away Rosenthal file drawer Sterling Easterbrook; Nissen arXiv 1609.00494 eLife canonization false facts Markov process unless sufficient fraction negative published science poor discriminating false from true; null result page null means did not support hypothesis not zero non significant not necessarily absent negative result repositories Journal Negative Results BMC Research Notes; Lakens equivalence tests TOST only formally correct conclusion data not surprising assuming null cannot conclude no effect when p greater alpha might lack power possible reject effects large enough worthwhile; equivalence noninferiority one sided bound not worse than delta not equal zero; Decullier BMJ 2005 confirmatory more likely published adjusted odds ratio 4.59 190 of 501 published main reason invalidating results)',
        'null proto instrument only when already registering and failing to resolve with declared bound Michelson Morley bounded residual TOST declared delta; without bound null is absence of reading low power missing sensor; null constrains instrument reach and admissible models cannot decide underivable in principle versus unreachable at budget different instructions; reversers file drawer publication bias low power equivalence bound promoted to zero',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Pich Santhanam feasible anticheckers premises filters',
        'a null-result result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Clinical screening and confirmatory testing originals (Manrai 2014 PPV prevalence 1 in 1000 false positive 5 percent PPV 1.96 percent modal clinician 95 percent; Deeks likelihood ratios posttest odds pretest odds times LR LR above 10 rule in below 0.1 rule out sensitivity specificity describe abnormality predicting results not reverse; Hall 2019 spectrum bias case control excluded indeterminates convenience sampling 99 Se 95 Sp PPV 51 percent at 5 percent prevalence 16.7 percent at 1 percent; Schulz 2025 preregistered crossover PPV first test base rate of second two sequential tests biologically dependent altering sensitivity specificity odds chain 10 990 to 80 990 to 640 990; Kea 2019 differential verification double gold standard incorporation criteria gold standard includes index test review bias unblinding; Leeflang 2008 triage filter versus add on confirmation verification bias depends whether both tests make same mistakes; Habibzadeh 2025 high sensitivity rule out high specificity rule in AUC probability rank not verdict; arXiv 1001.4970 Bayes factor posterior mean likelihood ratio exoplanet cross field)',
        'screening returns rankable reading but fails to resolve at cutoff high Se rules out positive mostly false low prevalence proto instrument already there as filter not verdict confirmatory test same reading sharpened multiplies second LR into posterior odds supplies reference classification; reversers spectrum bias verification partial differential incorporation base rate PPV collapse confirmatory shares first test error mechanism conditional dependence voids LR multiplication filter never verdict',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; diagnostic verdict not a complexity witness',
        'a screening-confirmatory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Neptune style prediction from residuals originals (SEP theory and observation all observations theory laden saving the phenomena Osiander calculating suppositions Duhem economy; Neptune discovered 1846 within less than one degree less than hour searching Le Verrier predicted Uranus residuals inverted into determinate position independent registration post hoc Babinet Hyperion Planet X; Halley comet 1705 predicted 1758 return rough estimate perturbations 1531 1607 1682 apparitions Palitzsch observed 1758; Pich Santhanam feasible anticheckers conditional; GW150914 arXiv 1602.03837 waveform predicted general relativity inspiral merger ringdown matched filter tells detector what to register before instrument built; ATLAS arXiv 1207.7214 Higgs neutral boson 126.0 plus minus 0.4 stat 0.4 sys compatible standard model predicted channels mass window theory first; Vulcan hypothetical planet 1860 claimed sighting tinkered parameters after failed transits disproved 1915 general relativity dissolved 43 arcsec century residual no planet; gravitational wave predicted 1916 indirect Hulse Taylor 1974 orbital decay matched direct 2015 Weber non replicating)',
        'residual proto instrument only when stable repeatable deviation already registered theory inverts into determinate risky coordinate falsifiable and wins independent registration not contained in residual and instrument can extend edge; GW indirect registration edge century before direct; reversers theory laden observation manufactured by theory reading it Lorentz FitzGerald ad hoc retuning Vulcan mere redescription saving phenomena nothing ever registered no edge',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Pich Santhanam anticheckers conditional filters',
        'a Neptune-prediction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'reversal imports a prior, catalyst or record and returns a different product; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 true flag downgraded to filter);'
new = 'reversal imports a prior, catalyst or record and returns a different product; + super-resolution/null/screening/Neptune: proto-instrument is an operation on an already-registered failing residual, not a new description; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 true flag downgraded to filter);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 124: proto-instruments already returning something (WATSON derived) (2026-11-29)
Fig 8 :32-40 governs: an instrument is improved from a worse one already returning something, and the
proto-instrument is one already there. Four differing rooms all close negative.
 - Super-resolution: the sharper instrument is an operation on the residual; what is recovered is
   already encoded, what is supplied is a prior; perception-distortion tradeoff separates sharp from true.
 - Null results: a null is a proto-instrument only with a registering signal and a declared bound;
   otherwise it is absence of a reading; file drawer and low power promote absence into evidence.
 - Screening: a rankable reading that fails to resolve is sharpened by a second likelihood ratio;
   spectrum/verification bias and shared error mechanism void the sharpening.
 - Neptune: a residual points only when registered, inverted into a risky coordinate, falsifiable and
   independently confirmed; theory-laden observation, ad hoc retuning and redescription are reversers.
Derived: the next instrument is an operation on an already-registered failing residual, not a fresh
description, and prior-driven detail is not recovery. Reversers named; none fired as receipts.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 124 CLOSED with four WATSON-derived proto-instrument rooms (super-resolution / null results / screening / Neptune prediction):
  - SUPER-RESOLUTION: STED keeps the diffraction-limited spot and depletes its outer region; STORM/PALM
    accumulate sparse localizations; POLISH learns a mapping from the dirty image; sensorless AO reads
    the wavefront error out of the degraded image. The sharper instrument is an operation ON the residual,
    not a fresh description. Recovered detail is already encoded and checkable; prior-driven detail
    (natural-image manifold, MAP, synthetic training) is authored, not measured. Perception-distortion
    tradeoff: sharp-looking is not ground-certified fidelity.
  - NULL RESULTS: a null is a proto-instrument only when something is already registering and failing
    to resolve under a declared bound (Michelson-Morley's velocity bound, TOST's +/- delta). Without a
    bound it is absence of a reading (low power, p>alpha merely "not surprising"). File drawer bias
    (3:1 publication, Decullier OR 4.59) removes null readings and canonizes false facts. A null bounds
    instrument reach; it cannot decide underivable-in-principle from unreachable-at-budget.
  - SCREENING: the screening test returns an ordered reading that fails to resolve at its cutoff (PPV
    1.96% at 1/1000 prevalence vs modal 95%). The confirmatory test is the same reading sharpened:
    post-test odds = pre-test odds x LR, with the first test's PPV as the second's base rate. Reversers
    spectrum bias, verification/incorporation bias, base-rate collapse, and a confirmatory test sharing
    the first test's error mechanism (conditional dependence voids the LR multiplication).
  - NEPTUNE: a residual is a pointer only if stable, repeatable, inverted by theory into a determinate
    risky coordinate, falsifiable, and then winning an independent registration (Neptune within one
    degree, GW150914, 126 GeV bump). GW had indirect registration (Hulse-Taylor 1974) a century before
    direct detection. Reversers theory-laden observation, ad hoc retuning (Vulcan), mere redescription
    (saving the phenomena), and nothing ever registering (Fig 8 :40, no edge to extend).
Derived: the next instrument is an operation on an already-registered failing residual, never a fresh
description, and prior-driven detail is not recovery. No source constructs an explicit NP-verifiable
antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers
named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no
receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
