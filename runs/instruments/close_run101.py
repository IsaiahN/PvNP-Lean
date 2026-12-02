from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a neurology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Constraint programming / constraint satisfaction originals (Schaefer 1978 STOC Boolean dichotomy every member in P or NP-complete six tractable classes 0-valid 1-valid bijunctive Horn dual-Horn affine; Feder-Vardi dichotomy proved unconditionally Bulatov arXiv 1703.03021v2 Theorem 1 any finite language over finite set CSP in P or NP-complete polymorphism reduction weak-NU Taylor criterion bounded width; Zhuk arXiv 1704.01914v10 Theorem 1.4 WNU preserving Gamma iff polynomial time hardness from McKenzie-Maroti; Allender Bauland Immerman Schnoor Vollmer ECCC TR04-100 MFCS 2005 at most two CSPs up to polynomial-time isomorphism and isomorphism types distinct iff P not equal NP six AC0 types conditional on NP P parity-L NL L distinct; clone theory pp-definability Inv(Pol); CP 2019 tutorial bounded width local propagation Datalog few subpowers Gaussian-like algorithms)',
        'dichotomy is unconditional as a theorem (algorithms on tractable side, reductions on hard side) and does not presuppose P not equal NP to be true; what presupposes P not equal NP is that the two cases are disjoint and non-vacuous; if P=NP every NP-complete CSP is in P and the dichotomy degenerates to the triviality that every finite-domain CSP is in P; ECCC TR04-100 gives the precise conditional distinct iff P not equal NP',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; complete classification of a restricted family still leaves the global question open',
        'a constraint-programming result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Dermatology / cutaneous medicine originals (PASI Psoriasis Area and Severity Index intensity 0-4 area 0-6 weighted region totals summed DLQI; SCORAD EASI severity instruments paper-based scoring inter-observer and intra-observer errors apps need validation across populations; teledermatology diagnostic accuracy systematic review dermoscopy concordance 67 percent to 80 percent skin cancers Cohen kappa sensitivity specificity QUADAS-2 histopathology gold standard; ESCD 2026 patch testing guideline type IV hypersensitivity in vivo elicitation plus to triple plus grading clinical relevance Delphi GRADE consensus; Cochrane CAD dermoscopy sensitivity 90.1 percent specificity 74.3 percent bivariate hierarchical model; Nature Reviews Disease Primers contact dermatitis)',
        'verification/severity scoring here is clinical assessment and diagnostic-test validation against face-to-face or histopathology reference standards; PASI is weighted arithmetic clinical scoring, not Boolean formula verification',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; diagnostic concordance is clinical measurement',
        'a dermatology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Dendrochronology / tree-ring science originals (crossdating skeleton plot visual matching and statistical matching against a dated master chronology; floating chronology anchored by cross-matching; ITRDB World Data Service for Paleoclimatology 5000 sites six continents raw ring width wood density isotope site growth index; radiocarbon calibration IntCal curve anchored by tree-counted wood wiggle matching; WSL Multilingual Glossary 351 terms 7 languages; COFECHA crossdating quality analysis builds master from every other series correlates every 50-year segment flag B when shifted segment correlates better than as-dated at 99 percent significance; dendroclimatology response function calibration)',
        'verification/crossdating is empirical dating cross-check of ring series against a dated master chronology; COFECHA A/B flags are statistical error-checking of tree dates, the checker is a chronology not an NP verifier',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; a flag is not a witness',
        'a dendrochronology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Volcanology / eruption forecasting originals (Whakaari New Zealand short-term probabilistic forecast probability e.g. 5 percent in specified 48 h window prospective pseudo-prospective retrospective Brier score logarithmic skill score against uninformed model; unified probabilistic framework aleatory variability epistemic uncertainty ontological error Bayesian event trees unconditional testability; USGS VHP integrated seismic geodetic gas rock chemistry water chemistry satellite continuous monitoring; VDAP cognitive bias mitigation qualitative ranking event trees elicited probabilities after-action Brier scores counterfactual; Campi Flegrei BET_EF probability unrest times magma given unrest times eruption given magma unrest 30 experts 5-year elicitation hindcast 1981-2010; Nature Reviews 2023 precursor detection conduit opening physics-based models data assimilation; QVA ash exceedance thresholds 0.2 2 5 10 mg/m3)',
        'verification is statistical forecast verification; Brier and logarithmic scores are strictly proper scoring rules, with skill scores against an uninformed baseline; the source states complexity means physical nonlinearity, not computational complexity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; scoring a probability is not verifying a witness',
        'a volcanology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'origami NP-hardness is reduction INTO folding; conditional A only under NC1/feasible anticheckers;'
new = 'origami NP-hardness is reduction INTO folding; + csp/dermatology/dendro/volcano; CSP dichotomy two cases distinct iff P not equal NP; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 101: four differing closures, including a complete restricted-family classification (2026-11-29)

 - Constraint programming: the second closure in this ledger with a genuine structural theorem,
   and the closest to the question. Bulatov (arXiv:1703.03021v2) and Zhuk (arXiv:1704.01914v10)
   prove the Feder-Vardi dichotomy unconditionally: every finite-domain CSP(Gamma) is in P or
   NP-complete, via weak-NU/Taylor polymorphisms, pp-definability and algorithms on the tractable
   side. It does NOT presuppose P not equal NP. What does: the two cases are disjoint and the
   classification non-vacuous. ECCC TR04-100 (Allender et al., MFCS 2005): there are at most two
   CSPs up to polynomial-time isomorphism, and these isomorphism types are distinct IF AND ONLY IF
   P not equal NP; their six AC0 types are conditioned on NP, P, parity-L, NL, L being distinct.
   If P=NP the dichotomy degenerates to the triviality that every finite-domain CSP is in P.
   Complete coverage of a restricted family still leaves the global question open. No A.
 - Dermatology: PASI/SCORAD arithmetic severity scoring, diagnostic concordance and sensitivity
   against histopathology under QUADAS-2. No A.
 - Dendrochronology: COFECHA segment-to-master correlations with A/B shift flags; the checker is
   a chronology, not an NP verifier. No A.
 - Volcanology: Brier and logarithmic scores are strictly proper scoring rules; source states
   complexity means physical nonlinearity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 101 CLOSED with four differing imports (csp/dermatology/dendrochronology/volcanology):
  - CSP: the closest genuine theorem yet. Bulatov arXiv:1703.03021v2 Theorem 1 and Zhuk
    arXiv:1704.01914v10 Theorem 1.4 prove the dichotomy UNCONDITIONALLY: any finite-domain
    CSP(Gamma) is in P or NP-complete. It does not presuppose P not equal NP to be true.
    ECCC TR04-100 / MFCS 2005 (Allender et al.) states the exact conditional link: at most two
    CSPs up to polynomial-time isomorphism, isomorphism types distinct IF AND ONLY IF P not equal
    NP; finer AC0 types conditional on NP, P, parity-L, NL, L being pairwise distinct. If P=NP the
    hard branch collapses into the easy branch and the statement degenerates to every finite-domain
    CSP is in P. Under Fig 8 :23/:25 the classification adds an atom to the CSP frame only;
    complete coverage of a restricted family is not a receipt for the global question. No A.
  - DERMATOLOGY: clinical severity scoring and diagnostic-test validation. No A.
  - DENDROCHRONOLOGY: crossdating against a master chronology, COFECHA A/B flags. No A.
  - VOLCANOLOGY: strictly proper scoring rules, physical not computational complexity. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Integrated into L2 import ledger and static SVG footer. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
