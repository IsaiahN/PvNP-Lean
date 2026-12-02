from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a model-based-planning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Exceedance and one class detection originals (Scholkopf 1999 one class SVM estimate simple subset S test point outside probability nu function f positive on S negative complement; Ruff 2018 Deep SVDD compact description normal data only boundary authored training support cannot import differing closure; SVDD ell p slack 2203.08932 smallest hypersphere symmetric slack two sided collapses wrong into missing; OOD survey 2110.11334 anomaly novelty open set outlier closely related definitions confuse readers signless score cannot decide what do residual; POT 2310.17951 peaks over threshold upper tail exceedance score only excess above threshold occasion act; LSTM EVT 1909.06041 prediction errors Gaussian symmetric rule rejected favour EVT exceedance; EVT extrapolation 2605.01909 leftover above high threshold modeled not zeroed cutoff declares zero discards tail; Bayesian anomaly EVT withdrawn 1905.12150 threshold sensitive fitted screened data self referential zero leftover; Fig 1 support some slot carries positive mass global near zero one live slot legal aggregating across slots live signal disappears average; Fig 5 acceptance bargain not threshold; Fig 9 finding nothing proves nothing)',
        'live mass signed positive excess R plus s max 0 o prime minus Gamma on slot only positive occasion act negative overshoot owes refusal not new term triangulated Fig 1 5 6 9 reversers threshold fitted stream screens self scoring symmetric distance erases sign one class support authors boundary novelty relative atoms not world remedy slot indexed signed leftover nonzero MDL bargain cutoff held out budget only',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all filters',
        'an exceedance-detection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Surprise signalling originals (novelty or surprise 2013 surprise requires comparing expectation actuality two headed lady incongruity extra head prediction missed Bayesian surprise zero only perfect predictions zero silence not verdict; mismatch negativity 2009 deviant minus standard response violation calls adjustment internal model repetition suppresses prediction error MMN disappears live goes silent not confirmation; Bayesian surprise attention 2009 D carries no surprise posterior identical prior surprising posterior differs KL not symmetric; dopamine reward prediction error 2016 reward exactly predicted no prediction error keep prediction behavior unchanged learn nothing positive error unexpected more reward drives updating; dopamine uncertainty TD 2005 symmetric coding d 1 average response 0 positive negative cancel signed errors vanish average; generalised free energy 2019 surprise negative log model evidence self information entropy precision gain prediction error nothing carry zero; vMMN review 2025 deviant minus standard confounded adaptation control required unauthored isolate genuine deviance; Pich Santhanam anticheckers conditional)',
        'surprise signed positive per slot residual event prediction missed no error silence not evidence right negative residual subtraction refit global near zero compatible one live slot summing failure symmetric measure counts absence presence cancels live signal self issuing verdict reversers no error confirmation surprise fitted events detect expectation authored after event',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; anticipators conditional',
        'a surprise-signalling result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Unexplained variance originals (R squared monotone increasing variables never decrease R2 1 manufactured adding terms in sample residual disappearance not leftover zero; lack of fit sum of squares remainder residual attributed lack fit mathematically possible eliminate entirely split pure error versus removable lack fit genuine remaining signal needs replication F test; overfitting unknowingly extract residual variation noise as model structure leftover zero artifact; errors residuals trend regression model likely incorrect true function quadratic higher order; Bayesian workflow 1709.01449 iterative model building checking evaluation expansion leftover checked handed next round not closed declaring zero; goodness fit nonlinear dynamics 1312.0294 three sources lack fit stochastic variation misspecified rate forms omitted dynamic variables tests not specific preferred alternative; simple lack of fit test 1003.2294 residual plots heuristic formal test completely specified response versus unspecified alternatives; Bayesian R squared 2410.14002 decompose posterior predictive variance explained unexplained per term partial R2 single R2 not whole residual)',
        'leftover after term genuine signal exceeds pure error floor structure residual diagnostics recurs misspecified form omitted variable survives replication and live slot noise pure error unstructured zero no replicate leftover zero unearned saturated overfit p n memorizes check favored terms only R2 whole residual reversers saturated model restricted lack fit R2 as whole',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; regression filters',
        'an unexplained-variance result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Hinge loss originals (hinge loss max 0 1 ty correctly classified beyond margin loss zero squared hinge positive part squared; Cortes Vapnik 1995 support vector network solution expanded support vectors soft margin leftover may greater zero; Boser Guyon Vapnik 1992 solution linear combination supporting patterns closest boundary subset not whole sample; all pairs squared hinge 2302.11062 positive part z I z greater 0 nonzero loss index set square loss complete only violating subset squared hinge margin cross validation seed reverser; one sided margin 2206.01002 achieved margin width not guaranteed margin explicitly hyperparameters patch; implicit maximizing margins 2006.14286 complete hinge assigns gradients zero region critical points nothing idle support vectors stay ahead; hinge vs logistic gradient never zero logistic all samples affect sparse hinge; Nguyen Sanner 2013 squared loss harsh penalizes correct margin far 0 1 loss NP hard optimization filter not receipt)',
        'positive part makes violating points live support subset zero region only way point absent decision symmetric loss every slot live no support outliers steer boundary leftover never closes idle and violating indistinguishable reversers margin fitted points screens everywhere positive loss zero loss proof correct everywhere Fig 1 58 forbids',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP hard optimization not receipt',
        'a hinge-loss result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'prediction is belief-and-action before observation, residual is the aim not only the error signal, only when target is independent of predictor; conditional A only under NC1/feasible anticheckers'
new = 'prediction is belief-and-action before observation, residual is the aim not only the error signal, only when target is independent of predictor; + exceedance/surprise/unexplained-variance/hinge-loss: live mass is the signed positive part of a per-slot residual, leftover may be greater than zero; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 151: live mass and the leftover that may be greater than zero (30 Nov 2026)
Fig 1 :45-59 mined: live mass is the positive part of a slot's residual; a candidate term has a stated cost;
the leftover after it explains what it can may be greater than zero. Four differing rooms all close negative.
 - Exceedance: live mass is the signed positive excess; a symmetric score erases the mint/refuse distinction.
 - Surprise: surprise is signed positive per-slot residual; "no prediction error" is silence, not confirmation.
 - Unexplained variance: leftover=0 can be manufactured by fitting; a genuine leftover needs a pure-error
   benchmark and replication.
 - Hinge loss: the positive part makes only violating points live; a symmetric loss erases the idle set.
Derived: only the signed positive part is live, and leftover is a quantity in the bargain, never a threshold.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 151 CLOSED with four WATSON-derived live-mass rooms (exceedance / surprise / unexplained variance / hinge loss):
  - EXCEEDANCE: live mass is the signed positive excess R+_s = max(0, o' - Gamma(b,a)) on a slot; only positive
    deviation is an occasion to act, while negative overshoot owes a refusal of a held term, not a new term.
    Triangulated across Fig 1/5/6/9: a global R near zero with one live slot is a legal state, and aggregating
    across slots is how a live signal disappears into an average. Reversers threshold fitted on the stream it
    screens, symmetric distance erasing the sign, and one-class fitted support authoring the boundary.
  - SURPRISE: surprise is the signed positive part of a per-slot residual (Itti-Baldi: KL is not symmetric, zero
    = posterior identical to prior). "No prediction error" is silence, not a verdict (Schultz: reward exactly
    predicted → learn nothing; MMN disappears as error is suppressed). Symmetric coding averages live mass to
    zero (Niv/Day: d=1 average response 0) — Fig 1's live signal vanishing into an average in equations.
    Reversers no-error-as-confirmation, surprise fitted to the events it detects, expectation authored after the event.
  - UNEXPLAINED VARIANCE: R2 is monotone in parameters, so leftover=0 can be manufactured (p>=n memorizes).
    A genuine leftover needs a pure-error benchmark (lack-of-fit F-test), residual structure, replication,
    and a live slot. Model criticism is a loop handing the leftover to the next round. Reversers saturated model,
    lack-of-fit test restricted to favored terms, R2 reported as the whole residual explained.
  - HINGE LOSS: the positive part (m - yf(x))+ makes only violating points live (support vectors); the zero
    region is the only way a point can be absent from the decision. A symmetric loss (logistic/square) makes
    every slot live, erasing support, sparsity and the idle set. Reversers margin fitted to the points it screens,
    everywhere-positive loss, and "zero loss therefore correct everywhere" (forbidden by :58's leftover).
Derived: only the signed positive part of a residual is live, and leftover is a quantity inside the MDL bargain,
never a threshold that declares zero. No source constructs an explicit NP-verifiable antichecker set A over SAT
truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
