from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a coarse-graining result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Wicked problems originals (Rittel Webber 1973 dilemmas general theory planning P1 formulation solution same no problem defined until solution found P2 no stopping rule P3 good bad not true false P9 choice explanation driven analysts worldview; Head 2022 conflicting ends no problem to solve conflict cannot resolved applied research techniques degrees wickedness continuum; fifty years 2022 second generation planning argumentative process image problem solution emerges incessant judgment critical argument; SSM Checkland Poulter one purposeful activity model per worldview CATWOE root definition accommodations not consensus; ethics wicked 2023 whoever tames part not whole morally wrong framing effects solution encapsulated formulation Sachzwang ought from fact; Checkland 2025 abandon goal seeking debate whats not hows learning cycle never ending; Ackoff mess 2012 system changing interconnected problems none independent extracts lose essential properties; Ackoff 1974 fail solving wrong problem more often than wrong solution right problem)',
        'non shrinking disagreement each rule works different subset partition signal formulation already solution no stopping rule reformulation in process one model per worldview accommodations not consensus reversers fiat closure relabeling same frame stakeholders pathologized naive decomposition loses mess split into right well formed questions',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; planning filters',
        'a wicked-problem result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Factorial interaction originals (Fisher 1926 2 k factorial orthogonal contrasts interaction undetectable OFAT serious misconception main effect marginal average non parallel lines cell means; interaction statistics Cox 1984 omission confounds main and interaction sign reversing qualitative interaction hierarchy principle retain main with interaction; sparsity effects Wu Hamada 2000 systems dominated main low order higher rare reverser forbids needed term; Simpson 1951 combining reverses within groups partition versus combined hinges data generating process cannot determine observing tables alone second paradox combined correct; response surface Box Wilson 1951 second degree approximation easy estimate apply budget filter; significance first splitting 2607.03999 outcome agnostic honest trees sacrifice interaction sensitivity fuse significance splitting honest sample splitting cross validation; resolution heterogeneity 2607.17280 true subgroup count model dependent resolution profile population estimand set valued band; subgroup dilution 2606.17841 logic respecting overall lies between subgroup dilution toward 1)',
        'main effect marginal average non stable signals interaction each subrule stable disagreement not shrink boundary pre specifiable orthogonal contrast nonadditivity test sign reversal split checkable held out resolution profile reversers interaction authored after subsets hierarchy prior forbids term pooled average dilution Simpson second combined correct',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; design filters',
        'a factorial-interaction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Multi task interference originals (Caruana 1997 multitask shared representation relatedness discovered not declared; Jacobs 1991 adaptive mixtures local experts divides vowel task subtasks gating allocates cases partition input cases decoupled weights; French 1993 catastrophic forgetting representational overlap reduce overlap not retrain harder; PCGrad 2001.06782 conflicting gradients not detrimental alone averaging correct tragedy conflict magnitude domination high curvature remedy gradient surgery within model; negative transfer survey 2009.00909 NT gap positive remedies gradient relatedness routing Pareto NP hard A distance aside; surrogate identification 2303.14582 k source tasks 2 k models impractical transfer defined held out evaluation witness not test set; Pareto MTL 1912.12854 no single solution optimize all scalarization cannot reach concave front; routing challenges 1904.12774 module collapse same decision all inputs per sample overfit condition independent metadata not activations)',
        'raw conflict not signal conflict persists after deconflicting concave Pareto front scalarization cannot reach negative transfer gap held out interference survives retraining decouple input side boundary legitimate cut specify without outcome fixed before samples reversers tasks named desired outcome routing authored test set averaged objective hides conflict',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; A distance NP hard aside only',
        'a multi-task-interference result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Competing constraints originals (ATAM SEI 2000 tradeoff point parameter host more than one sensitivity point quality attributes affected differently; Simon 1956 satisficing aspiration thresholds specified level all needs simplification depends environment structure no utility function incomparable wants; NSGA II 2002 two goals convergence Pareto set maintain diversity cannot measured one metric; TRIZ contradiction matrix 2004 more than two requirements related one worsens other uncouple into new DPs not compromise; Boehm In 1996 identify conflicts before balance failed systems one attribute optimized expense another; WinWin 2001 surface negotiate conflicts generate distinct resolution options exponential option space explicit conflict artifacts; IMAP IGS 2607.17304 scalarisation collapses heterogeneous preferences obscures stakeholder conflict NP hard benchmark label; iron triangle 2015 within constraints yet waste one aggregate verdict several questions)',
        'tradeoff point locatable single parameter two sensitivities split independent checks each side own witness Pareto front diversity posterior preference when commensurable monotonic reversers hierarchy authored preferred solution compromise closes without checking either side scalar averaging incomparable objectives',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP hard benchmark label only',
        'a competing-constraints result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'compounding needs stretch fold reinject, discarded detail returns as noise often encoding the chosen map; conditional A only under NC1/feasible anticheckers'
new = 'compounding needs stretch fold reinject, discarded detail returns as noise often encoding the chosen map; + wicked-problems/factorial-interaction/multi-task-interference/competing-constraints: a disagreement that does not shrink is a partition signal, split into independently checkable questions rather than search harder; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 145: split it rather than search (WATSON derived) (2026-11-29)
Fig 9 :3-5 mined: a non-shrinking disagreement with each rule working on a different subset is several
well-formed questions. Four differing rooms all close negative.
 - Wicked problems: formulation is solution, no stopping rule, good/bad not true/false; SSM builds one
   model per worldview and seeks accommodations; naive decomposition loses the mess.
 - Factorial interactions: a main effect is a marginal average; a non-stable one signals interaction only
   with a pre-specified contrast and held-out validation.
 - Multi-task: raw gradient conflict is not a signal; persistent negative transfer on held-out data and a
   concave Pareto front are.
 - Competing constraints: a tradeoff point carries two sensitivities; the right instrument is a Pareto
   front, not a scalar over incomparable objectives.
Derived: a partition signal must be split into independently checkable questions; a compromise or average
closes it without checking either side. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 145 CLOSED with four WATSON-derived split-not-search rooms (wicked problems / factorial interactions / multi-task interference / competing constraints):
  - WICKED PROBLEMS: Rittel-Webber P1 formulation = solution, P2 no stopping rule, P3 good/bad not true/false,
    P9 explanation chosen by analyst's worldview — "try harder" has no internal terminus. SSM builds one purposeful
    activity model per declared worldview and seeks accommodations, not consensus. Reversers fiat closure, a
    reformulation that only relabels the same frame, dissent pathologized as the stakeholders' problem, and
    Ackoff's bound: a mess taken apart loses its essential properties, so split into the right questions.
  - FACTORIAL INTERACTIONS: a main effect is a marginal average, so non-stability signals interaction only when
    each sub-rule is internally stable and the subset boundary is pre-specifiable (orthogonal contrast, non-additivity
    test, honest sample splitting, resolution profile). Reversers interaction authored after seeing subsets,
    sparsity/hierarchy prior forbidding the needed term, pooled averaging (odds-ratio dilution toward 1), and
    Simpson's second paradox where the combined table is the correct reading.
  - MULTI-TASK INTERFERENCE: raw gradient conflict is not the signal (PCGrad's gradient surgery handles it in one
    model). The signal is non-shrinking conflict after deconflicting — a concave Pareto front scalarization cannot
    reach, a negative-transfer gap persisting out-of-sample, interference surviving retraining. Reversers tasks
    named by desired outcome, routing authored from the test set, averaged objective hiding per-task losses.
  - COMPETING CONSTRAINTS: an ATAM tradeoff point is one parameter carrying two differently-directed sensitivities;
    TRIZ uncouples structural contradictions rather than accepting a compromise. The right instrument is a Pareto
    front with diversity (NSGA-II), never a scalar over incomparable objectives (Simon's satisficing). Reversers
    constraint hierarchy authored from the preferred solution, compromise closing without checking either side,
    scalarization collapsing heterogeneous preferences.
Derived: a partition signal must be split into independently checkable questions; a compromise or average closes
it without checking either side. No source constructs an explicit NP-verifiable antichecker set A over SAT truth
tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle
unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
