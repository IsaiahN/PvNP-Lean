from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a wrong-atom-price result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Conjunctive gates originals (reliability block diagram series R SYS product R1 R2 Rn any failure path fails; fault tree AND gate output only if all inputs P A and B product guard safety feature two button; Boolean function AND xy polynomial probability extension necessity sufficiency conjunction necessary conditions jointly sufficient; guard computer science Boolean expression must true continue AND combinations false stops element; SEP conditionals de Finetti void tri-event null when antecedent false; read once functions 1802.03815 poly versus coNP complete; SAT Cook Levin NP complete open)',
        'necessary conditions multiply AND product indicators any zero nullifies silence underdetermined guard closed by design not error reversers weighted additive checklist turns AND threshold by design zero read fault force mint telemetry healthy',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT open source',
        'a conjunctive-gates result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'MDL model selection originals (Rissanen 1978 shortest data description minimize description length structure parameters priced; Grunwald tutorial minimize L H plus L D H polynomial n 1 through n points reflects random fluctuations fits test badly; Vitanyi Li MDL Bayesianism Kolmogorov H empty zero K D empty K D H D also K D both tie raw code describes all data no errors; NML normalized maximized likelihood minimax regret parametric complexity countable; Occam Blumer 1987 minimum DNF DFA NP hard unless P NP open conditional)',
        'acceptance strict bargain L H L D H less L D not threshold vacuous and one occasion both land raw cost reversers threshold pass saving hidden complexity one occasion fit general',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Occam NP hardness conditional filter',
        'an mdl-model-selection result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Absence of output originals (Solvers paradox 2511.14665 v2 withdrawn structural obstruction relativizes truth table decides only outside language certification hierarchy; failure detection liveness AI fleets silence ambiguous quiet producer healthy idle or dead no staleness timer distinguish require positive evidence failure separate liveness freshness state suspicion state not verdict; never called failure no error zero normal output healthy nothing to do data contract attempted failed partial empty zero failures coverage met genuinely quiet invocation heartbeat expected minimum alarm gates prove had something check monitoring monitoring; absence evidence not evidence absence; high reliability dynamic non events no accidents yesterday not safe today; alarm fatigue cry wolf; Chandra Toueg completeness accuracy suspicion set failure domain independent)',
        'silence underdetermined healthy quiet versus closed guard system must report guard state verdict not product reversers no output failure forced healthy telemetry cannot report guard state',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; withdrawn relativized claim filter',
        'an absence-of-output result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'One occasion fit originals (MDL Scholarpedia model codelength separates maximum likelihood global per parameter log n log C; SEP induction single instance universal proposition question; Grunwald Roos 1908.08484 model distribution p z n 1 perfect fit severe overfitting normalized p bar mass withdrawn; Goodman grue entrenchment projectibility incompatible predictions same evidence; IEP confirmation evidence confirms hypothesis and negation VE day grue keyed occasion; Zhang 1611.03530 deep learning random labeling fit chance test perfect finite sample expressivity; instance based Aha no abstractions stores specific instances; RISE Domingos one rule per example specific to general)',
        'term tailored single occasion encodes index cost matches data zero compression reusable drops occasion index reversers one occasion general grue random label cost excludes parameters maximum likelihood memorization knowledge',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; generalization filters',
        'a one-occasion-fit result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'idempotent-closure/metaframe-limits/resource-search/wrong-atom-price: underivable vs unreachable-at-budget are opposite negatives with opposite remedies, closure search adds no atom by definition, metaframe limits non locative, completeness certificate separates verdict from timeout; conditional A only under NC1/feasible anticheckers'
new = 'idempotent-closure/metaframe-limits/resource-search/wrong-atom-price: underivable vs unreachable-at-budget are opposite negatives with opposite remedies, closure search adds no atom by definition, metaframe limits non locative, completeness certificate separates verdict from timeout; + conjunctive-gates/mdl-model-selection/absence-of-output/one-occasion-fit: guards multiply so silence not malfunction, acceptance is a strict cost bargain both vacuous and single-occasion terms fail, a term must drop its occasion index to be reusable; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 170: the guards are a product, the test is a bargain (30 Nov 2026)
 - Conjunctive gates: necessary conditions multiply; any zero nullifies, and zero output is underdetermined.
 - MDL: acceptance is a strict cost comparison; vacuous and one-occasion terms both tie the raw-data cost.
 - Absence of output: silence is ambiguous; a system must report its own guard state, not just its product.
 - One-occasion fit: a term keyed to its fitting occasion buys no compression; reusability drops the index.
Derived: guards multiply so silence is not malfunction; acceptance is a bargain, not a threshold. Reversers named;
none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 170 CLOSED with four WATSON-derived product-gate rooms (conjunctive gates / MDL model selection / absence of output / one-occasion fit):
  - CONJUNCTIVE GATES: Fig 5 :33-41 "The three guards are a product, not a checklist... any one at zero stops the
    mint entirely." Necessary conditions combine as a product of indicators (AND); reliability block diagrams and
    fault trees multiply, so any zero nullifies. Zero output is underdetermined (guard legitimately closed vs broken
    factor); de Finetti's void tri-event and programming guards corroborate. Reversers weighted additive checklist
    (turns AND into a threshold where a score compensates a zero), by-design zero read as fault, and forcing mint so
    telemetry looks healthy (the high-availability-but-unsafe inversion).
  - MDL MODEL SELECTION: Fig 5 :42-45 "The acceptance test is a bargain, not a threshold." Rissanen 1978 minimizes
    total description length; Grunwald L(H)+L(D|H), Vitanyi-Li K(H)+K(D|H). The vacuous hypothesis (says nothing,
    leaves data literal) and the forcing hypothesis (fits one occasion, costs K(D) to state) both land exactly at
    the raw-data codelength K(D), tying the do-nothing code and saving zero bits. NML counts parametric complexity.
    Reversers threshold pass reported as saving, hidden model cost, one-occasion fit reported as general term.
  - ABSENCE OF OUTPUT: Fig 5 :41 "a system that is minting nothing may have nothing wrong with its minting." Silence
    is ambiguous (healthy idle vs dead); failure detectors require positive evidence of failure, output a suspicion
    set, and monitor the monitor. A data contract reports attempted/failed/partial so empty-with-zero-failures and
    coverage-met means genuinely quiet. High-reliability "dynamic non-events": no accidents yesterday is not safe
    today. Alarm fatigue is the symmetric failure of a noisy detector. Reversers no-output-as-failure, forced-healthy
    telemetry, and a system that cannot report its own guard state.
  - ONE-OCCASION FIT: Fig 5 :43-44 "a term that explains one occasion perfectly" fails the bargain. A term tailored
    to one occasion must encode its index, so its description cost matches the data and it buys no compression.
    Goodman's grue, random-label fits (Zhang et al.), instance-based learning and one-rule-per-example corroborate:
    reusability is dropping the occasion index. Reversers one-occasion fit as general, cost excluding parameters
    (maximum likelihood), memorization presented as knowledge.
Derived: guards multiply so silence is not malfunction; acceptance is a strict cost bargain that both vacuous and
  single-occasion terms fail; a term must drop its occasion index to be reusable. No source constructs an explicit
  NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP. Reversers
  named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
  No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
