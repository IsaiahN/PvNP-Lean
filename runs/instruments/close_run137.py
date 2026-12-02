from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a contractual-ambiguity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Root cause analysis originals (BMJ Card 2017 problem 5 whys forces single analytical pathway single root cause most distal fifth why inherently most effective errors omission proximate 100 percent control can beat distal; Peerally 2017 simple linear narrative displaces multiple interacting contributions stop cause mutual convenience edits beyond remit tombstone effect; Trbovich Shojania 2017 first causal factor staff violation focused rather sociotechnical human error terminus reiterate policy train educate; EUROCONTROL 2006 no root cause Mark III Swiss cheese Reason root cause contributing factor working on when money time runs out condition not cause necessary; Wong Pawlicki 2025 each human error preceding cause procedure violations not root causes root cause seduction hidden functions missing information exchange links no instrument; Serrat 2017 Toyota Sakichi Toyoda stop rule no further useful information pitfall stop symptoms verify on spot; Jimenez Roa 2023 fault tree DAG low failures propagate top event minimal cut sets BDD variable ordering NP hard hardness label; Pich Santhanam conditional)',
        'break is reading never property chain stop where money time measurement runs out reading below break not weak but nothing predecessor cannot diagnosed only predecessor FTA backward dependency search thin rule terminus unmeasured input never checked reversers stop first measured cause chain ends thin rule fixed factor frozen',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; BDD ordering NP hardness label not separation',
        'a root-cause result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Theory of constraints originals (Goldratt 1990 system performance sealed dictated constraints five focusing steps goal measure identify prioritize by impact otherwise trivialities sneak in; Scholarpedia Blackstone 2010 hour saved nonconstraint mirage nonconstraint labor no OE change T I OE drum buffer rope dummy policy constraints constraint shift inertia warning; ACCA 2018 five steps compute time full demand versus available rank throughput per bottleneck hour machine Z replaced market demand; TOC Institute 2021 improve non weakest link adding steel chain strength never increases locating via WIP expediting utilization backlog bottleneck versus policy paradigm market constraint; Wikipedia 2026 only increasing flow constraint increases throughput product mix heuristic unlikely optimal because would imply P equals NP Linhares 2009 conditional filter; throughput accounting T only exists sale unsold output investment NP T minus OE; Linhares IJPE 2009 knapsack to product mix NP complete heuristics fail single bottleneck one way conditional hardness)',
        'throughput bounded least capacity link relative load surplus WIP not sales local gain measurement artifact cost per part efficiency utilization constraint found dependency load not measurement availability reversers constraint declared where measurements are local efficiency counted system improvement constraint shift mistaken refutation instead reidentify',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Linhares conditional hardness filter opposite constructing A',
        'a bottleneck result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Data centric ML originals (Sculley 2015 hidden technical debt no tooling data dependencies unlike compilers linkers large chains hard untangle; Sambasivan 2021 data cascades opaque long term frequent persistent no clear indicators tools metrics detect effects visible manual review chance; Northcutt 2021 pervasive label errors higher capacity models better original labels worse corrected labels NASNet 1 of 34 becomes 29 of 34 unknowable without corrected test data; AQuA 2024 no extensive tuning avoid overfit label noise unclear tune cleaning without explicit error knowledge controlled noise injection detection measurement; Slice Finder 2019 overall performance fails reflect smaller slices interpretable slices effect size significance false discovery; data centric AI survey 2303.10158 model centric keeps data unchanged overlooks missing incorrect anomalies; Whang 2022 accuracy plateaus more data no improvement only label quality moves; data quality survey 2406.19614 lineage provenance DQ metrics monitoring)',
        'effort above broken label link fits artefact not ground gradient no truth land reading of nothing instrument link itself corrected labels noise benchmarks slicing significance lineage reversers benchmark hides label errors pipeline data link no measurement model metric as ground original accuracy instead corrected',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P versus NP material outside closure',
        'a data-centric-ML result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Leading lagging indicators originals (BMJ 2011 surrogates fallible correlations fatal consequences treating to target delusion helping numbers improve health flecainide HRT aggressive glucose lowering reverse; BMJ 1991 surrogate endpoints marker survival correlation does not imply treatment effect marker predicts treatment effect survival; PMC1968384 1993 drug desired surrogate limited clinical outcome adverse outweigh DES tumour shrinkage worse survival CAST antiarrhythmics mortality; Manheim Garrabrant 2019 causal Goodhart indirect causal path intervening changes relationship measure proxy ignored intermediary; PMC10591122 2023 intermediate outcomes unknown poorly understood relation final goals strategy surrogation reify measures goals; MEASURE Evaluation intermediate indicators preliminary links usefulness depends validity hypothesis linking final performance; ACF OPRE process indicators link outcomes no evidence linking short long multiple cohorts data sources cycles to establish link; Pich Santhanam 2312.08163 A^{f,s}_n poly size anticheckers p time witnesses SAT(x,y_x) unequal C x NP not in SIZE n^ell conditional S1_2 EF not p bounded)',
        'middle link unmeasured outcome reading inference proxy not measurement marker outcome correlation licenses no treatment effect prediction both error directions indistinguishable proxy up outcome down or outcome other path falsifiable instrument mediator itself require surrogate effect predict outcome reversers proxy promoted goal surrogate fails predict indicator middle assumed; agent flags constructs_set_A true and crosses true for Pich Santhanam DOWNGRADED to filters conditional S1_2 provable feasible anticheckers EF not p bounded no ground certified receipt no claim',
        'DOWNGRADED agent true flags: conditional implications only not ground certified; no unconditional explicit NP-verifiable A; no ell-gap realized; no Boolean crossing',
        'a leading-indicator result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'a two-sensed term is a visible open item about set membership, not behavior; fiat closure or sense-switching hides it; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'a two-sensed term is a visible open item about set membership, not behavior; fiat closure or sense-switching hides it; + root-cause/bottleneck/data-centric/indicators: the middle link has no instrument, a reading below the break is of nothing, local optimization is a mirage; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 137: the middle link with no instrument (WATSON derived) (2026-11-29)
Fig 3Dependency Chain mined for the first time; one agent returned two true flags, both downgraded.
 - Root cause: a "root cause" is what you work on when money/time runs out; the break is a reading.
   FTA searches predecessors; thin rules and first measured causes are early stops.
 - Bottleneck: an hour saved at a non-constraint is a mirage; unsold output is Investment, not throughput;
   the constraint is found by dependency and load, not measurement availability.
 - Data-centric ML: tuning above a broken label link fits the artefact (NASNet 1/34 to 29/34 on corrected
   labels); data cascades have no indicators; instrumentation at the link is the cure.
 - Indicators: marker-outcome correlation licenses no treatment-effect prediction; proxy promoted to goal,
   failed surrogates and assumed middle links are reversers.
Derived: instrument the middle link, not the link with the most measurements. Flags downgraded to filters.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 137 CLOSED with four WATSON-derived dependency-chain rooms (root cause / bottleneck / data-centric ML / indicators):
  - ROOT CAUSE: Reason's "root cause" is the factor you are working on when money or time runs out — the break
    is a reading, never a property. FTA is backward dependency search to minimal cut sets; its NP-hard BDD
    ordering is a hardness label, not a crossing. Reversers stop at first measured cause, thin rule as terminus,
    fixed factor frozen while the unmeasured link stays broken.
  - BOTTLENECK: "an hour saved at a non-constraint is a mirage"; T exists only on sale and unsold output is
    Investment. The constraint is found by dependency and load (WIP, expediting, utilization), not by where
    instruments exist. A constraint shifting after elevation demands re-identification, not a refutation.
    Linhares' product-mix NP-completeness is a one-way conditional hardness filter.
  - DATA-CENTRIC ML: tuning above a broken label link fits the artefact, not ground; higher-capacity models
    winning on original labels lose on corrected ones (NASNet 1/34 to 29/34). Data cascades have no indicators;
    the instrument is corrected labels, noise benchmarks, slicing with significance control, and lineage.
  - INDICATORS: a marker-outcome correlation does not imply a treatment's marker effect predicts its outcome
    effect (CAST, DES, flecainide). Both error directions are indistinguishable without an instrument on the
    middle link. Reversers proxy promoted to goal, failed surrogate, assumed arrow.
    FLAG DOWNGRADE: the agent returned constructs_set_A=true and crosses_to_P_vs_NP=true for Pich-Santhanam's
    A^{f,s}_n. Both are CONDITIONAL on S1_2-provable feasible anticheckers and EF not p-bounded. Under Fig 9 :60
    and reverser_flag_notice.md both are DOWNGRADED to FILTERS; no ground-certified receipt exists.
Derived: instrument the middle link, not the link where measurements already exist; a reading below the break
is a reading of nothing. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
