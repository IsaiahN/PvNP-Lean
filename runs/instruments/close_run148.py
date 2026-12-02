from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a case-based-reuse result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Prediction market originals (Hayek 1945 use knowledge society dispersed facts prices coördinate separate actions overlapping fields vision intermediaries not survey; IEM Berg Nelson Rietz 2008 market closer outcome 74 percent 964 polls five elections long horizons ground resolves after; Gruca 2007 public information bias markets incentive debias public signal otherwise shared prior recycling; Arrow Debreu Kyle 2302.13426 state contingent claims private information impounded state prices; Chen LMSR 0802.1362 pricing exponentially large outcome space LMSR #P hard even languages polynomial matching without maker; CLUM 2510.12952 too thinly traded AMM liquidity pricing #P hard from 2SAT model counting; evidence markets 2606.07434 reveal belief not evidence reasoning need external ground truth resolves known date endogenous resolution filter hardens verdict; manipulability 2503.03312 817 markets effects visible 60 days more traders volume external estimates harder manipulate)',
        'price aggregates independent evidence only each trade distinct instrument anchor fixed external ground resolved after markets recycling shared prior one frame many names thin manipulated ranks liquidity capital herding cost curvature reversers common source market maker authors price price as verdict endogenous resolution',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; #P and 2SAT counting filters',
        'a prediction-market result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Crowd aggregation originals (Galton 1907 vox populi ox weighed 1198 median estimate 1207 independent uncoached checked external ground outside pool; Condorcet jury Berg 1996 independence binomial premise pairwise dependency monotonicity fails large correlated group not infallible; Dietrich Spiekermann 2013 independence notoriously violated common causes defensible large crowds fallible better small; Dawid Skene confusion matrix EM conditional independence true label common cause outside model reliability weights certify pool; information cascade BHW 1992 previous actions override private signal cascade infinite from two decisions public info stops accumulating reverse cascade wrong; Kohli 2605.29800 nine judges about 2 effective votes unanimous accuracy 90.9 not 99.99 Condorcet Dawid Skene close 11 percent gap; Morante 2026 n eff k over 1 plus k minus 1 rho ceiling 1 over rho hundred agents rho 0.3 about three structural versus cosmetic diversity consensus not correctness)',
        'aggregate triangulation only independent conditional world common causes structural diversity effective count near k gold label outside pool cascades destroy independence reversers correlated workers shared source cascade origin pool internal accuracy metric unanimity alpha Chernoff self consistency',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; correlation filters',
        'a crowd-aggregation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Delphi consensus originals (Morgan 2014 Delphi consensus specious consensus Woudenberg strong group pressure conformity minority outlier correct seed questions known realizations calibration information scoring after panel answers Cooke performance weighting no better equal weights out sample; Jorm 2025 forced consensus group suggestion exaggerated illusion precision pressures harmony rather than justify disagreements Daye loss rich exchange reasons; Schifano 2025 consensus 81 percent percentage agreement experts respond terminate Delphi agree majority feedback 75 percent threshold convergence group opinion heterogeneous panels fewer items preserve dissent; Connor Desai 2026 independent versus dependent consensus consumers give similar credence unique unconnected information versus claims single source independent more persuasive; hidden anchors 2606.19494 each agent hidden anchor pulls opinion held out prediction test anchor dynamics orthogonal correctness; ESPP 2607.28439 evidence grounded persona panel external 5 human raters only 42.6 percent fully converge removing grounding majority gap judge fully converges indistinguishable mean)',
        'iterative aggregation genuine triangulation only frames range separately anchor cannot move no common evidence pool if only new input other answers negotiation mirrors manufactured convergence reversers feedback convergence shared prior consensus verdict anchor updates ground outside feedback seed questions pre registered cutoffs external raters retained dissent',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; consensus filters',
        'a Delphi-consensus result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Social choice and judgment aggregation originals (Arrow SEP 2025 social welfare functions constitutions with more two alternatives no f satisfies U SO WP D I; social choice SEP 2022 aggregation rule extensional mapping input output not intensional instructions same mapping different instruction sets doctrinal paradox premise liable conclusion not liable Sen liberal paradox majority inconsistency iff agenda minimal inconsistent subset size at least 3; Endriss 1401.5863 winner determination strategic manipulation safety agenda complexity authored agenda not ground; Bredereck Luo 2402.16016 P versus NP dichotomy clause restrictions relationship manipulation SAT filter not crossing; Slavkovik 1607.03307 judges logically related propositions agenda shared library; Zhang 1810.11582 Fourier aggregators Hamming cube surviving non dictatorial OR AND XOR; Liu Xia 2105.05138 doctrinal paradox smoothed likelihood 0 exp theta n theta n minus half theta 1 agenda dependent; de Haan 1808.03043 tractability restricting representation Krom Horn DNNF authored library high complexity property agenda language)',
        'ranking rule decides outcome it reports when hidden intension authors verdict agenda after preferences premise versus conclusion identical profile majority coherence logically connected p p to q not q impossible neutral ranker dictator oligarchy imposed restricted domain reversers agenda chosen after preferences rule authored intension coherence imposed majority P versus NP dichotomy filter no crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P versus NP dichotomy classifies manipulation not separation',
        'a judgment-aggregation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'methods cross up, head starts down, recordings neither; conditional A only under NC1/feasible anticheckers'
new = 'methods cross up, head starts down, recordings neither; + prediction-market/crowd-aggregation/Delphi/judgment-aggregation: many agents and a shared library are not many frames unless evidence is independent, a ranker that decides its own outcome is an authored convention; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 148: the population and the ranking of what it produces (WATSON derived) (30 Nov 2026)
Fig 1 :4-5 mined: many agents, a shared library, and something that ranks what they produce; Fig 2 :31-47
supplies the independence condition. Four differing rooms all close negative.
 - Prediction markets: a price aggregates dispersed local knowledge only when trades are distinct instruments;
   a shared prior, a market maker, or endogenous resolution turns it into a recycled signal or verdict.
 - Crowd aggregation: independence is load-bearing; 9 correlated judges count as ~2 votes (n_eff <= 1/rho), and
   information cascades convert independent signals into one echoed pool.
 - Delphi: "specious consensus" when the only new input between rounds is other panels' answers; retained dissent
   and an external ground are what make it triangulation.
 - Judgment aggregation: Arrow's ranker is an authored constitution; the doctrinal paradox flips verdicts on
   identical judgments, and majority-imposed coherence on connected propositions authors the outcome.
Derived: many agents plus one shared report is one frame counted many times; a ranker that decides its own
outcome is a convention that has stopped reporting. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 148 CLOSED with four WATSON-derived population-ranking rooms (prediction markets / crowd aggregation / Delphi / judgment aggregation):
  - PREDICTION MARKETS: Hayek's dispersed knowledge is coordinated through overlapping but non-identical fields of
    vision. A price aggregates independent evidence only when each trade is a distinct instrument and the anchor does
    not move (IEM beat 74% of polls, ground resolves after the fact). Reversers common-source traders (one frame under
    many names), a market maker authoring the price (LMSR/CLUM cost-function prices are #P-hard, counting not crossing),
    and a price treated as a verdict once resolution becomes endogenous.
  - CROWD AGGREGATION: Galton's ox check was outside the estimator pool; Condorcet's warrant depends on independence
    and fails with pairwise dependence (Dietrich-Spiekermann: large crowds fallible but better than small). Information
    cascades override private signals and stop public information accumulating. Nine correlated LLM judges provide about
    2 effective votes (n_eff <= 1/rho); unanimity's error rate is 9.1% where independence predicts ~0.02%. Reversers
    correlated workers, a majority inheriting a common source/cascade origin, and pool-internal accuracy metrics.
  - DELPHI: "Delphi consensus is specious consensus" when rounds deliver only medians/other panels' answers — negotiation
    among mirrors, convergence manufactured however tight the IQR (81% of studies define consensus as percent agreement).
    Reversers feedback-driven convergence, shared prior among experts, and consensus reported as a verdict. The constructive
    case uses seed questions with known realizations, pre-registered cutoffs, external human ground and retained dissent
    (evidence-grounded panels fully converge only 42.6% of the time).
  - JUDGMENT AGGREGATION: Arrow's social welfare functions are "constitutions" — the ranker is an authored convention;
    with |X|>2 no non-dictatorial Pareto IIA ranker exists. An aggregation rule is extensional (input-output mapping),
    so identical mappings can hide different authored intensions (doctrinal paradox: premise-based liable vs conclusion-based
    not liable on identical judgments). Majority-imposed coherence on {p, p->q, ~q} authors the outcome. The Bredereck-Luo
    "P vs NP dichotomy" classifies specific manipulation problems under clause restrictions, not Boolean P vs NP.
Derived: many agents plus one shared report is one frame counted many times; a ranker deciding its own outcome has
stopped reporting. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
