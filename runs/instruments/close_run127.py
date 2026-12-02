from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a replication result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Iterative refinement and convergence originals (Banach fixed point theorem constructive existence uniqueness asymptotic convergence successive approximations q less than 1 complete space; Wikipedia Banach suitable choice metric makes map contraction Bessaga converse look for such metric T(X) subset X most difficult part x+1/x on 1 infinity weak contraction motion no fixed point; fixed point iteration not all fixed points attractive convergence acceleration Anderson Aitken Steffensen changes rate not target; Higham iterative refinement r=b-Axhat Ad=r xhat update converges requires kappa_inf(A) less than u inverse floor cond(A,x)u GMRES IR authors preconditioned map A tilde U inverse L inverse A; nlKrylov arXiv 2511.14713 g(x)=x+beta f(x) fixed points roots convergence not guaranteed Anderson stagnation deflation adaptive SR_j; Newton method seed -1.488 to 0 -1.487 diverges -1.486 to -1 -1.4843 to 3 -1.484 to 1 x^3-2x+2 cycle 0 1 x^(1/3)exp(-x^2) f and step vanish while x diverges false stopping; basins fractal disconnected seed 2.35287527 to 4 2.35284172 to -3; mathlib contracting_with forward invariant set a posteriori d(f^n x,fixed) at most d(x,fx) K^n/(1-K))',
        'progress per handoff R equals h squared times S h shrink factor S signal transmitted contraction needs complete forward invariant room metric in which map contracts h less than 1 and S nonzero; convergence asymptotic no last room a posteriori bound only receipt; reversers identity h 1 mirror Newton wrong attractor stagnation false stopping authored preconditioned map convergence certifies map not target',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; contraction results analogies filters',
        'a convergence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Ensemble diversity originals (Wood Mu Webb Reeve Lujan Brown JMLR 24 359 unified theory diversity hidden dimension bias variance decomposition expected loss average bias plus average variance minus diversity diversity E_D 1/m sum loss qbar q_i for 0/1 loss no additive decomposition Krogh Vedelsby ambiguity only squared loss arithmetic mean often erroneously cited; Krogh Vedelsby NIPS 1994 E equals Ebar minus A A weighted variance around ensemble no more information million identical networks want networks disagree; Liu Mazumder random forests Var mean B trees equals gamma sigma squared plus (1-gamma) sigma squared / B correlated term survives as B grows; Kuncheva Whitaker 2003 diversity measures pairwise strongly intercorrelated relation accuracy weak inconsistent; Bian Chen 2021 diversity helps only in restricted ranges margin bound; Zou SEA k 0 identical training objectives seed randomness only approximate equality; Kim 2026 audit 31900 subsets oracle gain positive 100 percent simple voting beats strongest only 9.98 percent strict diversity collinear one minus mean accuracy Spearman 0.991 identity strict equals disagreement plus double fault; Ivascu sampling rate flips diversity error correlation sign)',
        'one closure handed along agreement compounds evidence does not ambiguity A zero for identical members correlation floor rho sigma squared caps gain novelty divided by m or removed by majority vote; reversers bagging identical learners seed only diversity one training set averaging swamps novelty genuine error independence needed',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; diversity term not null space construction',
        'an ensemble-diversity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Active learning and sequential experimental design originals (Angluin 1988 queries and concept learning membership query string x adversary answers no equivalence subset singleton x counterexample x adversary maintains S uneliminated strings 2^n-1 lower bound; Seung Opper Sompolinsky 1992 query by committee committee trained same data set next query maximal disagreement shared pool reverser; MacKay information based objective functions expected informativeness all criteria depend hypothesis space correct main weakness; Chaloner Verdinelli 1995 Bayesian experimental design review design utility conditional on data linear cases sequential gain nothing prior utility modification; Robbins 1952 Wald sequential design samples functions of observations stopping rule terminate sufficiently certain; Freund Seung Shamir Tishby 1992 information prediction QBC two member positive lower bound prediction error decreases exponentially; Settles 2009 active learning survey uncertainty sampling pool stream oracle label ground)',
        'query genuine handoff iff address is residual surfaced last answer counterexample surviving S uncertainty region disagreement among hypotheses still consistent composed query from fixed plan prior wanted answer is more of the same; h grip residual S ground pressure certified label MacKay computed gain not ground reversers exploiting known arm leading query committee shared pool premature stopping',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ECCC TR23-199 anticheckers conditional',
        'an active-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Numerical continuation and homotopy originals (Chow Mallet Paret Yorke 1978 homotopy methods constructive with probability one set A subset R^m nonempty interior generic parameter almost every a path T_a leads to solution s_a small errors shift trajectory nearby curve as good; Farrell Beentjes Birkisson 2016 disconnected bifurcation diagrams homotopy works if solution continuously connects epsilon 0 to epsilon 1 fails otherwise switching computes only connected fragments disconnected branches overlooked Newton undecidable radii nonconstructive; HomotopyContinuation jl H(x,0)=F(x) H(x,1)=G(x) predictor corrector monodromy loop induces permutation on all solutions can end with another solution than started; Allgower Georg Acta Numerica 1993 predictor corrector piecewise linear homotopy one family; Sommese Verschelde Wampler 2005 diagonal homotopy special structure; BifurcationKit branch switching minute predictor amplitude errors impede Newton correction ampfactor 1e6 or 1e-10; Bates Hauenstein Sommese 2011 predictor choice precision part of handoff schedule; bisection endpoint sign change bracket survives handoff signs remain same if same sign may or may not bracket)',
        'bracket survives as invariant carried unchanged endpoint sign change zero curve component full rank Jacobian corrector lands Newton Kantorovich ball H(x,0)=F(x) target equation; reversers corrector loses bracket schedule dependent path monodromy permutation disconnected branches homotopy endpoint auxiliary not target Chow set A Lebesgue generic not NP verifiable antichecker',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; numerical statements filters only',
        'a continuation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'clearing requires disjoint evidence, disjoint error, immovable anchor and power to disagree; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'clearing requires disjoint evidence, disjoint error, immovable anchor and power to disagree; + convergence/ensemble/active-learning/continuation: handoff progresses only if next room summoned by residual, bracket fidelity h and ground pressure S both nonzero, correlated members add no evidence; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 127: handoff progress in the room chain (WATSON derived) (2026-11-29)
Fig 7 mined for the first time: R = h² × S, low ρ between rooms, a chain of mirrors is one long room.
Four differing rooms all close negative.
 - Convergence: contraction needs h<1 in an authored metric on a forward-invariant room and S≠0;
   Newton's wrong attractor, stagnation and authored maps certify the map, not the target.
 - Ensemble diversity: E = Ē − A and Var(f̄)=ρσ²+(1−ρ)σ²/M; at ρ=1 averaging never reduces variance;
   oracle gain in 100% of subsets vs voting beating the strongest in only 9.98%.
 - Active learning: a query is a handoff only if addressed by the last residual (Angluin's counterexample);
   shared-pool committees and leading queries collapse ground pressure S.
 - Continuation: the bracket survives as an invariant (bisection sign change, Newton–Kantorovich ball);
   at a singular handoff the schedule can book another direction and land on another branch.
Derived: R = h² × S — both factors must be nonzero; more of the same is motion, not progress.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 127 CLOSED with four WATSON-derived handoff rooms (convergence / ensemble diversity / active learning / continuation):
  - CONVERGENCE: R = h² × S formalized. Banach needs a complete forward-invariant room, the metric in which
    the map contracts, h<1 and S≠0; convergence is asymptotic (no last room) with an a posteriori bound.
    Bessaga's converse authors the metric; Newton sends nearby seeds to four different roots; x^(1/3)e^(-x^2)
    has vanishing f and step while x diverges (false stopping); GMRES-IR and nlKrylov author the map.
    Convergence certifies the map, not the target.
  - ENSEMBLE DIVERSITY: Krogh-Vedelsby E = Ebar - A, with A=0 for identical members; Brown covariance form
    Var(fbar) = rho sigma^2 + (1-rho)sigma^2/M, so rho=1 caps the gain no matter how many learners. Kim 2026
    audit: oracle gain positive in 100% of subsets, voting beats the strongest member in only 9.98%.
    Reversers bagging identical learners, seed-only diversity, one training set, averaging that swamps novelty.
  - ACTIVE LEARNING: a query is a handoff iff addressed by the residual (Angluin's surviving counterexample,
    uncertainty region, QBC disagreement among hypotheses still consistent). Freund's positive information-gain
    lower bound gives exponential error decrease; MacKay warns criteria assume the hypothesis space is correct.
    Reversers known arm, query authored from the wanted answer, shared-pool committee, premature stopping.
  - CONTINUATION: the bracket survives a handoff only as an invariant carried unchanged (bisection endpoint sign
    change, zero-curve component with full-rank Jacobian, corrector back in the Newton-Kantorovich ball, H(x,0)=F(x)).
    At a singular handoff a monodromy loop permutes solutions and disconnected branches are lost. Chow et al.'s
    set A is a Lebesgue-generic parameter set, not an NP-verifiable antichecker set over SAT truth tables.
Derived: a handoff progresses only if the next room is summoned by the residual (low rho), carries the bracket
(h), and faces ground pressure (S); more of the same is motion, not progress. No source constructs an explicit
NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP.
Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
