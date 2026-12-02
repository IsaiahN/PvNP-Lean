from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a proof-assistant result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Statistical learning theory and uniform convergence originals (empirical risk minimization population versus empirical risk VC dimension shattering Sauer lemma growth function Rademacher and Gaussian complexity Bartlett Mendelson 2002 Hoeffding concentration symmetrization ghost sample structural risk minimization sample complexity N Theta((D + ln 1/delta)/epsilon squared) fundamental theorem Vapnik Chervonenkis inequality 8 S(F,n) e^{-n eps squared /32}; ERM with 0-1 loss NP-hard even for linear classifiers; Vapnik 1992 principle 1974 VC SRM)',
        'license chain fixed class before data measure capacity VC Rademacher Hoeffding concentrates symmetrization union bound yields high probability class wide claim but universal is relative uniform over H and iid relative to one source P not all distributions or computations; reversers capacity mismatch infinite VC vacuous distribution shift iid violation overfitting bounded sample and NP hardness of minimizing empirical risk',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ERM NP hardness is computational receipt only',
        'a statistical-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'No free lunch and problem of induction originals (Wolpert Macready 1997 any two algorithms identical averaged uniformly over all objective functions NFL holds iff objective distribution permutation invariant free lunches with exploitable structure; Wolpert 1996 lack of a priori distinctions as many targets where A better as B supervised NFL 50 percent binary zero one even cross validation indistinguishable; Wolpert 2023 meta induction category error to read NFL as epistemic assumption uniform averaging over priors still no universal justification free lunches via error correlations OLEA Parrondo stacking; Goodman grue same finite evidence confirms green and grue needs prior projectibility; Hume uniformity principle neither demonstrative nor probabilistic without circularity; Gold 1967 language identification chain L1 subset L2 subset union unlearnable from positive text escaped by negative examples finite thickness elasticity; conservation of expected evidence martingale E posterior equals prior; Black swan)',
        'counting no go finite local observations leave 2^{n-m} consistent total functions nothing ranks them; load bearing assumptions finite domain uniform permutation invariant distribution homogeneous loss off training set cost isolated marginal comparison; reversers all biases nonuniform prior inductive bias simplicity bias structured compressible data negative examples restricted classes nonhomogeneous loss error correlations; saying world nonuniform without committing which establishes nothing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NFL averaging over Boolean functions is a counting identity not an antichecker',
        'a no-free-lunch result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Occam razor and learnability compressibility originals (BEHW Occam theorem compress suffices to PAC learn K(r prime vertical r n s) less than m/f(m) sample complexity max 2/eps ln 2/delta f inverse 2 ln2/eps Board Pitt partial reverse under exception closure majority of three; Blumer Shoshani substance of efficient PAC learning; proper PAC learning is compressing 2^{O(d)} sample compression finite VC dimension; on statistical learning via compression k o(m) implies generalization PAC implies O(log m log log m) compression; list sample compression 2026 k greater zero concept classes PAC learnable with no finite k list scheme; Solomonoff Levin semi predictors not semicomputable Putnam diagonalization; MDL Rissanen data codelength plus model codelength NML prequential model class relativity misspecification; Kolmogorov complexity uncomputable)',
        'bridge is counting union bound few short descriptions while any hypothesis with true error greater eps agrees with m iid samples with probability at most (1-eps)^m requiring 2^{m/f(m)}(1-eps)^m less than delta converts brevity to generalization; pinned description length not truth reversers compressible but wrong exceptions reencoded free converse fails outside binary closed settings shortest relative to code model luckiness function universal optimum uncomputable',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; information theoretic existential not efficient',
        'an Occam result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cryptographic hardness of learning originals (Regev lattices learning with errors quantum reduction GapSVP SIVP open classical reduction Brakerski 2013 classical hardness; single periodic neurons noise necessary LLL polynomial learner without noise 2021; Massart halfspaces subexponential LWE hardness no poly learner better Omega eta; ECCC TR14-063 sparse LPN embedding hypercube to Gaussian random Gaussian noise polynomial positive; ECCC TR10-185 NP hard weak agnostic learning monomials by halfspaces decision lists conditional collapse NP to P; What can we learn privately local algorithms iff statistical query model sample logarithmic in class size; adversarially robust learning computational advantage implies average case NP hardness 2019)',
        'sample step closes ignoring computation almost anything learnable with polynomial samples learnable privately; promoting sample learner to efficient universal is what fails and blocker is computational not informational; assumptions OWF pseudorandomness LWE worst case lattice sparse LPN weak agnostic NP hardness; discharging unconditionally is strength preserving already implies NP not subset P/poly; reversers assumption failure quantum lattice algorithms structured distributions noise essential Feigenbaum Fortnow nonadaptive reductions cannot transfer average to worst case',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all flags filters not verdicts',
        'a learning-hardness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Circuit minimization as a learning problem originals (ECCC TR16-197 CCC 2017 Oliveira Santhanam equivalence for typical class C subexponential time MQ learning uniform MQ plus EQ probabilistic function compression average case compression exponential time distinguishability from random full truth table confers no advantage over limited access; ECCC TR16-008 randomized compression equivalent BPP natural properties deterministic reverse fails; learning with distributional inverters 2021 quantifier ordering local distribution dependence universal inverter future work Oliveira Santhanan equivalence compressibility testing and learning with MQ uniform; Occam algorithms equivalence 2025 compression implies learning unconditional reverse partial exception closure; ECCC TR22-119 FOCS 2022 PAC equivalent Occam statistical level NP search problem NP hardness of learning linear sized circuits by polynomial circuits open mild inapproximability would exclude Heuristica; local PRG hardness improper learners output outside class defeats NP consistency reductions all lower bounds crypto or average case; ECCC TR23-165 SAT reduces to MCSP with random oracle hash instantiation heuristic candidates MCSP NP completeness open)',
        'equivalence local and reversible inside regime uniform distribution subexponential time randomized; local to universal step separate uncompleted samplable to uniform to all distribution PAC needs universal distributional inverter future work; reversers learn implies compress partial exception closure cryptographic hardness OWF PRF local PRG dichotomy improper learning gap average worst case Heuristica gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT to MCSP relativized to random oracle with heuristic unrelativized candidates',
        'a circuit-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
print('html rows inserted: 5')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'external atom real, soundness not completeness; conditional A only under NC1/feasible anticheckers;'
new = 'external atom real, soundness not completeness; + statistical-learning/NFL/Occam/learning-hardness/circuit-learning; local-to-universal is a counting license, universal step uncompleted; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 111: five local-to-universal rooms (WATSON derived) (2026-11-29)

Governing lines Fig 8 :39, Fig 5 :69-72, Fig 6 :35 and the seat map's derivable-never-derived
rule. Derived shape: what operation converts finitely many local acceptances into a universal
claim, and what blocks it. Five rooms (one extra, bearing on the antichecker premise) all close
negative.
 - Statistical learning theory: fixed class plus capacity plus iid gives a high-probability
   class-wide claim relative to one source; universal is relative, not absolute.
 - No-free-lunch: 2^(n-m) consistent functions remain; uniform averaging makes all learners equal;
   reversers are biases, and Wolpert warns saying the world is nonuniform establishes nothing.
 - Occam/compressibility: union bound over few short descriptions converts brevity to generalization;
   a short description pins length not validity; reverse partial; universal optimum uncomputable.
 - Cryptographic hardness of learning: sample step closes, efficient universal promotion fails;
   blocker is computational and strength-preserving (already implies NP not subset P/poly).
 - Circuit learning: learning-compression equivalence local (uniform, subexponential, randomized);
   uniform-to-PAC step needs a universal distributional inverter and is future work; SAT to MCSP
   relativized with heuristic candidates only.
Derived: the equivalence is local and reversible inside its regime; the step to all distributions
or worst case is separate and uncompleted. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 111 CLOSED with five WATSON-derived local-to-universal rooms (statistical learning / no-free-lunch / Occam / learning hardness / circuit learning):
  - STATISTICAL LEARNING: fixed H before data, capacity VC/Rademacher, Hoeffding, symmetrization,
    union bound gives class-wide high-probability claim. Universal is uniform over H and iid to one
    P only; ERM 0-1 loss NP-hard even for linear classifiers.
  - NO-FREE-LUNCH: finite observations leave 2^(n-m) consistent functions. Wolpert: all learners
    identical under uniform targets; Hume uniformity principle circular; Goodman grue; Gold chain
    unlearnable from positive text; conservation of expected evidence. Reversers are biases; saying
    world nonuniform without committing which establishes nothing.
  - OCCAM: compress implies learn unconditionally; union bound 2^{m/f(m)}(1-eps)^m <= delta converts
    brevity to generalization. A short description pins length not validity; exceptions re-encoded
    free; converse partial; shortest relative to a code; Kolmogorov optimum uncomputable.
  - LEARNING HARDNESS: sample step closes (private learning from logarithmic samples ignoring compute);
    promotion to efficient universal blocked by OWF/LWE/LPN/crypto or worst-case NP hardness.
    Discharging is strength-preserving (already implies NP not subset P/poly). Reversers assumption
    failure, quantum lattice, structured/noise-free distributions, Feigenbaum-Fortnow barrier.
  - CIRCUIT LEARNING: Oliveira-Santhanam equivalence (MQ learning, compression, distinguishability
    from random) local to uniform/subexponential/randomized; full truth table confers no advantage.
    Uniform-to-PAC needs universal distributional inverter (future work); learn implies compress
    partial; improper learning gap; SAT to MCSP relativized to random oracle with heuristic candidates.
Derived: local-to-universal is a counting license that makes a relative claim; the equivalence is
local and reversible inside its regime, and the step to all distributions or worst case is separate
and uncompleted. No source constructs an explicit NP-verifiable antichecker set A over SAT truth
tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
