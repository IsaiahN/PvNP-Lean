from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a linguistic-convention result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Transfer learning originals (Pan Yang 2009 survey inductive transductive unsupervised transfer what how when negative transfer worse no transferring; Ben David 2009 theory learning different domains shared hypothesis bounded H divergence target error source error; DANN 2016 domain adversarial gradient reversal labeled source unlabeled target features cannot discriminate domains contrast invariance authored target labels; Yosinski 2014 transferred features boost lingers after fine tune copied weights head start down recovering coadapted interactions new success; Rosenstein 2005 negative transfer tasks too dissimilar detect avoid little target data; dataset shift 2008 covariate prior label concept shift PAC bounds; Thrun Pratt 1998 learning to learn changes way generalize inductive bias; Schmidhuber metalearning modified method positive gain additional experience OOPS non writable first solution recording)',
        'procedure crosses up inductive bias feature map update rule generates new success head start down consumed initialization replay stays one occasion cannot new success reversers fine tuned model reproduces source invariance authored target labels negative transfer blamed method when relatedness premise failed',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; statistical PAC filters',
        'a transfer-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Meta learning originals (Schmidhuber 1987 self improving metalearning GP program modifying programs recursively applied meta levels; Schmidhuber metalearning RSI 2020 self referential self modifying code universal language recursive survival filter only useful modifications survive more than transfer training set; Andrychowicz 2016 learned optimizer LSTM gradient descent generalizes similar structure applicability condition; Li Malik 2016 optimization as policy step reapplied rule not trajectory; MAML 2017 sensitive initialization plus unchanged gradient theta prime theta minus alpha grad L_T outer loop sample adapt score update crosses classification regression RL p T assumption pretraining reversal initialization solves tasks recording; Hospedales 2020 survey meta overfitting bias clamped around source task solutions; Yin 2019 meta learning without memorization I yhat star D given x star theta equals zero ignores support high pre update low meta test label shuffling internal antichecker; meta augmentation 2020 mutual exclusivity random label permutation forces adaptation)',
        'kernel reapplicable operator self modifiable code survival filter learned update outer loop what crosses method not parameters stored answers reversers memorization non mutually exclusive tasks initialization encodes answers support ignored bias clamped same p T only similarity structure scope untested',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; label shuffling internal not external verifier',
        'a meta-learning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Curriculum and skill reuse originals (Bengio 2009 curriculum learning self paced ordering easier to harder; hierarchical RL options macro operators skill libraries abstract operators planning head start cheaper search; Fig 4 send down head start never recording makes next search cheaper; replay past success cannot new; negative transfer reused skill misleads)',
        'reused macro genuine head start cheaper search new problem versus replay past trajectory reversers option only training environment skill library encodes complete solutions curriculum ordered desired outcome',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; planning filters',
        'a curriculum-reuse result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Case based reasoning originals (CBR cycle retrieve reuse revise retain case problem solution derivation annotations provenance statistical similarity what tends make cases similar versus CBR what suffices claim similarly symptomatic replay fails truly novel; Aamodt Plaza 1994 foundational reuse revision retainment distinct dynamic memory generalized episodes; Carbonell 1985 derivational analogy recreating lines reasoning decision sequences justifications transferred not old solution; Schank dynamic memory episodic indexes reconstructive; Gentner 1983 systematicity mappable relations transfer not attributes literal similarity reverser factual goal checks; Portinale 1905.12464 similarity assumption fails structural similar cases not reusable adaptation level target side checks budget hotel acceptance kNN no guarantee adaptable; Ye 2107.07095 case difference heuristic problem difference to solution difference rule adaptation not guaranteed improve retrieval; Voskoglou 1405.7567 analogy and CBR adaptation not copying criticism anecdotal no guarantee generalisation)',
        'carried item characterised residual adaptation derivation rule triggering conditions provenance target side check source case not carried reversers surface similarity authored metric no target test adaptation renames old solution retained case lost derivation recording mistaken knowledge',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; CBR filters',
        'a case-based-reuse result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'install what can be violated, a convention that decides its own outcome is an authored constant; conditional A only under NC1/feasible anticheckers'
new = 'install what can be violated, a convention that decides its own outcome is an authored constant; + transfer-learning/meta-learning/curriculum-reuse/case-based-reuse: membrane is a filter with direction, methods cross up, head starts down, recordings neither; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 147: the membrane is a filter with a direction (WATSON derived) (30 Nov 2026)
Fig 4 :19-35 mined: only methods cross up, only head starts come down, a recording of one occasion is the
reverser both ways. Four differing rooms all close negative.
 - Transfer learning: the procedure crosses up; copied weights are a head start consumed down; negative transfer
   is a failed relatedness premise, not a broken method.
 - Meta-learning: the kernel is the reapplicable operator, not the initialization; memorization on non-mutually-exclusive
   tasks ignores the support set and never runs the loop.
 - Curriculum/skill reuse: a macro is a head start only if it cheapens search on a new problem, not a replayed trajectory.
 - Case-based reasoning: what crosses is the characterised residual — derivation, rule, provenance, target-side check.
Derived: a recording carried upward looks like knowledge and replayed downward repeats a past success; only a
reapplicable method or a consumed head start crosses. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 147 CLOSED with four WATSON-derived direction-of-transfer rooms (transfer learning / meta-learning / curriculum reuse / case-based reuse):
  - TRANSFER LEARNING: the reusable object crossing up is the procedure (inductive bias, feature map, update rule),
    licensed by a shared hypothesis and bounded H-divergence; copied weights are a head start coming down, consumed
    at the new occasion, becoming a method only if the receiving learner reruns the procedure. Reversers fine-tuned
    model reproducing the source task (replay), "domain-invariant" representation authored from target labels
    (an occasion's answers in a method's costume), and negative transfer blamed on the procedure when the relatedness
    premise failed.
  - META-LEARNING: the kernel is the reapplicable operator (self-modifiable code plus survival filter, learned update
    rule plus outer loop), never the parameters it produced. Memorization on non-mutually-exclusive tasks encodes answers
    in the initialization and ignores the support set (I(yhat*;D|x*,theta)=0) — high pre-update, low meta-test accuracy.
    Reversers stored answers, bias clamped around source solutions, a "learning rule" tested only on the same p(T).
  - CURRICULUM/REUSE: a macro is a head start only if it makes the next search cheaper on a new problem, never a replayed
    trajectory; reversers option working only in the training environment, skill library encoding complete solutions,
    and a curriculum ordered by the desired outcome.
  - CASE-BASED REASONING: what crosses is the characterised residual — derivation, problem-difference to solution-difference
    rule, provenance and an independent target-side check (Carbonell's derivational analogy, Gentner's systematicity,
    Portinale's adaptation level). Reversers surface-similarity retrieval with no target test, adaptation renaming the old
    solution, and a retained case with lost derivation.
Derived: only methods cross up and head starts down; a recording carried upward looks like knowledge and replayed
downward repeats a past success. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
