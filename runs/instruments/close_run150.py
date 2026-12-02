from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a predictive-processing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Forward internal models originals (Wolpert 1995 internal model CNS simulates dynamic behavior state motor command predicted sensory consequence; Tseng 2007 sensory prediction errors drive cerebellum adaptation reaching mismatch predicted actual motor outcome; Adams 2012 predictions not commands forward model efference copy corollary discharge two ways reduce error change predictions cohere input or change sampling so input conforms predictions; Jordan Rumelhart forward models future state AFM special purpose IFM heart perception action one evidence pool; Markkula 2017 intermittent control reacts control error prediction error not control error per se self generated external discrimination; Baltieri Buckley 2018 estimator relays estimates controller sends copy motor command efference copy current command not stored history active inference dissolves copy; Li 2021 delay incomplete sensing necessitate internal feedback current state motor output guess future estates subtract sensed leaving unpredicted residual; Priorelli 2023 eps y equals y minus g mu nu prediction belief intention residual drives action or model revision)',
        'prediction generated from belief state current command before observation counterfactual pre observational residual genuine gap drives estimation model revision corrective action fulfil prediction aim preferred sensory state not zeroing signal reversers forward model reverse fitted observation residual vanishes belief collapsed observation error noise efference copy replay past commands',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; control analogues filters',
        'a forward-model result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Kalman innovation originals (Welch Bishop 2006 a posteriori state estimate linear combination a priori estimate weighted difference actual measurement measurement prediction innovation residual discrepancy predicted actual measurement gain blending factor minimize posterior covariance R zero trust measurement prior P zero trust prediction predictor corrector unobservable diverges; Pei 2019 weight proportional confidence precision alpha beta 1 fused variance 1 over 1 sigma1 squared plus 1 sigma2 squared strictly below either discarding low confidence not optimal measurement alone cannot replace model; Fang 2017 Bayesian prediction update p x k Y k minus 1 model predicted then measurement modifies via Bayes measurement modifies belief does not become belief EKF UKF; Chiani 2026 no data prediction corrected K z minus H x innovation Q R adjusted iteratively from innovation statistics gap aim adaptation; Luenberger 1971 observers reconstruct missing state not measured directly output injection gain; IEEE observers gain weighted measured minus predicted drives state fault detection flags deviations)',
        'belief a priori estimate conditioned prior measurements not current z gain K confidence weight adjustable innovation statistics residual innovation drives posterior x plus K z minus H x zero no correction measurement never unweighted substitute residual aim covariance adaptation fault flags slice only part observable unreadable reversers gain forced state measurement as estimate belief equals observation residual noise discard',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; estimation filters',
        'a kalman-innovation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Active inference aim originals (Friston 2016 epistemic policies search observations resolve uncertainty vanishes no posterior uncertainty future encoding plan explore expectations next outcome enslave behaviour; Millidge 2020 epistemic value term present by construction natural forward extension FEF discourages exploration EFE aim chosen objective not derived imperative; generalized free energy 2019 crooked scientist designs experiments confirm prior beliefs preferred outcomes reductio only tenable prior action minimise free energy; Williams 2021 descriptive FEP unfalsifiable must necessarily in play explanatory empirical not necessary conjunction equivocation; Andrews 2021 math not territory FEP model structure falsifiability demand category error any dynamics reconstrued; Ramstead 2024 no more falsifiable than calculus only specific generative models verifiable)',
        'future gap selects policy residual aim not past error epistemic slice unperceivable future outcomes hidden states exploratory aim authored construction not free energy imperative reversers fitted error policy crooked scientist authored residual information gain chosen by construction unfalsifiable cover any action free energy minimisation guard residual per slot name objective',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; FEP filters',
        'an active-inference-aim result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Model based planning originals (Sutton 1991 Dyna learning compiles planning results updates model action effects planning incremental uses probabilistic ofttimes incorrect world models model error intrinsic; Schmidhuber 1991 curiosity boredom model network model own ignorance knowledge aim targeted action; PowerPlay 1112.5309 continually seek simplest still unsolvable problem provably solves learned plus new predecessor not competence boundary; Pathak 1705.05363 curiosity self supervised forward dynamics f phi s a predicts next feature prediction error intrinsic reward inverse dynamics carve uncontrollable excluded; RND 1810.12894 frozen random network prediction target reader independent residual cannot collapse own updated output; World Models 1803.10122 hallucinated dream transfer back actual environment else residual measured model own output; MBPO 1906.08253 short model rollouts branched real data plus model generalization estimate not long hallucinated errors compound; survey 2006.16712 forward model s a to s prime belief states under partial observability residual uncertainty control variable)',
        'learned forward model f b a predicts next belief feature residual observed minus prediction intrinsic reward aim select next experiment competence edge not noise reversers model trained outcomes predicts hallucinated replay self consistency exploration revisits known artificial curiosity trap residual inside hallucinated replay guard independent target RND frozen inverse dynamics learning progress still unsolvable real data branching transfer',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; RL filters',
        'a model-based-planning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'identical architectures diverge by history and learned w, not structure; conditional A only under NC1/feasible anticheckers'
new = 'identical architectures diverge by history and learned w, not structure; + forward-model/Kalman-innovation/active-inference-aim/model-based-planning: prediction is belief-and-action before observation, residual is the aim not only the error signal, only when target is independent of predictor; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 150: the residual is the aim, not only the error (WATSON derived) (30 Nov 2026)
Fig 1 :30-40 mined: prediction is what the library says should happen given belief and action; belief is not
the observation; the residual between them is the aim, not only an error signal. Four differing rooms all close
negative.
 - Forward models: prediction generated from state and current command before observation, so the residual drives
   adaptation; reversers reverse-fit to the observed outcome or replay of past commands.
 - Kalman innovation: the prediction-measurement gap drives the posterior; gain is the confidence weight; belief
   is not the measurement; reversers forced gain, measurement-as-estimate, residual-as-noise.
 - Active inference: the future gap selects the policy, but the epistemic term is present by construction and
   descriptive FEP is unfalsifiable — the aim is chosen, not derived.
 - Model-based planning: prediction error is intrinsic reward only when the target is independent of the predictor.
Derived: the residual drives only while the prediction precedes observation and its target is independent.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 150 CLOSED with four WATSON-derived residual-as-aim rooms (forward models / Kalman innovation / active inference aim / model-based planning):
  - FORWARD MODELS: a prediction is generated from (belief/state, current action/efference copy) BEFORE observation;
    the residual is a genuine gap driving state estimation, model revision and corrective action. Reversers a model
    reverse-fitted to the observed outcome (belief collapsed into observation, residual vanishes by construction),
    prediction error treated only as noise, and efference copy as a replay of past commands.
  - KALMAN INNOVATION: the innovation z - H x- drives the posterior x+ = x- + K(z - H x-); gain K is the confidence/
    precision weight adjusted from innovation statistics; belief (a priori estimate) is NOT the measurement — fused
    variance 1/(1/sigma1^2+1/sigma2^2) is strictly below either input, and setting estimate=z discards history and the
    unobservable slice. Reversers gain tuned to force the state, measurement used directly as the estimate, residual
    treated as pure noise to discard. The gap also drives covariance adaptation and fault flags (the aim), and only
    part of the state is observable, so what cannot be perceived stays residual and unread.
  - ACTIVE INFERENCE: the future gap selects the policy; epistemic value searches observations that resolve uncertainty
    and vanishes when posterior uncertainty is zero. But Millidge shows the epistemic term is "present by construction"
    and the natural forward extension discourages exploration — the aim is a chosen objective, not a free-energy
    imperative. Williams: descriptive FEP is unfalsifiable and explanatory FEP empirical but not necessary (equivocation);
    Andrews: FEP is model structure, so "any action is free-energy minimization" is a redescription. Guard keep R per
    slot, enumerate candidates from what is read, name the objective.
  - MODEL-BASED PLANNING: Gamma(b,a) is the learned forward model; prediction error is intrinsic reward only when the
    target is independent (RND's frozen random network, ICM's inverse-dynamics carve, PowerPlay's still-unsolvable
    competence boundary). Reversers a model trained on the outcomes it predicts (hallucinated replay → self-consistency),
    exploration revisiting known regions (artificial curiosity trap), and a residual measured inside the dream.
Derived: the residual is the aim only while the prediction precedes observation and its target is independent of the
predictor. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
