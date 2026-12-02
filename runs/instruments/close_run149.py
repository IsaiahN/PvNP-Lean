from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a judgment-aggregation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Bayesian weighting originals (SEP Bayes theorem subjectivists learning belief revision prior replaced posterior incorporates new information conditional probability unconditional times predictive power; SEP Bayesian epistemology 2022 probabilism conditionalization too weak alone tell inductive counter inductive depends specific prior same norms different prior opposite posterior; SEP confirmation 2025 naive HD any h confirmed any e shaping k conveniently use novelty dried out; GP marginal likelihood 1110.6546 posterior tradeoff prior likelihood hyperparameters tuned empirical Bayes; empirical Bayes regression 2208.10910 penalty form learned data optimization cross validation holdout hedge; pyhgf 2410.09206 precision weighted predictions local computations message topology fixed precision history change inference; closed form predictive coding 2605.20293 fix precision identity discards required errors learns activations weights precisions single free energy degradation precision frozen not topology; tree reconstruction 2109.06915 computational statistical gap not ell gap)',
        'belief f inherited prior own history w learnable prior evidence gain pseudo counts over N prior precision over total precision same rule different histories and learned precision opposite posterior reversers auxiliary authored force posterior precision fitted same data double count divergence blamed architecture',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; computational statistical gap filter',
        'a bayesian-weighting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Motivated reasoning originals (Nickerson confirmation bias attitude polarization same evidence different conclusions disconfirmation bias higher standards unwanted hypotheses Kunda hot cold can I believe versus must I believe threshold asymmetry; Acharya 2512.10125 motivated reasoning truth seeking weight too little worse aggregation differing signal quality sign state dependent; Thaler 2012.01663 Bayesians infer nothing source veracity bad news motivated beliefs evoked identical priors source trust separator; Thaler 2012.01548 good news motivated reasoning precisely estimated null valence only insufficient; Ecker 2020 familiarity backfire substantial evidence against N 1718; Prike 2023 standalone corrections no backfire N 1156 rare conditional skepticism; Peters 2020 motivated unmotivated flavors evidence less robust than assumed adaptive reality matching; Williams 2023 divergent priors information networks source trust rationally orthogonal belief bundles generate polarization without directional motivation Benoit Dubra accuracy only matched information confounds conclusion prior)',
        'same evidence different conclusion generated divergent priors information diets source trust without directional motive defensible weighting independently identifiable provenance symmetric threshold motivated inferred backward from conclusion reversers w from desired conclusion unidentified backfire label dismisses disagreement fails replicate bias tag renames history',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; reasoning analogues filters',
        'a motivated-reasoning result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Polarization originals (Aumann 1976 agree to disagree same priors common knowledge posteriors equal differing information partitions alone never produce divergence common prior hinge; Jern 2009 Bayesian belief polarization shared Bayes net structure CPDs differ only root priors R1 contrary updating impossible simple H to D net architecture permissive not variable; Henderson Gebharter 2021 source reliability priors sufficient polarize no attitude difference no biased assimilation; OConnor Weatherall 2018 consensus or polarization law merge probability absolute continuity delta polarization 1 delta infinite shared evidence no convergence; Danenberg 2509.02513 order theoretic frontier conflicting definitions; Zollman 2017 scientific polarization shared evidence same aims values source trust distance Jeffrey updating data level same likelihood level different; NormAN 2311.09254 same prior same evidence interpretation different evidence sets non convergence; Aaronson 2015 failed prediction reject common priors O 1 over delta epsilon squared communication complexity)',
        'architecture constant cannot explain divergence prior history weighting variable common prior assumption buys impossibility declaring irrational circular architecture only permissive same evidence must cashed weighted likelihoods l_A l_B not raw data reversers common prior to irrational attribute divergence architecture shared evidence hides pools',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; order and measure gaps not complexity',
        'a polarization result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Predictive processing originals (Friston 1906.10184 free energy Markov blankets recursive composition ensembles scales shared architecture; Bastos 2012 canonical microcircuits feedforward prediction errors feedback predictions same laminar wiring gain precision attention gain modulation; Friston 2005 cortical responses prediction error Sigma inverse half u minus g phi theta prior regularizes precision hyperparameters learned empirical Bayes; Fisher Hohwy 2024 universal optimism priors acquire precision over evidential history less updating needed belief system adrift truth yet coherent; Parr 2019 active inference identical sensory data different priors dramatically different inferences hold topology data fixed vary omega zeta fading neglect rivalrous alternation precision by fiat manufactures percept; Biehl 2021 technical critique free energy lemma wrong blanket to inference not valid; Hohwy 2025 myth Bayesian brain models post hoc fit virtually any data precision polysemic attention salience relevance falsifiability uncertainty manipulation must modulate neural gain)',
        'precision inverse variance scaling prediction error is w learned from outcomes topology fixed precision differs divergence same data different percept reversers precision tuned after percept unfalsifiable any belief free energy minimization divergence blamed architecture anticheck estimate w independent percept state refuting observation hold architecture data vary w',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; free energy filters',
        'a predictive-processing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'many agents and a shared library are not many frames unless evidence is independent, a ranker that decides its own outcome is an authored convention; conditional A only under NC1/feasible anticheckers'
new = 'many agents and a shared library are not many frames unless evidence is independent, a ranker that decides its own outcome is an authored convention; + bayesian-weighting/motivated-reasoning/polarization/predictive-processing: identical architectures diverge by history and learned w, not structure; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 149: identical architectures diverge by history and weighting (WATSON derived) (30 Nov 2026)
Fig 1 :18-26 mined: belief is formed from private history and inherited prior mixed by learnable w; two frames
with identical architecture diverge because histories and w diverge. Four differing rooms all close negative.
 - Bayesian weighting: w is a learnable prior/evidence gain (empirical Bayes, online precision), not architectural.
 - Motivated reasoning: "same evidence, different conclusion" arises from divergent priors, information diets and
   source trust without directional motivation; a bias label that renames a history is not a mechanism.
 - Polarization: Aumann's impossibility is purchased by the common-prior assumption; declaring one side irrational
   from divergence is circular; architecture only permits divergence.
 - Predictive processing: precision is learned w; identical data with different precision yields different percepts,
   while "any belief is free-energy minimization" is the unfalsifiability reverser.
Derived: architecture is constant and cannot explain divergence; locate it in history and weight, and demand an
independently identified w. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 149 CLOSED with four WATSON-derived belief-and-weighting rooms (Bayesian weighting / motivated reasoning / polarization / predictive processing):
  - BAYESIAN WEIGHTING: w is a learnable prior-vs-evidence gain (pseudo-counts/(pseudo-counts+N), prior precision/(total
    precision)), calibrated by empirical Bayes/marginal likelihood and online precision learning — not an architectural
    constant. SEP Bayesian Epistemology: identical probabilism plus conditionalization yields induction or counter-induction
    depending on the prior. Reversers prior/auxiliary authored to force the posterior, precision fitted on the very data it
    weights, and divergence blamed on architecture when the trace shows different histories and w.
  - MOTIVATED REASONING: Williams 2023 — the "same evidence, different conclusion" signature is generated by divergent
    priors, information diets and source trust without any directional motivation; polarization occurs under accuracy-only
    motivation. Thaler's separator: identical priors plus bad-news source should leave source trust unchanged under Bayes; a
    change identifies motivated re-weighting. Reversers a weighting inferred only from the desired conclusion (unidentified),
    backfire used to dismiss all disagreement (fails to replicate, N=1718 and N=1156), and a "bias" label merely renaming
    a different history.
  - POLARIZATION: Aumann's "people with the same priors cannot agree to disagree" is purchased entirely by the common-prior
    assumption plus common knowledge — differing information partitions alone never produce it, so declaring one side
    irrational from divergence is circular. Jern holds net structure/CPDs fixed and varies root priors; Henderson-Gebharter
    shows reliability priors suffice with no attitude difference or biased assimilation. O'Connor-Weatherall: with shared
    increasing evidence, merge probability = delta (absolute continuity), polarization = 1-delta; singular priors force
    persistence. "Same evidence" must be cashed at weighted likelihoods, not raw data.
  - PREDICTIVE PROCESSING: precision (inverse-variance gain on prediction error, Sigma^(-1/2), omega/zeta) is the learned w;
    Bastos' canonical microcircuit fixes topology but not precision. Parr holds topology and data fixed, varies only precision,
    and gets dramatically different percepts — precision by fiat manufactures the wanted percept. Reversers precision tuned
    after the percept, the unfalsifiable "any belief is free-energy minimization" (models fit virtually any data post hoc),
    and divergence attributed to shared architecture. Anticheck estimate w independently and state a refuting observation.
Derived: architecture is constant and cannot explain divergence; locate it in history and learned w, with an independently
identified weight. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
