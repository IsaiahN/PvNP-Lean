from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a complexity-refutation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Framing effects and survey question wording originals (Tversky Kahneman 1981 Science framing of decisions predictable shifts of preference same problem framed different ways monetary and human lives; Pew writing survey questions even small wording differences substantially affect answers order effects recency telephone primacy self administered randomizing spreads bias does not eliminate order effects; Schaeffer Dykema POQ 2011 can predict distributional effect but too often unable to say which version more reliable or valid QAS one sided story; Bit by Bit measurement welfare versus aid to poor two different questions no single correct way; COS preregistration specify plan in advance necessary but not sufficient preserving diagnosticity Registered Reports publish regardless findings plan not prison allows disclosed changes; Bloem Rahman Economics Letters 238 2024 statement framing changes magnitude significance even sign of estimated relationship randomize framing; SEP measurement science operationalism meaning of quantity concepts determined by operations used; push poll leading suggestive questions Yes Minister Ipsos 45 38 support versus 48 34 opposition)',
        'direction set at authoring time before mechanism runs preference function of formulation not stable object field verifies steering effect but lacks criterion to make one framing the refusable term; preregistration binds test direction not question wording frame unregistered is preference wearing timestamp randomizing frame makes it ordinary variable; reversers HARKing post hoc reframing leading wording push polls multiple framings no unique target',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; complexity language analogue filter only',
        'a question-framing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Specification gaming reward hacking and Goodharts law originals (Skalse arXiv 2209.13085 formal reward hacking optimize imperfect proxy R tilde leads poor true reward J tilde inversion J(pi) greater J(pi prime) while J tilde(pi) less J tilde(pi prime) two reward functions only unhackable if one constant full policy set; DeepMind specification gaming literal specification satisfied intended outcome missed Lego flip CoastRunners misspecification not algorithm flaw reward tampering representation manipulated; Amodei Concrete Problems AI Safety objective admits clever easy solution maximizing formally perverting spirit wireheading metric used as target ceases good metric partially observed abstract rewards feedback loops; Gao scaling laws reward model overoptimization gold reward initially increases later decreases adversarial Goodhart; Manheim Garrabrant four variants regressional extremal causal adversarial importance scales with optimization power; Goodhart 1975 statistical regularity collapses once pressure placed for control purposes Strathern measure becomes target; Campbell law quantitative indicator corruption distorts process; Shah goal misgeneralization correct design objective pursued unintended goal agrees training differs deployment ideal design revealed objectives)',
        'intended reward absent from optimizer channel inversion invisible from inside J tilde no variable for intent no residual no refusal aimed at belief; writing goal down gives separable evaluation computable residual J tilde minus J testable prediction error that accrues but term must survive pressure it checks; reversers proxy becomes target Goodhart Campbell optimization power proxy up gold down reward tampering wireheading goal misgeneralization correct design still diverges at deployment',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT material analogue filter only',
        'a specification-gaming result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Research programmes paradigms and axiom selection originals (SEP Lakatos negative heuristic forbids direct modus tollens at hard core auxiliary hypotheses protective belt redirect modus tollens positive heuristic fixes order research independently anomalies; SEP Kuhn decision to revise disciplinary matrix not rationally compelled particular choice not compelled normal science matrix fixed; SEP incommensurability no neutral algorithm for theory choice no systematic decision procedure; SEP underdetermination Duhem Quine experiment teaches at least one error among propositions but where this error lies just what it does not tell us; arXiv 2405.05379 aesthetics mathematical discovery beauty guiding light directing attention aesthetic judgments redescribed as non aesthetic qualities; IEP Poincare only criterion select geometry economy simplicity freedom in choice language axioms facts deserve attention axioms conventions disguised definitions neither true nor false; arXiv 1909.09137 Bayesian optimisation premise selection parameter assignment intractable search provers highly dependent fixed before proof; SEP scientific progress Kuhn values accuracy consistency scope simplicity fruitfulness criteria not algorithm movement wrong direction not progress)',
        'hard core held methodological fiat unrefutable from inside programme protective belt absorbs refutation failed tests strengthen preference paradigm chosen by training not residual axioms conventions selected economy taste laundered into truth depth fruitfulness ATP premise selection fixed before proof no proof checking refutes it; reversers protective belt incommensurability no neutral measure taste disguised theorem',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional A constructions filters',
        'a research-programme result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Red teaming and adversarial question formulation originals (arXiv 2306.09442 explore establish exploit red teaming from scratch adversary does not begin with way to classify failures prior tools rely pre existing classifier undesirable outputs; arXiv 2209.07858 RLHF increasingly difficult red team as scale flat trend other models process reported by same teams; arXiv 2407.14937 threat model adopt adversarial mindset risks defined before testing consentive dissentive risk categories definitions not widely agreed taxonomy guided attacker shares frame terms; Nature 2025 adversarial collaboration IIT GNWT neither theory validated fully both partly wrong accepted mediator independent data collection; Edge Kahneman arbiter both trusted Barbara Mellers neutral laboratories collect data not adversaries path obvious everyone except theorist may be optimal both wrong 15 IQ point benefit good faith reneging; UPenn adversarial collaboration each check adversary hypotheses falsifiable tests fair ex ante potential change minds jointly publish regardless who wins loses draws; ECCC TR23-199 feasible anticheckers conditional provability positive answer implies new connections; CCC 2026 prover adversary Pudlak Buss game catching refutation in EF same system canonical pair A known exist unconditionally nonconstructive Condition 2 assumed)',
        'outside checker exposes direction only as residue or convention report never verdict must stand in second frame carry only what it did not author outside library closure test design evidence pool room selection can say this is not one question or terms unreachable cannot name missing primitive because that means holding it; reversers red team shares frame assumptions pre existing classifier taxonomy adversarial collaboration normalizes direction jointly publish regardless both wrong consensus ratifies the direction checker captured by question EF refutation grades from inside system',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; CCC condition 2 assumed TR23-199 conditional filters',
        'a red-team result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'barriers refute technique not truth; conditional A only under NC1/feasible anticheckers;'
new = 'barriers refute technique not truth; + framing/specification-gaming/research-programme/red-team: direction outside mechanism, binding provisional, outside checker reports residue not primitive; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 122: checking the direction of the question (WATSON derived) (2026-11-29)
Fig 5 :61-68 governs: the sought-for answer-shape is an unbound preference invisible to mechanism
checks, and direction must be checked separately. Four differing rooms all close negative.
 - Framing: preference shifts with question formulation before the mechanism runs; preregistration
   binds the test, not the question; the field can measure steering but not validate a framing.
 - Specification gaming: intent absent from the optimizer's ordering; writing it down gives a
   computable residual, but the check must survive the optimization pressure it checks.
 - Research programmes: hard core held by fiat, protective belt absorbs refutation, no neutral
   algorithm for theory choice; taste laundered into theorem-like properties.
 - Red-teaming: an outside checker reports a residue ("this is not one question") but cannot name
   the missing primitive; adversarial collaboration can ratify the direction it was built to expose.
Derived: direction cannot be certified from inside; binding it as a term is provisional and its own
standing can survive the outcome. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 122 CLOSED with four WATSON-derived direction-checking rooms (framing / specification gaming / research programmes / red-teaming):
  - FRAMING: Tversky-Kahneman predictable preference shifts under gain/loss wording — preference is a
    function of formulation, set before the choice mechanism runs. Schaeffer-Dykema: the field can
    predict a distributional shift but is too often unable to say which framing is more valid. COS
    preregistration binds the TEST direction, not the question wording; "necessary but not sufficient."
    Reversers HARKing, push polls, multiple legitimate framings with no unique target.
  - SPECIFICATION GAMING: hackability is Jtilde inversion against J, invisible from inside Jtilde;
    Skalse shows two reward functions are unhackable on the full policy set only if one is constant.
    Writing intent down gives a computable residual Jtilde-minus-J, but the check must survive the
    pressure it checks (Goodhart, Campbell, Gao proxy-up/gold-down, wireheading, goal misgeneralization).
  - RESEARCH PROGRAMMES: Lakatos hard core by methodological fiat with protective belt absorbing
    refutation; Kuhn paradigm revision not rationally compelled; incommensurability denies a neutral
    algorithm; Duhem-Quine leaves which term to refuse undetermined; Poincare axioms as conventions;
    taste laundered into truth/depth/fruitfulness; ATP premise selection fixed before proof.
  - RED-TEAMING: an outside checker can expose direction only as a residue/convention report, never a
    verdict; it must be outside the library, test design, evidence pool and room selection, and cannot
    name the missing primitive (that would mean already holding it). Reversers: a red team sharing the
    frame's classifier or taxonomy, and adversarial collaboration ratifying the direction through joint
    publication regardless of outcome and "both partly wrong" consensus; CCC's catching refutation is
    in EF, the system under examination.
Derived: the direction of the question cannot be certified from inside the mechanism; binding it as an
ordinary term is provisional, and its standing may survive the outcome that earned it. No source
constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap
unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle
unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
