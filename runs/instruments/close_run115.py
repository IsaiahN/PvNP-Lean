from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a precommitted-prediction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Eligibility and inclusion criteria originals (EHR cohort construction prospective eligibility prospectively applied versus retrospective criteria post hoc information completeness threshold difficult define objective largely untestable; BMJ 2010 subgroup credibility subgroups defined post randomisation compromised hypothesis and direction specified a priori; protocol amendment entry criteria changed FEV1 1.5-2.0 to 2.5 to 3.0 amendment must independent of p values unblinded data; subgroup simulation conditioning on participation collider manufactures effect even prespecified; Danish register risk set sampling at risk on index date exclusion before sampling both groups do not exclude everyone ever exposed conditions on future; registry few inclusion exclusion criteria enhances applicability restriction reduces generalizability; target accessible actual population criteria authorship boundary; EMA registry based studies enrolment of all eligible patients population definition before question)',
        'boundary legitimately authored only when criteria fixed before outcome inspection otherwise room imports answer; reversers criteria chosen after outcome post randomisation subgroup survivor restriction amendments driven by unblinded data information threshold tuned untestable collider conditioning on participation; defense is temporal fixed before outcome pool enumerated before examination',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no complexity receipt',
        'an eligibility result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Sampling frames and coverage originals (sampling frame source material list of all within population who can be sampled Jessen frame matter of choice critical Kish four faults missing foreign duplicate cluster entries; coverage error no one to one correspondence target population and frame undercoverage overcoverage ineligible units mark recapture Lincoln Petersen N hat equals nK/k equal capture premise pinned differential undercounts stakeholder shaped boundary longitudinal drift; probability sample every unit nonzero known inclusion probability Horvitz Thompson Y hat sum Yi/pi unbiased on frame; nonresponse may turn probability design into nonprobability effectively modifying inclusion probability; self selection participant control over participation authors pool entire segments excluded pi zero unrecoverable by weighting; total survey error frame construction upstream of draw unknown count omissions; response rate weak proxy for nonresponse bias Groves R squared 0.11)',
        'frame authored by planner before draw draw from fixed frame is unauthored move known nonzero pi buys design unbiased totals on frame but nothing about omitted units pi zero pinned unrepairable; reversers undercoverage duplicates nonresponse self selection stakeholder frame drift Horvitz Thompson receipt applies to authored frame never target population',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; sampling sources only',
        'a sampling-frame result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Causal diagrams and backdoor adjustment originals (Pearl 1995 causal diagrams empirical research graphical models integrate statistical and subject matter information query diagram to determine if assumptions suffice identify effects; Greenland Pearl Robins 1999 diagrams starting point identifying variables must measure and control; Westreich Greenland 2013 table 2 fallacy diagrams encode analysts best understanding of literature one adjustment set cannot serve every exposure outcome pair Figure 2 smoking adjustment biases age direct effect unmeasured confounding and collider; SEP causal models data identify only Markov equivalence class absence of double headed arrow asserts no latent common causes; Wikipedia correct confounder list cannot determined a priori data cannot show which of two models correct same independence conditions; counterfactual framework dominant; do calculus frontdoor collider bias',
        'DAG is explicit boundary of admissible conditioning but subject matter authored so backdoor certificate self issued reversers unmeasured confounding omitted U lets backdoor pass falsely collider conditioning authored arrowhead turns blocking into opening graph misspecification absence asserts no latent cause Markov equivalence ambiguity data cannot select graph all four invisible in observed distribution',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; data cannot certify the boundary that certifies the claim',
        'a causal-diagram result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Target trial emulation and transportability originals (Hernan Robins 2016 seven protocol components eligibility strategies assignment follow up outcome causal contrasts analysis plan written before analysis post baseline eligibility forbidden cloning censoring grace periods; target trial framework 2025 six components articulate unambiguous causal estimand prevents design bias not data limitation not automatically transportable; TARGET statement BMJ 2025 specification items 6a h mapping 7a h not a risk of bias tool; immortal time bias time zero eligibility assignment misaligned cloning censoring IP weighting nested trials; hormone therapy 2008 sequence of trials Table 6 shifting time zero exposed group covariates eligibility moves HR 1.42 to 0.67; data fusion selection diagrams S nodes S admissibility do calculus transport formula source target mechanism differences block transport regardless sample size; generalizability review different target populations alternative PATEs selection exchangeability all effect modifiers measured positivity; 2022 assignment effect not identifiable under engagement unmeasured participation adherence causes)',
        'protocol written before outcome inspection pins boundary target population and estimand authored choices not data given reversers estimand drift Table 6 1.42 to 0.67 target authored after results unmeasured effect modifiers structural non transportability regardless n trial engagement; transportability buys identification structurally not by sample size complete means graphical do calculus completeness not NP completeness',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no complexity receipt',
        'a target-trial result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'preference bound as term then migrates to set boundary; conditional A only under NC1/feasible anticheckers;'
new = 'preference bound as term then migrates to set boundary; + eligibility/sampling-frame/causal-diagram/target-trial; unauthored pool bounded by authored frame, certificate self-issued; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 115: four unauthored-pool rooms (WATSON derived) (2026-11-29)

Governing lines Fig 10 :73-79 re-opened: a candidate set chosen by a participant is an authored
room; the pool must be unauthored first and examined second. Four differing rooms instantiate the
boundary choice; all close negative, and all show the certificate issued from inside the authored
boundary.
 - Eligibility: criteria fixed before outcome is the pin; post-hoc criteria, amendments on unblinded
   data and collider conditioning on participation re-author the room.
 - Sampling frames: planner authors frame before draw; Horvitz-Thompson unbiased on frame only;
   pi=0 off-frame unrepairable; nonresponse and self-selection re-author pi.
 - Causal diagrams: DAG is the boundary of admissible conditioning but subject-matter authored, so
   backdoor certificate is self-issued; unmeasured confounding, collider, misspecification,
   Markov-equivalence ambiguity all invisible in the data.
 - Target trial: protocol pins target and estimand before outcome; estimand drift moves HR 1.42 to
   0.67; transportability structural not sample-size; non-transportability regardless of n.
Derived: unauthored pool is always bounded by an authored frame, and the certificate from inside
that frame is self-issued. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 115 CLOSED with four WATSON-derived unauthored-pool rooms (eligibility / sampling frame / causal diagram / target trial):
  - ELIGIBILITY: criteria fixed before outcome is the unauthored pool; post hoc, post randomisation
    subgroups, protocol amendments on unblinded data, untunable information thresholds and collider
    conditioning on participation re-author the room. Defense temporal: fixed before outcome, pool
    enumerated before examination.
  - SAMPLING FRAMES: frame authored by planner before draw; draw from fixed frame is unauthored.
    Horvitz-Thompson known nonzero pi buys unbiased totals ON THE FRAME only; pi=0 off-frame is
    pinned and unrepairable by weighting; nonresponse and self-selection effectively re-author pi;
    stakeholder frames and longitudinal drift bake interest into the boundary.
  - CAUSAL DIAGRAMS: DAG is the explicit boundary of admissible conditioning, but subject-matter
    authored, so the backdoor certificate is self-issued. Reversers unmeasured confounding (omitted
    U lets backdoor pass), collider conditioning (authored arrowhead turns blocking into opening),
    graph misspecification (absence asserts no latent cause), Markov equivalence (data cannot select
    the graph). All invisible in the observed distribution.
  - TARGET TRIAL: seven protocol components pinned before analysis, post-baseline eligibility
    forbidden; target population and estimand are authored choices, not data-given. Hormone therapy
    HR 1.42 to 0.67 as time zero, exposed group, covariates and eligibility shift; transport formula
    is structural, non-transportability holds regardless of n; complete means do-calculus completeness.
Derived: an unauthored pool is always bounded by an authored frame, and a certificate issued from
inside that frame is self-issued — the boundary that certifies the claim cannot be certified by the
data it certifies. No source constructs an explicit NP-verifiable antichecker set A over SAT truth
tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
