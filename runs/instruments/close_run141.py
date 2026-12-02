from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a sensor-placement result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Patient reported outcomes originals (FDA 2009 PRO guidance measurement directly patient without interpretation health professional; patient interviews focus groups ensure comprehension completeness final instrument development history complete item list reasons deleting modifying; FDA PFDD 2025 four guidance documents patient experience data priming inadvertently patients poorly represent important; SPIRIT PRO 2021 outcome versus endpoint same source data names contact competing interests ghost authorship; surrogate framework 2023 obesity target outcome valid PRO instrument obesity QOL versus surrogate BMI unvalidated PRO surrogate; BMJ 2013 surrogate treatment effects 47 percent higher positive 52 of 84 62 percent versus 37 of 101 37 percent; Basch 2017 symptoms undetected clinicians half time PRO group median survival 31.2 versus 26.0 hazard 0.83; lung cancer discordance patient clinician four six symptoms significant differences agreement 10 percent or less different goals no consensus compare; biomarkers PMC3340583 symptoms QOL subjective valid instruments biomarkers correlates identify risk not replacements)',
        'patient report constitutive anchor for own experience without interpretation same state target outcome valid PRO surrogate BMI validation not technology decides; reversers validated PRO physiological discordance clinician grading 10 percent biomarker promoted experience 47 percent inflation sponsor authored PRO concept elicitation development history audit',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical analogies filters',
        'a patient-reported-outcome result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Human evaluation versus automated metrics originals (Callison Burch 2006 improved BLEU neither necessary sufficient quality two counterexamples R squared 0.14 to 0.87 removing cross strategy outlier incremental same strategy comparison; Reiter 2018 structured review BLEU diagnostic MT original purpose not outside MT individual texts hypothesis testing; BERTScore 2019 correlation human judgments validity gate trained human supervision adversarial paraphrases failure axes not covered; video captioning 2017 METEOR minus 0.602 BLEU 0.800 validated metric inverts new task; agreement overrated 2019 IAA only criterion limits correlation coefficients together; best practices W19 8643 expert readers inject opinions biases expert WEIRD samples guidelines paradigm variance metrics sometimes more reliable; NLE survey 25 years difference opinion versus error computer differs judge computer error Godfrey Gap metric rise utility not; AMTA 2022 metric validity correlation human standards movable exposure MT output calibration anchor pushed frame)',
        'question good for person constitutively about people human judgment ground metric instrument ranged against it metric good axes not measured high system correlation high IAA million tied scores validity collapse outlier inversion adversarial; reversers validation then replacement annotators shared system assumptions agreement score as correctness human standards pushed output',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Godfrey gap filter',
        'a human-evaluation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Reasonable person originals (SEP feminist philosophy law 2025 reasonable person still reflects male norms relabel cosmetic; Wikipedia 2026 legal fiction susceptible ad hoc manipulation misconceived seek evidence actual people Hand rule nonbinding does not encompass all criteria Vaughan Menlove ordinary prudence; Wex 2025 blind person objective reasonable standard blind not sighted legitimate enumeration; Moran 2010 most enduring fiction vehicle judicial discretion equality paradox import public law criticized private criminal no latitude mental disability focus injured plaintiff; Cahn 1992 little but male language changed not defined explicitly merely used without elaboration meaning contrast after fact; Ashraf 1992 person independent real plaintiff gender race ethnicity slide subjective unworkable; Mangini 2019 merely descriptive reasonableness Nazi apartheid slavery goes astray reasonable woman subjectivization concrete circumstances; Alicke Weigel 2021 self values predilections dominate RPP negligence self defense provocation empirical)',
        'legitimate anchor only question constitutively human reasonableness content fixed before case checkable outside frame both frames range separately reversers court own standards self dominance standard excludes parties reasonable man woman no mental disability content set after outcome defined use',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; legal analogies filters',
        'a reasonable-person result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Subjective wellbeing originals (Stiglitz Sen Fitoussi 2009 subjective wellbeing key information quality life incorporate life evaluations hedonic experiences priorities GDP not wrong wrongly used; Krueger Schkade 2008 life satisfaction reliability 0.59 income 0.96 transient mood weather nonsystematic review income correlation weaker experienced than evaluative; Harrison 2025 scale expansion happiness underreported up to 50 percent stress happiness; Kimball Nunn Silverman 2015 adaptation mean reversion after events; Alexandrova 2005 Kahneman objective happiness precludes retrospective information momentary and evaluative distinct instruments; SEP wellbeing 2026 objective list elitist goods even if person not enjoy want resonance constraint; ECCC TR23-199 anticheckers conditional; OWID Easterlin happiness not increasing rising income some countries scale dispute)',
        'anchor function question experience question person own report two distinct readings experience and evaluation GDP income objective list anchors other questions only valence correlation efficient convention disqualifying verdict shared evidence pool GDP moves frames ground becomes frame reversers scale authored measurer adaptation drift objective list imposed',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; TR23-199 conditional filter',
        'a wellbeing-measure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'a generator must not be in the closure of the others, minimality relative to theory, logic, model and metric; conditional A only under NC1/feasible anticheckers'
new = 'a generator must not be in the closure of the others, minimality relative to theory, logic, model and metric; + PRO/human-evaluation/reasonable-person/wellbeing: the anchor is legitimate only when the question is constitutively about it, otherwise an instrument wrong on axes it does not measure; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 141: when the anchor is constitutive (WATSON derived) (2026-11-29)
Fig 2 :36-47 mined: an anchor is legitimate only when the question is constitutively about it; otherwise
an instrument wrong on axes it does not measure. Four differing rooms all close negative.
 - Patient-reported outcomes: the report is ground for the patient's own experience, a surrogate for a
   biomarker question, and an instrument for survival; sponsor authorship requires re-certification.
 - Human evaluation: human judgment is ground for quality-for-people; validation-then-replacement turns a
   metric into the anchor, and annotators share the system's assumptions.
 - Reasonable person: legitimate only with content fixed before the case and checkable outside the frame;
   court's own standards, exclusion of the parties and after-the-fact content are reversers.
 - Well-being: GDP is "not wrong as such, but wrongly used" for a question about lived experience; a scale
   authored by the measurer, adaptation and objective lists move the human anchor.
Derived: the anchor is a function of the question, not the instrument. Reversers named; none fired as receipts.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 141 CLOSED with four WATSON-derived constitutive-anchor rooms (PRO / human evaluation / reasonable person / wellbeing):
  - PATIENT-REPORTED OUTCOMES: the report is ground only for the patient's own experience, "without interpretation
    by a clinician or anyone else." The same state is a target outcome under a valid PRO and a surrogate under
    BMI — validation, not technology, decides the question. Biomarker substitution inflated effects 47% and positive
    results 62% vs 37%; PRO vs clinician grading agreed on observed symptoms 10% or less; Basch's PRO monitoring
    changed survival (31.2 vs 26.0 months) while not being the anchor of the survival question. FDA requires concept
    elicitation and the full item-deletion history to re-certify a sponsor-authored instrument.
  - HUMAN EVALUATION: "is this a good answer for a person?" is about people, so human judgment is ground and a metric
    is an instrument ranged against it. BLEU improvement is neither necessary nor sufficient (R2 0.14 to 0.87 after
    removing an outlier); METEOR inverts on video captioning (-0.602 vs 0.800). Validation-then-replacement is the
    cardinal reverser; IAA is reliability not truth; annotators' standards move under exposure to system output.
  - REASONABLE PERSON: legitimate only when the question is constitutively about human reasonableness, its content is
    fixed before the case, and it can be checked against what it did not author (blind person standard read off the
    world). Reversers court's own standards (empirical self-dominance), a standard excluding the parties (reasonable
    man/woman, no latitude for mental disability), and content defined by use after the outcome.
  - WELL-BEING: GDP is "not wrong as such, but wrongly used" when it answers a question about lived experience.
    Life evaluation and hedonic experience are distinct readings, neither replaced by a third-party counter. Agreement
    between GDP and a report is efficient for a convention but disqualifying for a verdict (shared evidence pool).
    Reversers scale authored by the measurer (up to 50% underreporting), adaptation drift, and imposed objective lists.
Derived: the anchor is a function of the question, not the instrument. No source constructs an explicit NP-verifiable
antichecker set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none
fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
