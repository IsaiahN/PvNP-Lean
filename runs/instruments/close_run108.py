from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a certificate-transparency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Held-out test sets and benchmark contamination originals (train test splits held-out evaluation cross-validation leakage data leakage benchmark contamination test-set reuse ImageNetV2 rebuilt fresh test sets accuracy drops 3-15 percent CIFAR-10 and 11-14 percent ImageNet rank order preserved slope greater than 1 adaptivity gap distribution gap generalization gap; Kaggle 120 competitions public holdout reused private test once typically less than 1 percent adaptive overfitting; black-box contamination via canonical versus shuffled likelihood asymmetry 1.4B parameters 1000 examples exchangeability required; benchmark watermarking radioactivity p-value 1e-3; MATH single replica beats uncontaminated irreducible error verbatim memorization collapses under rephrase; soft contamination semantic duplicates 76 percent CodeForces 100 percent MBPP Olmo 3 up to 22pp held-out gains no transfer; visual datasets 20 splits 7 datasets all leakage ImageNet 1.54 percent hard 1.95 percent soft zero-shot gain 5.97 and 13.47pp; ConTAM 13 benchmarks 7 models false negatives at large n)',
        'maker must not know criterion extensionally over equivalence classes not just literal strings; reverser is acquisition of criterion exact near-duplicate semantic duplicate test replicas memorized ordering leaderboard adaptation; check collapses into memorization test gains vanish under rephrase stay within one benchmark or concentrate on leaked items with labels; check can fail silently when detection metrics give false negatives; natural reuse often does not break it under 1 percent public-private gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; empirical and statistical not complexity-theoretic',
        'a held-out-testing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Blinding and outcome-assessor masking originals (allocation concealment blinded assessment of outcomes possible in most trials regardless of clinician or patient awareness outcome not influenced by beliefs; single double triple blinding defined by who is ignorant triple adds adjudication and safety committees; outcome assessor ignorance operative even in open trials; diagnostic test and exposure assessment require reader ignorant of true class; IMS III assessors guessed allocation 267/459 58.2 percent one-sided p 0.0003 correct guesses associated better intervention mRS cOR 2.28 and worse control cOR 0.47 p interaction less than 0.001; Cochrane RoB 2 signalling question assessor awareness and likely influence; activated expectancy bias 78 percent false positives cut to about 3 percent by Correct Guess Rate Curve resampling to 0.5; five-category blinding schema participants providers collectors assessors analysts only 2 percent of 1599 trials tested; maintenance procedures in 61 percent of blinded assessor trials role separation masked re-rating replacement of unblinded assessors)',
        'ignorance of assignment is load-bearing outcome read as intervention effect only while assessor function of A severed; reverser unblinding side effects conspicuous efficacy disclosure shared records emergency code break re-attaches outcome to assignment so check manufactures expected contrast rather than detecting it; repairs restore ignorance but are not equivalent and guess tests cannot separate true unblinding from hunches or reversed causality',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; only A is a Stata matrix of blinding guess counts',
        'a blinding result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Result-blind review and editorial masking originals (Registered Reports peer review prior to observing outcomes in-principle acceptance not revoked based on results; Japanese Journal of Political Science editors do not send complete manuscript reviewers limited to result-blind paper editors hold Stage 2 authors may collect and analyze data but may not refer to results; Nature survey results are the controlled variable; Journal of Development Economics Stage 1 result blind Stage 2 shown results for data quality fidelity interpretation; journal policies 8 percent registered reports 6 percent results-free review 91 percent editors identify situation to alter report 39 percent edit without permission when reviewer self-identifies; ten rules design summary table maps each hypothesis to results confirming or disconfirming prediction with power priors pilot outcome-neutral checks decision results-agnostic pre-study; meta-analysis 45 studies inter-reviewer correlation 0.34 double blind hard to achieve)',
        'reviewer as outside frame denied results by transmission rule not information-theoretic barrier authors may already know; primary reverser method-to-result inference Stage 1 design summary plus power priors pilot and outcome-neutral checks let reviewer simulate anticipated outcome acquiring method content collapses outside frame into frame it checks; secondary unmasking self-citation editorial editing decision letter leakage Stage 2 re-exposure',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; masking yields no reproducible review guarantee correlation 0.34',
        'a result-blind-review result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Dead code feature flags and unread telemetry originals (SRE monitoring chapter signals collected but not exposed in dashboard nor used by any alert candidates for removal email alerts rarely read every page actionable; feature toggles release toggles ship incomplete untested codepaths as latent code may never be turned on unretired flags as debt; dark data acquired but not used for insights or decisions organization may not know data collected 90 percent sensor data never used; SRE alerting on SLOs 100 percent error spikes 5 minutes every 10 minutes never triggers alert despite 35 percent error budget 144 alerts per day not acted upon still meets SLO synthetic traffic hides real signal; synthetic monitoring reports myriad metrics decision delegated to operator; observability Kalman property of what observer can decide from outputs not what system emits unobservable subspace detectability only requires unobservable states stable; dead code executed but result never used test scaffolding makes it appear live; alarm fatigue 8000 track-circuit alarms per week desensitized Prop 65 no penalty unnecessary warning)',
        'what is pinned is production and record what is unpinned is a reader consuming record; every instrument points inward unless built to point out synthetic monitoring points outward in generation but not verification; dead channel is record-to-verdict read edge silence because evidence exists and nothing missing reader aborts ignores suppresses desensitizes; reverser guaranteed-number test on zeros inject decisive constant record require downstream sink consume and decide verify the read not the write',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Kalman observability not complexity theory',
        'an unread-instrumentation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'un-authored seat is institutional and breakable; conditional A only under NC1/feasible anticheckers;'
new = 'un-authored seat is institutional and breakable; + held-out/blinding/result-blind/unread-instrumentation; ignorance load-bearing, read-edge silent; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 108: four enforced-ignorance rooms (seat-map derived) (2026-11-29)

WATSON Addendum 7 recorded the seat map as corroboration; figures remain primary. Derived next
shape: the load-bearing property is NOT-KNOWING and the failure is knowledge acquisition, not a
computational shortfall. Four differing rooms instantiate it; all close negative.
 - Held-out testing: maker must not know criterion extensionally over equivalence classes;
   semantic-duplicate soft contamination up to 22pp; single replica breaches irreducible error;
   detection false negatives mean the breach can fail silently.
 - Blinding: assessor ignorance load-bearing; unblinding measured at 58.2 percent correct guesses
   and cOR 2.28/0.47; activated expectancy bias 78 percent false positives; repairs partial.
 - Result-blind review: mask is a transmission rule, not an information barrier; method-to-result
   inference collapses the outside frame into the frame it checks; editorial editing and Stage 2
   re-exposure are secondary reversers; inter-reviewer correlation 0.34.
 - Unread instrumentation: production pinned, read-edge unpinned; dark data 90 percent unused;
   100 percent spikes never alert; reverse by guaranteed-number test on zeros.
All constructs_set_A false, crosses_to_P_vs_NP false. Reversers named; none fired as receipts.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 108 CLOSED with four WATSON-derived enforced-ignorance rooms (held-out / blinding / result-blind / unread instrumentation):
  - HELD-OUT: criterion must be withheld extensionally over equivalence classes, not literal strings.
    Reverser is leakage: semantic duplicates (76% CodeForces, 100% MBPP, up to 22pp), single MATH
    replica breaching uncontaminated irreducible error, canonical-order memorization, leaderboard
    adaptation. Detection false negatives let the breach fail silently; counterweight 120 Kaggle
    competitions under 1% public/private gap. Empirical, not complexity-theoretic.
  - BLINDING: enforced assessor ignorance is load-bearing; outcome a function of assignment only
    while assessor function of A severed. Reverser unblinding: 58.2% correct guesses (p=0.0003),
    cOR 2.28 intervention / 0.47 control, activated expectancy bias 78% false positives cut to 3%
    by CGR resampling. Repairs restore ignorance but are not equivalent; guess tests confounded.
  - RESULT-BLIND REVIEW: transmission rule not information barrier; authors may know but may not
    speak. Primary reverser method-to-result inference (design summary maps hypotheses to confirming
    results, plus power/priors/pilot/outcome-neutral checks) collapses the outside frame into the
    frame it checks under WATSON. Secondary self-citation, editorial editing (91%), Stage 2 exposure.
    Inter-reviewer correlation 0.34; masking no reproducibility guarantee.
  - UNREAD INSTRUMENTATION: production pinned, read-edge unpinned; dark data ~90% unused; 100%
    spikes 5 min/10 min never alert despite 35% error budget; observability is what an observer can
    decide from outputs, not what system emits; dead code kept live-looking by test scaffolding.
    Reverser guaranteed-number test on zeros: verify the read not the write.
Derived: ignorance is load-bearing and extensional; a check fails on knowledge acquisition or a
dead read edge, neither of which looks like a missing computation. No source constructs an explicit
NP-verifiable A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP.
Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open
premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
