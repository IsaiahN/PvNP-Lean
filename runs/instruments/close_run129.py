from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a relativization-union result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Systematic review and preregistered search originals (PRISMA 2020 bMJ 372 n71 protocol registration item moved other section amendments item 24a 24c full search strategies item 7 selection subset item 10a; Cochrane handbook chapter 1 post hoc decisions when impact known highly susceptible bias review question determines methods not vice versa MECIR C23 forbids outcomes from anticipated magnitude; chapter 3 PICO elements study design setting timeframe pre specified eligibility changes not based on findings C5 C7 C13; chapter 4 strategy biased towards known studies searches motivated directly eligibility C19 peer reviewed before run; PRISMA P 2015 items 7 PICO 8 eligibility 9 sources 10 repeatable draft search 13 outcomes rationale 16 meta biases 22 percent of 288 reviews discrepant outcomes upgraded more likely significant; PROSPERO 2013 registration before screening 37 rejected already completed 33 too far advanced; De Cassai 2026 114 reviews 100 percent protocol deviation only 18 percent justified PICOS 65 percent primary outcome 15 percent two declared search 28 percent GRADE 38 percent post search registrations excluded; publication bias meta epidemiological 17 percent assessed outcome reporting bias lack preregistered protocols impediment)',
        'described R is PICO plus eligibility predicates sources outcomes analysis fixed protocol before screening predicates name habitat admissible studies inclusion one pass match describe effect rather than cause outcome rationale not magnitude dated public description makes deviations visible; reversers post hoc inclusion criteria search tuned known studies outcome switching protocol amended after results',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; review gates filter admissibility not verdict',
        'a systematic-review result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Clinical differential diagnosis originals (Slaton separate observations from interpretation lightheaded after medication change versus medication induced hypotension short of breath versus new progressive exertional breathlessness two weeks previously active adult discordant finding what does leading diagnosis fail to explain; PMC3200103 availability heuristic judge probability by recall skewed recent memorable anchoring cling initial hypothesis as contradictory evidence accumulates confirmation bias seek support ignore contradict misinterpret corrective what else could this be diagnostic time out; PMC1122649 correct solution often not in initial hypothesis set restructuring needed psychological commitment blocks representativeness prototype without base rate; spectrum effect PMC4916916 sensitivity specificity likelihood ratios vary prevalence distribution LR population dependent; M&M curriculum PMC8551265 cognitive errors anchoring 12 cases omission 8 framing 7 3.7 per case; PMC3427763 clinicians underestimate examination impact especially negative findings order more tests when posterior above 85 percent experience does not correct; Nendaz premature closure when diagnosis made thinking stops availability viral meningitis anchoring spine pain ignored confirmation only lumbar puncture forcing questions does hypothesis explain all findings abstract representation acute monoarthritis large joint)',
        'first hypothesis installs predicates later read as findings workup launched from it only rediscovers it describe syndrome problem representation before naming disease name hypothesis about cause naming before describing reverses direction of fit split unresolved disagreement into effect habitat LR each finding unexplained; reversers availability anchoring representativeness confirmation premature closure spectrum bias workup only first hypothesis',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical analogies filters',
        'a differential-diagnosis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Information need formulation originals (vocabulary problem 1987 two people favored same term probability less than 0.20 many aliases one object one term different objects thesaurus equivalence masks effects; facet analysis ISKO 2013 facet group concepts considered equivalent by searcher homogeneous mutually exclusive ordering assumption; informationr 2013 facets ersatz resource tag narrowing filtering operations permute symmetric final subset order inconsequential arity symmetry scale frame invariant; RL query reformulation arXiv 1704.04572 candidate terms q0 union D0 returned relevant documents reward recall returned rows concise only after answer shaped; Naru deep unsupervised cardinality arXiv 1905.04278 no supervised signals query feedback selectivity underlying joint distribution not returned rows; query understanding LLM arXiv 2306.16004 explanation plausible persuasive not faithful if ranker different reasoning machine intent fully specified before retrieval; CardEst benchmark arXiv 2109.05877 estimate Card(T,Q) without executing Q self tuning histograms query feedback reverser Q error P error filters)',
        'describe effect frame invariant predicates arity symmetry scale before query selects habitat facets partition and narrowing permutes query precedes result set RL reformulation from returned rows and reward recall is reverser selectivity from rows habitat never independently named thesaurus equivalence masks effects; reversers answer tuned query result derived selectivity facet taxonomy encodes conclusion equivalence masking',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Lipton Young antichecker verification Sigma2P not NP filter',
        'an information-need result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Pattern matching versus search originals (Knuth Morris Pratt 1977 fast pattern matching O(m+n) no backing up naive try every position inefficient; Boyer Moore 1977 inspect each character once usually sublinear; Aho Corasick 1975 finite state machine all keywords simultaneously single pass cost independent number keywords; Rabin Karp 1987 randomized fingerprint family false match unlikely short fingerprints later verified bit by bit; Thompson NFA 1968 Cox 2007 track reachable states n not paths 2^n backtracking exponential Perl 60s or 10^15 years microseconds; Navarro pattern discovery search unknown patterns pattern matching one pass check known pattern; Gibney arXiv 2008.11786 formula SAT to pattern matching labeled graph |P| O(2^(n/2)s) |E| O(2^(n/2)s^2) P occurs iff g output 1 on a b honest reduction exponential in authored pattern; Pich Santhanam A^{f,s}_n anticheckers nonuniform Lipton Young MinMax feasible anticheckers open assumption conditional)',
        'one pass match fixes pattern before text arrives each symbol bounded work tracks reachable states not paths search ranges candidate patterns not fixed no one pass certificate of exhaustion; reverse authored pattern relocates search construction keywords satisfying assignments exponential sits authored pattern not scan Fig 9 :44 truth table finite but frame not sealed room Rabin Karp fingerprints filter not witness; reversers pattern derived wanted result match search conflation sealed frame fallacy',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Gibney reduction honest but no antichecker set',
        'a pattern-matching result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'union surplus only when residual described first and low-overlap frame found second, otherwise mute blend; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'union surplus only when residual described first and low-overlap frame found second, otherwise mute blend; + systematic-review/differential-diagnosis/information-need/pattern-matching: describe R in effect terms before lookup, matching is one-pass check not search; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 129: the lookup — describe R before going (WATSON derived) (2026-11-29)
Fig 9 (Leave/Arrive/Search) mined for the first time: describe the residual in effect terms before the
lookup, or any frame picked will seem to fit; matching is a one-pass check, not a search. Four differing
rooms all close negative.
 - Systematic review: PICO/eligibility predicates fixed in a dated protocol before screening; every
   reverser is a re-description of R after the lookup (post-hoc criteria, tuned search, outcome switching).
 - Differential diagnosis: describe the syndrome before naming the cause; the first hypothesis installs
   the predicates later read as findings; split the unresolved disagreement rather than search it.
 - Information need: effect description in arity/symmetry/scale before the query; answer-tuned queries
   and result-derived selectivity collapse the habitat into the answer.
 - Pattern matching: one-pass check fixes the pattern before the text; a reverse-authored pattern hides
   the search upstream; a truth table is a frame, not a sealed room.
Derived: the description precedes the lookup; the habitat is named by the effect, not the result.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 129 CLOSED with four WATSON-derived lookup rooms (systematic review / differential diagnosis / information need / pattern matching):
  - SYSTEMATIC REVIEW: PICO plus eligibility predicates, sources, outcomes and analysis fixed in a dated
    protocol/PROSPERO before screening — the predicates name the habitat and inclusion is a one-pass match.
    PRISMA 2020 item 24a-c requires amendment disclosure; Cochrane forbids post hoc decisions when impact is
    known and outcomes chosen by effect magnitude; a search biased toward known studies is named. De Cassai 2026:
    100% of 114 reviews had protocol deviations, only 16% justified. All reversers re-describe R after lookup.
  - DIFFERENTIAL DIAGNOSIS: the first hypothesis installs the predicates later read as findings, so a workup
    launched from it only rediscovers it; describe syndrome/problem representation before naming the disease
    (a hypothesis about cause). Clinicians underweight negative findings and order more tests above 85% posterior.
    Corrective: force the disconfirming finding and split the disagreement into effect, habitat, LRs, unexplained.
    Reversers availability, anchoring, representativeness, confirmation, premature closure, spectrum bias.
  - INFORMATION NEED: describe R with frame-invariant predicates (arity, symmetry, scale) before the query;
    facets partition the habitat and narrowing permutes. RL reformulation from returned rows rewarded by their
    recall is the reverser; selectivity from query feedback never names the habitat (Naru models the joint
    distribution first). Vocabulary problem <0.20 term agreement and thesaurus equivalence mask distinct effects.
  - PATTERN MATCHING: KMP/Boyer-Moore/Rabin-Karp/Aho-Corasick/Thompson NFA fix the pattern before the text —
    one-pass check, tracks n states not 2^n paths. A reverse-authored pattern relocates the search upstream
    (Gibney reduction places the exponential in |P|, not the scan). Fig 9 :44: 2^n assignments are finite, but
    a truth table is a frame, not a sealed room. Fingerprints are filters, not witnesses.
Derived: the description precedes the lookup and the habitat is named by the effect, not the result. No source
constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses
to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
