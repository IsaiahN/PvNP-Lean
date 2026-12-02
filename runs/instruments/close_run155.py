from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a syntax-dependency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Logical depth originals (Bennett depth c x min time p subject to program length at most K x plus c significance knob not exchange rate; sophistication measures program lengths depth running times comparable only after Busy Beaver rescaling O log x close never O 1; zenil 1301.4451 difference depths significance levels differing one rises faster any computable incomputably fast not more Busy Beaver depth 0 incomputable high significance O n log n; image physical complexity 1006.0051 no significant correlation Kc Dc two different measures random images highest compressed length lowest decompression time few extra bits shorter decompression; universal search Kt min l p plus log time p canonical sum computable intractable exchange rate convention; depth randomness deficiency TCS 45 tradeoff not sum chain rule time profiles fails description profiles antistochastic; relativity depth sophistication 2002.06709 equivalent after Busy Beaver renormalization two axes N squared never collapse; computational depth TCS 354 difference two Kolmogorov measures shallow sets NP reducible yields polynomial size circuits conditional; Fortnow blog depth difference measures SAT witness research program not receipt)',
        'bits price description actions price settling Bennett lexical fix budget then minimize time reading held apart random large shallow one extra significance bit flips incomputable to computable no significant empirical correlation two axes N squared reversers Kt and basic depth add bits log time one score depth from K x alone omits budget significance fitted after seeing string post hoc statistic',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; shallow set and SAT witness results conditional filters',
        'a logical-depth result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Generation recognition originals (Cook 1971 Levin 1973 SAT witness assignment verified polynomial Levin search problems finding not determining existence transformation not constructive unless upper bound p n known; Clay NP iff relation R decidable polynomial and p x y with y length at most p x P versus NP closed under polynomially bounded existential quantification Aaronson creative leaps analogy; Merkle 1978 puzzles Alice brute forces one Eve solve all quadratic if m about n; Barak Mahmoody 0801.3669 every key agreement random oracle n honest queries broken O n squared adversary queries optimal; one way function easy compute hard invert inversion easy check existence implies FP not FNP implies P not NP but P not NP does not imply OWF; Liu Pass 2009.11514 OWF equivalent t time bounded Kolmogorov K t mildly hard on average bits reading time bound relative; PRG seed stretch distinguisher class existence implies P not NP natural proofs barrier; graph isomorphism Babai quasipolynomial exp log n O 1 Blum Kannan checker blackbox checker not tuned witness)',
        'witness y length prices description not existential search budget short arrangement costly operand cheap state whole budget settle gap Merkle O m plus n versus O m n Barak n versus theta n squared Babai quasipolynomial Liu Pass K t time relative reversers witness length reductionism verifier tuned witnesses finding is checking collapse unproved P equals NP direction conditional filter',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; relativized oracle and conditional implications filters',
        'a generation-recognition result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Learning sample cost originals (Goldman Kearns 1992 teaching dimension lemma td C equals C minus 1 vcd C equals 1 theorem 4 deleting one concept drops td to k or 1 teaching dimension fundamentally different VC; teaching dimension bounds membership query cost CT OT RT PBT NCT models query protocol dependent; ADL 2209.12882 approximate description length equivalent classical covering VC in real range breaks high dimensional range log N O 1 but ADL omega d log d; NeurIPS 2021 equivalence queries best case counterexample significant query reduction not bits of class; MDL legitimate two part sum model bits plus data bits both bits legal; description length deep models 1802.07044 codelength versus sample complexity related distinct many parameters compress well; Occam bound L D h at most L S h plus sqrt L h ln2 ln 1 delta over 2m L h and m separate axes MDL rule ERM different; 2307.04093 NP hard properly learn decision trees queries hardness distillation small input set not antichecker; query learning tutorial information queries and computation singletons need 2 n minus 1 membership queries trivially describable bottleneck information theoretic)',
        'concise class many labeled queries singletons O 1 name 2 n minus 1 queries td C C minus 1 vcd 1 one counterexample settles class Occam L h and m separate axes MDL sum legal only both bits illicit total cost adds bits to examples reversers total cost sum budget authored hypotheses low dimensional implies easily learnable',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP hard query learning and hardness distillation filters',
        'a learning-sample-cost result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Formal verification cost originals (model checking state explosion combinatorial blow up unroll fixed k check violation k steps repeat larger k until all violations ruled out; SAT solvers timeouts different solvers easy hard excel UNSAT versus finding models CNF exponential Tseytin equisatisfiable linear; BMC feature omission 1610.08020 adding constraints reduces verification problem decreases time find counterexample partial no counterexample useful not property; loop acceleration 2401.09973 deep counterexamples large bound challenging acceleration compress steps; compact symbolic execution 1201.4715 compact tree same information substantially smaller finite while classic infinite; code coverage full path 2 n paths loops infinite infeasible path detection impossible 100 percent suspicious tests written make numbers happy; formal verification sound only covered entire space unsound subset good enough symbolic models few hundred bits; Cook Levin satisfiability polynomial iff P equals NP oracle A relativized P A not NP A filter not antichecker)',
        'short property few LTL symbols cheap author checking state space explodes 2 n paths timeouts budget decides how much reached soundness needs entire space budget stopped run settles reached subset unsatisfiable unsound partial ell gap state explosion timeouts deep bounds no theorem antichecker reversers coverage as proof verifier tuned properties spec length as verification cost oracle relativized',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; relativized oracle filter not unrelativized crossing',
        'a formal-verification-cost result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'the typed bond is information the operands do not carry, the arrangement is the substance, bond is priced log in the bond vocabulary; conditional A only under NC1/feasible anticheckers'
new = 'the typed bond is information the operands do not carry, the arrangement is the substance, bond is priced log in the bond vocabulary; + logical-depth/generation-recognition/learning-sample-cost/formal-verification-cost: two currencies do not add, bits price description and actions price settling, neither predicts the other, summing is the named error; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 155: two currencies that do not add (30 Nov 2026)
Fig 12 :125-130 mined: bits price the description, actions price finding out whether it holds, neither
predicts the other, and summing them into one figure is the named error. Four differing rooms all close negative.
 - Logical depth: Bennett's depth is lexical (fix the description budget, then minimize derivation time);
   one significance bit can flip depth from incomputable to computable; Kt is the canonical sum reverser.
 - Generation/recognition: witness length prices only the description, not the existential search budget;
   Merkle O(m+n) vs O(mn), Barak-Mahmoody n vs Theta(n^2), Babai quasipolynomial GI.
 - Learning: teaching dimension |C|-1 with VC dimension 1 — a constant-size description, maximal query price;
   one counterexample settles a class; the illicit total cost adds bits to example counts.
 - Verification: a short property is cheap to write but state space explodes; soundness needs the whole space,
   so a budget-stopped run settles only the reached subset; coverage-as-proof is a reverser.
Derived: keep the two readings apart; small in one axis does not certify small in the other. Reversers named;
none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 155 CLOSED with four WATSON-derived two-currency rooms (logical depth / generation-recognition / learning sample cost / formal verification cost):
  - LOGICAL DEPTH: Bennett's depth_c(x) = min time(p) subject to |p| <= K(x)+c is lexical, not additive — first
    fix a description-budget, then minimize derivation time. Sophistication (bits) and depth (time) are comparable
    only after Busy Beaver rescaling and then only O(log|x|)-close; no significant empirical K-D correlation.
    One extra significance bit can flip depth_0 from incomputable to O(n log n). Reversers Levin Kt (bits + log time
    as one score), depth claimed from K(x) alone (omits the derivation budget), significance fitted after seeing x.
  - GENERATION/RECOGNITION: in x in L iff exists y (|y| <= p(|x|) and R(x,y)) the witness length prices only the
    description, not the existential search budget. The gap appears as Merkle's O(m+n) vs O(mn), Barak-Mahmoody's
    tight n vs Theta(n^2) oracle queries, Babai's exp((log n)^O(1)) for GI, and Liu-Pass (K^t time-bound-relative).
    Reversers witness-length reductionism, a verifier tuned to its witnesses, and the "finding is checking" collapse
    — the unproved P=NP direction, admissible only as a conditional filter, never a receipt.
  - LEARNING SAMPLE COST: Goldman-Kearns td(C)=|C|-1 with vcd(C)=1 (constant-size description, maximal query price),
    and deleting one concept drops td to 1 — one counterexample settles a class. Occam bounds carry L(h) and m as
    separate axes; the MDL sum is legal only because both terms are bits. Reversers the illicit "total cost" adding
    bits to example counts, a budget authored from the hypotheses it tests, and low dimension implying easy learning.
  - FORMAL VERIFICATION: a few LTL symbols are cheap to author but state space explodes (2^n paths, unbounded loops);
    soundness requires exhausting the space, so a budget-stopped run settles only the reached subset (unsound partial).
    SAT solvers meter by timeouts not formula bits. Reversers coverage-as-proof, a verifier tuned to the properties it
    checks, and spec length quoted as verification cost. Baker-Gill-Solovay's oracle A is relativized, not an antichecker.
Derived: keep the two readings apart; small in one axis does not certify small in the other, and summing them is the
named error. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
