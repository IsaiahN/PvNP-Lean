from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an independent-regulator result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Abstract interpretation and Galois connections originals (Cousot and Cousot 1977 1979 abstraction alpha concretisation gamma soundness inequality (f compose gamma)(a prime) less than (gamma compose f prime)(a prime) best abstract transformer alpha compose f compose gamma Galois connection F(a) less than b iff a less than G(b) closure operator GF extensive monotone idempotent kernel operator FG Galois insertion kernel identity no loss; composition loses precision z=x-y with x y in 0,1 gives -1,1 not 0 because equality dropped; widening nabla overapproximates least fixpoint upper bound to infinity narrowing recovers precision; reduced products; formal concept analysis double derivation closure exponential concepts; precision versus decidability tractability via Rice halting',
        'membrane is adjoint pair round trip gamma compose alpha is closure operator extensive monotone idempotent residue cl(X) minus X stable and measurable what coarser stratum cannot hold false alarms not error to delete; reversers domain refinement restoring forgotten relations best transformer reduced products narrowing; widening deliberately enlarges gap to force convergence unsound abstraction trades false alarms for false negatives; tradeoff precision versus decidability not P vs NP',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; round trip gap measurable not a complexity separation',
        'an abstract-interpretation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Padding arguments and adjacent stratum transfer originals (Aaronson proposition 17 P=NP implies EXP=NEXP and P=PSPACE implies EXP=EXPSPACE pad x to x0^(2^p(|x|)) upward translation Aspnes cannot unpad long input to short so P not equal NP compatible EXP=NEXP; general schema CLASS1(g(n)) subset CLASS2(h(n)) implies CLASS1(g(f(n))) subset CLASS2(h(f(n))) round trip must pay generating padding time T(n) or space S(2^n) pointer counter trick; ECCC TR24-145 circuit size hierarchy nonconstructive provability in T1_2 implies P^NP requires n^(1+eps) circuits conditional; downward translation equality hard won bounded query PH arXiv cs/9910008; sparsity survives padding Magnification TR19-118; anti checker circuit prints S_f for MCSP truth tables conditional NP subset Circuit poly ECCC TR18-158)',
        'padding is the method that crosses up an instance does not only membership answer and equality survive certificate structure completeness constructivity reverse convertibility and ell gap scale are lost; level remakes method polynomial padding keeps P/NP exponential padding moves NP to NEXP and P to EXP; separations descend collapses ascend neither is a Boolean receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; antichecker circuit over MCSP truth tables conditional',
        'a padding-transfer result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Strict link hierarchy chain originals (P not equal EXP time hierarchy DTIME(2^n) strictly subset DTIME(2^(2n)); L not equal PSPACE and NL not equal PSPACE space hierarchy plus Savitch; at least one of P not equal NP, NP not equal PSPACE, PSPACE not equal EXP strict and at least one of L not equal NL, NL not equal P, P not equal NP, NP not equal PSPACE strict which is open; PSPACE expansion at least one strict link each chain widely suspected all strict; P=NP iff P=PH any Sigma k equals Sigma k+1 or Sigma k equals Pi k collapses PH to level k Karp Lipton NP subset P/poly implies PH=Sigma2; conditional P=NP implies EXPTIME=NEXPTIME E not equal NE iff sparse NP languages outside P; TR23-199 anticheckers open CCC 2026 condition 2 efficiently provable antichecker assumed implies NP not in Circuit[n^ell])',
        'diagonalization gives endpoint separations only pure logic yields disjunctive fact about whole chain and no information which link; separating language lives at endpoints not NP verifiable certificate discriminating adjacent pair; parent ground does not name child checker all links strict is conjecture not ruling; reversers collapse propagates upward P=NP iff P=PH NP subset P/poly implies PH=Sigma2 P=NP implies EXP=NEXP',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap unconditionally; no Boolean crossing; anticheckers conditional assumption',
        'a strict-link result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Layered architecture and abstraction barriers originals (Parnas 1972 module hides design decision interface reveals as little as possible uses partial ordering hierarchy and clean decomposition independent costs procedure call overhead; Dijkstra THE multiprogramming EWD196 level 0 erases processor count level 1 erases core drum pages level 3 erases physical peripherals controllers translate vocabularies provability exhaustive testing else relevant states explode; Saltzer Reed Clark end-to-end correctness only at endpoints lower layer checks performance only gateway byte swap passed every hop checksum; OSI SDU encapsulated with header footer into PDU cross layer functions norm RFC 3439 layering considered harmful multiplexing segmentation hide vital lower layer facts ATM cell tax about 31 percent cross layer optimization buys throughput chaos of unbridled design; leaky abstraction all non trivial abstractions leaky TCP retransmission latency cache misses query plans NFS broken connections; Popek Goldberg virtual machine efficient isolated duplicate ISA ABI boundary',
        'interface is membrane only normalized service crosses hidden representation location timing identity failure mode lost by keeping boundary global information; crossing buys speed by destroying barrier coupling cost cell tax unintended interaction reversers leaky abstraction layer violation interface capture end to end checksum puts guarantee where correctness defined',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no complexity receipt',
        'a layered-architecture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'seats outside in mandate but wired or captured inside; conditional A only under NC1/feasible anticheckers;'
new = 'seats outside in mandate but wired or captured inside; + abstract-interpretation/padding-transfer/strict-link/layered-architecture; membrane loses information, parent ground names no child checker; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 117: membrane mechanisms and adjacent-stratum transfer (WATSON derived) (2026-11-29)

User correction applied: GM behind membrane on a different stratum; only output crosses down;
members lose information; changing selection constraints make strata differ. Governing lines Fig 4
:22/:27-35 and Fig 10 :67-70 re-opened. Four differing rooms all close negative.
 - Abstract interpretation: membrane is adjoint pair, round trip is closure operator, residue is
   measurable what the coarser stratum cannot hold; precision vs decidability not P vs NP.
 - Padding: method crosses up, instance does not; membership and equality survive, certificate
   structure, completeness, constructivity, reverse convertibility and ell-gap scale are lost.
 - Strict-link chain: diagonalization endpoint separations yield a disjunctive whole-chain fact
   naming no link; all-strict is conjecture; collapses propagate upward, not boundary location.
 - Layered architecture: interface passes normalized service; hidden interior leaks as performance;
   cross-layer buys speed by destroying barrier; end-to-end puts guarantee where correctness is.
Derived: the parent's ground does not name the child's checker; membrane loss is measurable but
not a Boolean crossing. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 117 CLOSED with four WATSON-derived membrane rooms (abstract interpretation / padding transfer / strict link / layered architecture):
  - ABSTRACT INTERPRETATION: Cousot and Cousot 1977/1979. Membrane is adjoint pair alpha/gamma;
    round trip gamma compose alpha is a closure operator (extensive monotone idempotent), so residue
    cl(X) minus X is stable and measurable — what coarser stratum cannot hold, false alarms not error.
    Composition loses precision (z=x-y in [0,1] gives [-1,1] not {0}); widening enlarges gap for
    convergence; reversers domain refinement, restoring relations, best transformer, reduced products,
    narrowing. Tradeoff precision vs decidability/tractability, not P vs NP.
  - PADDING: the method crosses up, the instance does not (Fig 4 :22). P=NP implies EXP=NEXP; cannot
    unpad, so collapses ascend and separations descend, neither a receipt. Membership and equality
    survive; certificate structure, completeness, constructivity, reverse convertibility and ell-gap
    scale lost. Level remakes method: polynomial vs exponential padding land on different strata.
  - STRICT LINK: endpoint separations from hierarchy theorems yield a disjunctive whole-chain fact
    (at least one link strict) naming no link; all links strict is conjecture. Separating language
    at endpoints is not an NP-verifiable certificate discriminating adjacent pair. Reversers collapse
    propagates upward (P=NP iff P=PH, NP subset P/poly implies PH=Sigma2, P=NP implies EXP=NEXP).
  - LAYERED ARCHITECTURE: Parnas/Dijkstra/OSI, only normalized service crosses; hidden interior
    reappears as leaky abstraction; cross-layer buys throughput by destroying barrier with coupling
    cost (ATM cell tax about 31 percent) and unintended interaction; end-to-end puts guarantee where
    correctness is defined.
Derived under the GM correction: an adjacent stratum transfers a method with loss, the parent's
ground does not name the child's checker, and the membrane gap is measurable but not a Boolean
receipt. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
