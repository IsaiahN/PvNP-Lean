from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a formal-system-imports result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Universal physical computation originals (SEP Church Turing thesis not simulation physical systems but human computation; SEP Turing machines rules of operation written within itself note instructions carry one step write next; SEP computation physical systems modeled computationally does not follow they compute ontic pancomputationalism it from bit hardware software; Lloyd 0110141 universe 10 120 ops 10 90 bits budget not library; Wolfram PCE computational irreducibility observers computationally equivalent no formulas overall behavior; Fredkin new cosmogony ultimate computer other place not in universe finite nature subject Turing proof universe artifact; Pich Santhanam conditional; Lipton Young min max multiset certificates conditional)',
        'machine as world compatible Turing universality frame side ceiling not anchor Lloyd ops budget filter irreducibility lossy channel mapping not computing reversal ground reads transition table ground updates simulation as world detect ground changes vantage library',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional and oracle filters',
        'a universal-physical-computation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Intrinsic resource pricing originals (AIT Hutter invariance K machine independent up constant Kt length plus log time one currency repackaging; sophistication logical depth 1304.8046 each Busy Beaver exceed other non prediction precision linear shift; depth significance 1301.4451 b plus 1 incomputable to computable gap Busy Beaver ceiling not ell gap; Micadei 1211.0506 information encoded limited dissipated work thermodynamic tradeoff; Landauer finite time 2211.02065 saturation reversible infinite time finite correction coupling; logical depth thermodynamic 2508.03203 entropy flow measurable with resources controlled; Pich Santhanam nonuniform antichecker Lipton Young assumption EF not p bounded; efficient adversaries conditional separates EF canonical pair)',
        'bound price configuration forecloses log bonds available paid process not observer description and action ledgers separate Kt converts time bits reversers price convention adding currencies costless bound',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; b gap not ell gap conditional filters',
        'an intrinsic-resource-pricing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Two currencies held apart originals (Immerman Szelepcsenyi NSPACE s co NSPACE s s at least log inductive counting no similar time result NP coNP conjectured; Savitch NSPACE f subset DSPACE f squared time analogue open; Fortnow lesson 19 path longer t repeats configuration total space O s counting turns nonreachability certificate; time hierarchy more time more languages casts no light P NP; Fortnow Santhanam TR07-004 simulation negation space but nondeterministic time cannot negate directly; BGS oracles A P NP B P not NP relativization robust; polls opinions filters)',
        'space revisitable countable within budget seals complement time consumed irreversible re enumeration costs resource measured port space seal time verdict named error gap honest report reversers port seal sum currencies open axis closed',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; BGS oracle not antichecker filters',
        'a two-currencies-held-apart result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Grounding a bound originals (SEP measurement science measurable independent beliefs conventions methods yardstick; Poincare apparent hypotheses definitions conventions mistaken hypotheses guided experience; SI redefinition constants unchanging properties vote 2018 values stipulated realization can fail; meet constants same everywhere universe candela artificial human centered reverser; Fletcher 1510.08324 fixed values justified least squares conventional units incoherent; IJMQE realisation traceable multiple procedures failure violation slot; MCSP 2108.03171 truth table size s unknown P NP hard antichecker lemma conditional)',
        'bound world feature survives convention method change not authored regulating frame declared vs measured error bars traceable violation slot reversers frame authored bound declared as measured convention decides outcome',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; MCSP anticheckers conditional filters',
        'a grounding-a-bound result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'algebraic-closure/vocabulary-incommensurability/translational-incommensurability/formal-system-imports: no composition of the six recreates any ledger or spine term (checked), foreign kind requires import debited against independence, definitions are abbreviations not primitives; conditional A only under NC1/feasible anticheckers'
new = 'algebraic-closure/vocabulary-incommensurability/translational-incommensurability/formal-system-imports: no composition of the six recreates any ledger or spine term (checked), foreign kind requires import debited against independence, definitions are abbreviations not primitives; + universal-physical-computation/intrinsic-resource-pricing/two-currencies-held-apart/grounding-a-bound: machine as world is ground not frame, bounds intrinsic prices of states, space seals by revisitable counting time cannot re-enumerate, a bound grounded only if it can be violated; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 166: machine as world, bounds as intrinsic pricing (30 Nov 2026)
User reframing: assume the Turing machine is the world/universe itself.
 - Universal physical computation: machine-as-world compatible only as frame-side ceiling; universe-as-TM reversal
   gives the ground a transition table, updates it, and treats simulation as world.
 - Intrinsic pricing: a bound is what the available bonds foreclose, priced by the process not the observer; two
   ledgers (bits/actions) stay separate.
 - Two currencies: space seals by revisitable counting; time steps consumed, cannot re-enumerate without spending.
 - Grounding a bound: a bound is a world feature only if it survives convention change and can be violated.
Derived: machine-as-world makes bounds intrinsic prices, held apart; no collapse into a computable frame. Reversers
named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 166 CLOSED with four WATSON-derived machine-as-world rooms (universal physical computation / intrinsic resource pricing / two currencies held apart / grounding a bound):
  - UNIVERSAL PHYSICAL COMPUTATION: Fig 1 :104-106 and Fig 10 :21-24 fix the ground as anchor with no vantage to
    update from, not in the library. Compatible: Church-Turing as a claim about effective methods (frame-side ceiling),
    Lloyd's 10^120 ops on 10^90 bits as a habitat budget filter, computational irreducibility as the lossy channel,
    and the modeling/performing distinction. Reversal in three moves: give the ground a transition table it reads
    (UTM's S.D./D.N. on its own tape; Deutsch-Wolfram universal simulator as anchor), make the ground update when a
    frame computes (Turing's "note of instructions... write the next note"), and treat the simulation as the world
    (ontic pancomputationalism, "it from bit", Fredkin's artifact). Detection: does the claimed ground change with
    what any frame thinks, does R arrive at it, can a seat outside range against it?
  - INTRINSIC PRICING: Fig 12 :99-102 a bond costs what it could have been, logarithmic in bonds available. A bound is
    intrinsic, not an observer label: Kolmogorov invariance up to a constant, significance b+1 flips computability with
    an incomputable Busy-Beaver-capped gap (a b-gap, not the ell-sampling gap), thermodynamic cost as dissipated work
    and entropy flow with finite-time corrections. Bits and actions are two ledgers; Kt converts time to bits before
    adding, so it is one currency, not Fig 12 :130's forbidden addition. Reversers price as convention, adding the two
    currencies, a bound that costs/carries nothing.
  - TWO CURRENCIES: space seals because NSPACE(f) configurations are finite, revisitable and countable inside one O(s)
    budget (Immerman-Szelepcsenyi inductive counting); time steps are consumed and cannot be re-enumerated without
    spending the resource being measured (Fortnow-Santhanam: "can no longer negate the answer directly"). BGS oracles
    on both sides show the gap is relativization-robust. Porting the space seal to a time verdict is the named error;
    the gap is reported, not spent.
  - GROUNDING A BOUND: a bound is a world feature only if it survives changes of human convention and measuring method
    (SEP measurement), is traceable to frame-invariant constants realizable by more than one procedure (SI, IJMQE),
    and has an experiment that would violate it (Fig 10 :18-19 install what can be violated). The candela constant is
    the standing reverser: an anthropocentric convention elevated to a foundation. Poincare's apparent hypotheses are
    declarations wearing the costume of measurements.
Derived: machine-as-world makes the machine the ground, bounds intrinsic prices held apart; no collapse into a
  computable frame and no receipt. No source constructs an explicit NP-verifiable antichecker set A over SAT truth
  tables, realizes the ell-gap, or crosses Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
  one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
