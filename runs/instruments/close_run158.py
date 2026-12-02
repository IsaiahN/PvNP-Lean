from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a role-swap-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Repeated seal originals (Savitch theorem NSPACE f subset DSPACE f squared square polynomial seals PSPACE NPSPACE time analogue believed absent open; space hierarchy for every constructible f language decidable O f not o f strict boundaries corollary diagonal proves neither P not subset SPACE n nor SPACE n not subset P; NL complexity larger space classes unaffected quadratic nondeterministic deterministic known equal PSPACE NPSPACE NL subset L2 L NL and NL P unknown; L complexity open L P L NL L NP; Fortnow lesson 18 CHECK midpoint settled consumed atom parent recursive space O s squared; Reingold ECCC TR04-094 undirected st connectivity log space SL L real seal symmetric log scale only; EXPSPACE NEXPSPACE equal by Savitch exponential squared exponential; Immerman Szelepcsenyi NSPACE s co NSPACE s s at least log seal complement at every space level determinization unsealed)',
        'seal same fold repeated squaring closed families polynomial exponential double exponential each closed class handed next as atom rungs N D inside one family one stratum strict space hierarchy jumps boundaries log does not absorb square log squared not O log lands L2 open seam reversers suspected seal certified rungs as strata space seal as time verdict',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SL L and complement seals axis specific filters',
        'a repeated-seal result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Celestial sealed remainder originals (two body problem reduced pair one body solved completely conic semi major eccentricity momentum angular momentum energy conserved n greater 2 no general closed form; three body Sun effect Moon Keplerian orbit led discovery chaos 1901.07289; KAM galactic 1508.06855 averaging discards all but one term retaining interacting terms includes chaos; Scholarpedia KAM planetary system perturbation N decoupled two body star planet Kolmogorov iteration K eps P to K1 eps2 P1 to Kj eps 2 j Pj complement Kolmogorov set measure O sqrt eps Arnold diffusion; KAM theorem invariant tori deformed survive others destroyed Cantori; Kepler laws good approximations empirical fitted Brahe ellipse equal areas T squared proportional a cubed describe isolated two body conic not ground Newton inverse square laws motion conserved anchor; Trojan 19767315 failure structured hierarchy separatrix resonance spectral gap falsifiable early warning)',
        'two body conic sealed unit holds motion third body mutual pull re entering remainder Kepler laws description sealed case Newton law ground KAM remainder arithmetic each turn input next chaos compounded remainder structured not absence reversers ellipse as law fit orbit to perturbations explain chaos absence order',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; celestial analogies filters',
        'a celestial-sealed-remainder result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Level irreducibility originals (0707.4198 reductionism emergence levels abstraction computer science level of abstraction explains higher laws reducible physics autonomy fact about abstraction level not world; 2410.15468 maximality decomposition convention else everything elementary particles no bottom coarse graining many to one lossy; 2610.20922 compositional structure recursive tissues organs motifs phrases functions higher functions new abstraction only join whole; PMC7061953 level defined between mechanism constituents no basis identifying levels across natural world; MLIR 2405.12841 partial lowering levels coexist high gradually lower settled low modules reused primitives higher dialects; 2611.06641 scientific fields multiple partial orders same set cycles collapse all into one level relation defined; MAXQ 2000 subtask decomposition locally recursively optimal reusable policies ignore lower detail optimality relative level not global)',
        'seal closes equivalence level certifies settled composition consumed atom next stratum strata indexed seals not rung numbers Fig 4 seed no small tree no bottom latest seal irreducible level relative world never reversers absolute irreducibility bottom atom unsettled level no atom unsealed interval promoted stratum',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; level and IR analogies filters',
        'a level-irreducibility result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Unsealed time axis originals (Savitch PSPACE NPSPACE space specific no port time open; time hierarchy theorem provides no means relate deterministic nondeterministic or time space casts no light P NP NP PSPACE PSPACE EXPTIME EXPTIME NEXPTIME equal strict same mode P strictly EXP NP strictly NEXPTIME; Immerman Szelepcsenyi no similar time result NP not coNP conjectured space reuse versus time irreversibility; P versus NP open P subset NP poll belief reductions conditional filters; ECCC TR25-017 and arXiv 2502.17779 Williams TIME t subset SPACE sqrt t log t STOC 2025 simulation bridge not seal weaker all epsilon conditional P not PSPACE not Boolean receipt; ECCC TR23-174 TreeEval log n log log n strengthens case TreeEval L membership suspected not certified; ECCC TR25-078 direct circuit value tree evaluation sqrt s log s weaker Williams no nondet collapse)',
        'time axis no seal at any scale theorems separate sizes within mode never relate det nondet strata space delimited PSPACE NPSPACE NL coNL sqrt bridge time rungs open Fig 6 depth absence look same Fig 4 round trip gap no time seal Fig 9 60 filter not verdict reversers port space collapse time suspected equivalence certified open interval closed',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; simulation bridges and conditional implications filters',
        'an unsealed-time-axis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'two kinds in lockstep, no rank, crossing is a change of role not a step upward, neither generates the other, same-evidence pairs carry no information; conditional A only under NC1/feasible anticheckers'
new = 'two kinds in lockstep, no rank, crossing is a change of role not a step upward, neither generates the other, same-evidence pairs carry no information; + repeated-seal/celestial-remainder/level-irreducibility/unsealed-time-axis: sealed equivalence closes a level and becomes the atom for the next, rungs between seals are one stratum, time axis stays unsealed and suspected seals are filters; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 158: sealed equivalence as the stratum boundary (30 Nov 2026)
User-derived cadence correction: seals are the delimiters, rungs between two seals are one stratum with one
ground, and the same recursive step repeats at each scale. Four differing rooms all close negative.
 - Repeated seal: Savitch folds squaring-closed families at every space scale; strict space hierarchy jumps
   separate scales; log does not absorb its square, so L=NL stays an open seam.
 - Celestial: the two-body conic is the sealed unit and chaos is the compounded re-entering remainder;
   Kepler's laws are a description of the sealed case, Newton's law the ground.
 - Level irreducibility: a settled result becomes the atom for the next stratum; irreducibility is level-relative.
 - Unsealed time axis: the time hierarchy separates sizes within a mode but never det from nondet; strata
   are space-delimited; Williams's square-root-space bridge is a simulation, not a seal.
Derived: a seal closes a level and hands it up as an atom; unsealed intervals are not strata and suspected
seals are filters. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 158 CLOSED with four WATSON-derived sealed-stratum rooms (repeated seal / celestial remainder / level irreducibility / unsealed time axis):
  - REPEATED SEAL: Savitch's NSPACE(f) subset DSPACE(f^2) is the same fold at each squaring-closed family —
    PSPACE=NPSPACE, EXPSPACE=NEXPSPACE, 2EXPSPACE=N2EXPSPACE. The recursive CHECK settles a midpoint that the
    parent consumes as an atom. Strict boundaries come from the space hierarchy; log does not absorb its square
    (log^2 not O(log)), so Savitch lands in L2 and L=NL stays open. Reingold's SL=L is a real seal on a different
    axis; Immerman-Szelepcsenyi NL=coNL seals complement, not determinization. Reversers suspected seal certified,
    rungs counted as strata, space seal ported to time.
  - CELESTIAL REMAINDER: the two-body conic is exactly solvable with conserved momentum, angular momentum and
    energy — the sealed unit. A third body's mutual pull is what the seal discarded; KAM makes the re-entry
    arithmetic K+epsP -> K1+eps^2 P1 -> ... -> Kj+eps^(2^j) Pj, and chaos is the compounded remainder with
    structure (tori persist, destroyed tori become Cantori). Kepler's ellipse, equal areas and T^2 proportional
    a^3 are explicitly "good approximations" fitted from Brahe's data — a description of the sealed case.
    Newton's inverse-square law and laws of motion are the ground. Reversers ellipse-as-law, orbit fitted to the
    perturbations it should explain, chaos read as absence of order.
  - LEVEL IRREDUCIBILITY: a seal closes an equivalence at a level, and the closed result becomes an atom for the
    next stratum; strata are indexed by seals, not rungs. Higher-level autonomy is a fact about an abstraction
    level, not the world ("no bottom": the latest seal is the current atom). Compilers' partial lowering and
    MAXQ's recursively optimal subtasks corroborate. Reversers absolute irreducibility (invented bottom atom),
    unsettled level (no atom, nothing composes over it), unsealed interval promoted to a stratum.
  - UNSEALED TIME AXIS: the time hierarchy explicitly "casts no light" on P vs NP, EXP vs NEXPTIME, etc.; it
    separates sizes within a mode but never det from nondet. Savitch and Immerman-Szelepcsenyi seal space because
    configurations can be revisited and counted; time is irreversible. Williams's TIME[t] subset SPACE[sqrt(t log t)]
    is a simulation bridge, not a seal. Strata are space-delimited and time rungs stay open. Reversers porting a
    space collapse to time, treating a suspected equivalence as certified, reading an open interval as closed.
Derived: a seal closes a level and hands it up as an atom; an unsealed interval is not a stratum and a suspected
seal is a filter. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes
the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one
composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
