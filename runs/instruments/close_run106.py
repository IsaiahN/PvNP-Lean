from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a random-oracle result yielding an unconditional ground-certified antichecker or Boolean crossing'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Physical unclonable functions originals (manufacturing variation as hardware root of trust challenge-response pairs arbiter ring-oscillator and SRAM PUFs strong extensive vs confined weak PUFs Ruhrmair et al ePrint 2013/112 modeling attacks given CRPs construct algorithm indistinguishable from PUF impersonate clone distribute four million CRPs from FPGAs and ASICs; Becker CHES 2015 commercial XOR arbiter attacked by 4 protocol executions 1024 CRPs 172 ms 85.8 percent accuracy vs 87.5 percent native reliability $25 Chameleon emulator accepted XOR scaling assumption false linear not exponential; Ganji 2018 polynomial time PAC learners plus property testing; Herder et al ePrint 2014/938 stateless cryptographically secure PUF reduced to LPN in random oracle model; Katzenbeisser CHES 2012 empirical evaluation 96 ASICs TSMC 65nm; Gunlu Wyner-Ziv and nested polar codes key-leakage-storage regions)',
        'physical unclonability survives contact but functional mathematical unclonability of strong extensive PUFs does not; queried CRPs train a polynomial time simulator that authors the function; confined weak PUFs survive by having no reusable structure but fail by CRP exhaustion probing side channels and extracted key copyability; pin in ontology description reproduces function',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness never certified by NP-completeness',
        'a PUF result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Quantum no-cloning and unclonable cryptography originals (Aaronson CCC 2009 quantum copy protection and quantum money oracle relative only Complexity-Theoretic No-Cloning Theorem explicit stabilizer money candidate broken by Lutomirski; Ji Liu Song pseudorandom states CRYPTO 2018 cryptographic no-cloning from OWF public generator and seed distribution; Broadbent Lord unclonable encryption 0.85^n vs ideal 0.5^n with 0.71^n and 0.75^n cloning attacks; Ananth Sahai unconditional unclonable encryption 2026 one-bit one-time single-qubit Clifford no iO no OWF no QROM advantage 1/2 + 2^{-(n+1)/2} Choi-Jamiolkowski monogamy operator norm; Bilyk 2022 cryptanalysis three quantum money schemes verification circuit used to mint; QROM copy protection evaluate-and-compare nontrivial security learnable programs cannot be copy protected; CRYPTO 2021 hidden cosets tokenized signatures iO OWF extractable witness encryption monogamy conjecture proved by Culf Vidick)',
        'law-based pin survives contact at the law level even with full public description key seed and verification circuit; full classical description of the SPECIFIC protected state permits preparation and a public verification circuit mints banknotes; quantitative pins fail 0.85 versus 0.5 with explicit attacks; law must be supplemented by assumptions where description failure re-enters',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; assumptions are filters not verdicts',
        'an unclonable-cryptography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Device-independent cryptography and self-testing originals (self-testing strongest form of certification black box inference of underlying physics up to local isometry; Colbeck Kent private randomness expansion untrusted devices general attack security open composability failure; Certifiable Quantum Dice statistical test plus no-signalling only no other device assumptions; device-independent uncloneable encryption no trust in states or measurements tensor product or commuting; Bowles et al entanglement certification from statistics assuming quantum theory validity and network correctness partial transpose sign ambiguity prevents genuine multipartite certification; Barrett Hardy Kent no signalling and QKD Bell violation no trust in quantum theory; fully DI QKD spatial isolation and quantum mechanics; Arnon-Friedman reductions to IID and statistical analysis price)',
        'strongest in-class instance of the derived shape pin fixed by observed input-output statistics with no device description; but pin is frame relative not frame free assumptions relocated to no-signalling isolation quantum theory IID seed randomness finite statistics and loophole closure; no description of device is not no description at all',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certification only for game-relevant properties up to local isometry',
        'a device-independence result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Oblivious transfer and information-theoretic secrecy foundations originals (Rabin 1981 How to Exchange Secrets first k knowledge symmetry argument noiseless exchange asymmetry receiver can abort; Even Goldreich Lempel 1985 1-out-of-2 OT under public key cryptosystem and Equal Resources Assumption conjecture cheat detection above 1/2 unimplementable; Shannon 1949 perfect secrecy requires key entropy at least message entropy one-time pad optimal finite key unlimited analyst; Damgard Kilian Salvail 1998 two-party noiseless communication OT and BC information-theoretically impossible even passive with infinite computing power (p,q)-WOT reducible iff p+q less than 1; Crepeau Morozov Wolf 2004 unconditional OT from any nontrivial noisy DMC capacity-zero parallel compositions fail O(log(1/alpha)^{2+eps}); Mayers 1996 unconditional quantum bit commitment impossible parties have not met before; Wolf Wullschleger 2006 OT B to A reduces perfectly to OT A to B authorship direction carries no power; Kilian 1988 OT universal noninteractive zero knowledge for NP unconditional in OT hybrid)',
        'neither party authors the others input is the ideal OT privacy condition satisfiable only relative to noise prior entropy trusted setup ideal OT or hardness never from noiseless interaction alone; rotating authorship escapes no-go by perfect reduction; no-go is load-bearing on noiseless channel no shared correlations unbounded players',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP appears only in Kilian noninteractive ZK for NP statements',
        'an oblivious-transfer result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'ROM antichecker flags conditional not receipt; conditional A only under NC1/feasible anticheckers;'
new = 'ROM antichecker flags conditional not receipt; + PUF/unclonable/DI/OT; pin survives contact only when law, not description or variation; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 106: four pin-survives-contact rooms (WATSON derived) (2026-11-29)

WATSON re-census from run 105 residual: the ROM pin failed because its description became
authorable. Four differing rooms test what kind of ground survives contact. Result is a clean
three-way contrast: the pin survives only when it is a LAW, not a description and not a variation.
 - PUF: pin is manufacturing variation; physical unclonability survives but functional
   unclonability fails — queried CRPs train a polynomial-time simulator; Becker cloned a commercial
   tag from 4 executions. Description reproduces the function.
 - Quantum no-cloning: pin is a physical law; survives full public description at the law level;
   scheme level requires assumptions (OWF, iO, QROM) where description failure re-enters;
   quantitative pins fail (0.85^n vs 0.5^n with explicit attacks).
 - Device independence: pin from statistics with no device description but frame-relative to
   no-signalling, isolation, quantum theory, IID, seed and loophole closure.
 - OT: neither authors the others input holds only relative to noise, prior entropy, setup or
   hardness; no-go with noiseless channel and unbounded players; perfect authorship-reversal reduction.
All four: constructs_set_A false, crosses_to_P_vs_NP false. Reversers named; none fired as receipts.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 106 CLOSED with four WATSON-derived pin-survives-contact rooms (PUF / unclonable crypto / DI / OT):
  - PUF: physical unclonability survives contact, FUNCTIONAL unclonability does not. Ruhrmair et al
    ePrint 2013/112: CRPs train an indistinguishable cloneable simulator; Becker CHES 2015 cloned a
    commercial tag from 4 protocol executions (1024 CRPs, 172 ms, $25 emulator), XOR scaling linear
    not exponential; Ganji 2018 polynomial-time PAC learners; confined/weak PUFs survive by no reusable
    structure but fail by exhaustion/probing/key copyability; repair re-pins on LPN in ROM.
  - UNCLONABLE CRYPTO: law-level pin survives full public description (seed, key, verification circuit)
    but scheme level needs OWF/iO/QROM where description failure re-enters; Aaronsons explicit money
    candidate broken; Broadbent-Lord 0.85^n vs ideal 0.5^n with explicit 0.71^n/0.75^n attacks;
    Ananth-Sahai unconditional one-bit one-time UE with no iO/OWF/QROM is the strongest receipt the
    law holds; public verification circuit mints banknotes (Bilyk 2022). Law necessary not sufficient.
  - DEVICE INDEPENDENCE: strongest in-class instance, pin from p(a,b|x,y) alone with no device
    description, but frame-relative to no-signalling, spatial isolation, quantum theory validity,
    IID/reductions, seed randomness and loophole closure; certification up to local isometry only
    for game-relevant properties; composability gaps and memory attacks.
  - OT: neither-parties-authors condition holds only relative to noise, prior entropy, setup or
    hardness; Damgard-Kilian-Salvail no-go (noiseless, unbounded, even passive); Wolf-Wullschleger
    perfect authorship-reversal reduction; Kilian universality is in the OT-hybrid model.
Derived conclusion: a pin survives contact only when it is a law, not a description or a variation.
Descriptions are authorable; variations are learnable; laws are not changed by what a frame knows.
No source constructs an explicit NP-verifiable A over SAT truth tables, realizes the ell-gap, or
crosses to Boolean P vs NP. All reversers named; none fired as receipts. Fig 8 :54 and Fig 9 :60
applied throughout. Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
""", encoding='utf-8')
print('record appended')
