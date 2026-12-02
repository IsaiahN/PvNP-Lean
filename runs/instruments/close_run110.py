from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an auditor-rotation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Proof assistants and independent proof checkers originals (de Bruijn criterion small kernel language checked by small independently developed programs; exported proof term authored by untrusted tactics and metaprograms checked by kernel that did not author it; soundness bugs found in Lean HOL Light and Rocq kernels invalidating every proof checked; multiple independent checkers Swiss cheese principle; proof complexity P takes formula and purported proof in poly time TAUT iff exists proof Cook Reckhow p-bounded system for TAUT exists iff NP=coNP implying P=NP open; Lean trust page tactics untrusted code producing kernel terms for something else trusted base logic kernel extensions toolchain hardware; Kepler Navier Stokes formalization confirmed by more than a dozen checkers yet cross checking does not remove all doubt out of date Nanoda kernel accepted illicit Collatz disproof; LCF Isabelle distinct branch no exported atom checking inside ML abstract data type; Metamath 24 independent verifiers mmverify.py about 500 lines; Automath de Bruijn 1967)',
        'external proof atom real under de Bruijn branch provenance is exported term rechecked by kernel disjoint from producer shadow test explains search versus check gap but not claim versus term or kernel versus world gap; reversers kernel soundness bugs unauthorized axioms trusted toolchain checker authoring claim it checks and shared defects across cross checks; Cook Reckhow is conditional not receipt',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; local polynomial check not a search algorithm',
        'a proof-assistant result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Verified compilers and translation validation originals (Pnueli Siegel Singerman TACAS 1998 each individual translation followed by validation that target correctly implements source; Necula PLDI 2000 validator watches GCC from outside reads RTL dumps infers correspondence without optimizer help checking program equivalence undecidable no complete procedure isolated gcc 2.7.2.2 bug up to 10 percent false alarms 4x slowdown; Tristan Leroy POPL 2008 proved in Coq V(c1,c2) true implies c1 refined by c2 compiler black box names matching bug failure mode; Leroy 2009 formal compiler back end wrapper theorem validated compiler either rejects or returns conforming result; proof carrying code Necula POPL 1997 consumer does not care how proofs constructed no cryptography or trusted third parties checks intrinsic properties not origin proof to code binding; foundational PCC Appel minimal proof checker machine language specification needed; Alive2 PLDI 2021 bounded SMT validation of LLVM passes 47 bugs 28 fixed 8 spec patches bounded unrolling means no counterexample not correctness; Pilsner ICFP 2015 compositional verified compilation 55000 Coq lines link witness phi foreign modules need evidence)',
        'external per run check real atom source target pair or shipped proof or SMT encoded pair; provenance gate on evidence and refinement not author identity; shadow test is Coq correctness proof of validator; soundness not completeness equivalence undecidable so acceptance per pair certificate not universal theorem; guarantees relative to formal semantics bounded checks conditional and checkers patching semantics means target spec not independent anchor',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; only complexity boundary is undecidability of program equivalence',
        'a verified-compiler result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Counterexample generators and model finders originals (QuickCheck properties generate falsifying test case shrink to minimal failing subset; Alloy analyzer model finder atop SAT solver finite user defined scopes small scope hypothesis decidability limited generality; symbolic execution solve path constraints for concrete input reaching failure path explosion; fuzzing demonstrates presence of bugs not absence weeks without bug does not prove correct absence of crash not absence of vulnerability; bounded model checking unroll FSM k steps SAT violation shadow CEGAR feasibility distinguishes spurious counterexample from real bug; SMT NP hard often undecidable external oracle returns models counterexamples guide synthesis; Kodkod model finding engine finding holes in security mechanisms)',
        'external refuting atom real maker authors universal claim generator returns counterexample not authored by maker provenance certified by external engine shadow test replay against concrete artifact QuickCheck shrink replay fuzz crash reproduction CEGAR feasibility; reversers bounded scopes incomplete falsification no witness for absence maker supplied seeds sharing evidence with maker; negation is an operator not a bond',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT NP complete SMT NP hard are standard facts not receipts',
        'a counterexample-generator result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'External audit and peer review of formal proofs originals (Formal proof checking usually simple finding proofs intractable or semi decidable; Kepler conjecture referees 99 percent certain could not certify computer calculations 2014 completion 2017 acceptance Forum of Mathematics Pi; proof assistant soundness bugs Lean HOL Light Rocq multiple independent checkers Swiss cheese principle; Flyspeck official published account by Hales and 21 collaborators author of paper also authors checking; formalizing 100 theorems 100 percent Lean 100 HOL Light 99 Isabelle 95 Rocq 80 concentration one prolific author across HOL Light entries; de Bruijn factor compressed formal over compressed informal size metric not gap theorem; computer assisted proof replication across languages compilers hardware Boolean Pythagorean triples 200 terabytes; Bernstein computer checking caught proof errors same author rechecked own papers in Lean and HOL Light bugs page)',
        'outside frame partially realizes shape source gate provenance Flyspeck authored by checked papers author shadow test referees could not certify computations machine checking catches errors but no outside frame independently rederived published formalization to find hidden gap; independence debited twice shared authors and shared foundations kernel and library bugs classical choice Tarski Grothendieck axioms social acceptance lags machine check 19 years',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; SAT results are large computations not antichecker constructions',
        'a formal-proof-audit result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'rotation relocates correlation, only replacement refreshes; conditional A only under NC1/feasible anticheckers;'
new = 'rotation relocates correlation, only replacement refreshes; + proof-assistant/verified-compiler/counterexample/proof-audit; external atom real, soundness not completeness; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 110: four external-checker-atom rooms (WATSON derived) (2026-11-29)

Governing lines Fig 6 :9-14/:23/:24 and Fig 9 :19 re-opened verbatim: import from external
source with provenance and shadow test, the only operator that moves the wall, debited against
independence. Four differing rooms instantiate the external-checker shape; all close negative.
 - Proof assistants: exported kernel proof term authored by untrusted tactics, checked by small
   kernel; soundness bugs and shared defects are reversers; Cook-Reckhow conditional.
 - Verified compilers: per-run translation validation, PCC and foundational PCC; acceptance is a
   per-pair certificate; equivalence undecidable so soundness is not completeness.
 - Counterexample generators: external refuting atom, shadow test is replay; no witness for absence.
 - Formal proof audit: outside frame partially realized; shared authors and foundations debit it.
Derived: the external atom is real and frame-crossing, but acceptance is local and per-pair;
no universal guarantee is imported with it. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 110 CLOSED with four WATSON-derived external-checker-atom rooms (proof assistants / verified compilers / counterexample generators / formal proof audit):
  - PROOF ASSISTANTS: de Bruijn criterion, exported proof term authored by untrusted tactics and
    checked by small kernel; soundness bugs in Lean HOL Light Rocq; cross-checks share defects;
    Cook-Reckhow p-bounded system for TAUT iff NP=coNP is conditional, not a receipt.
  - VERIFIED COMPILERS: translation validation (Pnueli 1998, Necula 2000, Tristan-Leroy 2008 with
    Coq theorem V true implies refinement), PCC and foundational PCC, Alive2 bounded SMT, Pilsner
    compositional linking. Acceptance is a per-pair certificate; equivalence undecidable, so
    soundness is not completeness; guarantees relative to semantic contracts; checkers patching
    semantics means target spec is not an independent anchor.
  - COUNTEREXAMPLE GENERATORS: QuickCheck shrinking, Alloy finite scope, symbolic execution path
    conditions, fuzzing, BMC and CEGAR feasibility, SMT external oracle. External refuting atom
    with replay as shadow test; no witness for absence: weeks of fuzzing prove nothing about absence.
  - FORMAL PROOF AUDIT: Flyspeck authored by the checked paper's own author; 100-theorem list shows
    concentration; Kepler panel 99 percent certain but could not certify computations; machine check
    caught errors but no independent rederivation found a hidden gap; shared kernels, libraries and
    axioms debit independence; social acceptance lagged machine check by 19 years.
Derived under Fig 6 :9-14/:23/:24 and Fig 9 :19: the external atom is real and frame-crossing,
but it is local and per-pair; no universal guarantee is imported with it. The lineage's own four
premises remain uncut; no source constructs an explicit NP-verifiable antichecker set A over SAT
truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
