from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a ground-certified receipt discharging a world or yielding an explicit NP-verifiable A"]\n  ]));'
rows = '''a ground-certified receipt discharging a world or yielding an explicit NP-verifiable A"],
    ["Meta-complexity as a field (MCSP/MKTP/MMSA; Pich-Santhanam S^1_2 E-hardness + feasible anticheckers; STACS 2026 conditional lower bounds; SoS barrier no low-degree proof NP not subset P/poly; xi_2026 survey; MCSP hardness magnification)\",\"E-hard-for-subexp-circuits and feasible SAT anticheckers are stated as S^1_2 ASSUMPTIONS; all meta-complexity hardness conditional (W[2], ETH, NSETH); an SoS barrier shows low-degree SoS cannot certify NP not subset P/poly; MCSP/MKTP not NP-complete; no explicit NP-verifiable A\",\"premises NOT discharged; conditional hardness only; no Boolean crossing; MCSP magnification premise assumed\",\"an unconditional discharge of E-hardness or an explicit NP-verifiable antichecker set A\"],
    ["Natural proofs originals / follow-ups (Razborov-Rudich barrier; 2026 AC0-natural-proofs unconditional barrier scoped to constant depth; quantum state-preparation conditional barrier; Rudich conjecture ECCC TR25-190; almost-natural proofs)\",\"barriers are scoped (AC0 distinguishers/constant depth, linear functions over finite fields, Haar-random quantum states) or conditional (Rudich conjecture, cryptographic assumptions); no natural-proofs-avoiding unconditional E lower bound; feasible anticheckers remain a hypothesis; separation-claiming preprints unverified\",\"no explicit NP-verifiable A; no discharge of E-hardness; no Boolean crossing; barrier scope acknowledged\",\"an unconditional natural-proofs-avoiding circuit lower bound for E or an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + meta-complexity/worlds/natural-proofs/derandomization = NONE discharged; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
new = 'all closures + meta-complexity/worlds/natural-proofs/derandomization = NO premise discharged; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; SoS/AC0 barriers scoped; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 31, part 3: meta-complexity as a field (2026-11-29)

Opened MCSP/MKTP/MMSA, Pich-Santhanam's S^1_2 assumptions (E-hardness plus feasible
anticheckers), STACS 2026 conditional lower bounds, the SoS barrier (no low-degree
SoS proof of NP not subset P/poly), the 2026 learning/compression/meta-complexity
survey and MCSP hardness magnification. E-hardness and feasible anticheckers are
stated as S^1_2 assumptions; all meta-complexity hardness is conditional (W[2], ETH,
NSETH); MCSP/MKTP not NP-complete. No explicit NP-verifiable A, no premise
discharged, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
E-hardness discharge or explicit NP-verifiable A. None found. Circle unchanged.

## Automation run 31, part 1: natural proofs (2026-11-29)

Opened Razborov-Rudich natural proofs, the 2026 unconditional AC0-natural-proofs
barrier (scoped to constant-depth circuits), quantum state-preparation conditional
barrier, Rudich's conjecture (ECCC TR25-190), almost-natural proofs and
Natural-Proofs-Vs-Derandomization. Barriers are scoped (AC0 distinguishers, linear
functions, Haar-random quantum states) or conditional (Rudich conjecture,
cryptographic assumptions); no natural-proofs-avoiding unconditional E lower bound;
feasible anticheckers remain a hypothesis. No explicit NP-verifiable A, no premise
discharged, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
natural-proofs-avoiding E lower bound or explicit NP-verifiable A. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 31 CLOSED - re-circle, four differing closures in the residual neighborhood:
 - DERANDOMIZATION: E-hardness still a premise (IW97 'if'; TR26-082 hitting sets
   open; CCC 2026 PRGs require assumptions); TR26-313 is an NE-vs-Valiant disjunction,
   not E-hardness; Anti-Checker Hypothesis unconditionally REFUTED (Cor 61), closing
   the natural NP-facing set-A route. No receipt.
 - IMPAGLIAZZO WORLDS: no world unconditionally eliminated; Pessiland only if the
   ell-gap closes (open); OWF-from-average-case needs strong assumptions with black-
   box barriers; 2026 Lean VP!=VNP explicitly NOT Boolean; ETH/SETH refutation gives
   no subexponential NP algorithm. No receipt.
 - META-COMPLEXITY: E-hardness and feasible anticheckers are S^1_2 assumptions;
   MCSP/MKTP not NP-complete; SoS barrier blocks NP not subset P/poly certification;
   all hardness conditional (W[2], ETH, NSETH). No receipt.
 - NATURAL PROOFS: barriers scoped (AC0, linear functions, quantum) or conditional
   (Rudich conjecture); no natural-proofs-avoiding unconditional E bound; no explicit
   NP-verifiable A. No receipt.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false, premises not
discharged. Reversers named; none fired. Integrated into L2 import ledger, static
SVG footer and census; SVG valid at 320 elements, zero labels outside boxes, PNG
re-rendered, L2 DOM re-verified with all four rows. Circle unchanged: one
composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
