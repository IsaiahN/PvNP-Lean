from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a closure of the ell^{1-o(1)}-vs-O(ell) gap, or a Boolean P vs NP receipt"]\n  ]));'
rows = '''a closure of the ell^{1-o(1)}-vs-O(ell) gap, or a Boolean P vs NP receipt"],
    ["Derandomization originals (Impagliazzo-Wigderson P=BPP if E has exponential circuits; Nisan-Wigderson hardness vs randomness; ECCC TR26-082 hitting sets open; TR26-313 NE-vs-VP^0 disjunction; Chen et al. Cor 61 Anti-Checker Hypothesis FALSE; Dermer-Shaltiel CCC 2026)\",\"E-hard-for-(sub)exponential-circuits is STILL a premise (IW97 'if'; TR26-082 says even nearly optimal hitting sets open; CCC 2026 PRGs require hardness assumptions); TR26-313 is an unconditional DISJUNCTION (NE lower bound OR constant-free Valiant), not E-hardness; Anti-Checker Hypothesis unconditionally REFUTED (Cor 61), closing the natural NP-facing set-A route\",\"premise NOT discharged; natural antichecker collection refuted, not constructed; no explicit NP-verifiable A; no crossing\",\"an unconditional discharge of E-hardness or an explicit NP-verifiable A\"],
    ["Impagliazzo five worlds original / follow-ups (Algorithmica-Heuristica-Pessiland-Minicrypt-Cryptomania; TR26-052 ell-gap; Efficient Adversaries CCC 2026; conditional Kolmogorov worlds ICALP 2024; fine-grained OWF JCRYPT 2025; Fortnow VP!=VNP and ETH-refutation notes)\",\"no world unconditionally eliminated: Pessiland ruled out only IF the ell-gap closed (left open); OWF-from-average-case only from strong block-finding assumption with black-box barriers; anticheckers remain a hypothesis; the 2026 Lean VP!=VNP is explicitly NOT a Boolean separation, and the ETH/SETH refutation gives no subexponential NP algorithm\",\"no explicit NP-verifiable A; no gap closure; no Boolean crossing; all world-eliminations conditional\",\"a ground-certified receipt discharging a world or yielding an explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures + ALL FOUR PREMISES ZOOMED on fresh 2026 sources = NONE discharged; no receipt; ell-gap open (Rev 1 self-corrected); NP subset coAM barrier;'
new = 'all closures + meta-complexity/worlds/natural-proofs/derandomization = NONE discharged; Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 31, part 4: derandomization originals (2026-11-29)

Opened Impagliazzo-Wigderson (P=BPP if E has exponential circuits), Nisan-Wigderson
hardness vs randomness, ECCC TR26-082 (hitting sets open), TR26-313 (unconditional
NE-vs-constant-free-Valiant disjunction), Chen et al. Cor 61 (Anti-Checker Hypothesis
FALSE) and Dermer-Shaltiel CCC 2026. E-hardness is still a premise; TR26-313 is a
disjunction, not a discharge of E-hardness, and concerns NE, not E. The natural
NP-facing antichecker collection is unconditionally REFUTED (Cor 61), closing that
candidate set-A route; only an average-case version is proved by random sampling.
No explicit NP-verifiable A, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unconditional
E-hardness discharge or an explicit NP-verifiable A. None found. Circle unchanged.

## Automation run 31, part 2: Impagliazzo five worlds (2026-11-29)

Opened the five worlds (Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania),
TR26-052 ell-gap, Efficient Adversaries CCC 2026, conditional-Kolmogorov worlds
(ICALP 2024), fine-grained OWF construction (JCRYPT 2025) and Fortnow's 2026 notes.
No world is unconditionally eliminated: Pessiland only IF the ell-gap closes (open);
OWF from average-case only from a strong assumption with black-box barriers;
anticheckers remain a hypothesis; the 2026 Lean VP!=VNP is explicitly NOT a Boolean
separation and the ETH/SETH refutation gives no subexponential NP algorithm. No
explicit NP-verifiable A, no gap closure, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a ground-certified
world-elimination receipt or explicit NP-verifiable A. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
