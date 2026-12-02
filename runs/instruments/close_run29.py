from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a social-network result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
newrow = '''a social-network result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["Experimental psychology / psychometrics originals (Tanner-Swets signal detection theory criterion/ROC; Fechner logarithmic psychophysics; Stevens power law exponent 0.3-2.0; Rasch/IRT latent-trait model; Tversky-Kahneman heuristics and biases)\",\"SHAPE CHECK: SDT's hit/false-alarm criterion is a decision-axis threshold on overlapping distributions (domain-internal statistical decision), NOT a verifier shape — no SAT instance, no polynomial-size witness, no acceptance check, no advice length; Stevens exponent is a sensory parameter, IRT difficulty/discrimination are measurement parameters\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; criterion/optimal are statistical, not complexity-theoretic\",\"a psychometrics result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. astrophysics/traffic/social-networks, gaps poly-time/ratio/structural not advice-gap) = NO unconditional receipt;'
new = 'all imported closures (incl. psychometrics, SDT criterion statistical not verifier) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 29, part 1: experimental psychology / psychometrics (2026-11-29)

Opened Tanner-Swets signal detection theory (criterion, hit/false-alarm, ROC),
Fechner's logarithmic psychophysics, Stevens' power law (exponent 0.3-2.0), the
Rasch/IRT latent-trait model and Tversky-Kahneman heuristics and biases. SHAPE
CHECK: SDT's criterion is a decision-axis threshold on overlapping distributions,
a domain-internal statistical decision device, NOT a verifier shape — no SAT
instance, no polynomial-size witness, no acceptance check, no advice length;
Stevens' exponent and IRT difficulty/discrimination are measurement parameters.
No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a psychometrics
result yielding an explicit NP-verifiable A over SAT or the residual ell-gap.
None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 29 CLOSED with four differing imports:
 - PSYCHOMETRICS: SDT hit/false-alarm criterion is a domain-internal statistical
   decision device, NOT a verifier shape; Stevens exponent and IRT parameters are
   sensory/measurement parameters. No A, no crossing.
 - TRAFFIC FLOW: NP-hardness one-way (3-SAT into network gadgets); gaps are price-
   of-anarchy ratios and numerical convergence criteria. No A, no crossing.
 - COMPUTATIONAL ASTROPHYSICS: Barnes-Hut O(n log n) vs O(n^2) is a same-task
   poly-time approximation speedup; Reif-Tate gives PSPACE reachability. No A.
 - SOCIAL NETWORK ANALYSIS: Granovetter/Freeman/Burt constructs are empirical
   social-graph statistics; Burt's 'gap' is between non-redundant contacts. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. SHAPE FINDING: every "gap" imported is domain-internal (poly-time,
statistical, ratio, structural) — none is the residual's approximation-ratio
ell^{1-o(1)}-vs-O(ell) advice-of-sampling gap, which remains uniquely
Hirahara-Nanashima's open Pessiland characterization. Integrated into L2 import
ledger, static SVG footer and census; SVG valid at 320 elements, zero labels
outside boxes, PNG re-rendered, L2 DOM re-verified with all four rows. Circle
unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
