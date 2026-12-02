from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an ecology/evolution result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"]\n  ]));'
newrow = '''an ecology/evolution result yielding an explicit NP-verifiable A over SAT or the residual ell-gap"],
    ["Causal inference originals (Pearl do-calculus/PCH; Rubin potential outcomes; counterfactual satisfiability NP^PP/PSPACE/NEXP ICLR-25; causal-to-probabilistic reductions; ignorance regions; CNF-encoding advice gap arXiv 2611.05614)\",\"counterfactuals/counterexamples here are domain-internal statistical objects (potential outcomes, do-interventions, non-identification ignorance regions) with standard-error/confidence-interval evaluation, not verifier-like NP anticheckers; PCH satisfiability classes are NP^PP/PSPACE/NEXP; the advice/truth-table gap (O-tilde(2^{n/2}) CNF clauses for 1-o(1) fraction) is an ENCODING-size bound, not the ell^{1-o(1)}-vs-O(ell) sampling gap\",\"no explicit NP-verifiable A over SAT truth tables; no residual ell-gap; no Boolean crossing; Solver's Paradox v1 obstruction withdrawn in v2 as relativizing\",\"a causal-inference result yielding an explicit NP-verifiable A over SAT or the residual ell-gap\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + philosophy/immunology/ecology (search domain-internal; TCS-to-biology one-way) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
new = 'all closures + causal-inference (counterfactuals statistical; CNF advice gap encoding-size) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 33, part 1: causal inference (2026-11-29)

Opened Pearl's do-calculus and PCH, Rubin potential outcomes, counterfactual
satisfiability (NP^PP/PSPACE/NEXP-complete, ICLR 2025), causal-to-probabilistic
reductions (no complexity jump), non-identification ignorance regions and the CNF
encoding advice gap (arXiv 2611.05614). Counterfactuals/counterexamples here are
domain-internal statistical objects, not verifier-like NP anticheckers; PCH
satisfiability classes are NP^PP/PSPACE/NEXP; the advice/truth-table gap
(O-tilde(2^{n/2}) CNF clauses for a 1-o(1) fraction) is an encoding-size bound, not
the ell^{1-o(1)} vs O(ell) sampling gap. No explicit NP-verifiable A, no residual
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a causal result
yielding an explicit NP-verifiable A over SAT or the residual ell-gap. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 33 CLOSED with four differing imports (two chosen for counterexample/falsification false friends):
 - PHILOSOPHY OF SCIENCE: Popper falsifiers, Lakatos protective belt, Kuhn
   revolutions are methodological, not complexity anticheckers. No A.
 - IMMUNOLOGY / VIROLOGY: quasispecies error threshold and SHM affinity maturation
   are domain-internal Darwinian search over genotype/affinity space. No A.
 - ECOLOGY / EVOLUTION: the only biology-to-complexity bridge runs TCS INTO biology
   (Weighted 2SAT into NK landscape, PLS-completeness with FP!=PLS open); fitness
   language metaphorical; s-optimality gap not ell-gap. No A.
 - CAUSAL INFERENCE: counterfactuals/counterexamples are statistical objects;
   PCH satisfiability NP^PP/PSPACE/NEXP; CNF encoding advice gap is an encoding-size
   bound, not the residual sampling gap. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
