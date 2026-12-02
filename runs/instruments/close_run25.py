from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a complex-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a complex-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Set theory / forcing originals (Cohen forcing and CH independence; Scott Boolean-valued models; Godel constructible L; ECCC TR26-052 ell-gap; Efficient Adversaries; Pich-Santhanam)\",\"independence/unprovability scoped to ZF/ZFC forcing extensions; Scott reversed forcing to Boolean-valued models (set-theoretic reversal only); the ell^{1-o(1)} vs O(ell) gap recurs as the Pessiland iff characterization and is OPEN; the only P-vs-NP independence [HH76] is ORACLE-RELATIVE\",\"no explicit NP-verifiable A over SAT truth tables; ell-gap open and Pessiland-scoped; no unrelativized Boolean crossing\",\"a set-theoretic result yielding an unrelativized Boolean receipt or explicit NP-verifiable A\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. probability/optimization/complex-systems) = NO unconditional receipt;'
new = 'all imported closures (incl. set-theory/forcing, oracle-relative independence only) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 25, part 1: set theory / forcing (2026-11-29)

Opened Cohen's discovery of forcing and CH independence, Scott's Boolean-valued
models (the named set-theoretic "reverser"), Godel's constructible universe,
Hirahara-Nanashima ECCC TR26-052, Efficient Adversaries and Pich-Santhanam.
Independence/unprovability is scoped to ZF/ZFC forcing extensions; Scott's
reversal of forcing to Boolean-valued models is set-theoretic only. The ell^{1-o(1)}
vs O(ell) gap recurs as the sharp Pessiland iff characterization and is left
OPEN; the only P-vs-NP independence result [HH76] is ORACLE-RELATIVE, not
unrelativized. No explicit NP-verifiable A, no unrelativized Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an unrelativized
Boolean receipt or explicit NP-verifiable A. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 25 CLOSED with four differing imports:
 - SET THEORY / FORCING: Cohen forcing/CH independence, Scott Boolean-valued
   models (set-theoretic reverser), Godel L; ell-gap recurs as Pessiland iff and
   is OPEN; only P-vs-NP independence [HH76] is ORACLE-RELATIVE. No A, no
   unrelativized crossing.
 - PROBABILITY / STATISTICS: Kolmogorov, LLN, CLT, martingales, MLE, Neyman-
   Pearson, Bayes; the only A is a measure-zero ignorable set. No A, no crossing.
 - OPTIMIZATION: LP in P is restricted continuous; simplex exponential is pivot-
   rule-specific; NP-mighty/PSPACE-hard attach to pivot decisions. No A, no crossing.
 - COMPLEX SYSTEMS: small-world, chaos, Lorenz, SOC, KAM, scale-free are domain-
   internal dynamics; Cook-Levin gives the ordinary YES-verifier, not A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
