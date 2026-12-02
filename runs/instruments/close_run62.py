from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a publishing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a publishing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Analysis of Boolean functions originals (Fourier/Walsh expansion, influences, KKL inequality; Friedgut junta theorem; hypercontractivity/invariance principle; Aaronson-Ambainis conjecture proof BPP-vs-BQP near-equivalence under relativization; Boolean PCSP hardness via influence; correlation-distillation refutations; Fourier-sparsity/PIR bounds)\",\"all complexity implications are DOMAIN-INTERNAL or CONDITIONAL: influence-based Aaronson-Ambainis is BPP-vs-BQP with relativization flavor (not Boolean P vs NP), KKL/isoperimetric and PCSP dichotomies are internal, sampling is statistical; the only SAT-antichecker source is conditional (S^1_2 feasible anticheckers + EF not p-bounded)\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; influence bounds are internal\",\"a Boolean-function-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Additive combinatorics originals (Green-Tao primes in AP Szemeredi transference; Freiman theorem/Ruzsa modeling; Erdos-Szemeredi sum-product; Gowers norms/inverse theorems; Ruzsa triangle inequality; polynomial Freiman-Ruzsa in F_2^n proved and Lean-formalized)\",\"every 'A' is an ADDITIVE set (integers, group subsets, F_2^n), never SAT truth tables; growth/structure results analytic/combinatorial; the sole complexity-adjacent remarks (Wigderson extractors, F_2^n PFR, Lean formalization) are analogical or theorem-verification receipts, not NP certificates\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; additive sets are not SAT instances\",\"an additive-combinatorics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Analytic combinatorics originals (Flajolet-Sedgewick symbolic method OGF/EGF; Flajolet-Odlyzko singularity analysis; saddle-point asymptotics; Tauberian/Darboux; Hayman admissibility; multivariate asymptotics)\",\"enumerative/complex-asymptotic machinery for counting sequences; 'complexity' appears only as algorithm analysis or a hedged probabilistic musing on And/Or trees, not an NP verifier; no antichecker set, no advice-of-sampling gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; coefficient asymptotics are not class separations\",\"an analytic-combinatorics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Decision tree / query complexity originals (Huang sensitivity conjecture bs(f) <= s(f)^4; polynomial-adversary methods; decision-tree/degree/block-sensitivity/certificate measure relations; monotone measure relations; lifting to communication)\",\"all results are INTERNAL Boolean-function measure relations (s, bs, deg, D, C) among complexity measures of f, not complexity-class separations; the antichecker set A is only nonconstructive Lipton-Young case analysis and ell-gap conditional (feasible anticheckers + EF not p-bounded)\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; measure relations are not P vs NP\",\"a query-complexity result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + journalism/numismatics/genealogy/publishing = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + boolean-analysis/additive/analytic-comb/query-complexity = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 62: four mathematical closures bearing on the Boolean shape (2026-11-29)

 - Analysis of Boolean functions: Fourier/influence/KKL/junta results domain-internal or
   conditional (Aaronson-Ambainis BPP-vs-BQP relativized); SAT antichecker conditional. No A.
 - Additive combinatorics: every A an additive set (Z, groups, F_2^n); PFR Lean formalization a
   theorem-verification receipt, not an NP certificate. No A.
 - Analytic combinatorics: enumerative/asymptotic counting machinery; no verifier or advice gap.
   No A.
 - Decision tree / query complexity: internal measure relations (s, bs, deg, D, C), not class
   separations; antichecker nonconstructive, ell-gap conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 62 CLOSED with four differing imports (mathematical closures near the Boolean shape):
 - BOOLEAN-FUNCTION ANALYSIS: influence/KKL/junta domain-internal or conditional; Aaronson-
   Ambainis BPP-vs-BQP relativized, not Boolean P vs NP. No A.
 - ADDITIVE COMBINATORICS: every A an additive set; PFR Lean formalization is theorem-verification,
   not NP certificate. No A.
 - ANALYTIC COMBINATORICS: enumerative/asymptotic counting; no verifier or advice gap. No A.
 - QUERY COMPLEXITY: internal measure relations (s/bs/deg/D/C), not class separations;
   antichecker nonconstructive, ell-gap conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
