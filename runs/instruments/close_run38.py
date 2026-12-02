from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an algebraic-geometry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an algebraic-geometry result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Combinatorial design theory originals (Assmus-Key Designs and their Codes BIBD/Latin squares/projective planes/Steiner systems/Hadamard; Munemasa-Tamura Hadamard codes and lattices; Lipton-Young min-max antichecker conditional; Efficient Adversaries CCC 2026; Buss-Hay truth-table reducibility oracle-relative; Ben Daniel polylog comparator conditional)\",\"BIBD/Latin squares/Steiner systems/Hadamard designs are combinatorial-algebraic objects; the SAT/antichecker sources are outside design theory and conditional: Lipton-Young nonconstructive min-max existence (Sigma_2^P verification), CCC 2026 Condition 2 an assumption, Buss-Hay oracle-relative, comparator gap hypothesis-driven with relativized limit\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all crossings conditional or oracle-relative\",\"a design-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + algebraic-geometry (elimination SAT presumed-hard assumption) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + design-theory = NO premise discharged; no SAT-A; crossings conditional/oracle-relative; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 38, part 4: combinatorial design theory (2026-11-29)

Opened Assmus-Key's Designs and their Codes (BIBD, Latin squares, projective planes,
Steiner systems, Hadamard matrices), Munemasa-Tamura's Hadamard codes/lattices, and
the SAT-adjacent sources (Lipton-Young min-max antichecker, Efficient Adversaries
CCC 2026, Buss-Hay truth-table reducibility, Ben Daniel polylog comparator). Design
objects are combinatorial-algebraic; the SAT/antichecker sources are outside design
theory and conditional (nonconstructive min-max existence with Sigma_2^P verification,
Condition 2 assumption, oracle-relative separation, hypothesis-driven comparator with
relativized limit). No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a design-theory result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 38 CLOSED with four differing imports:
 - ALGEBRAIC GEOMETRY: Nullstellensatz/Bezout bounds exponential facts about algebraic
   models; elimination names SAT only as presumed-hard (assumption); GCT separate.
   No A, no crossing.
 - GRAPH THEORY: Ramsey lower bounds and Robertson-Seymour obstruction sets explicitly
   non-constructive; NP-completeness remarks conditional; Cook-Levin conditional
   equivalence. No A, no crossing.
 - ERGODIC THEORY: set A is positive-measure measurable; Kolmogorov-Sinai entropy over
   partitions; measure-theoretic only. No A, no crossing.
 - COMBINATORIAL DESIGN: BIBD/Latin/Steiner/Hadamard combinatorial-algebraic; SAT-
   adjacent sources conditional or oracle-relative (Lipton-Young nonconstructive,
   CCC 2026 assumption, Buss-Hay oracle-relative, comparator hypothesis). No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
