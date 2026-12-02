from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a decision-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a decision-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Epidemiology / mathematical biology originals (Kermack-McKendrick SIR; Lotka-Volterra predator-prey; basic reproduction number R0; next-generation spectral radius; SEIR-V wastewater models; Kendall pandemic threshold)\",\"continuous ODE/PDE/integral compartment dynamics, spectral radii and threshold parameters; 'complexity' and identifiability mean parametric/structural modeling difficulty, not computational hardness; R0 threshold non-uniqueness is a mathematical caution\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; no discrete complexity objects\",\"an epidemiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. belief-revision/computational-law/decision-theory, PH-level and oracle-relative only) = NO unconditional receipt;'
new = 'all imported closures (incl. belief-revision/computational-law/decision-theory/epidemiology, PH-level and oracle-relative only) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 26, part 3: epidemiology / mathematical biology (2026-11-29)

Opened Kermack-McKendrick SIR theory, Lotka-Volterra predator-prey, basic
reproduction number R0, next-generation spectral radius, SEIR-V wastewater models
and Kendall's pandemic threshold theorem. These are continuous ODE/PDE/integral
compartment dynamics, spectral radii and threshold parameters; 'complexity' and
identifiability mean parametric/structural modeling difficulty, not computational
hardness; R0 threshold non-uniqueness is a mathematical caution. No explicit NP-
verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 26 CLOSED with four differing imports:
 - BELIEF REVISION / NONMONOTONIC: AGM, Reiter default logic (Sigma_2^P),
   circumscription (Pi_2^P), Dung argumentation; epistemic reinstatement is not a
   complexity reverser; Karp-Lipton NP subset P/poly implies PH = Sigma_2 conditional.
 - DECISION THEORY: vNM/Savage utility, Allais/Ellsberg paradoxes, prospect theory;
   preference inconsistencies are not verifiers; info-gap is not the ell-gap. No A.
 - EPIDEMIOLOGY: SIR, Lotka-Volterra, R0, SEIR, Kendall; continuous compartment
   dynamics; 'complexity' means parametric modeling difficulty. No A, no crossing.
 - COMPUTATIONAL LAW: SAT/SMT/ASP backends; NP-hardness of argumentation hedged;
   formal-system-scoped, refuses universal verdict; Buss-Hay oracle-relative. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
