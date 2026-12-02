from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an optics/photonics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an optics/photonics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Legal philosophy / jurisprudence originals (legal positivism rule of recognition; natural law Fuller eight principles; Kelsen pure theory basic norm; Dworkin law as integrity fit/justification; Austin command theory; legal realism indeterminacy; Hart-Fuller 1958 debate)\",\"normative/descriptive jurisprudence on legal validity, normativity and interpretation; legal-realism indeterminacy is underdetermination of judicial outcomes, not computational hardness; no SAT truth tables, verifier or ell-gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; computation absent from the closure\",\"a legal-philosophy result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + optics/photonics = NO premise discharged; analog speedups conditional; no SAT-A; no receipt;'
new = 'all closures + optics/legal-philosophy = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 39, part 4: legal philosophy / jurisprudence (2026-11-29)

Opened legal positivism (rule of recognition), natural law (Fuller's eight
principles), Kelsen's pure theory (basic norm), Dworkin's law as integrity, Austin's
command theory, legal realism and the Hart-Fuller 1958 debate. These are normative/
descriptive jurisprudence on legal validity, normativity and interpretation; legal-
realism indeterminacy is underdetermination of judicial outcomes, not computational
hardness. No SAT truth tables, no verifier, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a legal-philosophy
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
