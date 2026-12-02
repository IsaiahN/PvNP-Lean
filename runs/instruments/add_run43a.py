from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a writing-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a writing-systems result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Anthropology originals (Geertz interpretive culture webs of significance; Levi-Strauss structuralism myth/kinship structures; Boas four-field subdivision; human evolution paleontology/genetics; kinship theory; ethnography participant observation; material culture)\",\"cultural anthropology is interpretive (search for meaning, not law); Levi-Strauss 'structures' are mythic/kinship structures, not verifier circuits; physical anthropology and ethnography are empirical/qualitative; no verifier, no sampling gap\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; apparent bridges metaphorical/categorical\",\"an anthropology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + writing-systems(frontier sources) = NO premise discharged; antichecker route BARRIER documented; no SAT-A; no receipt;'
new = 'all closures + anthropology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 43, part 1: anthropology (2026-11-29)

Opened Geertz's interpretive anthropology, Levi-Strauss's structuralism, Boas's
four-field subdivision, human evolution, kinship theory, ethnography and material
culture. Cultural anthropology is interpretive (search for meaning, not law);
Levi-Strauss's "structures" are mythic/kinship structures, not verifier circuits;
physical anthropology and ethnography are empirical/qualitative. Apparent bridges
("webs of significance," "structures," four-field unification) are metaphorical/
categorical, not reductions. No explicit NP-verifiable A, no ell-gap, no Boolean
crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an anthropology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
