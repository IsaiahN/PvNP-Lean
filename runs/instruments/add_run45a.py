from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an entomology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an entomology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Archival science / museology originals (respect des fonds provenance principle; Dutch Manual/Jenkinson/Schellenberg appraisal; ISAD(G) multilevel description; museum registration/accessioning; conservation reversibility; OAIS ISO 14721:2025 SIP/AIP/DIP)\",\"archival arrangement/description/documentation frameworks; OAIS Preservation Description Information includes provenance and checksums as AUTHENTICITY METADATA, never NP verifiers over SAT; provenance is custodial chain-of-custody, appraisal is record-value judgement; conservation reversibility is physical, not logical\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; checks are authenticity metadata\",\"an archival/museology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + mycology/entomology(ACO heuristic) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + archival/museology = NO premise discharged; OAIS checksums authenticity metadata; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 45, part 3: archival science / museology (2026-11-29)

Opened respect des fonds/provenance, the Dutch Manual/Jenkinson/Schellenberg appraisal
tradition, ISAD(G) multilevel description, museum registration, conservation and the
OAIS reference model (ISO 14721:2025). These are archival arrangement, description and
documentation frameworks; OAIS Preservation Description Information includes provenance
and checksums as authenticity metadata, never as NP verifiers over SAT; provenance is
custodial chain-of-custody, appraisal is record-value judgement, and conservation
reversibility is physical, not logical. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an archival result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
