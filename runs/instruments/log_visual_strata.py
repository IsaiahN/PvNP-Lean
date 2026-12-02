from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

VISUAL UPDATE (user cadence correction, 30 Nov 2026) - p_np_venn.html panel 1c added: "The cadence corrected — strata, not rungs".
 - The seals are the delimiters; the rungs between two seals are ONE stratum with one ground.
 - STRATUM A: ground EXPSPACE = NEXPSPACE (sealed teal); interior NEXP, EXP as time rungs with no seal.
 - STRATUM B: ground PSPACE = NPSPACE (sealed teal); interior PH, NP, P, NL, L and polyL as rungs, one ground.
 - STRATUM C: suspected ground L = NL ? (dashed amber, NOT certified). Fig 6 :27 — depth and absence look
   the same from inside the frame; dashed = filter, not verdict.
 - Arrows between strata: "settled seal becomes atom for next stratum" (Fig 12 :103-104, Fig 4 :33-36).
 - Each stratum's GM + Ground shown as a G on its container; rungs are seats, not strata.
 - Re-rendered and inspected p_np_venn_spine_opened.png. No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
