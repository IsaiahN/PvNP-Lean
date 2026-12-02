from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

VISUAL FIX 2 (user, 30 Nov 2026): GM/Ground markers are now on EVERY rung, not scattered on the outer edge.
 - Main nested spine: 8 G markers, one per rung (EXPSPACE, NEXP, EXP, PSPACE, NP, P, NL, L), aligned at the
   centre line. Note: "one GM + Ground per rung (8 rungs); actors inside that rung cannot see it."
 - ZOOM 2: one G per space band (PSPACE, polyL, L^3, L^2, NL, L) plus an explicit TIME AXIS — NO SEAL strip
   restoring NP, P, NL, L, each with its own G. L and NL are marked as sitting on both axes.
 - User: "the gm ground markers need to be on every rung right? also in zoom 2 you have removed np, p, l and nl."
   Principle: hidden things must be visible in the map; every stratum has its own GM and Ground.
 - Re-rendered and inspected p_np_venn_spine_opened.png. No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
