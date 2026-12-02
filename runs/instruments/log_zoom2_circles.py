from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

VISUAL CORRECTION 6 (user, 30 Nov 2026): zoom 2 rebuilt to match zoom 1's circle language.
 - User: "in zoom 2, you are missing P and NP and NL as actual circles. you keep adding boxes instead"
   and "compared to zoom 1, it makes np p and nl look like they disappeared." Also: "move [the note
   block] off to the side like a sidebar" and "this [TIME AXIS box] may not even be needed."
 - Zoom 2 now draws NP, P, NL as concentric blue-dashed ellipses (time rungs), L as a blue ellipse,
   polyL / DSPACE(log^3 n) / DSPACE(log^2 n) as grey ellipses (space rungs), PSPACE seal teal,
   suspected L=NL boundary amber dashed. No rung boxes remain.
 - The explanatory notes moved into a sidebar beside the SVG; the TIME AXIS box was removed.
 - Caption states radii across the two kinds assert no containment; within a chain containment is proved.
 - Stratum C symmetry label kept: DSPACE(log n) = NSPACE(log n) ?
 - Re-rendered and inspected p_np_venn_spine_opened.png. No P=NP or P!=NP claim.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
