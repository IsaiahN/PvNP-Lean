from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

VISUAL UPDATE (user request, 30 Nov 2026) - the nested spine was incomplete and has been opened:
 - User: "hidden things don't exist to me" — the structure must be visible to be reason-able. The map is
   outside all frames, so it can show a seat that the actors inside that stratum cannot see.
 - p_np_venn.html: added panel "1b · ZOOM 2 — the bottom of the spine, opened (what was missing)". The old
   spine jumped from L directly to PSPACE. The opened panel now draws the strictly increasing log stack:
   L = DSPACE(log n) ⊂ L² = DSPACE(log² n) ⊂ L³ ⊂ ... ⊂ polyL ⊂ PSPACE = NPSPACE ⊂ EXPSPACE = NEXPSPACE.
 - Marking convention: thick teal border = sealed unit (D=N: PSPACE=NPSPACE, EXPSPACE=NEXPSPACE); red dashed
   = open seam (L=NL?, Savitch log n → log² n lands in the NEXT unit); small G = each band has its own
   GM and Ground, hidden from its own actors. Time axis inside PSPACE (L⊆NL⊆P⊆NP⊆PH) has NO seal; P⊊EXP
   proved, EXP vs NEXP open. NL=coNL is a complement seal, not a determinism seal.
 - Savitch's transform is the same at every scale; the difference is whether the scale can absorb its
   round-trip gap (Fig 4 :27-32). Polynomial and exponential families can; log cannot (log² ≠ log).
 - literature_graph.html L2 index now links to the visual. Rendered and inspected: p_np_venn_spine_opened.png.
 - No P=NP or P!=NP claim. Sealings are space-axis facts; the time axis stays open at every scale.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
