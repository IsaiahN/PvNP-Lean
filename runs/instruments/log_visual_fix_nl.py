from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

VISUAL FIX (user caught two omissions, 30 Nov 2026):
 - NL was drawn but unlabelled in ZOOM 1b (the rx=120 band). It is now labelled "NL = NSPACE(log n) — is it L ?"
   in red, placed correctly between L (inner) and L² (outer), with its own table row: directed reachability is
   NL-complete; NL ⊆ L² proved by Savitch; L = NL open. Caption corrected: red band = open seam.
 - GM/Ground markers were only in ZOOM 1b. They are now on the main nested spine too: seven G seats following
   the outer boundary, with the note "every band has its own GM + Ground; actors inside that band cannot see
   it (the map is outside all frames)." Re-rendered and inspected p_np_venn_spine_opened.png.
 - User principle recorded: "hidden things don't exist to me" — the map must show what the lineage relies on.
"""
p.write_text(s, encoding='utf-8')
print('record appended')
