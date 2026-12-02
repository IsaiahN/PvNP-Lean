from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 118 - REACHABILITY IN A WEB, NOT A SPINE (2026-11-29)
User correction applied to run 117: crossings are inward/outward between frames in a web, never
upward/downward in a rank hierarchy. Rank language removed from HTML rows and the run-117 record.
Re-census of residual in effect terms: we keep importing frames whose certificates are local; the
question is now how one frame reaches another when there is NO top and NO rank, and what it means
for reach to fall. Governing lines re-opened verbatim:
 - Fig 13 :4 "There is no order of rank here. The two kinds are in lockstep, a crossing is a change
   of role rather than a step upward" — GOVERNING: web, not spine.
 - Fig 8 :27-31 "Which is why some unreachability is depth and some is genuine absence, and from
   inside the frame the two look the same... Which makes reachability two questions, not one. The
   instruments are opposed." inward: representation adequate? outward: does another frame hold it?
 - Fig 8 :42-46 "What is recorded only grows. What is reachable is derived, and it can fall. A
   refutation adds a term that refuses; it removes nothing, and the reach falls because something
   was added rather than because anything was deleted... the closure and the reach are two
   quantities: one monotone, one not."
 - Fig 6 :21-23 "MINT composes inside the closure and can never add an atom... IMPORT adds an atom,
   and the added atom is what expands the closure. No frame escapes its own closure. The bound
   moves only on contact with a frame whose closure differs."
Derived SHAPE: a frame's reach is not a position in a hierarchy but adjacency in a web; reach can
FALL when a refuting term is added even while the record grows; selection constraints change at each
membrane, so what crosses differs per stratum; and from inside a frame, depth (unfound) and genuine
absence look identical. Test this shape in four differing closures:
 - percolation and connectivity thresholds (statistical physics): is there a path at all? a giant
   component appears at a threshold; from inside a finite cluster it looks like the infinite one;
   occupation probability is the changing selection constraint.
 - graph reachability and network science (small-world, six degrees, connected components, graph
   diameter): adjacency without rank; reach as existence of a path; edge removal makes reach fall.
 - sheaf theory, local-to-global gluing and cohomology obstruction (mathematics): local sections on
   patches glue to a global section only when overlap compatibility holds; the obstruction to gluing
   is invisible from inside one patch; changing constraints at each overlap.
 - belief revision and nonmonotonic logic (AGM, truth maintenance, defeasible reasoning): the record
   grows but reachable conclusions fall when a refuting belief is added; reach is derived, not stored.
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth
tables, realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 118 stamped')
