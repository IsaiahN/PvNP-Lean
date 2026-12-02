from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 143 - THE FRAME TRANSFORM NEEDS A POSE (2026-11-29)
Fig 1's frame-transform line is mined as rooms. Governing lines re-opened verbatim:
 - Fig 1 :79-82 "F / the frame transform: The map between allocentric and egocentric at one scale.
   Distinct from T_A and T_E, which run between scales. Cannot be run without a pose."
 - Fig 1 :68-78 "T_A going up: Abstraction. Detail is thrown away... T_E coming back: Concretisation...
   R_T the round trip: The gap between what was sent up and what came back down... Measures what the
   coarser description cannot hold."
Derived SHAPE: a transform between frames of reference at the same scale is not a free relabeling — it
requires a pose (a standpoint relating the two), and it is distinct from abstraction/concretisation,
which run between scales. Test where such transforms are attempted without a pose, or where a scale
transform is mistaken for a frame transform. Four differing rooms (census-clean):
 - allocentric vs egocentric spatial navigation (world-centered vs self-centered maps and the pose that links them);
 - reference frames in physics and coordinate transforms (a frame change needing an origin/orientation);
 - pose estimation and viewpoint transformation in robotics/computer vision (camera-to-world without known pose);
 - perspective-taking and theory of mind (moving between another's frame and one's own requires a standpoint).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 143 stamped')
