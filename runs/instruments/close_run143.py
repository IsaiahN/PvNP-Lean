from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a discoverability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Allocentric egocentric spatial navigation originals (Tolman 1948 cognitive maps comprehensive map survives starting position change strip map observer route anchored; Wang Knierim 2020 6 parameters x y z yaw pitch roll 3D pose allocentric self location apparent allocentric head direction center actually egocentric distal landmark; Nature 2025 allocentric egocentric coexist medial entorhinal reciprocal transformations gated head direction conjunctive HD center bearing cells difficult dissociate symmetric arenas; conversational orientation 2509.18200 egocentric on my right to allocentric N E S W three steps extract relations map coordinates absolute directions infer user orientation; retrosplenial gating PMC10403145 arbitrary start unseen goal needs allocentric position affine rotation size translation hierarchical abstraction size versus frame; Bicanski Burgess 2018 head gaze direction gain rotates egocentric allocentric imagery re instantiates head direction PRo HDC)',
        'pose rigid body state SE3 translation plus yaw pitch roll head direction angular gain turns egocentric bearing world direction without pose no unique allocation rotation translation ambiguity strip map same firing infinitely many position heading pairs reversers observer anchored map posed allocentric pose re instantiated from transform imagery scale breadth strip comprehensive grid spacing affine size mistaken frame',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; navigation filters',
        'a spatial-frame result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Physics reference frames originals (SEP hole argument passive general covariance not active arbitrary redistributions fail solutionhood indeterminism unobservable facts; Einstein philosophy 1915 point coincidences reference system signifies nothing real 1905 two fold arbitrariness inertial frame plus light signal convention; Pooley 1506.03512 general covariance no physical content style formulating even background dependent SR diffeo invariant; active passive supplement y equals 2x passive one field new description zero stays active new field zero moves origin scale decides transform; gauge supplement physical issue not mathematics verifiability determinism inertial frames SEP three free particles non coplanar straight mutually proportional distances one cannot fix frame; conventionality simultaneity Reichenbach epsilon in 0 1 standard synchrony half unsettled Rynasiewicz; frame dragging arXiv 1603.04303 Lense Thirring precession locally inertial frames dragged measurable gyroscope weak field omega 1 over r cubed versus Kerr)',
        'pose invariant spatiotemporal coincidences plus synchrony congruence convention inertial frame origin orientation time scale fixed three non coplanar particles hole argument relabeling indeterminism gauge versus real physical not mathematical reversers covariance no content relabel everything observer fixed frame circular scale approximation confused frame weak field versus Kerr',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; gauge orbit analogy filter',
        'a physics-reference-frame result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Pose estimation originals (Blind PnP 2007.14628 pose correspondences coupled pose easy given correspondences vice versa prior work assumes noisy correspondences good pose prior small problem; PnP star 2610.31797 certifiable globally optimal convex relaxation exact moderate noise certifiable means relaxation optimality not NP verification; convex relaxations pose graph 1801.02112 no initial guess multi robot recovery localization failure; monocular hand eye 2005.08298 fusion needs relative pose unobservable scale bounded noise certified known unknown scale; Horaud Dornaika 1995 AX XB canonical frame transform equation unknown X pose; LRBO 2311.01335 robot base external anchor no calibration objects pinned reference; dual quaternion 2209.07870 solution set complete description zero subproblem rotationwise noiseless many poses; SteinPnP 2611.15437 multimodal pose posterior alternative hypotheses SVI misses clusters)',
        'bootstrap transform needs pose pose needs correspondences transform supplies exit import pinned anchor LRBO convex no initial guess bounded noise prior reversers circular self bootstrap pose initialized transform degenerate solution set many poses scale pose confusion unobservable global scale resized map viewpoint certifiable convex relaxation not NP verification',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certifiable not Boolean NP',
        'a pose-estimation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Perspective taking originals (SEP folk psychology simulation Gordon egocentric shift rerecentring egocentric map other referent first person I offline quarantined simulation projection own results understand only oneself Wimmer Perner false belief; Keysar 2003 adults reflectively distinguish beliefs yet routine deployment fails reached hidden object director ignorant; Camerer 1989 curse knowledge better informed cannot ignore private information more information not always better; spatial egocentric allocentric children 2020 egocentric own position point view allocentric landmarks tasks dissociate anchor explicit position orientation; rTPJ ALE 2015 posterior typical ToM anterior attentional fractionated shift not single operation; empathy review 2021 cognitive understanding versus affective indirectly feeling affective alone no standpoint intensify projection; psychological distance 2008 negotiation 91 percent distant perspective logrolling versus 50 near construal omits incidental detail same egocentric origin coarser; AutoToM 2502.15676 query guided hypothesis sampling pose reverse engineered from desired belief circular)',
        'pose offline decoupled standpoint other becomes I own online quarantined failure identity map other belief populated own contents reversers egocentric projection pose inferred desired belief query guided inverse inference coarser abstraction mistaken frame entry',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ToM analogies filters',
        'a perspective-taking result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'could this have been reached with the library as it stood is decidable before search, returns a shape not a name, unreachable is a verdict but silence is not; conditional A only under NC1/feasible anticheckers'
new = 'could this have been reached with the library as it stood is decidable before search, returns a shape not a name, unreachable is a verdict but silence is not; + spatial-navigation/reference-frame/pose-estimation/perspective-taking: the frame transform needs a pose and cannot self-bootstrap, distinct from a between-scales change; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 143: the frame transform needs a pose (WATSON derived) (2026-11-29)
Fig 1 :79-82 mined: the allocentric-egocentric map at one scale cannot be run without a pose and is
distinct from the between-scales round trip. Four differing rooms all close negative.
 - Spatial navigation: the pose is a 6-DOF SE(3) state with head direction as angular gain; without it
   an egocentric bearing has no world interpretation and the map collapses to a viewpoint-locked strip.
 - Physics: the pose is invariant coincidences plus a synchrony convention; covariance alone has no
   physical content and gauge vs real change is decided physically, not formally.
 - Pose estimation: the bootstrap loop — transform needs pose, pose needs correspondences; exit is an
   imported pinned anchor. "Certifiable" means convex-relaxation optimality, not Boolean NP verification.
 - Perspective-taking: the pose is an off-line recentred standpoint; egocentric projection collapses
   the transform to identity.
Derived: a frame change needs an anchored standpoint from outside the pair; it cannot self-bootstrap and
is not a scale change. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 143 CLOSED with four WATSON-derived frame-transform rooms (spatial navigation / physics reference frames / pose estimation / perspective taking):
  - SPATIAL NAVIGATION: the pose is the observer's rigid-body state in SE(3) (position + yaw/pitch/roll), with
    head direction as the angular gain converting egocentric bearing to a compass direction. Without it, rotation
    and translation are ambiguous and the same firing pattern fits infinitely many position/heading pairs — the
    claimed allocentric map collapses to Tolman's viewpoint-locked strip map. Reversers observer-anchored map,
    pose re-instantiated from the transform (imagery via PRo to HDC), scale/breadth mistaken for frame.
  - PHYSICS: the pose is invariant spatiotemporal coincidences plus a synchrony/congruence convention (Einstein's
    two-fold arbitrariness); an inertial frame needs three non-coplanar free particles. The hole argument shows
    passive relabeling is not active field-spreading; "whether a transformation is a gauge transformation cannot
    merely be decided by the mathematics." Reversers covariance with no physical content, observer-fixed frame
    (rods/clocks are themselves solutions), scale change mistaken for frame (weak-field vs exact Kerr).
  - POSE ESTIMATION: the bootstrap — pose is easy given correspondences and vice versa; prior work assumes a good
    pose prior. Exit is an import: the robot base as pinned anchor (LRBO), convex relaxations without initial guess,
    bounded-noise prior. Reversers circular self-bootstrapping, degenerate solution sets, unobservable global scale.
    "Certifiable" certifies convex-relaxation global optimality under bounded noise, not Boolean NP verification.
  - PERSPECTIVE TAKING: the pose is an off-line recentred standpoint in which another becomes the referent of "I",
    with one's on-line here-and-now quarantined (Gordon). Reflective knowledge coexists with egocentric use (Keysar).
    Reversers egocentric projection (identity map), pose reverse-engineered from the desired belief (query-guided
    inverse inference), coarser construal mistaken for entering the other's frame.
Derived: a frame change needs an anchored standpoint from outside the pair; it cannot self-bootstrap and is distinct
from a between-scales change. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
