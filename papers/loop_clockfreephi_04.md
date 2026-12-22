# Clock-free Phi increment 04: slice-4 product crossing banked, kernel-timeout crash pinpointed and restructured

Slice outcome (serialized, pass-alone after restructuring):
PhiSlice4 as found in the tree (cumulative through the original
monolithic `prod_cross_d7`, delta lines 3682-3833 over the banked
slice-3 prefix, banked file byte-identical to PhiSlice3) does NOT
pass alone: in a quiet window (atomic check-then-build, no other
lake/lean process) it fails EXIT=1 with
`(kernel) deterministic timeout` at `prod_cross_d7` (line 3769).
All earlier delta declarations kernel-check fine, so the crash
declaration is `prod_cross_d7` itself.

Bisect (serialized builds only, one at a time): splitting the
monolith into `prod_cross_d7_PhiRec` / numeric PhiPsi/Bnd
equalities / tmCost / assembly localized the timeout to the
PhiRec block; splitting that into step/LB/altQ<LB pieces localized
it to the step lemma; term-mode rewrite localized it further to
the comp equation
`PhiStep (PhiRec 24) 24 crossCode 0 = ... + PhiStep (PhiRec 24) 24 (precTower 7) (out0Val sqCode2 0 25)`
proved by `rfl`/`rw [PhiStep_comp]`: kernel defeq explodes
unfolding `PhiStep` at the concrete `prev := PhiRec 24`,
`crossCode`, `precTower 7`. Probe (EXIT=0, 29s) confirmed the
trigger: stating the equation with the syntactically matching
fuel `(24 + 1)` instead of the literal `25` removes the deep
literal mismatch that forced kernel unfolding (a literal
mismatch inside `PhiStep (PhiRec 24) 24 (precTower 7) (out0Val ..)`
makes the kernel unfold the match instead of congruent
literal reduction). Fix (lemma restructuring only, no
maxRecDepth/maxHeartbeats escalation): standalone
`prod_cross_hout` (fuel `(24 + 1)`), `crossCode_eq` (delta rfl),
`prod_cross_comp_eq` built from `congrArg` + generic
`PhiStep_comp` instantiation (opaque constants, no unfolding of
PhiStep at concrete code), `prod_cross_step` as a term-mode calc
(`Nat.le_add_left`, `congrArg`, `Eq.trans` with `PhiRec_succ`),
plus standalone `prod_cross_LB`, `prod_cross_altLB`,
`prod_cross_d7_PhiRec`, `altQ7_eq`, `crossCode_sqrt25/5`,
`crossCode_erank/fFac/rankR/rankP`, `crossCode_PhiPsi_eq`
(= 52428800), `crossCode_Bnd_eq` (= 409600),
`prod_cross_d7_Phi`, `prod_cross_d7_tmCost`, and the original
statement `prod_cross_d7 : altQ 7 < Phi 25 crossCode 0 /\ tmCost
(fun _ => false) 25 crossCode 0 = (25, 0)` preserved verbatim.
Result: EXIT=0 serialized (26s; a kernel-timeout declaration
burns ~4m46s of deterministic budget, green builds of the
3872-line file take ~26-29s).

Crash/memory diagnosis (final for this segment): the slice-4
failure is NOT memory contention — it reproduces deterministically
alone in a quiet window as a kernel deterministic timeout in one
declaration's defeq. The earlier whole-file memory crashes under
concurrent builds remain user-reported context (multiple rooms'
2GB+ lean processes do contend; quiet-window protocol kept
throughout), but the segment past slice 3 contained a genuine
kernel-unfolding blowup in `prod_cross_d7`, now restructured
away. Serialized protocol stands: one build at a time, quiet
window check inside the building shell, slices only.

Banked: the restructured delta (187 lines) appended to
lean/ClockFreePhiShadow.lean (3872 lines), rebuilt alone EXIT=0
after banking. Scratch PhiSlice2/3/4(+b-g)/Probe deleted from the
tree (backup in temp phi-salvage, including PhiSlice4g).

Next: persistence tail (PhiSlice5 candidate prepped on this
prefix: three_d_add_four_le_altQ, sq1/sq0/prod straight
persistence, precChain, Phi_rfindNest_le), then the rfindNest
product closed-component crossings + axiom prints (PhiSlice6
candidate).

No claim change: clock-free Phi unification remains open until
the persistence tail is banked; persistence UNKNOWN both clocks
from the banked prefix alone (the prod_cross_d7 crossing above
is at the single point d = 7, fuel 25); minimum stays 7. No
filler claim, no P=NP or P-neq-NP claim.
