import SlotIIAtom

/-!
# Squared-clock empty-bound shadow: refutation of the conjectured
# linear empty bound, a corrected universal rank bound, and finite
# gap points at clockSq1 K=64 and clockSq0 K=16 (design/shadow only)

Attribution: `codeSize`, `pumpCode`, `evalB`/`costB`, the generated
code table (`codesUpTo` with completeness), the clock definitions
and the table-lift lemmas below are replayed from
`CombinedClockShadow.lean` (combinedclock_01 room, READ ONLY there,
not imported here), following its own attribution to
`CandidateAttainShadow.lean`. This file stands alone against
`SlotIIAtom`. New material in this file: the `rank` measure and the
universal query bound, the counterexample to the combined
room's conjectured empty bound
`q <= s + x + 2*floor(sqrt(x+1)) + 2`, the finite gap points
`(64,22)` at `clockSq1` and `(16,9)` at `clockSq0`, and (loop
sqbound_02) the square-root base bound `psi_bound` with its
prec-iteration lemma, plus threshold-oracle gadget families
`gadget2b_family_sq1/sq0` attaining about `k^2/2` queries at
infinitely many squared clock values k = a^2+a+2 (kernel), and
(loop sqbound_03) empty-oracle collapse lemmas for nested
`rfind' query` forms (`empty_comp_right_rfind_query`,
`empty_rfind_comp_right_eval`, `empty_rfind_comp_left_eval`)
plus a native long-search witness `empty_hitting_long`
refuting an `O(sqrt x)` hitting-time bound, and (loop
sqbound_04) a `hitDepth` measure with first triangular/square
existence lemmas and depth-1 step-bound corollaries
(`exists_first_triangular/square`,
`empty_rfind_comp_right/left_steps`), and (loop sqbound_05)
the empty value-range bound `vBoundU` with
`eval_empty_output_le_vBoundU`, (loop sqbound_06) the
pair simultaneous-zero instance `cf4` with
`empty_rfind_cf4_eval` (fourth-power hitting, kernel), and
(loop sqbound_07) prec rounds / nested rfind' triangular
composition lemmas (`prec_right_query_empty`,
`rfind_prec_right_query_empty`,
`empty_rfind_comp_rfind_prec_eval`) with a kernel-structured
proof of `empty_hitting_long`, and (loop sqbound_08) the
coordinate representation lemma `eval_value_determined` for
straight-line (prec/rfind'-free) codes via iterated unpair
paths (`pathVal`, `coordDepth`, `straightB`), and (loop
sqbound_09) Nat.pair fiber/block geometry with succ-transition
lemmas (`fst_unpair_eq_iff`, `snd_unpair_eq_iff`,
`max_unpair_eq_iff`, `unpair_succ_*`,
`candidate_pair_bound_ge_k_sq`), and (loop sqbound_10) depth-0
zero-condition independence (`eval_zeroCond`) with the gadget
units lemma `gadget_sq_le_k_sq`, and (loop sqbound_11) native
chunk removal (wideTree evaluations, conjBound inequalities and
the sq1K64 oracle are now kernel proofs), and (loop sqbound_12)
the sq0K16 table (kernel decide+kernel) and the
empty_hitting_long finite checks (kernel via pair
representations), and (loop sqbound_14) the sq0K16 oracle
(kernel via prec_query_query_thresh1 symbolic rounds) plus
straight-line zero-set bases (`eVal_eq_of_eval`,
`eval_comp_succ_ne_zero`), and (loop sqbound_15) restoration of
the sqbound_11 wideTree/conjBound/sq1K64-oracle kernel proofs
(lost in the sqbound_12 restructuring; re-applied with ordering
fixes — sq1K64_table is now the sole native chunk), and (loop
sqbound_16) succ-boundary zero normal forms with first-hit
bounds and a disjoint succ-pair search
(`eVal_comp_left/right_succ_pair_eq_zero`,
`rfind'_succ_pair_disjoint_none`, `hitBound1/2_*`), generalised
prec rounds (`prec_cf_query_empty`,
`rfind'_prec_cf_query_empty`), and clock-unit gap families
below gadget at fuel `k^2` (`depth1_right_sq1/sq0_gap`,
`cf4_sq1/sq0_gap`, `cf4_steps_le_sqrt`), and (loop sqbound_17)
exact straight persistence (`oevalnq_query_le_codeSize_of_straight`,
`sq1/sq0_straight_tmCost_lt_gadget`), general pair bound for
path-chain components (`pathCode`, `nestPairBound2`,
`hitBound2_pair_pathCode`), fuel persistence replayed from
ClockFreePhiShadow (`OEvalnQ_succ_persist`) with straight
prec rounds (`prec_cf_query_empty_of_straight`); `qB64F`
measurement (max 1332 at K=64 params) recorded — native chunk
(1) survives, see loop_sqbound_17, and (loop sqbound_18)
abstract `rfind'` triangular assembly (`rfind'_abstract_eval`,
`rfind'_comp_abstract_eval`, straight-comp step choice),
general-`cg` prec rounds for straight `cg`
(`prec_rounds_eval_straight`, `precRoundVal/Q`), explicit
`liftPath` comp-pathCode pullback bound with tower form
(`hitBound1_comp_pathCode`, `liftPath_add_one_le`), disclosed
least-hit existential `HitBound2` assembly (bound-form is the
least hit itself — no explicit form claimed), gadget-vs-tower
bound-form crossing lemma, and the fuel-64 prec cap
(`prec_iter_le_fuel64`); native chunk (1) survives (the cap
alone does not bring the banked `qB64` bound to `<=21`), and
(loop sqbound_19, ZOOM) `fstOnlyB`/`sndOnlyB` head classes
generalising true-head pairs (`hitBound2_pair_fstOnlyB_*`),
simultaneous path prescription under prefix-compatibility
(`compatP`, `nest2Val`), false-head `comp`-pathCode pullback
at searched inputs (`hitBound2_comp_pathCode`, `compPathPhi`),
and the nest tower bound (`nestPairBound_add_one_le`) with
`L<=1` bound-form gadget arithmetic; native chunk (1)
survives (see loop_sqbound_19), and (loop sqbound_20, ZOOM
to compat-realisation) zero-equation normal form with succ
4-case predecessor-shift equations (`zeroEq`,
`zeroEq_comp_succ_cases`), dependency-path determination
(`depB`, `eVal_determined_depB`), coordinate-tree
prescription (`buildCoord`, `buildCoord_spec_ne`) and the
root-free preservation theorem (`pair_preserve_hit_of_rootfree`,
bound via the given hit — not a `Phi(a,m)`); general
false-head pair remains reduced to compat-realisation of
frontier values (see loop_sqbound_20), and (loop sqbound_21,
ZOOM frontier-solving) `comp` with fstOnly inner (`Phi=m`),
`rfind'` pair tmCost bound from `HitBound2` under per-step
guards with the no-hit `none` case (`rfind'_pair_tmCost_le_of_guards`,
`rfind'_pair_none_of_no_hit`), and `L<=1` path-pair clock
gap families (`sq1/sq0_pathpair_L1_gap`); general frontier
solving for arbitrary straight pairs remains open (see
loop_sqbound_21), and (loop sqbound_22, ZOOM frontier)
semantic fstOnly via depB root-freeness (`depB_length_le_one`,
`eVal_indep_of_depB_rootfree`, pair transfer `Phi=m`) and
`L<=3` path-pair clock gaps by min-component no-hit
(`sq1/sq0_pathpair_L3_gap`); refined (depth-sensitive) depB
remains the exact frontier term (see loop_sqbound_22), and
(loop sqbound_23, ZOOM refined depB) depth-sensitive
dependency `depB2` (fuel-first mutual `depPV2f`/
`depThroughPVf`, same-fuel comp-through arm) with
determination (`eVal_determined_depB2`), true-head pair
transfer `Phi=m`, and the depB2-rootfree insufficiency
counterexample; general frontier solving at depth>=2
remains open (see loop_sqbound_23), and (loop sqbound_24,
ZOOM depB2-path frontier) depB2 length bound
(`depB2_length_le_coordDepth`) and depB2-rootfree
preservation (`pair_preserve_hit_of_depB2_rootfree`, bound
via the given hit — not a `Phi(a,m)`); fresh frontier-value
solving at depth>=2 under depB2 remains open (see
loop_sqbound_24), and (loop sqbound_25, ZOOM depB2 frontier)
comp with depB2-truehead inner (`Phi=m`) and the depB2
maximal-coordinate unboundedness counterexample
(`comp left (comp right right)`, path `[false,true]`
unbounded at zeros — syntactic maximal depB2 bounding is
false; see loop_sqbound_25), and (loop sqbound_26, ZOOM
essential coordinates) correction + validation: depB2 for
`comp left (comp right right)` is the singleton
`{[false,false,true]}` (the sqbound_25 `[false,true]`
witness is not a depB2 path), whose coordinate vanishes at
zeros; essential-coordinate frontier solving remains open
(see loop_sqbound_26), and (loop sqbound_27, ZOOM essential
coordinates) essential depB2 sets as minimal determining
subsets (`determinesE`, `exists_essDepB2` by finite
minimisation over depB2 paths) with preservation for
arbitrary straight pairs along essential sets
(`pair_preserve_hit_via_ess`, bound via given hit);
fresh essential frontier values bounded in `(a,m,code)`
remain the exact open term (see loop_sqbound_27), and
(loop sqbound_28, ZOOM essential coordinates) correct
maximal depB2 instance for `comp (pathCode [true])
(comp right right)` (maximal path `[false,false,true,true]`
vanishes at zeros; sqbound_25's `[false,true]` witness is
not depB2) + semantic essentiality `essDepB2` with
`essDepB2_subset_depB2`; essential frontier solving
remains open (see loop_sqbound_28), and (loop sqbound_29,
ZOOM essential coordinates) `headsB` possible-first-
coordinate classification of depB2 paths
(`depPV2f_and_depThroughPVf_heads`, length-`>=2` paths
start in `headsB`; a single head coordinate is false for
pair second components) applied to essential sets
(`essential_heads_classification`): all-true-head essential
sets give `t`-independence with `Phi=m` including `comp`
with arbitrary outer code, all-false-head essential sets
give `a`-independence with `HitBound1`-to-`HitBound2`
transfer, and prec rounds are constant (true-head) /
`a`-independent (false-head); mixed essential sets with
length-`<=1` coordinates of both heads remain the exact
open prescription term (see loop_sqbound_29), and
(loop sqbound_30, ZOOM short-coordinate stratum) split
determination at searched inputs
(`eVal_pair_eq_of_split_agree`: `[]`/true-side/false-side
agreement on essential sets forces equal values; same-`a`
false-side transfer `pair_hit_of_false_agree_same_a`, with
`[]`-essential rigidity `t'=t0`), disjoint short-coordinate
validations (`pair_left_right_no_hit`,
`rfind'_pair_left_right_none`, succ-pair disjointness in
`eVal`/`zeroEq` forms), and cf4 short-coord solving (all
three short depB2 computations false; essential set
all-false-headed; `hitBound2_cf4_via_ess` re-derives
`Phi=(sqrt(sqrt m)+1)^4` through the essential transfer);
fresh values on mixed false-side essential systems bounded
in `(a,m,code)` remain the exact open term (see
loop_sqbound_30), and (loop sqbound_31, ZOOM false-side
essential stratum) fresh prescription at fixed `a`
(`pair_hit_fresh_of_prescribed`: `buildCoord` rebuild
from a consistent prescribed `phi` matching a given hit
on false-side essentials, bound `(B+2)^(2^D)` in the
PRESCRIBED bound `B`; `pair_hit_fresh_or_nil` packages the
`[]`-essential rigidity subcase `t'=t0`), assembly
(`comp_hit_fresh_of_prescribed` arbitrary outer;
`precRoundVal_eq_of_true_agree` for mixed ess sets), and
fresh instances (cf4, sq26 singleton; bound via given-hit
values disclosed); existence of consistent prescribed
`phi <= B(a,m,code)` meeting both zeroEq systems remains
the exact open term (see loop_sqbound_31), and (loop
sqbound_32, ZOOM prescription-existence stratum) least
consistent prescription by well-ordering
(`exists_least_presAdm`: least-measure admissible
assignment from a given hit, `Nat.find` descent
termination; `pair_hit_least_prescription`:
`Phi_pair <= ((pathsLE D).length*t0+2)^(2^D)` composite;
`cf4_hit_least_bound`: unconditional-in-`m` form
`(31*((sqrt (sqrt m)+1)^4)+2)^16`); uniform
`(a,m,code)` bound on the least measure remains the
exact open term (see loop_sqbound_32), and (loop
sqbound_33, ZOOM measure stratum) zero-coordinate normal
form for plain (succ-free) codes (`pullZ` pullback,
`zeroCoords` iff, `plainB`) with uniform construction
(`zeroPoint` depth-`D` vanishing point,
`(m+2)^(2^D)` bound) giving unconditional
`Phi_pair = (m+2)^(2^D)` in `(m,codeDepth)` for plain
pairs (`pair_hit_bound_plain`, `hitBound2_pair_plain`);
succ-containing straight codes (shifted-coordinate
regime splits) remain the exact open term (see
loop_sqbound_33), and (loop sqbound_34, ZOOM regime-wise
zeroPoint stratum) succ boundary regime characterization
(`pair_succ_cases` four regimes, `pathVal_pair_succ_cases`,
`eVal_comp_succ_plain_cases`) extended to layer codes
(plain or one succ layer: `layerCoords`/`LayerPlain`,
regime-A form `eVal_layer_A`/`layer_facts_A`) with
uniform bound in all regimes (`pair_hit_bound_layer`,
`hitBound2_pair_layer`: `Phi =
(max m (a+2)+2)^(2^D)`, `D` = max coordDepth, succ depth
adjustment `0`; plain pairs recover the sharper
sqbound_33 bound); succ depth `>=2` or succ under pair
components remains the exact open term (see
loop_sqbound_34), and (loop sqbound_35, PHASE 2 fill-in,
ZOOM regime-wise zeroPoint stratum) iterated succ layers
(`SuccLayerK`/`stripSucc` class: plain core after
stripping succ layers from comp-inner position,
`eVal cf z = eVal core (z+k)`, `pair_add_interior`)
with regime-A form (`eVal_layerK_A`/`layerK_facts_A` at
shifted point `pair (a+k) t`) and uniform bound
(`pair_hit_bound_layerK`, `hitBound2_pair_layerK`:
`Phi = (max m (a+max k1 k2+1)+2)^(2^D)` in
`(a,m,codeDepth,succDepth)` for SuccLayerK pairs;
sq33 plain and sq34 layer bounds recovered as special
cases, sharper forms stand); succ in comp-outer position
over non-plain cores remains the exact open term (see
loop_sqbound_35), and (loop sqbound_36, PHASE 2 fill-in)
comp-outer succ pullback (`shiftCoords` interior iff,
`compOuterCoords` composed coordinates,
`eVal_comp_outer_A` doubly-interior iff), equality-form
pullback (`pullZ_eq`, `eVal_eq_of_zeroCoords_agree`) with
prec rounds for SuccLayerK inners
(`precRoundVal_layerK_eq`), and conditional uniform
bound for comp-outer pairs (`pair_hit_bound_compOuter_A`
under regime-preservation `hreg`:
`Phi = (max m (a+I+1)+2)^(2^D)`); discharging `hreg`
(regime control on intermediate values) remains the
exact open term (see loop_sqbound_36), and (loop
sqbound_37, PHASE 2 fill-in) hreg disposition
(counterexample to strong hreg for all large `t`
(`hreg_counterexample_swap`), weakened all-true-prefix
iff `pathVal_add_iff_shiftCoords'`, unconditional
`o=0` composed form `eVal_comp_outer_zero_A`) with
unconditional o=0 comp-outer bound
(`pair_hit_bound_compOuter_zero`,
`Phi = (max m (a+I+1)+2)^(2^D)`) and succ first-hit
bound for `rfind'` search (`hitBound1_comp_succ_plain`);
all-true-prefix regime control for outer depth `>= 1`
remains the exact open term (see loop_sqbound_37), and
(loop sqbound_38, PHASE 2 fill-in) control disposition
(`compOuter_control_counterexample`: kernel counterexample
— doubly-interior hit at `t0=4` for
`comp (comp right right succ) right`, but the constructed
zeroPoint point fails the interior inequality and the
hit; vanishing prescriptions do not control regimes),
weakened conditional bound (`pair_hit_bound_compOuter_A'`
under all-true-prefix `hreg'`, same tower bound), and
prec seed transfer (`precRoundVal_layerK_seed_agree`);
two-sided prescription / per-round regime control for
outer depth `>= 1` remains the exact open term (see
loop_sqbound_38), and (loop sqbound_39, PHASE 2 fill-in)
two-sided prescription (`twoSidedPoint`/`bndTS`:
vanishing + inflated false-branch lower bounds;
queried-prefix inequality `twoSidedPoint_ineq_at` at
non-forced nodes; construction validated on the
sq38 counterexample instance by decide) with conditional
comp-outer bound under CoordialPrefix inners
(`pair_hit_bound_compOuter_twoSided`, bound
`bndTS O D (max m (a+I+O+1))`); discharging its
`hhitint`/`hV` hypotheses (interior at the given hit +
no composed path extending queried false-branches)
remains the exact open term (see loop_sqbound_39), and
(loop sqbound_40, PHASE 2 fill-in) hhitint disposition
(`compOuter_boundary_only_hits`: kernel family
`comp (comp left succ) right` where all hits are
boundary-regime and diagonal hits `pair x x` exist for
all `x` — no doubly-interior hit at any bound, so
`hhitint` is not dischargeable in general), weakened
queried inequality (`twoSidedPoint_ineq_at'` needs only
`hsnd0`/`hsnd2`, finite `prefixB` form for hV) with
conditional bound (`pair_hit_bound_compOuter_twoSided'`)
and instance discharge by computation
(`compOuter_instance_bound` on the sq38 codes);
boundary-regime constructions for outer depth `>= 1`
remain the exact open term (see loop_sqbound_40).

DISCLOSED native chunks (axiom `Lean.ofReduceBool`, itemized;
sqbound_11 housekeeping removed the sqbound_01 chunks (1) wideTree
evaluations, (2) conjBound Nat.sqrt inequalities and (5) sq1K64
oracle from native — now kernel via prec_succ_queryTree_empty,
Nat.sqrt antisymmetry, and gadget2b_eval_from respectively;
sqbound_12 housekeeping additionally removed sq0K16_table
(kernel decide+kernel at raised maxRecDepth, measured) and the
empty_hitting_long finite checks (kernel via pair-representation
rewrites, coordinate bounds, and phiSum unfolding); sqbound_14
housekeeping additionally removed sq0K16_oracle (kernel via
prec_query_query_thresh1 symbolic prec rounds + rfind'
assembly by hstep equations)):
(1) `sq1K64_table` (kernel decide measured stuck after 352s on
the 134285-code table at fuel 64, and qB64 structural-bound
decide measured stuck at Nat.unpair literals after 46s;
Nat.unpair kernel reduction).
Every other theorem in this file is kernel standard trio
(propext, Classical.choice, Quot.sound). See `#print axioms`.
No filler existence is claimed, no P vs NP claim, no circuit
lower bound.
-/

namespace SquaredBoundShadow

open SlotIIAtom

def codeSize : OCode → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .query => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos : ∀ c, 1 ≤ codeSize c := by
  intro c
  cases c <;> simp [codeSize] <;> omega

def codeEqB : OCode → OCode → Bool
  | .zero, .zero => true
  | .succ, .succ => true
  | .left, .left => true
  | .right, .right => true
  | .query, .query => true
  | .pair a b, .pair c d => codeEqB a c && codeEqB b d
  | .comp a b, .comp c d => codeEqB a c && codeEqB b d
  | .prec a b, .prec c d => codeEqB a c && codeEqB b d
  | .rfind' a, .rfind' c => codeEqB a c
  | _, _ => false

theorem codeEqB_eq_true {a b : OCode} : codeEqB a b = true ↔ a = b := by
  induction a generalizing b with
  | zero => cases b <;> simp [codeEqB]
  | succ => cases b <;> simp [codeEqB]
  | left => cases b <;> simp [codeEqB]
  | right => cases b <;> simp [codeEqB]
  | query => cases b <;> simp [codeEqB]
  | pair cf cg ihf ihg => cases b <;> simp_all [codeEqB]
  | comp cf cg ihf ihg => cases b <;> simp_all [codeEqB]
  | prec cf cg ihf ihg => cases b <;> simp_all [codeEqB]
  | rfind' cf ihf => cases b <;> simp_all [codeEqB]

instance : DecidableEq OCode := fun a b =>
  if h : codeEqB a b = true then Decidable.isTrue (codeEqB_eq_true.mp h)
  else Decidable.isFalse (fun heq => h (codeEqB_eq_true.mpr heq))

def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval_any (O : Nat → Bool) :
    ∀ (k n x : Nat), x ≤ k →
      ∃ y, OEvalnQ O (k + 1) (pumpCode n) x = some (y, n) := by
  intro k n
  induction n with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ, hx]
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy⟩ := ih x hx
    refine ⟨Nat.pair (if O x then 1 else 0) y, ?_⟩
    simp [pumpCode, OEvalnQ, hy, hx]
    omega

theorem pump_tmCost_any (O : Nat → Bool) (k q x : Nat) (hx : x ≤ k) :
    tmCost O (k + 1) (pumpCode q) x = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any O k q x hx
  simp [tmCost, hy]

def evalB (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cf x
    let (z, qz) ← evalB O B (F + 1) cg x
    return (Nat.pair y z, qy + qz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cg x
    let (z, qz) ← evalB O B (F + 1) cf y
    return (z, qy + qz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB O B (F + 1) cf a) fun y => do
        let (_base, qb) ← evalB O B (F + 1) cf a
        let (i, qi) ← evalB O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← evalB O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx) ← evalB O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx)
      else do
        let (res, qr) ← evalB O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

theorem evalB_eq_OEvalnQ (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      F + codeSize c ≤ B → evalB O B F c x = OEvalnQ O F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x h
    have := codeSize_pos c
    omega
  | succ B ih =>
    intro F c x hbound
    cases F with
    | zero => simp [evalB, OEvalnQ]
    | succ F =>
      cases c with
      | zero => simp [evalB, OEvalnQ]
      | succ => simp [evalB, OEvalnQ]
      | left => simp [evalB, OEvalnQ]
      | right => simp [evalB, OEvalnQ]
      | query => simp [evalB, OEvalnQ]
      | pair cf cg =>
        have h1 := ih (F + 1) cf x (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | comp cf cg =>
        have h1 : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | prec cf cg =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hcg : ∀ y, evalB O B (F + 1) cg y = OEvalnQ O (F + 1) cg y :=
          fun y => ih (F + 1) cg y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.prec cf cg) y
            = OEvalnQ O F (.prec cf cg) y :=
          fun y => ih F (.prec cf cg) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases m with
        | zero => simp [evalB, OEvalnQ, hcf]
        | succ m => simp [evalB, OEvalnQ, hcf, hcg, hrec]
      | rfind' cf =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.rfind' cf) y
            = OEvalnQ O F (.rfind' cf) y :=
          fun y => ih F (.rfind' cf) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases hcfv : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [evalB, OEvalnQ, hcf, hcfv]
        | some p =>
          obtain ⟨y, qx⟩ := p
          cases y with
          | zero => simp [evalB, OEvalnQ, hcf, hcfv]
          | succ y => simp [evalB, OEvalnQ, hcf, hrec, hcfv]

def costB (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) : Cost :=
  match evalB O (F + codeSize c + 1) F c x with
  | some (_y, q) => (F, q)
  | none => (F, 0)

theorem costB_eq_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    costB O F c x = tmCost O F c x := by
  have h := evalB_eq_OEvalnQ O (F + codeSize c + 1) F c x (by omega)
  cases h2 : evalB O (F + codeSize c + 1) F c x with
  | none =>
    have h3 : OEvalnQ O F c x = none := by rw [← h]; exact h2
    simp [costB, tmCost, h2, h3]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h3 : OEvalnQ O F c x = some (y, q) := by rw [← h]; exact h2
    simp [costB, tmCost, h2, h3]

def exactOf (prev : List (List OCode)) (i : Nat) : List OCode :=
  prev.getD i []

def codesExactSucc (prev : List (List OCode)) (m : Nat) : List OCode :=
  ((List.range (m + 2)).flatMap fun i =>
    let j := m + 1 - i
    if i = 0 ∨ j = 0 then []
    else
      (((exactOf prev (i - 1)).flatMap fun a =>
        (exactOf prev (j - 1)).map fun b => OCode.pair a b)
      ++ ((exactOf prev (i - 1)).flatMap fun a =>
        (exactOf prev (j - 1)).map fun b => OCode.comp a b)
      ++ ((exactOf prev (i - 1)).flatMap fun a =>
        (exactOf prev (j - 1)).map fun b => OCode.prec a b)))
  ++ (exactOf prev m).map OCode.rfind'

def codesBySize : Nat → List (List OCode)
  | 0 => []
  | 1 => [[.zero, .succ, .left, .right, .query]]
  | n + 2 =>
    let prev := codesBySize (n + 1)
    prev ++ [codesExactSucc prev n]

def codesUpTo (n : Nat) : List OCode := (codesBySize n).flatten

theorem getD_append_left {α : Type} (l l' : List α) (i : Nat)
    (h : i < l.length) (d : α) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]

theorem getD_append_last {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

theorem getD_mem_of_lt {α : Type} (l : List α) (i : Nat)
    (h : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [Option.getD_some]
  exact List.getElem_mem h

theorem codesBySize_length : ∀ n, (codesBySize n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m => simp [codesBySize, ih]

theorem codesBySize_succ_eq {n : Nat} (hn : 1 ≤ n) :
    codesBySize (n + 1)
      = codesBySize n ++ [codesExactSucc (codesBySize n) (n - 1)] := by
  conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
  simp [codesBySize, show (n - 1) + 1 = n by omega]

def exactList (i : Nat) : List OCode := (codesBySize i).getD (i - 1) []

theorem exactList_succ {i : Nat} (hi : 1 ≤ i) :
    exactList (i + 1) = codesExactSucc (codesBySize i) (i - 1) := by
  unfold exactList
  rw [codesBySize_succ_eq hi]
  have h := getD_append_last (codesBySize i)
    (codesExactSucc (codesBySize i) (i - 1)) []
  rw [codesBySize_length] at h
  exact h

theorem exactOf_codesBySize :
    ∀ (n i : Nat), 1 ≤ i → i ≤ n →
      exactOf (codesBySize n) (i - 1) = exactList i := by
  intro n
  induction n with
  | zero =>
    intro i hi1 hin
    omega
  | succ n ih =>
    intro i hi1 hin
    by_cases htop : i = n + 1
    · subst htop
      rfl
    · have hin' : i ≤ n := by omega
      cases n with
      | zero => omega
      | succ m =>
        unfold exactOf exactList
        rw [codesBySize_succ_eq (by omega : 1 ≤ m + 1)]
        have hlt : i - 1 < (codesBySize (m + 1)).length := by
          rw [codesBySize_length]; omega
        rw [getD_append_left _ _ _ hlt]
        exact ih i hi1 hin'

theorem mem_codesExactSucc_rfind' {prev : List (List OCode)} {m : Nat}
    {a : OCode} (ha : a ∈ exactOf prev m) :
    OCode.rfind' a ∈ codesExactSucc prev m := by
  simp [codesExactSucc, ha]

theorem mem_codesExactSucc_pair {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.pair a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_codesExactSucc_comp {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.comp a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_codesExactSucc_prec {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.prec a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_exactList : ∀ c : OCode, c ∈ exactList (codeSize c) := by
  intro c
  induction c with
  | zero => decide
  | succ => decide
  | left => decide
  | right => decide
  | query => decide
  | pair cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.pair cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_pair hf hg (by omega) (by omega)
      (by omega) (by omega)
  | comp cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.comp cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_comp hf hg (by omega) (by omega)
      (by omega) (by omega)
  | prec cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.prec cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_prec hf hg (by omega) (by omega)
      (by omega) (by omega)
  | rfind' cf ihf =>
    have hs := codeSize_pos cf
    have hsize : codeSize (OCode.rfind' cf) = codeSize cf + 1 := by
      simp only [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    apply mem_codesExactSucc_rfind'
    rw [exactOf_codesBySize _ _ hs (by omega)]
    exact ihf

theorem mem_codesUpTo_self : ∀ c : OCode, c ∈ codesUpTo (codeSize c) := by
  intro c
  unfold codesUpTo
  apply List.mem_flatten.mpr
  refine ⟨exactList (codeSize c), ?_, mem_exactList c⟩
  unfold exactList
  apply getD_mem_of_lt
  rw [codesBySize_length]
  have := codeSize_pos c
  omega

theorem codesUpTo_subset_succ (n : Nat) :
    ∀ c ∈ codesUpTo n, c ∈ codesUpTo (n + 1) := by
  intro c hc
  cases n with
  | zero => simp [codesUpTo, codesBySize] at hc
  | succ m =>
    unfold codesUpTo at hc ⊢
    rw [codesBySize_succ_eq (by omega : 1 ≤ m + 1)]
    simp only [List.flatten_append, List.mem_append, List.mem_singleton]
    exact Or.inl hc

theorem mem_codesUpTo_mono {m n : Nat} (h : m ≤ n) :
    ∀ c ∈ codesUpTo m, c ∈ codesUpTo n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  clear h
  intro c hc
  induction d with
  | zero => simpa using hc
  | succ d ih =>
    have h2 := codesUpTo_subset_succ (m + d) c ih
    rwa [show m + (d + 1) = (m + d) + 1 by omega]

theorem codeSize_pumpCode : ∀ q', codeSize (pumpCode q') = 2 * q' + 1 := by
  intro q'
  induction q' with
  | zero => rfl
  | succ q' ih =>
    show codeSize (.pair .query (pumpCode q')) = _
    simp [codeSize, ih]
    omega

def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

/-- Breaking-grade attainability for a clock function. -/
def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

def clockSq1 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2 + 1) ^ 2

def clockSq0 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2) ^ 2

def clockProd : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

def clockLinS2X : OCode × Nat → Nat := fun p => codeSize p.1 + 2 * p.2

def clockLin2SX : OCode × Nat → Nat := fun p => 2 * codeSize p.1 + p.2

theorem eq_of_sq_eq {a b : Nat} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h3 : a ^ 2 < b ^ 2 :=
      Nat.pow_lt_pow_left hlt (by norm_num : (2 : Nat) ≠ 0)
    omega
  · exact heq
  · have h3 : b ^ 2 < a ^ 2 :=
      Nat.pow_lt_pow_left hgt (by norm_num : (2 : Nat) ≠ 0)
    omega

/-- Pump at arbitrary clock value above the input (kernel). -/
theorem empty_pump_at (K q' x : Nat) (hK : 1 ≤ K) (hx : x < K) :
    tmCost (fun _ => false) K (pumpCode q') x = (K, q') := by
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any (fun _ => false) k0 q' x (by omega)

/-- `(size+input+1)^2` pump range: `2q'+2 ≤ k` gives empty
attainment of `q'` at clock value `k^2` (input absorbs slack). -/
theorem sq1_pump_range (k q' : Nat) (hk : 2 ≤ k) (h : 2 * q' + 2 ≤ k) :
    EmptyAttainsAt clockSq1 (k ^ 2) q' := by
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  refine ⟨pumpCode q', k - 2 * q' - 2, ?_, ?_⟩
  · show (codeSize (pumpCode q') + (k - 2 * q' - 2) + 1) ^ 2 = k ^ 2
    rw [codeSize_pumpCode]
    congr 1
    omega
  · exact empty_pump_at _ _ _ (Nat.one_le_pow 2 k (by omega)) (by omega)

/-- `(size+input)^2` pump range: `2q'+1 ≤ k` gives empty attainment
of `q'` at clock value `k^2`. -/
theorem sq0_pump_range (k q' : Nat) (h : 2 * q' + 1 ≤ k) :
    EmptyAttainsAt clockSq0 (k ^ 2) q' := by
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  refine ⟨pumpCode q', k - (2 * q' + 1), ?_, ?_⟩
  · show (codeSize (pumpCode q') + (k - (2 * q' + 1))) ^ 2 = k ^ 2
    rw [codeSize_pumpCode]
    congr 1
    omega
  · exact empty_pump_at _ _ _ (Nat.one_le_pow 2 k (by omega)) (by omega)

theorem sq1_empty_ne_of_table {K q' k : Nat} (hk : K = k ^ 2)
    (hall : (codesUpTo (k - 1)).all (fun c =>
      costB (fun _ => false) K c ((k - 1) - codeSize c) != (K, q')) = true)
    {c : OCode} {x : Nat} (h : clockSq1 (c, x) = K) :
    tmCost (fun _ => false) K c x ≠ (K, q') := by
  have hsum : codeSize c + x + 1 = k := by
    have h' : (codeSize c + x + 1) ^ 2 = k ^ 2 := by
      rw [← hk]; exact h
    exact eq_of_sq_eq h'
  have hsle : codeSize c ≤ k - 1 := by omega
  have hx : x = (k - 1) - codeSize c := by omega
  have hmem : c ∈ codesUpTo (k - 1) :=
    mem_codesUpTo_mono hsle c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp hall c hmem
  intro hh
  have hcost : costB (fun _ => false) K c ((k - 1) - codeSize c) = (K, q') := by
    rw [costB_eq_tmCost, ← hx]; exact hh
  rw [hcost] at hallc
  simp at hallc

/-- Generic `clockSq0` completeness lift from a generated table. -/
theorem sq0_empty_ne_of_table {K q' k : Nat} (hk : K = k ^ 2)
    (hall : (codesUpTo k).all (fun c =>
      costB (fun _ => false) K c (k - codeSize c) != (K, q')) = true)
    {c : OCode} {x : Nat} (h : clockSq0 (c, x) = K) :
    tmCost (fun _ => false) K c x ≠ (K, q') := by
  have hsum : codeSize c + x = k := by
    have h' : (codeSize c + x) ^ 2 = k ^ 2 := by
      rw [← hk]; exact h
    exact eq_of_sq_eq h'
  have hsle : codeSize c ≤ k := by omega
  have hx : x = k - codeSize c := by omega
  have hmem : c ∈ codesUpTo k :=
    mem_codesUpTo_mono hsle c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp hall c hmem
  intro hh
  have hcost : costB (fun _ => false) K c (k - codeSize c) = (K, q') := by
    rw [costB_eq_tmCost, ← hx]; exact hh
  rw [hcost] at hallc
  simp at hallc
/-! ## New material: rank measure and universal query bound

`rank` counts nested `prec`/`rfind'` constructors. The bound
`q <= codeSize c * (F+1)^(rank c)` is proved for an ARBITRARY
oracle `O` (the proof never uses that `O` is empty), by induction
on fuel `F` and, inside each fuel step, on the code. This is the
corrected universal bound replacing the conjectured linear bound
`q <= s + x + 2*floor(sqrt(x+1)) + 2`, which is false (next
section). Because the same bound holds for every oracle, it
cannot by itself separate empty from oracle spectra. -/

def rank : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rank cf) (rank cg)
  | .comp cf cg => max (rank cf) (rank cg)
  | .prec cf cg => max (rank cf) (rank cg) + 1
  | .rfind' cf => rank cf + 1

theorem query_bound (O : Nat → Bool) :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) →
      q ≤ codeSize c * (F + 1) ^ (rank c) := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, rank]
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, rank]
    | left =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, rank]
    | right =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, rank]
    | query =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, rank]
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf x yf qf hf
            have h2 := ihg x yg qg hg
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
            have hp2 : (F + 1 + 1) ^ (rank cg)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
            have h1' : qf ≤ codeSize cf
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h1 (Nat.mul_le_mul_left _ hp1)
            have h2' : qg ≤ codeSize cg
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h2 (Nat.mul_le_mul_left _ hp2)
            show qf + qg ≤ codeSize (.pair cf cg)
              * (F + 1 + 1) ^ (rank (.pair cf cg))
            simp only [codeSize, rank]
            calc qf + qg
                ≤ codeSize cf * (F + 1 + 1) ^ (max (rank cf) (rank cg))
                  + codeSize cg * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ O (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihg x yg qg hg
            have h2 := ihf yg yf qf hf
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
            have hp2 : (F + 1 + 1) ^ (rank cg)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
            have h1' : qg ≤ codeSize cg
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h1 (Nat.mul_le_mul_left _ hp2)
            have h2' : qf ≤ codeSize cf
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h2 (Nat.mul_le_mul_left _ hp1)
            show qg + qf ≤ codeSize (.comp cf cg)
              * (F + 1 + 1) ^ (rank (.comp cf cg))
            simp only [codeSize, rank]
            calc qg + qf
                ≤ codeSize cg * (F + 1 + 1) ^ (max (rank cf) (rank cg))
                  + codeSize cf * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf a yf qf hf
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg) + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h1' : qf ≤ codeSize cf
                * (F + 1 + 1) ^ (max (rank cf) (rank cg) + 1) :=
              le_trans h1 (Nat.mul_le_mul_left _ hp1)
            show qf ≤ codeSize (.prec cf cg)
              * (F + 1 + 1) ^ (rank (.prec cf cg))
            simp only [codeSize, rank]
            exact le_trans h1'
              (Nat.mul_le_mul_right _ (by omega))
        | succ m =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ O (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hqb := ihf a yf qb hf
                have hqz := ihg _ z qz hg
                have hqi := ihF (.prec cf cg) (Nat.pair a m) i qi hrec
                have hp1 : (F + 1 + 1) ^ (rank cf)
                    ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
                have hp2 : (F + 1 + 1) ^ (rank cg)
                    ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
                have hqb' : qb ≤ codeSize cf
                    * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  le_trans hqb (Nat.mul_le_mul_left _ hp1)
                have hqz' : qz ≤ codeSize cg
                    * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  le_trans hqz (Nat.mul_le_mul_left _ hp2)
                have hpow : (F + 1) ^ (max (rank cf) (rank cg) + 1)
                    ≤ (F + 1)
                      * (F + 1 + 1) ^ (max (rank cf) (rank cg)) := by
                  have hbase : (F + 1) ^ (max (rank cf) (rank cg))
                      ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                    Nat.pow_le_pow_left (by omega) _
                  calc (F + 1) ^ (max (rank cf) (rank cg) + 1)
                      = (F + 1) * (F + 1) ^ (max (rank cf) (rank cg)) := by
                        rw [pow_succ]; ring
                    _ ≤ (F + 1)
                        * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                      Nat.mul_le_mul_left _ hbase
                have hqi' : qi ≤ (1 + codeSize cf + codeSize cg)
                    * ((F + 1)
                      * (F + 1 + 1) ^ (max (rank cf) (rank cg))) := by
                  have hqi'' : qi ≤ (1 + codeSize cf + codeSize cg)
                      * (F + 1) ^ (max (rank cf) (rank cg) + 1) := by
                    have := hqi
                    simp only [codeSize, rank] at this
                    exact this
                  exact le_trans hqi''
                    (Nat.mul_le_mul_left _ hpow)
                show qb + qi + qz ≤ codeSize (.prec cf cg)
                  * (F + 1 + 1) ^ (rank (.prec cf cg))
                simp only [codeSize, rank, pow_succ]
                nlinarith [hqb', hqz', hqi',
                  Nat.zero_le (codeSize cf), Nat.zero_le (codeSize cg),
                  Nat.zero_le ((F + 1 + 1) ^ (max (rank cf) (rank cg)))]
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf _ yv qx hf
            show qx ≤ codeSize (.rfind' cf)
              * (F + 1 + 1) ^ (rank (.rfind' cf))
            simp only [codeSize, rank, pow_succ]
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (rank cf) * (F + 1 + 1) := by
              conv_rhs => rw [← pow_succ]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            nlinarith [h1, hp1, Nat.zero_le (codeSize cf),
              Nat.zero_le ((F + 1 + 1) ^ (rank cf))]
          · cases hrec : OEvalnQ O F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqx := ihf _ yv qx hf
              have hqr := ihF (.rfind' cf) _ res qr hrec
              have hpow : (F + 1) ^ (rank cf + 1)
                  ≤ (F + 1) * (F + 1 + 1) ^ (rank cf) := by
                have hbase : (F + 1) ^ (rank cf)
                    ≤ (F + 1 + 1) ^ (rank cf) :=
                  Nat.pow_le_pow_left (by omega) _
                calc (F + 1) ^ (rank cf + 1)
                    = (F + 1) * (F + 1) ^ (rank cf) := by
                      rw [pow_succ]; ring
                  _ ≤ (F + 1) * (F + 1 + 1) ^ (rank cf) :=
                    Nat.mul_le_mul_left _ hbase
              have hqr' : qr ≤ (1 + codeSize cf)
                  * ((F + 1) * (F + 1 + 1) ^ (rank cf)) := by
                have hqr'' : qr ≤ (1 + codeSize cf)
                    * (F + 1) ^ (rank cf + 1) := by
                  have := hqr
                  simp only [codeSize, rank] at this
                  exact this
                exact le_trans hqr'' (Nat.mul_le_mul_left _ hpow)
              show qx + qr ≤ codeSize (.rfind' cf)
                * (F + 1 + 1) ^ (rank (.rfind' cf))
              simp only [codeSize, rank, pow_succ]
              nlinarith [hqx, hqr',
                Nat.zero_le (codeSize cf),
                Nat.zero_le ((F + 1 + 1) ^ (rank cf))]
      · simp [OEvalnQ, hx] at h

/-- Fuel-clock form of the universal bound, for any oracle. -/
theorem tmCost_query_bound (O : Nat → Bool) (F : Nat) (c : OCode)
    (x q : Nat) (h : tmCost O F c x = (F, q)) :
    q ≤ codeSize c * (F + 1) ^ (rank c) := by
  cases he : OEvalnQ O F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact query_bound O F c x y q he

/-! ## Square-root base bound: iteration factors from the fuel guard

`erank c` is `rank c` minus 1 for a top-level `prec`/`rfind'`
code, else `rank c`. `fFac F c x` is the iteration factor of the
top-level constructor at input `x` and fuel `F`: for `prec` it is
`snd(unpair x) + 1` (the number of prec rounds), for `rfind'` it
is `(sqrt F + 3) - snd(unpair x)` (an upper bound on remaining
search steps: a successful step at index `j` needs
`pair a j <= F`, hence `j <= sqrt F`), and 1 otherwise. The bound
below is proved for every oracle: the iteration factors use only
the fuel guard (`eval_succ_guard`, `sq_snd_le_pair`), not the
oracle answers. It improves the base of `query_bound` from
`F+1` to `sqrt F + 3`. At clock fuel `F = k^2` it reads
`q <= codeSize c * (k+3)^(erank c) * fFac` with `fFac <= k+3`;
the exponent `erank` is where an empty-specific improvement
would have to collapse nested iteration (see loop_sqbound_02). -/

theorem pair_eq (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

theorem sq_snd_le_pair (a b : Nat) : b * b ≤ Nat.pair a b := by
  rw [pair_eq]
  split_ifs with h
  · omega
  · have hba : b ≤ a := by omega
    have hmono : b * b ≤ a * a := Nat.mul_le_mul hba hba
    omega

theorem sq_fst_le_pair (a b : Nat) : a * a ≤ Nat.pair a b := by
  rw [pair_eq]
  split_ifs with h
  · have hab : a ≤ b := by omega
    have hmono : a * a ≤ b * b := Nat.mul_le_mul hab hab
    omega
  · omega

theorem snd_unpair_le_sqrt (x : Nat) : x.unpair.2 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_snd_le_pair x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h

theorem fst_unpair_le_sqrt (x : Nat) : x.unpair.1 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_fst_le_pair x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h

/-- A successful evaluation at fuel `F+1` has input at most `F`
(the top fuel guard). -/
theorem eval_succ_guard {O : Nat → Bool} {F : Nat} {c : OCode}
    {z : Nat} {r : Nat × Nat} (h : OEvalnQ O (F + 1) c z = some r) :
    z ≤ F := by
  cases c <;> simp only [OEvalnQ] at h <;>
    (by_cases hz : z ≤ F
     · exact hz
     · simp [hz] at h)

/-! ## Refutation of the conjectured linear empty bound

The combined room's candidate `q <= s + x + 2*floor(sqrt(x+1)) + 2`
(for the empty oracle, at clock fuel) is false in general. The
counterexample is a wide query tree inside `prec`: with
`queryTree n` the right-nested pair tree of `n+1` query leaves
(size `2n+1`), the code `prec succ (queryTree 17)` has size 37,
and at input `16 = pair 0 4` its `prec` iterates 4 times, each
iteration evaluating all 18 query leaves of the tree at inputs
below the clock fuel (empty answers make every tree output 0, so
successive `prec` values stay 0). Empty query count is therefore
`4 * 18 = 72`, at clockSq1 fuel `(37+16+1)^2 = 2916` (resp.
clockSq0 fuel `(37+16)^2 = 2809`), while the conjectured bound
gives `37 + 16 + 2*4 + 2 = 63`. The combined room's probe
(sizes <= 5) could not see this: a wide tree needs size growing
with the leaf count, while the bound grows only with total size
plus the input. -/

def conjBound (s x : Nat) : Nat := s + x + 2 * Nat.sqrt (x + 1) + 2

/-- Right-nested pair tree of query leaves: `queryTree n` has
`n + 1` leaves and size `2n + 1`. -/
def queryTree : Nat → OCode
  | 0 => .query
  | n + 1 => .pair .query (queryTree n)

theorem queryTree_size : ∀ n, codeSize (queryTree n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [queryTree, codeSize, ih]
    omega

def wideTree : OCode := .prec .succ (queryTree 17)

theorem wideTree_size : codeSize wideTree = 37 := by
  show codeSize (.prec .succ (queryTree 17)) = 37
  simp [codeSize, queryTree_size]

theorem queryTree_empty_eval (L f z : Nat) (hz : z ≤ f) :
    OEvalnQ (fun _ => false) (f + 1) (queryTree L) z = some (0, L + 1) := by
  induction L generalizing z with
  | zero =>
    simp [queryTree, OEvalnQ, hz]
  | succ L ih =>
    have h1 : OEvalnQ (fun _ => false) (f + 1) .query z = some (0, 1) := by
      simp [OEvalnQ, hz]
    have h2 := ih z
    have h00 : Nat.pair 0 0 = 0 := rfl
    simp [queryTree, OEvalnQ, hz, h1, h2, h00]
    omega

theorem prec_succ_queryTree_empty (L : Nat) :
    ∀ (m f a : Nat), m ≤ f → a ≤ f →
      (∀ s ≤ m, Nat.pair a s ≤ f - (m - s)) →
      (∀ s < m, Nat.pair a (Nat.pair s (if s = 0 then a + 1 else 0))
        ≤ f - (m - s) + 1) →
      OEvalnQ (fun _ => false) (f + 1) (.prec .succ (queryTree L))
        (Nat.pair a m)
        = if m = 0 then some (a + 1, 0) else some (0, m * (L + 1)) := by
  intro m
  induction m with
  | zero =>
    intro f a _ ha h3 _
    have hg : Nat.pair a 0 ≤ f := by
      have := h3 0 le_rfl
      simpa using this
    simp [OEvalnQ, Nat.unpair_pair, hg, ha]
  | succ m ih =>
    intro f a ht ha h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ht' : m ≤ f' := by omega
    have ha' : a ≤ f' := by
      have h1 := h3 0 (by omega)
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    have hrec := ih f' a ht' ha' (by
      intro s hs
      have := h3 s (by omega)
      omega) (by
      intro s hs
      have := h4 s (by omega)
      omega)
    have hgouter : Nat.pair a (m + 1) ≤ f' + 1 := by
      have := h3 (m + 1) le_rfl
      simpa using this
    have hstep : OEvalnQ (fun _ => false) (f' + 1 + 1)
          (.prec .succ (queryTree L)) (Nat.pair a (m + 1))
        = do
          guard (Nat.pair a (m + 1) ≤ f' + 1)
          let (_b, qb) ← OEvalnQ (fun _ => false) (f' + 1 + 1) .succ a
          let (i, qi) ← OEvalnQ (fun _ => false) (f' + 1)
            (.prec .succ (queryTree L)) (Nat.pair a m)
          let (z, qz) ← OEvalnQ (fun _ => false) (f' + 1 + 1) (queryTree L)
            (Nat.pair a (Nat.pair m i))
          return (z, qb + qi + qz) := by
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha]
    by_cases hm0 : m = 0
    · subst hm0
      have hgq : Nat.pair a (Nat.pair 0 (a + 1)) ≤ f' + 1 := by
        have := h4 0 (by omega)
        simpa using this
      rw [hstep]
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha, ha', hrec, hgq,
        queryTree_empty_eval]
    · have hrec' : OEvalnQ (fun _ => false) (f' + 1)
          (.prec .succ (queryTree L)) (Nat.pair a m)
          = some (0, m * (L + 1)) := by
        rwa [if_neg hm0] at hrec
      have hgq : Nat.pair a (Nat.pair m 0) ≤ f' + 1 := by
        have h1 := h4 m (by omega)
        rw [if_neg hm0] at h1
        omega
      have hQT : OEvalnQ (fun _ => false) (f' + 1 + 1) (queryTree L)
          (Nat.pair a (Nat.pair m 0)) = some (0, L + 1) :=
        queryTree_empty_eval L (f' + 1) _ hgq
      rw [hstep, hrec']
      simp [OEvalnQ, ha, hgq, hm0, hQT, hgouter]
      ring

theorem wideTree_sq1_eval :
    tmCost (fun _ => false) 2916 wideTree 16 = (2916, 72) := by
  have hev := prec_succ_queryTree_empty 17 4 2915 0 (by norm_num) (by norm_num) (by
    intro s hs
    interval_cases s <;> decide) (by
    intro s hs
    interval_cases s <;> decide)
  show tmCost (fun _ => false) 2916 (.prec .succ (queryTree 17)) (Nat.pair 0 4)
    = (2916, 72)
  simp [tmCost, hev]

theorem wideTree_sq0_eval :
    tmCost (fun _ => false) 2809 wideTree 16 = (2809, 72) := by
  have hev := prec_succ_queryTree_empty 17 4 2808 0 (by norm_num) (by norm_num) (by
    intro s hs
    interval_cases s <;> decide) (by
    intro s hs
    interval_cases s <;> decide)
  show tmCost (fun _ => false) 2809 (.prec .succ (queryTree 17)) (Nat.pair 0 4)
    = (2809, 72)
  simp [tmCost, hev]

theorem conjBound_false_sq1 :
    ∃ c x, tmCost (fun _ => false) ((codeSize c + x + 1) ^ 2) c x
        = ((((codeSize c + x + 1) ^ 2)), 72)
      ∧ conjBound (codeSize c) x < 72 := by
  refine ⟨wideTree, 16, ?_, ?_⟩
  · have hf : (codeSize wideTree + 16 + 1) ^ 2 = 2916 := by
      rw [wideTree_size]
      norm_num
    rw [hf]
    exact wideTree_sq1_eval
  · rw [wideTree_size]
    have hsqrt : Nat.sqrt 17 = 4 := by
      apply le_antisymm
      · by_contra hcon
        have h5 : 5 ≤ Nat.sqrt 17 := by omega
        have h6 := Nat.le_sqrt.mp h5
        norm_num at h6
      · exact Nat.le_sqrt.mpr (by norm_num)
    show 37 + 16 + 2 * Nat.sqrt 17 + 2 < 72
    rw [hsqrt]
    omega

theorem conjBound_false_sq0 :
    ∃ c x, tmCost (fun _ => false) ((codeSize c + x) ^ 2) c x
        = ((((codeSize c + x) ^ 2)), 72)
      ∧ conjBound (codeSize c) x < 72 := by
  refine ⟨wideTree, 16, ?_, ?_⟩
  · have hf : (codeSize wideTree + 16) ^ 2 = 2809 := by
      rw [wideTree_size]
      norm_num
    rw [hf]
    exact wideTree_sq0_eval
  · rw [wideTree_size]
    have hsqrt : Nat.sqrt 17 = 4 := by
      apply le_antisymm
      · by_contra hcon
        have h5 : 5 ≤ Nat.sqrt 17 := by omega
        have h6 := Nat.le_sqrt.mp h5
        norm_num at h6
      · exact Nat.le_sqrt.mpr (by norm_num)
    show 37 + 16 + 2 * Nat.sqrt 17 + 2 < 72
    rw [hsqrt]
    omega

/-! ## Finite gap points: `clockSq1` K=64 (q=22), `clockSq0` K=16 (q=9)

Completeness lifts are the replayed `sq1_empty_ne_of_table` /
`sq0_empty_ne_of_table`. Oracle witnesses use threshold oracles
`fun n => decide (n <= T)`: at `clockSq1` K=64,
`rfind' (comp right (rfind' query))` (size 5) at input 2 with
threshold 17 attains 22 queries (nested search: the inner
`rfind' query` runs at each outer step); at `clockSq0` K=16,
`rfind' (prec query query)` (size 4) at input 0 with threshold 1
attains 9 queries. -/

/-- DISCLOSED native chunk (1): empty spectrum at `clockSq1`
K=64 (representations sizes <= 7) excludes `(64,22)`.
Kernel routes measured stuck/too weak (sqbound_12/17 records):
direct `decide +kernel` reduction stuck in `evalB` at
`rfind' zero`; `qB64` bound maxes at 1332 over `codesUpTo 7`
at actual clock params. -/
theorem sq1K64_table :
    (codesUpTo 7).all (fun c =>
      costB (fun _ => false) 64 c (7 - codeSize c) != (64, 22)) = true := by
  native_decide

theorem sq1K64_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 64) :
    tmCost (fun _ => false) 64 c x ≠ (64, 22) :=
  sq1_empty_ne_of_table (k := 8) (by norm_num) sq1K64_table h

/-! ## Square-root base bound (header lemmas are before the Refutation section; see psi_bound below) -/

def erank : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rank cf) (rank cg)
  | .comp cf cg => max (rank cf) (rank cg)
  | .prec cf cg => max (rank cf) (rank cg)
  | .rfind' cf => rank cf

def fFac (F : Nat) : OCode → Nat → Nat
  | .prec _ _, x => x.unpair.2 + 1
  | .rfind' _, x => (Nat.sqrt F + 3) - x.unpair.2
  | _, _ => 1

theorem erank_le_rank (d : OCode) : erank d ≤ rank d := by
  cases d <;> simp [erank, rank] <;> omega

theorem fFac_le_sqrt_add_three (F : Nat) (c : OCode) (z : Nat)
    (hz : z ≤ F) : fFac F c z ≤ Nat.sqrt F + 3 := by
  have h1 : z.unpair.2 ≤ Nat.sqrt F :=
    le_trans (snd_unpair_le_sqrt z) (Nat.sqrt_le_sqrt hz)
  cases c <;> simp [fFac] <;> omega

/-- Child factor bound: if `rank d <= E`, the Ψ-factor of `d` at
fuel `F` and input `z <= F` is at most `codeSize d * (sqrt F+3)^E`. -/
theorem psi_factor_le (F E : Nat) (d : OCode) (z : Nat) (hz : z ≤ F)
    (hE : rank d ≤ E) :
    codeSize d * (Nat.sqrt F + 3) ^ (erank d) * fFac F d z
      ≤ codeSize d * (Nat.sqrt F + 3) ^ E := by
  have hf : fFac F d z ≤ Nat.sqrt F + 3 :=
    fFac_le_sqrt_add_three F d z hz
  cases d with
  | prec f g =>
    have hE' : erank (.prec f g) + 1 ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.prec f g) * (Nat.sqrt F + 3) ^ (erank (.prec f g))
          * fFac F (.prec f g) z
        ≤ codeSize (.prec f g) * (Nat.sqrt F + 3) ^ (erank (.prec f g))
          * (Nat.sqrt F + 3) :=
        Nat.mul_le_mul_left _ hf
      _ = codeSize (.prec f g)
          * (Nat.sqrt F + 3) ^ (erank (.prec f g) + 1) := by
          rw [pow_succ]; ring
      _ ≤ codeSize (.prec f g) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) hE')
  | rfind' f =>
    have hE' : erank (.rfind' f) + 1 ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.rfind' f) * (Nat.sqrt F + 3) ^ (erank (.rfind' f))
          * fFac F (.rfind' f) z
        ≤ codeSize (.rfind' f) * (Nat.sqrt F + 3) ^ (erank (.rfind' f))
          * (Nat.sqrt F + 3) :=
        Nat.mul_le_mul_left _ hf
      _ = codeSize (.rfind' f)
          * (Nat.sqrt F + 3) ^ (erank (.rfind' f) + 1) := by
          rw [pow_succ]; ring
      _ ≤ codeSize (.rfind' f) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) hE')
  | zero =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | succ =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | left =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | right =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | query =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | pair f g =>
    have hf1 : fFac F (.pair f g) z = 1 := by simp [fFac]
    have he : erank (.pair f g) ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.pair f g) * (Nat.sqrt F + 3) ^ (erank (.pair f g))
          * fFac F (.pair f g) z
        = codeSize (.pair f g) * (Nat.sqrt F + 3) ^ (erank (.pair f g)) := by
          rw [hf1]; ring
      _ ≤ codeSize (.pair f g) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) he)
  | comp f g =>
    have hf1 : fFac F (.comp f g) z = 1 := by simp [fFac]
    have he : erank (.comp f g) ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.comp f g) * (Nat.sqrt F + 3) ^ (erank (.comp f g))
          * fFac F (.comp f g) z
        = codeSize (.comp f g) * (Nat.sqrt F + 3) ^ (erank (.comp f g)) := by
          rw [hf1]; ring
      _ ≤ codeSize (.comp f g) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) he)

theorem psi_bound (O : Nat → Bool) :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) →
      q ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    have hBmono : Nat.sqrt F + 3 ≤ Nat.sqrt (F + 1) + 3 :=
      Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 3
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | left =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | right =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | query =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf x yf qf hf
            have h2 := ihg x yg qg hg
            have h1' := le_trans h1
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf x (by omega)
                (Nat.le_max_left _ _))
            have h2' := le_trans h2
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cg x (by omega)
                (Nat.le_max_right _ _))
            show qf + qg ≤ codeSize (.pair cf cg)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.pair cf cg))
              * fFac (F + 1) (.pair cf cg) x
            simp only [codeSize, erank, fFac, Nat.mul_one]
            calc qf + qg
                ≤ codeSize cf * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                  + codeSize cg
                    * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ O (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hyg : yg ≤ F := eval_succ_guard hf
            have h1 := ihg x yg qg hg
            have h2 := ihf yg yf qf hf
            have h1' := le_trans h1
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cg x (by omega)
                (Nat.le_max_right _ _))
            have h2' := le_trans h2
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf yg (by omega)
                (Nat.le_max_left _ _))
            show qg + qf ≤ codeSize (.comp cf cg)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.comp cf cg))
              * fFac (F + 1) (.comp cf cg) x
            simp only [codeSize, erank, fFac, Nat.mul_one]
            calc qg + qf
                ≤ codeSize cg * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                  + codeSize cf
                    * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have ha : a ≤ F := eval_succ_guard hf
            have h1 := ihf a yf qf hf
            have h1' := le_trans h1
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf a (by omega)
                (Nat.le_max_left _ _))
            show qf ≤ codeSize (.prec cf cg)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.prec cf cg))
              * fFac (F + 1) (.prec cf cg) (Nat.pair a 0)
            simp only [codeSize, erank, fFac, Nat.unpair_pair]
            calc qf ≤ codeSize cf
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) := h1'
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                  * (0 + 1) := by
                  have hP : 0 ≤ (Nat.sqrt (F + 1) + 3)
                      ^ (max (rank cf) (rank cg)) := Nat.zero_le _
                  nlinarith [hP, Nat.zero_le (codeSize cf),
                    Nat.zero_le (codeSize cg)]
        | succ m =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ O (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have ha : a ≤ F := eval_succ_guard hf
                have hz : Nat.pair a (Nat.pair m i) ≤ F :=
                  eval_succ_guard hg
                have hqb := ihf a yf qb hf
                have hqz := ihg _ z qz hg
                have hqi := ihF (.prec cf cg) (Nat.pair a m) i qi hrec
                have hqb' := le_trans hqb
                  (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf a (by omega)
                    (Nat.le_max_left _ _))
                have hqz' := le_trans hqz
                  (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cg
                    (Nat.pair a (Nat.pair m i)) (by omega) (Nat.le_max_right _ _))
                have hqi' : qi ≤ (1 + codeSize cf + codeSize cg)
                    * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                    * (m + 1) := by
                  have h1 : (Nat.sqrt F + 3) ^ (erank (.prec cf cg))
                      ≤ (Nat.sqrt (F + 1) + 3)
                        ^ (max (rank cf) (rank cg)) := by
                    simp only [erank]
                    exact Nat.pow_le_pow_left hBmono _
                  have h2 : fFac F (.prec cf cg) (Nat.pair a m) = m + 1 := by
                    simp [fFac, Nat.unpair_pair]
                  calc qi ≤ codeSize (.prec cf cg)
                        * (Nat.sqrt F + 3) ^ (erank (.prec cf cg))
                        * fFac F (.prec cf cg) (Nat.pair a m) := hqi
                    _ = (1 + codeSize cf + codeSize cg)
                        * (Nat.sqrt F + 3) ^ (erank (.prec cf cg)) * (m + 1) := by
                        rw [h2]; simp [codeSize]
                    _ ≤ (1 + codeSize cf + codeSize cg)
                        * (Nat.sqrt (F + 1) + 3)
                          ^ (max (rank cf) (rank cg)) * (m + 1) := by
                        apply Nat.mul_le_mul_right
                        exact Nat.mul_le_mul_left _ h1
                show qb + qi + qz ≤ codeSize (.prec cf cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (erank (.prec cf cg))
                  * fFac (F + 1) (.prec cf cg) (Nat.pair a (m + 1))
                simp only [codeSize, erank, fFac, Nat.unpair_pair]
                nlinarith [hqb', hqz', hqi',
                  Nat.zero_le ((Nat.sqrt (F + 1) + 3)
                    ^ (max (rank cf) (rank cg)))]
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hmle : m ≤ Nat.sqrt F := by
          rw [Nat.le_sqrt]
          have hsq := sq_snd_le_pair a m
          omega
        cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          have hqx := ihf _ yv qx hf
          have hqx' := le_trans hqx
            (psi_factor_le (F + 1) (rank cf) cf (Nat.pair a m) (by omega) le_rfl)
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            show qx ≤ codeSize (.rfind' cf)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.rfind' cf))
              * fFac (F + 1) (.rfind' cf) (Nat.pair a m)
            simp only [codeSize, erank, fFac, Nat.unpair_pair]
            have hm2 : m < Nat.sqrt (F + 1) + 3 := by
              have hle := Nat.sqrt_le_sqrt (show F ≤ F + 1 by omega)
              omega
            calc qx ≤ codeSize cf
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf) := hqx'
              _ ≤ (1 + codeSize cf)
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf) :=
                Nat.mul_le_mul_right _ (by omega)
              _ ≤ (1 + codeSize cf)
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                  * ((Nat.sqrt (F + 1) + 3) - m) :=
                Nat.le_mul_of_pos_right _ (by omega)
          · cases hrec : OEvalnQ O F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqr := ihF (.rfind' cf) _ res qr hrec
              have hqr' : qr ≤ (1 + codeSize cf)
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                  * ((Nat.sqrt (F + 1) + 3) - (m + 1)) := by
                have h1 : (Nat.sqrt F + 3) ^ (erank (.rfind' cf))
                    ≤ (Nat.sqrt (F + 1) + 3) ^ (rank cf) := by
                  simp only [erank]
                  exact Nat.pow_le_pow_left hBmono _
                have h2 : fFac F (.rfind' cf) (Nat.pair a (m + 1))
                    ≤ (Nat.sqrt (F + 1) + 3) - (m + 1) := by
                  simp only [fFac, Nat.unpair_pair]
                  exact Nat.sub_le_sub_right hBmono _
                calc qr ≤ codeSize (.rfind' cf)
                      * (Nat.sqrt F + 3) ^ (erank (.rfind' cf))
                      * fFac F (.rfind' cf) (Nat.pair a (m + 1)) := hqr
                  _ = (1 + codeSize cf)
                      * (Nat.sqrt F + 3) ^ (erank (.rfind' cf))
                      * fFac F (.rfind' cf) (Nat.pair a (m + 1)) := by
                      simp [codeSize]
                  _ ≤ (1 + codeSize cf)
                      * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                      * ((Nat.sqrt (F + 1) + 3) - (m + 1)) := by
                      apply Nat.mul_le_mul _ h2
                      exact Nat.mul_le_mul_left _ h1
              show qx + qr ≤ codeSize (.rfind' cf)
                * (Nat.sqrt (F + 1) + 3) ^ (erank (.rfind' cf))
                * fFac (F + 1) (.rfind' cf) (Nat.pair a m)
              simp only [codeSize, erank, fFac, Nat.unpair_pair]
              have hm2 : m < Nat.sqrt (F + 1) + 3 := by
                have hle := Nat.sqrt_le_sqrt (show F ≤ F + 1 by omega)
                omega
              calc qx + qr ≤ codeSize cf
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    + (1 + codeSize cf)
                      * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                      * ((Nat.sqrt (F + 1) + 3) - (m + 1)) :=
                  Nat.add_le_add hqx' hqr'
                _ ≤ (1 + codeSize cf)
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    + (1 + codeSize cf)
                      * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                      * ((Nat.sqrt (F + 1) + 3) - (m + 1)) :=
                  Nat.add_le_add_right
                    (Nat.mul_le_mul_right _ (by omega)) _
                _ = (1 + codeSize cf)
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    * (((Nat.sqrt (F + 1) + 3) - (m + 1)) + 1) := by ring
                _ = (1 + codeSize cf)
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    * ((Nat.sqrt (F + 1) + 3) - m) := by
                    congr 1
                    omega
      · simp [OEvalnQ, hx] at h

/-- Clock form of the square-root bound, for any oracle. -/
theorem psi_tmCost_bound (O : Nat → Bool) (F : Nat) (c : OCode)
    (x q : Nat) (h : tmCost O F c x = (F, q)) :
    q ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x := by
  cases he : OEvalnQ O F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact psi_bound O F c x y q he

/-! ## Gadget family: nested rfind' search at threshold oracle

Replayed with attribution from `CombinedClockShadow.lean`:
`tmCost_guard`, `tmCost_pair_zero`, `padPair` and its two lemmas
(pairing a code with `.zero` preserves `tmCost` exactly, at every
fuel, input and oracle; size grows by 2 per layer).

New material: the threshold-oracle evaluation of `rfind' query`
(inner search stops at the first index whose pair exceeds the
threshold), the two-level gadget
`G2b = rfind' (comp right (rfind' query))` evaluated at inputs
`pair 1 m`, and the resulting oracle gadget families at both
squared clocks, for every `a >= 2` with `M = a^2 + a` and
`k = M + 2`: query count `M(M+1)/2 + 1` at `clockSq1` (input 2)
and `(M-1)M/2 + 1` at `clockSq0` (input 3), at clock value
`k^2`, threshold `(M-2)^2 + 1`. The inner search at outer step
`m <= M-1` stops at index `M-1` (whose second unpair component
is `a ≠ 0`, so the outer search continues), and at step `M` it
stops at `M` (second component 0, outer search stops). These are
oracle-reach theorems only; no empty-side upper bound below
these values is proved in this file. -/

theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

theorem tmCost_pair_zero (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    tmCost O F (.pair c .zero) x = tmCost O F c x := by
  cases F with
  | zero => simp [tmCost, OEvalnQ]
  | succ k =>
    by_cases hx : x ≤ k
    · cases h : OEvalnQ O (k + 1) c x with
      | none => simp [tmCost, OEvalnQ, hx, h]
      | some r =>
        obtain ⟨y, q⟩ := r
        simp [tmCost, OEvalnQ, hx, h]
    · have hg := tmCost_guard (O := O) (k := k) (c := c) (x := x) (by omega)
      rw [hg]
      simp [tmCost, OEvalnQ, hx]

def padPair : OCode → Nat → OCode
  | c, 0 => c
  | c, k + 1 => .pair (padPair c k) .zero

theorem padPair_size (c : OCode) :
    ∀ k, codeSize (padPair c k) = codeSize c + 2 * k := by
  intro k
  induction k with
  | zero => simp [padPair]
  | succ k ih =>
    simp [padPair, codeSize, ih]
    omega

theorem padPair_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    ∀ k, tmCost O F (padPair c k) x = tmCost O F c x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show tmCost O F (.pair (padPair c k) .zero) x = _
    rw [tmCost_pair_zero, ih]

/-- Inner search: `rfind' query` under the threshold oracle
`fun n => decide (n <= T)` at input `pair a m` and fuel `F`
stops at the first index `m + t` whose pair exceeds `T`,
returning it with `t + 1` queries, provided every queried pair
is within the fuel guard at its step. -/
theorem rfind_query_threshold (T : Nat) :
    ∀ (t F a m : Nat), t < F →
      T < Nat.pair a (m + t) →
      (∀ j < t, Nat.pair a (m + j) ≤ T) →
      (∀ j ≤ t, Nat.pair a (m + j) ≤ F - j - 1) →
      OEvalnQ (fun n => decide (n ≤ T)) F (.rfind' .query)
        (Nat.pair a m) = some (m + t, t + 1) := by
  intro t
  induction t with
  | zero =>
    intro F a m hF hstop _ hguard
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    have hg0 : Nat.pair a m ≤ f := by
      have := hguard 0 (by omega)
      simp at this
      omega
    have hT : ¬ Nat.pair a m ≤ T := by
      have := hstop
      simp at this
      omega
    simp [OEvalnQ, Nat.unpair_pair, hg0, hT]
  | succ t ih =>
    intro F a m hF hstop hbefore hguard
    obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
    have hg0 : Nat.pair a m ≤ f := by
      have := hguard 0 (by omega)
      simp at this
      omega
    have hT0 : Nat.pair a m ≤ T := by
      have := hbefore 0 (by omega)
      simpa using this
    have hrec := ih f a (m + 1) (by omega)
      (by
        have h1 : m + 1 + t = m + (t + 1) := by ring
        rw [h1]
        exact hstop)
      (by
        intro j hj
        have := hbefore (j + 1) (by omega)
        have h1 : m + 1 + j = m + (j + 1) := by ring
        rw [h1]
        exact this)
      (by
        intro j hj
        have hthis := hguard (j + 1) (by omega)
        have h1 : m + 1 + j = m + (j + 1) := by ring
        rw [h1]
        have h2 : f + 1 - (j + 1) - 1 = f - j - 1 := by omega
        rw [h2] at hthis
        exact hthis)
    simp [OEvalnQ, Nat.unpair_pair, hg0, hT0, hrec]
    congr 1
    omega

/-- Pair values at first component 1 (used by the gadget):
for `1 < j`, `pair 1 j = j^2 + 1`; in all cases `pair 1 j` is
bounded by the displayed formula. -/
theorem pair_one_lt (j : Nat) (hj : 1 < j) :
    Nat.pair 1 j = j * j + 1 := by
  rw [pair_eq]
  simp [hj]

theorem pair_one_le (j M : Nat) (hj : j ≤ M) (hM : 2 ≤ M) :
    Nat.pair 1 j ≤ M * M + 1 := by
  by_cases hj1 : 1 < j
  · rw [pair_one_lt j hj1]
    have hmono : j * j ≤ M * M := Nat.mul_le_mul hj hj
    omega
  · have hjle1 : j ≤ 1 := by omega
    interval_cases j
    · have h1 : Nat.pair 1 0 = 2 := rfl
      rw [h1]
      nlinarith [hM]
    · have h1 : Nat.pair 1 1 = 3 := rfl
      rw [h1]
      nlinarith [hM]

def gadget2b : OCode := .rfind' (.comp .right (.rfind' .query))

theorem gadget2b_size : codeSize gadget2b = 5 := rfl


/-- Outer two-level search. With `M = a^2 + a` (`a >= 2`),
threshold `T = (M-2)^2 + 1`, fuel `g` at outer step `m` satisfying
the guard inequalities below, the gadget at input `pair 1 m`
returns `M` with `d(d+1)/2 + 1` queries, where `d = M - m`: the
inner search stops at `M-1` (second unpair component `a ≠ 0`) for
`m <= M-1`, and at `M` (second component 0) for `m = M`. -/
theorem gadget2b_eval_from (a T M : Nat) (ha : 2 ≤ a)
    (hM : M = a * a + a) (hT : T = (M - 2) * (M - 2) + 1) :
    ∀ (d m g : Nat), m + d = M →
      (∀ j, m ≤ j → j ≤ M → Nat.pair 1 j ≤ g - (j - m) - 1) →
      OEvalnQ (fun n => decide (n ≤ T)) g gadget2b
        (Nat.pair 1 m) = some (M, d * (d + 1) / 2 + 1) := by
  have hM6 : 6 ≤ M := by
    rw [hM]
    nlinarith [ha]
  have hpairM1 : Nat.pair 1 (M - 1) = (M - 1) * (M - 1) + 1 :=
    pair_one_lt (M - 1) (by omega)
  have hpairM : Nat.pair 1 M = M * M + 1 :=
    pair_one_lt M (by omega)
  have hunpairM1 : (M - 1).unpair.2 = a := by
    have h1 : Nat.pair (a - 1) a = M - 1 := by
      rw [pair_eq, hM]
      have hlt : a - 1 < a := by omega
      simp only [hlt, if_true]
      omega
    have h2 := Nat.unpair_pair (a - 1) a
    rw [h1] at h2
    have h3 : (M - 1).unpair = (a - 1, a) := h2
    rw [h3]
  have hunpairM : M.unpair.2 = 0 := by
    have h1 : Nat.pair a 0 = M := by
      rw [pair_eq, hM]
      simp
    have h2 := Nat.unpair_pair a 0
    rw [h1] at h2
    rw [h2]
  intro d
  induction d with
  | zero =>
    intro m g hm hguard
    have hmM : m = M := by omega
    subst m
    have hg1 : 1 ≤ g := by
      have h1 := hguard M le_rfl le_rfl
      rw [hpairM] at h1
      simp at h1
      omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hinner : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        (.rfind' .query) (Nat.pair 1 M) = some (M, 1) := by
      have h := rfind_query_threshold T 0 (g' + 1) 1 M (by omega) (by
        simp only [Nat.add_zero]
        rw [hpairM, hT]
        obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith [Nat.zero_le n]) (by intro j hj; omega) (by
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.add_zero, Nat.sub_zero]
        have h1 := hguard M le_rfl le_rfl
        simp at h1 ⊢
        omega)
      simpa using h
    have hgM : M ≤ g' := by
      have h1 := hguard M le_rfl le_rfl
      simp at h1
      rw [hpairM] at h1
      have hMM : M ≤ M * M := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hright : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        .right M = some (0, 0) := by
      simp [OEvalnQ, hgM, hunpairM]
    have hgouter : Nat.pair 1 M ≤ g' := by
      have h1 := hguard M le_rfl le_rfl
      simp at h1
      omega
    simp [gadget2b, OEvalnQ, Nat.unpair_pair, hgouter, hinner, hright,
      hunpairM, hgM]
  | succ d ih =>
    intro m g hm hguard
    have hg1 : 1 ≤ g := by
      have h1 := hguard (M - 1) (by omega) (by omega)
      rw [hpairM1] at h1
      have hidx : (M - 1) - m = d := by omega
      rw [hidx] at h1
      omega
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hinner : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        (.rfind' .query) (Nat.pair 1 m) = some (M - 1, d + 1) := by
      have h := rfind_query_threshold T d (g' + 1) 1 m (by
        have h1 := hguard (M - 1) (by omega) (by omega)
        rw [hpairM1] at h1
        have hidx : (M - 1) - m = d := by omega
        rw [hidx] at h1
        omega) (by
        have hidx : m + d = M - 1 := by omega
        rw [hidx, hpairM1, hT]
        obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith [Nat.zero_le n, show 4 <= n by omega]) (by
        intro j hj
        have hjle : m + j ≤ M - 2 := by omega
        have hle := pair_one_le (m + j) (M - 2) hjle (by omega)
        rw [hT]
        exact hle) (by
        intro j hj
        have h1 := hguard (m + j) (by omega) (by omega)
        have hidx : (m + j) - m = j := by omega
        rw [hidx] at h1
        simpa using h1)
      have hidx : m + d = M - 1 := by omega
      rw [hidx] at h
      simpa using h
    have hgM : M - 1 ≤ g' := by
      have h1 := hguard (M - 1) (by omega) (by omega)
      rw [hpairM1] at h1
      have hidx : (M - 1) - m = d := by omega
      rw [hidx] at h1
      have hMM : M - 1 ≤ (M - 1) * (M - 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hright : OEvalnQ (fun n => decide (n ≤ T)) (g' + 1)
        .right (M - 1) = some (a, 0) := by
      simp [OEvalnQ, hgM, hunpairM1]
    have hgouter : Nat.pair 1 m ≤ g' := by
      have h1 := hguard m le_rfl (by omega)
      simp at h1
      omega
    have hrec := ih (m + 1) g' (by omega) (by
      intro j hj1 hj2
      have h1 := hguard j (by omega) hj2
      omega)
    have hrec' : OEvalnQ (fun n => decide (n ≤ T)) g'
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 (m + 1))
        = some (M, d * (d + 1) / 2 + 1) := hrec
    have ha0 : a ≠ 0 := by omega
    have hqeq : (d + 1) * (d + 2) / 2 + 1
        = (d + 1) + (d * (d + 1) / 2 + 1) := by
      have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      omega
    simp [gadget2b, OEvalnQ, Nat.unpair_pair, hgouter, hinner, hright,
      ha0, hrec', hqeq, hunpairM1, hgM]

/-- Oracle gadget family at `clockSq1`: for every `a >= 2`, with
`M = a^2 + a` and `k = M + 2`, the padded gadget at input 2 under
the threshold `(M-2)^2 + 1` attains `M(M+1)/2 + 1` queries at
clock value `k^2`. -/
theorem gadget2b_family_sq1 (a : Nat) (ha : 2 ≤ a) :
    OracleAttainsAt clockSq1 ((a * a + a + 2) ^ 2)
      ((a * a + a) * (a * a + a + 1) / 2 + 1) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = a * a + a := ⟨a * a + a, rfl⟩
  have hM6 : 6 ≤ M := by
    rw [hMdef]
    nlinarith [ha]
  obtain ⟨t, htM⟩ : ∃ t, M = 2 * t + 6 := by
    have hev : Even (a * (a + 1)) := Nat.even_mul_succ_self a
    obtain ⟨r, hr⟩ := hev
    have hMeq : M = a * (a + 1) := by rw [hMdef]; ring
    have hr2 : a * (a + 1) = 2 * r := by omega
    have h6 : 6 ≤ a * (a + 1) := by nlinarith [ha]
    exact ⟨r - 3, by rw [hMeq, hr2]; omega⟩
  refine ⟨padPair gadget2b t, 2, fun n => decide (n ≤ (M - 2) * (M - 2) + 1),
    ?_, ?_⟩
  · show clockSq1 (padPair gadget2b t, 2) = (a * a + a + 2) ^ 2
    rw [← hMdef]
    simp [clockSq1, padPair_size, gadget2b_size]
    congr 1
    omega
  · rw [← hMdef]
    have heval : OEvalnQ (fun n => decide (n ≤ (M - 2) * (M - 2) + 1))
        ((M + 2) ^ 2) gadget2b (Nat.pair 1 0)
        = some (M, M * (M + 1) / 2 + 1) := by
      have h := gadget2b_eval_from a ((M - 2) * (M - 2) + 1) M ha hMdef rfl
        M 0 ((M + 2) ^ 2) (by omega) (by
        intro j hj1 hj2
        have hle := pair_one_le j M hj2 (by omega)
        simp only [Nat.sub_zero]
        have hexp : (M + 2) ^ 2 = M * M + 4 * M + 4 := by ring
        rw [hexp]
        omega)
      simpa using h
    have hpair102 : Nat.pair 1 0 = 2 := rfl
    rw [hpair102] at heval
    have htm : tmCost (fun n => decide (n ≤ (M - 2) * (M - 2) + 1))
        ((M + 2) ^ 2) gadget2b 2 = ((M + 2) ^ 2, M * (M + 1) / 2 + 1) := by
      simp [tmCost, heval]
    rw [padPair_tmCost]
    exact htm

/-- Oracle gadget family at `clockSq0`: same padded gadget at
input 3 (`pair 1 1`), attaining `(M-1)M/2 + 1` queries at clock
value `(M+2)^2` where `M = a^2 + a`. -/
theorem gadget2b_family_sq0 (a : Nat) (ha : 2 ≤ a) :
    OracleAttainsAt clockSq0 ((a * a + a + 2) ^ 2)
      ((a * a + a - 1) * (a * a + a) / 2 + 1) := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = a * a + a := ⟨a * a + a, rfl⟩
  have hM6 : 6 ≤ M := by
    rw [hMdef]
    nlinarith [ha]
  obtain ⟨t, htM⟩ : ∃ t, M = 2 * t + 6 := by
    have hev : Even (a * (a + 1)) := Nat.even_mul_succ_self a
    obtain ⟨r, hr⟩ := hev
    have hMeq : M = a * (a + 1) := by rw [hMdef]; ring
    have hr2 : a * (a + 1) = 2 * r := by omega
    have h6 : 6 ≤ a * (a + 1) := by nlinarith [ha]
    exact ⟨r - 3, by rw [hMeq, hr2]; omega⟩
  refine ⟨padPair gadget2b t, 3, fun n => decide (n ≤ (M - 2) * (M - 2) + 1),
    ?_, ?_⟩
  · show clockSq0 (padPair gadget2b t, 3) = (a * a + a + 2) ^ 2
    rw [← hMdef]
    simp [clockSq0, padPair_size, gadget2b_size]
    congr 1
    omega
  · rw [← hMdef]
    have heval : OEvalnQ (fun n => decide (n ≤ (M - 2) * (M - 2) + 1))
        ((M + 2) ^ 2) gadget2b (Nat.pair 1 1)
        = some (M, (M - 1) * M / 2 + 1) := by
      have h := gadget2b_eval_from a ((M - 2) * (M - 2) + 1) M ha hMdef rfl
        (M - 1) 1 ((M + 2) ^ 2) (by omega) (by
        intro j hj1 hj2
        have hle := pair_one_le j M hj2 (by omega)
        have hexp : (M + 2) ^ 2 = M * M + 4 * M + 4 := by ring
        rw [hexp]
        omega)
      have hq : (M - 1) * ((M - 1) + 1) / 2 + 1 = (M - 1) * M / 2 + 1 := by
        congr 1
        rw [show (M - 1) + 1 = M by omega]
      rw [hq] at h
      exact h
    have hpair113 : Nat.pair 1 1 = 3 := rfl
    rw [hpair113] at heval
    have htm : tmCost (fun n => decide (n ≤ (M - 2) * (M - 2) + 1))
        ((M + 2) ^ 2) gadget2b 3 = ((M + 2) ^ 2, (M - 1) * M / 2 + 1) := by
      simp [tmCost, heval]
    rw [padPair_tmCost]
    exact htm

/-- Prec iteration bound (any oracle): a successful `prec`
evaluation at fuel `F+1` with `m+1` rounds has `m <= sqrt (sqrt F)`.
The last round evaluates `cg` at `pair a (pair m i)`, whose fuel
guard gives `pair m i <= sqrt F`, and `m * m <= pair m i`. -/
theorem prec_iter_le {O : Nat → Bool} {F : Nat} {cf cg : OCode}
    {a m y q : Nat}
    (h : OEvalnQ O (F + 1) (.prec cf cg) (Nat.pair a (m + 1))
      = some (y, q)) :
    m ≤ Nat.sqrt (Nat.sqrt F) := by
  have hx : Nat.pair a (m + 1) ≤ F := eval_succ_guard h
  cases hf : OEvalnQ O (F + 1) cf a with
  | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
  | some pf =>
    obtain ⟨yf, qb⟩ := pf
    cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
    | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
    | some pr =>
      obtain ⟨i, qi⟩ := pr
      cases hg : OEvalnQ O (F + 1) cg (Nat.pair a (Nat.pair m i)) with
      | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
      | some pg =>
        have hz : Nat.pair a (Nat.pair m i) ≤ F := eval_succ_guard hg
        have h1 : Nat.pair m i * Nat.pair m i ≤ F :=
          le_trans (sq_snd_le_pair a (Nat.pair m i)) hz
        have h2 : Nat.pair m i ≤ Nat.sqrt F := Nat.le_sqrt.mpr h1
        have h3 : m * m ≤ Nat.pair m i := sq_fst_le_pair m i
        exact Nat.le_sqrt.mpr (le_trans h3 h2)

/-! ## Empty-oracle collapse of nested rfind' query forms

Under the empty oracle, `rfind' query` stops after one query:
the query answer is 0, so it returns the starting second
component. Consequently `comp right (rfind' query)` and
`comp left (rfind' query)` at input `pair a m` return
`snd(unpair m)` resp. `fst(unpair m)` with one query, and the
outer searches `rfind' (comp right (rfind' query))` resp.
`rfind' (comp left (rfind' query))` stop at the first triangular
resp. square index at or after `m`, within `3*sqrt m + 3` resp.
`2*sqrt m + 2` steps. These are the nested forms in which the
empty oracle collapses an oracle search of length up to
`sqrt F` to length `O(sqrt m)`. The general hitting-time bound
for arbitrary predicate codes under the empty oracle is not
proved here (see loop_sqbound_03); these lemmas cover the
nested-query shapes. -/

theorem empty_rfind_query (f a m : Nat) (hguard : Nat.pair a m ≤ f) :
    OEvalnQ (fun _ => false) (f + 1) (.rfind' .query) (Nat.pair a m)
      = some (m, 1) := by
  simp [OEvalnQ, Nat.unpair_pair, hguard]

theorem empty_comp_right_rfind_query (f a m : Nat)
    (hguard : Nat.pair a m ≤ f) (hm : m ≤ f) :
    OEvalnQ (fun _ => false) (f + 1)
      (.comp .right (.rfind' .query)) (Nat.pair a m)
      = some (m.unpair.2, 1) := by
  have h1 : OEvalnQ (fun _ => false) (f + 1) (.rfind' .query)
      (Nat.pair a m) = some (m, 1) :=
    empty_rfind_query f a m hguard
  simp [OEvalnQ, Nat.unpair_pair, hguard, hm, h1]

theorem empty_comp_left_rfind_query (f a m : Nat)
    (hguard : Nat.pair a m ≤ f) (hm : m ≤ f) :
    OEvalnQ (fun _ => false) (f + 1)
      (.comp .left (.rfind' .query)) (Nat.pair a m)
      = some (m.unpair.1, 1) := by
  have h1 : OEvalnQ (fun _ => false) (f + 1) (.rfind' .query)
      (Nat.pair a m) = some (m, 1) :=
    empty_rfind_query f a m hguard
  simp [OEvalnQ, Nat.unpair_pair, hguard, hm, h1]

/-- Triangular numbers are exactly the indices with second unpair
component 0: `j.unpair.2 = 0` iff `j = t*t + t` for
`t = j.unpair.1`. -/
theorem pair_fst_zero (j : Nat) (hj : j.unpair.2 = 0) :
    j = j.unpair.1 * j.unpair.1 + j.unpair.1 := by
  have h := Nat.pair_unpair j
  rw [hj] at h
  rw [pair_eq] at h
  simp at h
  omega

theorem pair_snd_zero (j : Nat) (hj : j.unpair.1 = 0) :
    j = j.unpair.2 * j.unpair.2 := by
  have h := Nat.pair_unpair j
  rw [hj, pair_eq] at h
  by_cases hs : 0 < j.unpair.2
  · rw [if_pos hs] at h
    omega
  · rw [if_neg hs] at h
    have h0 : j.unpair.2 = 0 := by omega
    rw [h0] at h ⊢
    omega

/-- Empty outer search with predicate `snd(unpair ·)`: stops at
the first triangular index `V >= m` at which the predicate is 0,
with `V - m + 1` queries (one inner query per step). -/
theorem empty_rfind_comp_right_eval (V : Nat) :
    ∀ (d m f : Nat), m + d = V → V.unpair.2 = 0 →
      (∀ j, m ≤ j → j < V → j.unpair.2 ≠ 0) →
      (∀ j, m ≤ j → j ≤ V → Nat.pair 1 j ≤ f - (j - m) - 1 ∧
        j ≤ f - (j - m) - 1) →
      OEvalnQ (fun _ => false) f
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 m)
        = some (V, d + 1) := by
  intro d
  induction d with
  | zero =>
    intro m f hm hV _ hguard
    have hmV : m = V := by omega
    subst m
    have hg := hguard V le_rfl le_rfl
    obtain ⟨hg1, hg2⟩ := hg
    simp at hg1 hg2
    have hpairpos : 1 ≤ Nat.pair 1 V := by
      rw [pair_eq]
      split_ifs <;> omega
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair 1 V ≤ f' := by omega
    have hcomp : OEvalnQ (fun _ => false) (f' + 1)
        (.comp .right (.rfind' .query)) (Nat.pair 1 V)
        = some (V.unpair.2, 1) :=
      empty_comp_right_rfind_query f' 1 V hg1 hg2
    simp [OEvalnQ, Nat.unpair_pair, hg1', hcomp, hV]
  | succ d ih =>
    intro m f hm hV hbefore hguard
    have hg := hguard m le_rfl (by omega)
    obtain ⟨hg1, hg2⟩ := hg
    simp at hg1 hg2
    have hpairpos : 1 ≤ Nat.pair 1 m := by
      rw [pair_eq]
      split_ifs <;> omega
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair 1 m ≤ f' := by omega
    have hcomp : OEvalnQ (fun _ => false) (f' + 1)
        (.comp .right (.rfind' .query)) (Nat.pair 1 m)
        = some (m.unpair.2, 1) :=
      empty_comp_right_rfind_query f' 1 m hg1 hg2
    have hne : m.unpair.2 ≠ 0 := hbefore m le_rfl (by omega)
    have hrec := ih (m + 1) f' (by omega) hV (by
      intro j hj1 hj2
      exact hbefore j (by omega) hj2) (by
      intro j hj1 hj2
      have h1 := hguard j (by omega) hj2
      constructor <;> omega)
    have hrec' : OEvalnQ (fun _ => false) f'
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 (m + 1))
        = some (V, d + 1) := hrec
    simp [OEvalnQ, Nat.unpair_pair, hg1', hcomp, hne, hrec']
    omega

/-- Empty outer search with predicate `fst(unpair ·)`: stops at
the first square index `V >= m`, with `V - m + 1` queries. -/
theorem empty_rfind_comp_left_eval (V : Nat) :
    ∀ (d m f : Nat), m + d = V → V.unpair.1 = 0 →
      (∀ j, m ≤ j → j < V → j.unpair.1 ≠ 0) →
      (∀ j, m ≤ j → j ≤ V → Nat.pair 1 j ≤ f - (j - m) - 1 ∧
        j ≤ f - (j - m) - 1) →
      OEvalnQ (fun _ => false) f
        (.rfind' (.comp .left (.rfind' .query))) (Nat.pair 1 m)
        = some (V, d + 1) := by
  intro d
  induction d with
  | zero =>
    intro m f hm hV _ hguard
    have hmV : m = V := by omega
    subst m
    have hg := hguard V le_rfl le_rfl
    obtain ⟨hg1, hg2⟩ := hg
    simp at hg1 hg2
    have hpairpos : 1 ≤ Nat.pair 1 V := by
      rw [pair_eq]
      split_ifs <;> omega
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair 1 V ≤ f' := by omega
    have hcomp : OEvalnQ (fun _ => false) (f' + 1)
        (.comp .left (.rfind' .query)) (Nat.pair 1 V)
        = some (V.unpair.1, 1) :=
      empty_comp_left_rfind_query f' 1 V hg1 hg2
    simp [OEvalnQ, Nat.unpair_pair, hg1', hcomp, hV]
  | succ d ih =>
    intro m f hm hV hbefore hguard
    have hg := hguard m le_rfl (by omega)
    obtain ⟨hg1, hg2⟩ := hg
    simp at hg1 hg2
    have hpairpos : 1 ≤ Nat.pair 1 m := by
      rw [pair_eq]
      split_ifs <;> omega
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair 1 m ≤ f' := by omega
    have hcomp : OEvalnQ (fun _ => false) (f' + 1)
        (.comp .left (.rfind' .query)) (Nat.pair 1 m)
        = some (m.unpair.1, 1) :=
      empty_comp_left_rfind_query f' 1 m hg1 hg2
    have hne : m.unpair.1 ≠ 0 := hbefore m le_rfl (by omega)
    have hrec := ih (m + 1) f' (by omega) hV (by
      intro j hj1 hj2
      exact hbefore j (by omega) hj2) (by
      intro j hj1 hj2
      have h1 := hguard j (by omega) hj2
      constructor <;> omega)
    have hrec' : OEvalnQ (fun _ => false) f'
        (.rfind' (.comp .left (.rfind' .query))) (Nat.pair 1 (m + 1))
        = some (V, d + 1) := hrec
    simp [OEvalnQ, Nat.unpair_pair, hg1', hcomp, hne, hrec']
    omega



/-! ## Iterated hitting depth and first triangular/square indices

`hitDepth` counts nesting of the constructors that can delay an
empty-oracle search stop: `pair`/`comp` add one level over their
children (simultaneous-zero and composition delays, as in the
fourth-power example `pair (comp left right)
(comp left (comp right right))`, whose zero set is the fourth
powers), `prec`/`rfind'` add one level over their children on
top of that, leaves have depth 0. This is a bookkeeping
definition for the hitting analysis in loop_sqbound_03/04; no
general hitting bound in terms of `hitDepth` is proved here
(the psi bound remains the proved general bound). What is
proved: the first triangular/square index at or after `m`
exists within `3*sqrt m + 2` resp. `2*sqrt m + 1` steps, and
the depth-1 nested searches of the previous section therefore
take at most that many steps (plus one query) under their guard
hypotheses. -/

def hitDepth : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (hitDepth cf) (hitDepth cg) + 1
  | .comp cf cg => max (hitDepth cf) (hitDepth cg) + 1
  | .prec cf cg => max (hitDepth cf) (hitDepth cg) + 1
  | .rfind' cf => hitDepth cf + 1

theorem hitDepth_le_size (c : OCode) : hitDepth c ≤ codeSize c := by
  induction c with
  | zero => simp [hitDepth, codeSize]
  | succ => simp [hitDepth, codeSize]
  | left => simp [hitDepth, codeSize]
  | right => simp [hitDepth, codeSize]
  | query => simp [hitDepth, codeSize]
  | pair cf cg ihf ihg =>
    simp only [hitDepth, codeSize]
    omega
  | comp cf cg ihf ihg =>
    simp only [hitDepth, codeSize]
    omega
  | prec cf cg ihf ihg =>
    simp only [hitDepth, codeSize]
    omega
  | rfind' cf ihf =>
    simp only [hitDepth, codeSize]
    omega

theorem exists_first_triangular (m : Nat) :
    ∃ V, m ≤ V ∧ V ≤ m + 3 * Nat.sqrt m + 2 ∧ V.unpair.2 = 0 ∧
      ∀ j, m ≤ j → j < V → j.unpair.2 ≠ 0 := by
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := by
    have h := Nat.sqrt_le' m
    rwa [pow_two] at h
  have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by
    have h := Nat.lt_succ_sqrt m
    simpa [Nat.succ_eq_add_one] using h
  have hpair : Nat.pair (Nat.sqrt m + 1) 0
      = (Nat.sqrt m + 1) * (Nat.sqrt m + 1) + (Nat.sqrt m + 1) := by
    rw [pair_eq]
    simp
  have hex : ∃ j, m ≤ j ∧ j.unpair.2 = 0 := by
    refine ⟨Nat.pair (Nat.sqrt m + 1) 0, ?_, ?_⟩
    · rw [hpair]
      omega
    · rw [Nat.unpair_pair]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
    ?_⟩
  · have hle : Nat.find hex ≤ Nat.pair (Nat.sqrt m + 1) 0 :=
      Nat.find_min' hex ⟨by rw [hpair]; omega, by
        rw [Nat.unpair_pair]⟩
    rw [hpair] at hle
    have hexp : (Nat.sqrt m + 1) * (Nat.sqrt m + 1)
        = Nat.sqrt m * Nat.sqrt m + 2 * Nat.sqrt m + 1 := by ring
    omega
  · intro j hj1 hj2 hj0
    have hle : Nat.find hex ≤ j :=
      Nat.find_min' hex ⟨hj1, hj0⟩
    omega

theorem exists_first_square (m : Nat) :
    ∃ V, m ≤ V ∧ V ≤ m + 2 * Nat.sqrt m + 1 ∧ V.unpair.1 = 0 ∧
      ∀ j, m ≤ j → j < V → j.unpair.1 ≠ 0 := by
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := by
    have h := Nat.sqrt_le' m
    rwa [pow_two] at h
  have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by
    have h := Nat.lt_succ_sqrt m
    simpa [Nat.succ_eq_add_one] using h
  have hpair : Nat.pair 0 (Nat.sqrt m + 1)
      = (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by
    rw [pair_eq]
    have hpos : 0 < Nat.sqrt m + 1 := by omega
    simp [hpos]
  have hex : ∃ j, m ≤ j ∧ j.unpair.1 = 0 := by
    refine ⟨Nat.pair 0 (Nat.sqrt m + 1), ?_, ?_⟩
    · rw [hpair]
      omega
    · rw [Nat.unpair_pair]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2,
    ?_⟩
  · have hle : Nat.find hex ≤ Nat.pair 0 (Nat.sqrt m + 1) :=
      Nat.find_min' hex ⟨by rw [hpair]; omega, by
        rw [Nat.unpair_pair]⟩
    rw [hpair] at hle
    have hexp : (Nat.sqrt m + 1) * (Nat.sqrt m + 1)
        = Nat.sqrt m * Nat.sqrt m + 2 * Nat.sqrt m + 1 := by ring
    omega
  · intro j hj1 hj2 hj0
    have hle : Nat.find hex ≤ j :=
      Nat.find_min' hex ⟨hj1, hj0⟩
    omega

/-- Depth-1 nested search (right form) query bound: under the
displayed fuel guards, the empty search stops at the first
triangular index within `3*sqrt m + 3` queries. -/
theorem empty_rfind_comp_right_steps (m f : Nat)
    (hguard : ∀ j, m ≤ j → j ≤ m + 3 * Nat.sqrt m + 2 →
      Nat.pair 1 j ≤ f - (j - m) - 1 ∧ j ≤ f - (j - m) - 1) :
    ∃ V, OEvalnQ (fun _ => false) f
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 m)
        = some (V, V - m + 1) ∧ V - m + 1 ≤ 3 * Nat.sqrt m + 3 := by
  obtain ⟨V, hmV, hVle, hV0, hfirst⟩ := exists_first_triangular m
  refine ⟨V, empty_rfind_comp_right_eval V (V - m) m f (by omega) hV0
    hfirst (by
      intro j hj1 hj2
      exact hguard j hj1 (by omega)), by omega⟩

/-- Depth-1 nested search (left form) query bound: stops at the
first square index within `2*sqrt m + 2` queries. -/
theorem empty_rfind_comp_left_steps (m f : Nat)
    (hguard : ∀ j, m ≤ j → j ≤ m + 2 * Nat.sqrt m + 1 →
      Nat.pair 1 j ≤ f - (j - m) - 1 ∧ j ≤ f - (j - m) - 1) :
    ∃ V, OEvalnQ (fun _ => false) f
        (.rfind' (.comp .left (.rfind' .query))) (Nat.pair 1 m)
        = some (V, V - m + 1) ∧ V - m + 1 ≤ 2 * Nat.sqrt m + 2 := by
  obtain ⟨V, hmV, hVle, hV0, hfirst⟩ := exists_first_square m
  refine ⟨V, empty_rfind_comp_left_eval V (V - m) m f (by omega) hV0
    hfirst (by
      intro j hj1 hj2
      exact hguard j hj1 (by omega)), by omega⟩

/-! ## Empty value-range bound (comp case support)

`vBoundU F c B` bounds the output of any successful empty
evaluation of `c` at fuel `F` whose input is at most `B`. It is
defined by recursion on the code, monotone in `B`: leaves use
`sqrt B` for projections, `pair` uses the exact pairing of
component bounds, `comp` feeds the inner bound into the outer,
`prec` is bounded by `max (vBoundU F cf F) (vBoundU F cg F)`
(the output is either a `cf` output at input `a <= F` or a `cg`
output at a guarded input `<= F`), and `rfind'` is bounded by
`sqrt F` (a successful stop index `v` satisfies
`pair a v <= F`). This is the value-range component for a
comp/pair hitting analysis; by itself it does not improve the
query bound `psi_bound`. -/

def vBoundU (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, B => B + 1
  | .left, B => Nat.sqrt B
  | .right, B => Nat.sqrt B
  | .query, _ => 0
  | .pair cf cg, B => Nat.pair (vBoundU F cf B) (vBoundU F cg B)
  | .comp cf cg, B => vBoundU F cf (vBoundU F cg B)
  | .prec cf cg, _ => max (vBoundU F cf F) (vBoundU F cg F)
  | .rfind' _, _ => Nat.sqrt F

theorem pair_mono {u u' v v' : Nat} (hu : u ≤ u') (hv : v ≤ v') :
    Nat.pair u v ≤ Nat.pair u' v' := by
  rw [pair_eq, pair_eq]
  split_ifs with h1 h2 h2 h2 <;> nlinarith [hu, hv,
    Nat.zero_le u, Nat.zero_le u', Nat.zero_le v, Nat.zero_le v']

theorem vBoundU_mono (F : Nat) (c : OCode) : Monotone (vBoundU F c) := by
  induction c with
  | zero => intro x y _; simp [vBoundU]
  | succ => intro x y hxy; simp only [vBoundU]; omega
  | left => intro x y hxy; simp only [vBoundU]; exact Nat.sqrt_le_sqrt hxy
  | right => intro x y hxy; simp only [vBoundU]; exact Nat.sqrt_le_sqrt hxy
  | query => intro x y _; simp [vBoundU]
  | pair cf cg ihf ihg =>
    intro x y hxy
    simp only [vBoundU]
    exact pair_mono (ihf hxy) (ihg hxy)
  | comp cf cg ihf ihg =>
    intro x y hxy
    simp only [vBoundU]
    exact ihf (ihg hxy)
  | prec cf cg _ _ =>
    intro x y _
    simp [vBoundU]
  | rfind' cf _ =>
    intro x y _
    simp [vBoundU]

theorem eval_empty_output_le_vBoundU :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → y ≤ vBoundU F c x := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [vBoundU]
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [vBoundU]
    | left =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [vBoundU]
      exact fst_unpair_le_sqrt x
    | right =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [vBoundU]
      exact snd_unpair_le_sqrt x
    | query =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      simp [vBoundU, hy]
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf x yf qf hf
            have h2 := ihg x yg qg hg
            simp only [vBoundU]
            exact pair_mono h1 h2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihg x yg qg hg
            have h2 := ihf yg yf qf hf
            simp only [vBoundU]
            exact le_trans h2 ((vBoundU_mono (F + 1) cf) h1)
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have ha : a ≤ F := eval_succ_guard hf
            have h1 := ihf a yf qf hf
            simp only [vBoundU]
            refine le_trans h1 ?_
            refine le_trans ((vBoundU_mono (F + 1) cf) (by omega : a ≤ F + 1)) ?_
            exact Nat.le_max_left _ _
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hz : Nat.pair a (Nat.pair m i) ≤ F :=
                  eval_succ_guard hg
                have h1 := ihg _ z qz hg
                simp only [vBoundU]
                refine le_trans h1 ?_
                refine le_trans ((vBoundU_mono (F + 1) cg)
                  (by omega : Nat.pair a (Nat.pair m i) ≤ F + 1)) ?_
                exact Nat.le_max_right _ _
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hmle : m ≤ Nat.sqrt F := by
          rw [Nat.le_sqrt]
          have hsq := sq_snd_le_pair a m
          omega
        cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [vBoundU]
            exact le_trans hmle (Nat.sqrt_le_sqrt (by omega))
          · cases hrec : OEvalnQ (fun _ => false) F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := ihF (.rfind' cf) _ res qr hrec
              simp only [vBoundU] at h1 ⊢
              exact le_trans h1 (Nat.sqrt_le_sqrt (by omega))
      · simp [OEvalnQ, hx] at h

/-- Kernel derivation (sqbound_15, via gadget2b_eval_from): threshold-oracle witness at
`(64,22)`. -/
theorem sq1K64_oracle :
    tmCost (fun n => decide (n ≤ 17)) 64
      (.rfind' (.comp .right (.rfind' .query))) 2 = (64, 22) := by
  have heval := gadget2b_eval_from 2 17 6 (by norm_num) rfl rfl 6 0 64
    (by norm_num) (by
      intro j hj1 hj2
      interval_cases j <;> decide)
  show tmCost (fun n => decide (n ≤ 17)) 64 gadget2b (Nat.pair 1 0) = (64, 22)
  simp [tmCost, heval]

theorem sq1K64_oracleAttains : OracleAttainsAt clockSq1 64 22 :=
  ⟨.rfind' (.comp .right (.rfind' .query)), 2, fun n => decide (n ≤ 17),
    by decide, sq1K64_oracle⟩

theorem sq1K64_gap :
    OracleAttainsAt clockSq1 64 22 ∧ ¬ EmptyAttainsAt clockSq1 64 22 :=
  ⟨sq1K64_oracleAttains, by
    rintro ⟨c, x, hκ, hcost⟩
    exact sq1K64_empty_ne hκ hcost⟩

theorem clockSq1_not_attainable' : ¬ AttainableBreakingClock clockSq1 := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 64 22 sq1K64_oracleAttains
  exact sq1K64_empty_ne hκ hcost

set_option maxRecDepth 10000 in
/-- Kernel decide (sqbound_12 housekeeping): empty spectrum at
`clockSq0` K=16 (representations sizes <= 4) excludes `(16,9)`.
Kernel `decide +kernel` at raised recursion depth evaluates the
320-code table (measured this loop); the K=64 table still
resists kernel decide (stuck after 352s, measured). -/
theorem sq0K16_table :
    (codesUpTo 4).all (fun c =>
      costB (fun _ => false) 16 c (4 - codeSize c) != (16, 9)) = true := by
  decide +kernel

theorem sq0K16_empty_ne {c : OCode} {x : Nat} (h : clockSq0 (c, x) = 16) :
    tmCost (fun _ => false) 16 c x ≠ (16, 9) :=
  sq0_empty_ne_of_table (k := 4) (by norm_num) sq0K16_table h


/-! ## Pair simultaneous hitting: the fourth-power predicate

`cf4 = pair (comp left right) (comp left (comp right right))`
has no query leaves. At input `pair a j` its empty value is
`pair (fst (unpair j)) (fst (unpair (snd (unpair j))))` with
0 queries: `comp left right` extracts `j` then `fst (unpair j)`,
and the second component extracts `snd (unpair j)` then its
first unpair component. Hence `cf4` vanishes exactly at fourth
powers (indices `j = pair 0 (pair 0 t) = t^4`), and
`rfind' cf4` from `pair a m` stops at the first fourth power
at or after `m`. Pairing `cf4` with `queryTree L` gives a
predicate with the same hitting indices and `L+1` queries per
step. This is the pair simultaneous-zero mechanism in its
simplest nontrivial form; the general pair bound for arbitrary
components is not proved here. -/

def cf4 : OCode :=
  .pair (.comp .left .right) (.comp .left (.comp .right .right))

theorem cf4_eval (f a j : Nat) (hguard : Nat.pair a j ≤ f) :
    OEvalnQ (fun _ => false) (f + 1) cf4 (Nat.pair a j)
      = some (Nat.pair j.unpair.1 j.unpair.2.unpair.1, 0) := by
  have hjle : j ≤ f := by
    have h1 : j * j ≤ Nat.pair a j := sq_snd_le_pair a j
    by_cases hj0 : j = 0
    · omega
    · have h2 : j ≤ j * j := Nat.le_mul_of_pos_right j (by omega)
      omega
  have hsle : j.unpair.2 ≤ f :=
    le_trans (snd_unpair_le_sqrt j)
      (le_trans (Nat.sqrt_le_sqrt hjle) (Nat.sqrt_le_self f))
  have h1 : OEvalnQ (fun _ => false) (f + 1)
      (.comp .left .right) (Nat.pair a j)
      = some (j.unpair.1, 0) := by
    simp [OEvalnQ, Nat.unpair_pair, hguard, hjle]
  have h2 : OEvalnQ (fun _ => false) (f + 1)
      (.comp .left (.comp .right .right)) (Nat.pair a j)
      = some (j.unpair.2.unpair.1, 0) := by
    simp [OEvalnQ, Nat.unpair_pair, hguard, hjle, hsle]
  simp [cf4, OEvalnQ, hguard, h1, h2]

theorem cf4_pair_eval (L f a j : Nat) (hguard : Nat.pair a j ≤ f) :
    OEvalnQ (fun _ => false) (f + 1) (.pair cf4 (queryTree L))
      (Nat.pair a j)
      = some (Nat.pair (Nat.pair j.unpair.1 j.unpair.2.unpair.1) 0, L + 1) := by
  have h1 := cf4_eval f a j hguard
  have h2 := queryTree_empty_eval L f (Nat.pair a j) hguard
  simp [OEvalnQ, hguard, h1, h2]

theorem pair_eq_zero_iff {u v : Nat} : Nat.pair u v = 0 ↔ u = 0 ∧ v = 0 := by
  rw [pair_eq]
  split_ifs with h
  · constructor
    · intro h0
      have hv : v * v ≤ v * v + u := by omega
      have : v * v = 0 := by omega
      have hv0 : v = 0 := by
        by_contra hv0
        have : 1 ≤ v * v := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    · rintro ⟨rfl, rfl⟩
      omega
  · constructor
    · intro h0
      have hu : u * u ≤ u * u + u + v := by omega
      have h1 : u * u = 0 := by omega
      have h2 : u = 0 := by
        by_contra hu0
        have : 1 ≤ u * u := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    · rintro ⟨rfl, rfl⟩
      simp

theorem exists_first_fourth_power (m : Nat) :
    ∃ V, m ≤ V ∧ V ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 ∧
      V.unpair.1 = 0 ∧ V.unpair.2.unpair.1 = 0 ∧
      ∀ j, m ≤ j → j < V → j.unpair.1 ≠ 0 ∨ j.unpair.2.unpair.1 ≠ 0 := by
  have hsq2 : Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m) ≤ Nat.sqrt m := by
    have h := Nat.sqrt_le' (Nat.sqrt m)
    rwa [pow_two] at h
  have hlt2 : Nat.sqrt m < (Nat.sqrt (Nat.sqrt m) + 1)
      * (Nat.sqrt (Nat.sqrt m) + 1) := by
    have h := Nat.lt_succ_sqrt (Nat.sqrt m)
    simpa [Nat.succ_eq_add_one] using h
  have hm_le_pow : m ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by
    by_contra hcon
    have hcon' : (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 < m :=
      Nat.lt_of_not_ge hcon
    have hle : (Nat.sqrt (Nat.sqrt m) + 1) * (Nat.sqrt (Nat.sqrt m) + 1)
        ≤ Nat.sqrt m := by
      apply Nat.le_sqrt.mpr
      have h1 : ((Nat.sqrt (Nat.sqrt m) + 1) * (Nat.sqrt (Nat.sqrt m) + 1))
          * ((Nat.sqrt (Nat.sqrt m) + 1) * (Nat.sqrt (Nat.sqrt m) + 1))
          = (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by ring
      rw [h1]
      omega
    omega
  have hpair2 : Nat.pair 0 (Nat.sqrt (Nat.sqrt m) + 1)
      = (Nat.sqrt (Nat.sqrt m) + 1) * (Nat.sqrt (Nat.sqrt m) + 1) := by
    rw [pair_eq]
    have hpos : 0 < Nat.sqrt (Nat.sqrt m) + 1 := by omega
    simp [hpos]
  have hpair4 : Nat.pair 0 (Nat.pair 0 (Nat.sqrt (Nat.sqrt m) + 1))
      = (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by
    rw [hpair2, pair_eq]
    have hpos : 0 < (Nat.sqrt (Nat.sqrt m) + 1)
        * (Nat.sqrt (Nat.sqrt m) + 1) := by positivity
    simp only [hpos, if_true, Nat.add_zero]
    ring
  have hex : ∃ j, m ≤ j ∧ j.unpair.1 = 0 ∧ j.unpair.2.unpair.1 = 0 := by
    refine ⟨Nat.pair 0 (Nat.pair 0 (Nat.sqrt (Nat.sqrt m) + 1)), ?_, ?_, ?_⟩
    · rw [hpair4]
      exact hm_le_pow
    · rw [Nat.unpair_pair]
    · rw [Nat.unpair_pair, Nat.unpair_pair]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_,
    (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2, ?_⟩
  · have hle : Nat.find hex
        ≤ Nat.pair 0 (Nat.pair 0 (Nat.sqrt (Nat.sqrt m) + 1)) :=
      Nat.find_min' hex ⟨by rw [hpair4]; exact hm_le_pow, by
        rw [Nat.unpair_pair], by rw [Nat.unpair_pair, Nat.unpair_pair]⟩
    rwa [hpair4] at hle
  · intro j hj1 hj2
    by_contra hj
    have hj' := not_or.mp hj
    have h1 : j.unpair.1 = 0 := not_not.mp hj'.1
    have h2 : j.unpair.2.unpair.1 = 0 := not_not.mp hj'.2
    have hle : Nat.find hex ≤ j :=
      Nat.find_min' hex ⟨hj1, h1, h2⟩
    omega

/-- Empty search with predicate `pair cf4 (queryTree L)` stops
at the first fourth power `V >= m` with `(V - m + 1) * (L + 1)`
queries (one query-tree evaluation per step). -/
theorem empty_rfind_cf4_eval (a L V : Nat) :
    ∀ (d m f : Nat), m + d = V → 1 ≤ f →
      V.unpair.1 = 0 → V.unpair.2.unpair.1 = 0 →
      (∀ j, m ≤ j → j < V → j.unpair.1 ≠ 0 ∨ j.unpair.2.unpair.1 ≠ 0) →
      (∀ j, m ≤ j → j ≤ V → Nat.pair a j ≤ f - (j - m) - 1) →
      OEvalnQ (fun _ => false) f
        (.rfind' (.pair cf4 (queryTree L))) (Nat.pair a m)
        = some (V, (d + 1) * (L + 1)) := by
  intro d
  induction d with
  | zero =>
    intro m f hm hf hV1 hV2 _ hguard
    have hmV : m = V := by omega
    subst m
    have hg := hguard V le_rfl le_rfl
    simp at hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg' : Nat.pair a V ≤ f' := by omega
    have hpred := cf4_pair_eval L f' a V hg'
    have hval0 : Nat.pair (Nat.pair V.unpair.1 V.unpair.2.unpair.1) 0 = 0 := by
      rw [hV1, hV2]
      rfl
    simp [OEvalnQ, Nat.unpair_pair, hg', hpred, hval0]
  | succ d ih =>
    intro m f hm hf hV1 hV2 hbefore hguard
    have hg : Nat.pair a m ≤ f - 1 := by
      have h1 := hguard m le_rfl (by omega)
      simp at h1
      omega
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg' : Nat.pair a m ≤ f' := by omega
    have hpred := cf4_pair_eval L f' a m hg'
    have hne : Nat.pair (Nat.pair m.unpair.1 m.unpair.2.unpair.1) 0 ≠ 0 := by
      intro hcon
      have hX : Nat.pair m.unpair.1 m.unpair.2.unpair.1 = 0 :=
        (pair_eq_zero_iff.mp hcon).1
      have hboth := pair_eq_zero_iff.mp hX
      rcases hbefore m le_rfl (by omega) with h | h
      · exact h hboth.1
      · exact h hboth.2
    have hf' : 1 ≤ f' := by
      have h1 := hguard V (by omega) le_rfl
      have hposV : 1 ≤ Nat.pair a V := by
        have hsq := sq_snd_le_pair a V
        have h2 : 1 ≤ V * V := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    have hrec := ih (m + 1) f' (by omega) hf' hV1 hV2 (by
      intro j hj1 hj2
      exact hbefore j (by omega) hj2) (by
      intro j hj1 hj2
      have h1 := hguard j (by omega) hj2
      omega)
    have hrec' : OEvalnQ (fun _ => false) f'
        (.rfind' (.pair cf4 (queryTree L))) (Nat.pair a (m + 1))
        = some (V, (d + 1) * (L + 1)) := hrec
    simp [OEvalnQ, Nat.unpair_pair, hg', hpred, hne, hrec']
    ring

/-! ## Prec rounds and nested rfind' triangular composition

`prec right query` under the empty oracle: at input `pair a t`
with `t >= 1` the value is 0 (the last round is an empty query)
with `t` queries; at `t = 0` the value is `snd(unpair a)` with
0 queries. Hence `rfind' (prec right query)` at input `j` with
`(a2, s) = unpair j` returns `s` (with `s` queries) if `s >= 1`,
returns 0 with 0 queries if `s = 0` and `snd(unpair a2) = 0`,
and returns 1 with 1 query otherwise. Composing with `right`
on the outside (the sqbound_03 witness shape) gives a predicate
whose first zero at or after `m` is at a doubly triangular
index. All lemmas here are kernel; the sqbound_03 native
witness `empty_hitting_long` is replaced by a kernel proof of
the same instance at the end of this section. -/

theorem prec_right_query_empty :
    ∀ (t f a : Nat), t ≤ f → a ≤ f →
      (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
      (∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then a.unpair.2 else 0))
        ≤ f - (t - s) + 1) →
      OEvalnQ (fun _ => false) (f + 1) (.prec .right .query) (Nat.pair a t)
        = if t = 0 then some (a.unpair.2, 0) else some (0, t) := by
  intro t
  induction t with
  | zero =>
    intro f a _ ha h3 _
    have hg : Nat.pair a 0 ≤ f := by
      have := h3 0 le_rfl
      simpa using this
    simp [OEvalnQ, Nat.unpair_pair, hg, ha]
  | succ t ih =>
    intro f a ht ha h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ht' : t ≤ f' := by omega
    have ha' : a ≤ f' := by
      have h1 := h3 0 (by omega)
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    have hrec := ih f' a ht' ha' (by
      intro s hs
      have := h3 s (by omega)
      omega) (by
      intro s hs
      have := h4 s (by omega)
      omega)
    have hgouter : Nat.pair a (t + 1) ≤ f' + 1 := by
      have := h3 (t + 1) le_rfl
      simpa using this
    have hgq : Nat.pair a (Nat.pair t (if t = 0 then a.unpair.2 else 0))
        ≤ f' + 1 := by
      have := h4 t (by omega)
      omega
    have hg0 : Nat.pair a 0 ≤ f' := by
      have h1 := h3 0 (by omega)
      omega
    have hgouter' : Nat.pair a t ≤ f' := by
      have h1 := h3 t (by omega)
      simpa using h1
    by_cases ht0 : t = 0
    · subst ht0
      have hgq0 : Nat.pair a (Nat.pair 0 a.unpair.2) ≤ f' + 1 := by
        simpa using hgq
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha, ha', hrec, hgq0, hg0]
    · have hrec' : OEvalnQ (fun _ => false) (f' + 1) (.prec .right .query)
          (Nat.pair a t) = some (0, t) := by
        rwa [if_neg ht0] at hrec
      have hstep : OEvalnQ (fun _ => false) (f' + 1 + 1)
            (.prec .right .query) (Nat.pair a (t + 1))
          = do
            guard (Nat.pair a (t + 1) ≤ f' + 1)
            let (_b, qb) ← OEvalnQ (fun _ => false) (f' + 1 + 1) .right a
            let (i, qi) ← OEvalnQ (fun _ => false) (f' + 1)
              (.prec .right .query) (Nat.pair a t)
            let (z, qz) ← OEvalnQ (fun _ => false) (f' + 1 + 1) .query
              (Nat.pair a (Nat.pair t i))
            return (z, qb + qi + qz) := by
        simp [OEvalnQ, Nat.unpair_pair, hgouter, ha]
      have hgq0 : Nat.pair a (Nat.pair t 0) ≤ f' + 1 := by
        rwa [if_neg ht0] at hgq
      rw [hstep, hrec']
      simp [OEvalnQ, ha, hgq0, ht0, hgouter]


/-- The inner search stop index/queries as a function of `j`. -/
def phiTrip (j : Nat) : Nat :=
  if j.unpair.2 = 0 then
    (if j.unpair.1.unpair.2 = 0 then 0 else 1)
  else j.unpair.2

theorem rfind_prec_right_query_empty (a2 s f : Nat) (hf : 3 ≤ f)
    (hguard0 : Nat.pair a2 s ≤ f - 1)
    (hguardA : a2 ≤ f - 2)
    (hguardB : ∀ u ≤ max s 1, Nat.pair a2 u ≤ f - 2 - max s 1)
    (hguardC : ∀ u < max s 1,
      Nat.pair a2 (Nat.pair u (if u = 0 then a2.unpair.2 else 0))
        ≤ f - 2 - max s 1)
    (hs_le : s ≤ f - 2) :
    OEvalnQ (fun _ => false) f (.rfind' (.prec .right .query))
      (Nat.pair a2 s)
      = some (phiTrip (Nat.pair a2 s), phiTrip (Nat.pair a2 s)) := by
  by_cases hs : s = 0
  · subst hs
    by_cases h2 : a2.unpair.2 = 0
    · have hprec0 := prec_right_query_empty 0 (f - 1) a2 (by omega)
        (by omega) (by
          intro u hu
          have hu0 : u = 0 := by omega
          subst hu0
          have := hguardB 0 (by omega)
          simp at this ⊢
          omega) (by intro u hu; omega)
      have hf1 : f = (f - 1) + 1 := by omega
      rw [hf1]
      simp [OEvalnQ, Nat.unpair_pair, hguard0, hprec0, h2, phiTrip]
    · have hprec0 := prec_right_query_empty 0 (f - 1) a2 (by omega)
        (by omega) (by
          intro u hu
          have hu0 : u = 0 := by omega
          subst hu0
          have := hguardB 0 (by omega)
          simp at this ⊢
          omega) (by intro u hu; omega)
      have hprec1 := prec_right_query_empty 1 (f - 2) a2 (by omega)
        (by omega) (by
          intro u hu
          have hu01 : u ≤ 1 := hu
          have := hguardB u (by omega)
          omega) (by
          intro u hu
          have hu0 : u = 0 := by omega
          subst hu0
          have hcc := hguardC 0 (by omega)
          simp only [show max 0 1 = 1 from rfl, if_true] at hcc
          exact le_trans hcc (by omega))
      have hf1 : f = (f - 1) + 1 := by omega
      have hf2 : f - 1 = (f - 2) + 1 := by omega
      have hg0' : Nat.pair a2 0 ≤ f - 2 + 1 := by omega
      have ha2' : a2 ≤ f - 2 + 1 := by omega
      have hg1' : Nat.pair a2 1 ≤ f - 2 := by
        have h1 := hguardB 1 (by omega)
        simp only [show max 0 1 = 1 from rfl] at h1
        omega
      rw [hf1]
      simp [OEvalnQ, Nat.unpair_pair, hg0', ha2', hg1', hprec0, h2, phiTrip,
        hf2, hprec1]
  · have hprec_s := prec_right_query_empty s (f - 1) a2 (by omega)
      (by omega) (by
        intro u hu
        have := hguardB u (by omega)
        omega) (by
        intro u hu
        have := hguardC u (by omega)
        omega)
    have hf1 : f = (f - 1) + 1 := by omega
    rw [hf1]
    simp [OEvalnQ, Nat.unpair_pair, hguard0, hprec_s, hs, phiTrip]

theorem comp_rfind_prec_right_eval (a j f : Nat)
    (hguard0 : Nat.pair a j ≤ f)
    (hprecB : ∀ u ≤ max j.unpair.2 1,
      Nat.pair j.unpair.1 u ≤ f - 1 - max j.unpair.2 1)
    (hprecC : ∀ u < max j.unpair.2 1,
      Nat.pair j.unpair.1
        (Nat.pair u (if u = 0 then j.unpair.1.unpair.2 else 0))
        ≤ f - 1 - max j.unpair.2 1)
    (hprec2 : j.unpair.2 ≤ f - 1) :
    OEvalnQ (fun _ => false) (f + 1)
      (.comp (.rfind' (.prec .right .query)) .right) (Nat.pair a j)
      = some (phiTrip j, phiTrip j) := by
  have hjle : j ≤ f := by
    have h1 : j * j ≤ Nat.pair a j := sq_snd_le_pair a j
    by_cases hj0 : j = 0
    · omega
    · have h2 : j ≤ j * j := Nat.le_mul_of_pos_right j (by omega)
      omega
  have hf3 : 3 ≤ f + 1 := by
    have h1 := hprecB 1 (by omega)
    have h2 := sq_snd_le_pair j.unpair.1 1
    simp at h2
    omega
  have hinner := rfind_prec_right_query_empty j.unpair.1 j.unpair.2 (f + 1)
    hf3 (by rw [Nat.pair_unpair]; omega) (by
      by_cases hj1 : j ≤ 1
      · interval_cases j
        · have e1 : (0 : Nat).unpair.1 = 0 := by
            show (Nat.pair 0 0).unpair.1 = 0
            rw [Nat.unpair_pair]
          omega
        · have e1 : (1 : Nat).unpair.1 = 0 := by
            show (Nat.pair 0 1).unpair.1 = 0
            rw [Nat.unpair_pair]
          omega
      · have h1 : j.unpair.1 ≤ Nat.sqrt j := fst_unpair_le_sqrt j
        have h2 : Nat.sqrt j < j := by
          by_contra hcon
          have h3 : j ≤ Nat.sqrt j := by omega
          have h4 := Nat.le_sqrt.mp h3
          nlinarith [h4, hj1]
        omega) (by
      intro u hu
      have h2 := hprecB u hu
      omega) (by
      intro u hu
      have h2 := hprecC u hu
      omega) (by omega)
  have hpairj : Nat.pair j.unpair.1 j.unpair.2 = j := Nat.pair_unpair j
  rw [hpairj] at hinner
  have hthis : OEvalnQ (fun _ => false) (f + 1)
      (.comp (.rfind' (.prec .right .query)) .right) (Nat.pair a j)
      = OEvalnQ (fun _ => false) (f + 1)
        (.rfind' (.prec .right .query)) j := by
    simp [OEvalnQ, Nat.unpair_pair, hguard0, hjle]
  rw [hthis, hinner]

def phiSum (phi : Nat → Nat) : Nat → Nat → Nat
  | m, 0 => phi m
  | m, d + 1 => phi m + phiSum phi (m + 1) d

theorem empty_rfind_comp_rfind_prec_eval (a V : Nat) :
    ∀ (d m f : Nat), m + d = V → 2 ≤ f →
      phiTrip V = 0 →
      (∀ j, m ≤ j → j < V → phiTrip j ≠ 0) →
      (∀ j, m ≤ j → j ≤ V → Nat.pair a j ≤ f - (j - m) - 1 ∧
        (∀ u ≤ max j.unpair.2 1,
          Nat.pair j.unpair.1 u ≤ f - (j - m) - 2 - max j.unpair.2 1) ∧
        (∀ u < max j.unpair.2 1,
          Nat.pair j.unpair.1
            (Nat.pair u (if u = 0 then j.unpair.1.unpair.2 else 0))
            ≤ f - (j - m) - 2 - max j.unpair.2 1) ∧
        j.unpair.2 ≤ f - (j - m) - 2) →
      OEvalnQ (fun _ => false) f
        (.rfind' (.comp (.rfind' (.prec .right .query)) .right))
        (Nat.pair a m) = some (V, phiSum phiTrip m d) := by
  intro d
  induction d with
  | zero =>
    intro m f hm hf hV0 _ hguard
    have hmV : m = V := by omega
    subst m
    have hg := hguard V le_rfl le_rfl
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair a V ≤ f' := by
      have h1 := hg.1
      simp at h1
      omega
    have hpred := comp_rfind_prec_right_eval a V f' hg1' 
      (by
        intro u hu
        have h2 := hg.2.1 u hu
        omega) (by
        intro u hu
        have h2 := hg.2.2.1 u hu
        omega) (by
        have h2 := hg.2.2.2
        omega)
    simp [OEvalnQ, Nat.unpair_pair, hg1', hpred, hV0, phiSum]
  | succ d ih =>
    intro m f hm hf hV0 hbefore hguard
    have hg := hguard m le_rfl (by omega)
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair a m ≤ f' := by
      have h1 := hg.1
      simp at h1
      omega
    have hpred := comp_rfind_prec_right_eval a m f' hg1' 
      (by
        intro u hu
        have h2 := hg.2.1 u hu
        omega) (by
        intro u hu
        have h2 := hg.2.2.1 u hu
        omega) (by
        have h2 := hg.2.2.2
        omega)
    have hne : phiTrip m ≠ 0 := hbefore m le_rfl (by omega)
    have hrec := ih (m + 1) f' (by omega) (by
      have h1 := (hguard V (by omega) le_rfl).1
      have hpos : 1 ≤ Nat.pair a V := by
        have hsq := sq_snd_le_pair a V
        have h2 : 1 ≤ V * V := Nat.mul_pos (by omega) (by omega)
        omega
      omega) hV0 (by
      intro j hj1 hj2
      exact hbefore j (by omega) hj2) (by
      intro j hj1 hj2
      have h1 := hguard j (by omega) hj2
      refine ⟨by omega, fun u hu => by have h2 := h1.2.1 u hu; omega,
        fun u hu => by have h2 := h1.2.2.1 u hu; omega, by omega⟩)
    have hrec' : OEvalnQ (fun _ => false) f'
        (.rfind' (.comp (.rfind' (.prec .right .query)) .right))
        (Nat.pair a (m + 1)) = some (V, phiSum phiTrip (m + 1) d) := hrec
    simp [OEvalnQ, Nat.unpair_pair, hg1', hpred, hne, hrec', phiSum]

/-- Kernel version of the sqbound_03 long-search witness
(replaces the disclosed native chunk (8) of sqbound_03):
the doubly triangular predicate first vanishes at 42 from
m = 7, with 35 steps and 123 queries at clock fuel 3969.
Guards and the step sum are finite `decide` checks. -/
theorem empty_hitting_long :
    OEvalnQ (fun _ => false) 3969
      (.rfind' (.comp (.rfind' (.prec .right .query)) .right)) 55
      = some (42, 123) := by
  have hsnd6 : ∀ j ≤ 42, j.unpair.2 ≤ 6 := by
    intro j hj
    have h1 : j.unpair.2 ≤ Nat.sqrt j := snd_unpair_le_sqrt j
    have h2 : Nat.sqrt j ≤ 6 := by
      by_contra hcon
      have h3 : 7 ≤ Nat.sqrt j := by omega
      have h4 := Nat.le_sqrt.mp h3
      omega
    omega
  have hfst6 : ∀ j ≤ 42, j.unpair.1 ≤ 6 := by
    intro j hj
    have h1 : j.unpair.1 ≤ Nat.sqrt j := fst_unpair_le_sqrt j
    have h2 : Nat.sqrt j ≤ 6 := by
      by_contra hcon
      have h3 : 7 ≤ Nat.sqrt j := by omega
      have h4 := Nat.le_sqrt.mp h3
      omega
    omega
  have hne : ∀ j, 7 ≤ j → j < 42 → phiTrip j ≠ 0 := by
    intro j hj1 hj2 h0
    simp only [phiTrip] at h0
    by_cases hs : j.unpair.2 = 0
    · rw [if_pos hs] at h0
      have hfst2 : j.unpair.1.unpair.2 = 0 := by
        by_contra hc
        rw [if_neg hc] at h0
        omega
      have hu : j.unpair.1
          = j.unpair.1.unpair.1 * j.unpair.1.unpair.1 + j.unpair.1.unpair.1 :=
        pair_fst_zero _ hfst2
      have hjpair : j = Nat.pair j.unpair.1 0 := by
        have h0p := Nat.pair_unpair j
        rw [hs] at h0p
        exact h0p.symm
      have hjval : j = j.unpair.1 * j.unpair.1 + j.unpair.1 := by
        have h1 : Nat.pair j.unpair.1 0
            = j.unpair.1 * j.unpair.1 + j.unpair.1 := by
          rw [pair_eq, if_neg (Nat.not_lt_zero _), Nat.add_zero]
        rw [← h1]
        exact hjpair
      have ht2 : j.unpair.1.unpair.1 ≤ 2 := by
        have h1 : j.unpair.1.unpair.1 ≤ Nat.sqrt j.unpair.1 :=
          fst_unpair_le_sqrt _
        have h2 : Nat.sqrt j.unpair.1 ≤ 2 := by
          by_contra hcon
          have h3 : 3 ≤ Nat.sqrt j.unpair.1 := by omega
          have h4 := Nat.le_sqrt.mp h3
          have h5 := hfst6 j (by omega)
          omega
        omega
      have ht_cases : j.unpair.1.unpair.1 = 0 ∨ j.unpair.1.unpair.1 = 1 ∨
          j.unpair.1.unpair.1 = 2 := by omega
      rcases ht_cases with h | h | h <;> rw [h] at hu <;> rw [hu] at hjval <;>
        omega
    · rw [if_neg hs] at h0
      exact hs h0
  have hguard : ∀ j, 7 ≤ j → j ≤ 42 → Nat.pair 6 j ≤ 3969 - (j - 7) - 1 ∧
      (∀ u ≤ max j.unpair.2 1,
        Nat.pair j.unpair.1 u ≤ 3969 - (j - 7) - 2 - max j.unpair.2 1) ∧
      (∀ u < max j.unpair.2 1,
        Nat.pair j.unpair.1
          (Nat.pair u (if u = 0 then j.unpair.1.unpair.2 else 0))
          ≤ 3969 - (j - 7) - 2 - max j.unpair.2 1) ∧
      j.unpair.2 ≤ 3969 - (j - 7) - 2 := by
    intro j hj1 hj2
    have hsnd := hsnd6 j hj2
    have hfst := hfst6 j hj2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpm := pair_mono (le_refl 6) hj2
      have hp : Nat.pair 6 42 = 1770 := by decide
      omega
    · intro u hu
      have hu6 : u ≤ 6 := by omega
      have hpm := pair_mono hfst hu6
      have hp : Nat.pair 6 6 = 48 := by decide
      omega
    · intro u hu
      have hu6 : u ≤ 6 := by omega
      have hite : (if u = 0 then j.unpair.1.unpair.2 else 0) ≤ 6 := by
        split_ifs with hu0
        · exact le_trans (snd_unpair_le_sqrt _)
            (le_trans (Nat.sqrt_le_self _) hfst)
        · omega
      have hpm1 := pair_mono hu6 hite
      have hp66 : Nat.pair 6 6 = 48 := by decide
      have hpm2 := pair_mono hfst (le_trans hpm1 (le_of_eq hp66))
      have hp48 : Nat.pair 6 48 = 2310 := by decide
      omega
    · omega
  have h42 : phiTrip 42 = 0 := by
    rw [show (42 : Nat) = Nat.pair 6 0 from by decide,
      show (6 : Nat) = Nat.pair 2 0 from by decide]
    simp [phiTrip, Nat.unpair_pair]
  have h := empty_rfind_comp_rfind_prec_eval 6 42 35 7 3969 (by norm_num)
    (by norm_num) h42 hne hguard
  have hpair : Nat.pair 6 7 = 55 := by decide
  rw [hpair] at h
  have hq : phiSum phiTrip 7 35 = 123 := by
    have hv7 : phiTrip 7 = 1 := by rw [show (7 : Nat) = Nat.pair 2 1 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv8 : phiTrip 8 = 2 := by rw [show (8 : Nat) = Nat.pair 2 2 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv9 : phiTrip 9 = 3 := by rw [show (9 : Nat) = Nat.pair 0 3 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv10 : phiTrip 10 = 3 := by rw [show (10 : Nat) = Nat.pair 1 3 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv11 : phiTrip 11 = 3 := by rw [show (11 : Nat) = Nat.pair 2 3 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv12 : phiTrip 12 = 1 := by rw [show (12 : Nat) = Nat.pair 3 0 from by decide, show (3 : Nat) = Nat.pair 1 1 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv13 : phiTrip 13 = 1 := by rw [show (13 : Nat) = Nat.pair 3 1 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv14 : phiTrip 14 = 2 := by rw [show (14 : Nat) = Nat.pair 3 2 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv15 : phiTrip 15 = 3 := by rw [show (15 : Nat) = Nat.pair 3 3 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv16 : phiTrip 16 = 4 := by rw [show (16 : Nat) = Nat.pair 0 4 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv17 : phiTrip 17 = 4 := by rw [show (17 : Nat) = Nat.pair 1 4 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv18 : phiTrip 18 = 4 := by rw [show (18 : Nat) = Nat.pair 2 4 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv19 : phiTrip 19 = 4 := by rw [show (19 : Nat) = Nat.pair 3 4 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv20 : phiTrip 20 = 1 := by rw [show (20 : Nat) = Nat.pair 4 0 from by decide, show (4 : Nat) = Nat.pair 0 2 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv21 : phiTrip 21 = 1 := by rw [show (21 : Nat) = Nat.pair 4 1 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv22 : phiTrip 22 = 2 := by rw [show (22 : Nat) = Nat.pair 4 2 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv23 : phiTrip 23 = 3 := by rw [show (23 : Nat) = Nat.pair 4 3 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv24 : phiTrip 24 = 4 := by rw [show (24 : Nat) = Nat.pair 4 4 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv25 : phiTrip 25 = 5 := by rw [show (25 : Nat) = Nat.pair 0 5 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv26 : phiTrip 26 = 5 := by rw [show (26 : Nat) = Nat.pair 1 5 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv27 : phiTrip 27 = 5 := by rw [show (27 : Nat) = Nat.pair 2 5 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv28 : phiTrip 28 = 5 := by rw [show (28 : Nat) = Nat.pair 3 5 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv29 : phiTrip 29 = 5 := by rw [show (29 : Nat) = Nat.pair 4 5 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv30 : phiTrip 30 = 1 := by rw [show (30 : Nat) = Nat.pair 5 0 from by decide, show (5 : Nat) = Nat.pair 1 2 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv31 : phiTrip 31 = 1 := by rw [show (31 : Nat) = Nat.pair 5 1 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv32 : phiTrip 32 = 2 := by rw [show (32 : Nat) = Nat.pair 5 2 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv33 : phiTrip 33 = 3 := by rw [show (33 : Nat) = Nat.pair 5 3 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv34 : phiTrip 34 = 4 := by rw [show (34 : Nat) = Nat.pair 5 4 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv35 : phiTrip 35 = 5 := by rw [show (35 : Nat) = Nat.pair 5 5 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv36 : phiTrip 36 = 6 := by rw [show (36 : Nat) = Nat.pair 0 6 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv37 : phiTrip 37 = 6 := by rw [show (37 : Nat) = Nat.pair 1 6 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv38 : phiTrip 38 = 6 := by rw [show (38 : Nat) = Nat.pair 2 6 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv39 : phiTrip 39 = 6 := by rw [show (39 : Nat) = Nat.pair 3 6 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv40 : phiTrip 40 = 6 := by rw [show (40 : Nat) = Nat.pair 4 6 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv41 : phiTrip 41 = 6 := by rw [show (41 : Nat) = Nat.pair 5 6 from by decide]; simp [phiTrip, Nat.unpair_pair]
    have hv42 : phiTrip 42 = 0 := by rw [show (42 : Nat) = Nat.pair 6 0 from by decide, show (6 : Nat) = Nat.pair 2 0 from by decide]; simp [phiTrip, Nat.unpair_pair]
    unfold phiSum
    repeat unfold phiSum
    simp [hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv16,
      hv17, hv18, hv19, hv20, hv21, hv22, hv23, hv24, hv25, hv26, hv27, hv28, hv29,
      hv30, hv31, hv32, hv33, hv34, hv35, hv36, hv37, hv38, hv39, hv40, hv41, hv42]
  rwa [hq] at h

/-! ## Coordinate representation for straight-line predicates

`straightB cf` holds when `cf` contains no `prec`/`rfind'`
constructors (leaves, `pair`, `comp` only). For such codes the
empty-oracle output value depends only on iterated unpair
coordinates of the input: `pathVal p j` applies a list of
fst/snd unpair projections, and `coordDepth cf` bounds the path
length needed (`left`/`right` need length 1, `comp` adds
depths, `pair` takes max, other leaves need only the input
itself). This is the representation lemma behind the
coordinate-equation analysis of simultaneous hitting in
loop_sqbound_08; prec/rfind' components are excluded (their
values depend on search/iteration history, handled by the
triangular composition lemmas of sqbound_07 for the specific
shapes proved there). -/

def pathVal : List Bool → Nat → Nat
  | [], j => j
  | true :: rest, j => pathVal rest j.unpair.1
  | false :: rest, j => pathVal rest j.unpair.2

def coordDepth : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 1
  | .right => 1
  | .query => 0
  | .pair cf cg => max (coordDepth cf) (coordDepth cg)
  | .comp cf cg => coordDepth cf + coordDepth cg
  | .prec cf cg => max (coordDepth cf) (coordDepth cg)
  | .rfind' cf => coordDepth cf

def straightB : OCode → Bool
  | .zero => true
  | .succ => true
  | .left => true
  | .right => true
  | .query => true
  | .pair cf cg => straightB cf && straightB cg
  | .comp cf cg => straightB cf && straightB cg
  | .prec _ _ => false
  | .rfind' _ => false

theorem eval_value_determined :
    ∀ (cf : OCode), straightB cf = true →
      ∀ (F j1 j2 y1 y2 q1 q2 : Nat),
        OEvalnQ (fun _ => false) F cf j1 = some (y1, q1) →
        OEvalnQ (fun _ => false) F cf j2 = some (y2, q2) →
        (∀ p : List Bool, p.length ≤ coordDepth cf →
          pathVal p j1 = pathVal p j2) → y1 = y2 := by
  intro cf
  induction cf with
  | zero =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 _
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rfl
  | succ =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    have hj : j1 = j2 := hpaths [] (by simp [coordDepth])
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rw [hj]
  | left =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    have hj := hpaths [true] (by simp [coordDepth])
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      exact hj
  | right =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    have hj := hpaths [false] (by simp [coordDepth])
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      exact hj
  | query =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 _
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rfl
  | pair cf cg ihf ihg =>
    intro hst F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      cases h1f : OEvalnQ (fun _ => false) (F + 1) cf j1 with
      | none => simp [h1f] at h1
      | some pf =>
        obtain ⟨yf1, qf1⟩ := pf
        cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j1 with
        | none => simp [h1f, h1g] at h1
        | some pg =>
          obtain ⟨yg1, qg1⟩ := pg
          cases h2f : OEvalnQ (fun _ => false) (F + 1) cf j2 with
          | none => simp [h2f] at h2
          | some pf2 =>
            obtain ⟨yf2, qf2⟩ := pf2
            cases h2g : OEvalnQ (fun _ => false) (F + 1) cg j2 with
            | none => simp [h2f, h2g] at h2
            | some pg2 =>
              obtain ⟨yg2, qg2⟩ := pg2
              have heqf : yf1 = yf2 := ihf hst.1 (F + 1) j1 j2 yf1 yf2 qf1 qf2
                h1f h2f (by
                  intro p hp
                  exact hpaths p (by simp [coordDepth] at hp ⊢; omega))
              have heqg : yg1 = yg2 := ihg hst.2 (F + 1) j1 j2 yg1 yg2 qg1 qg2
                h1g h2g (by
                  intro p hp
                  exact hpaths p (by simp [coordDepth] at hp ⊢; omega))
              simp [OEvalnQ, hx1, hx2, h1f, h1g, h2f, h2g] at h1 h2
              obtain ⟨h1y, -⟩ := h1
              obtain ⟨h2y, -⟩ := h2
              rw [← h1y, ← h2y, heqf, heqg]
  | comp cf cg ihf ihg =>
    intro hst F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j1 with
      | none => simp [h1g] at h1
      | some pg =>
        obtain ⟨yg1, qg1⟩ := pg
        cases h1f : OEvalnQ (fun _ => false) (F + 1) cf yg1 with
        | none => simp [h1g, h1f] at h1
        | some pf =>
          obtain ⟨yf1, qf1⟩ := pf
          cases h2g : OEvalnQ (fun _ => false) (F + 1) cg j2 with
          | none => simp [h2g] at h2
          | some pg2 =>
            obtain ⟨yg2, qg2⟩ := pg2
            cases h2f : OEvalnQ (fun _ => false) (F + 1) cf yg2 with
            | none => simp [h2g, h2f] at h2
            | some pf2 =>
              obtain ⟨yf2, qf2⟩ := pf2
              have heqg : yg1 = yg2 := ihg hst.2 (F + 1) j1 j2 yg1 yg2 qg1 qg2
                h1g h2g (by
                  intro p hp
                  exact hpaths p (by simp [coordDepth] at hp ⊢; omega))
              have heqf : yf1 = yf2 := ihf hst.1 (F + 1) yg1 yg2 yf1 yf2 qf1 qf2
                h1f h2f (by
                  intro p _
                  rw [heqg])
              simp [OEvalnQ, hx1, hx2, h1g, h1f, h2g, h2f] at h1 h2
              obtain ⟨h1y, -⟩ := h1
              obtain ⟨h2y, -⟩ := h2
              rw [← h1y, ← h2y, heqf]
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

theorem coordDepth_pair_le (cf cg : OCode) :
    coordDepth cf ≤ coordDepth (.pair cf cg) ∧
    coordDepth cg ≤ coordDepth (.pair cf cg) := by
  simp [coordDepth]

/-! ## Nat.pair fiber geometry and succ transitions

With the max-block pairing (`pair a b = b*b+a` if `a < b`, else
`a*a+a+b`), the fiber of the first unpair component over `a`
splits into an interval `{a*a+a+b : b <= a}` and a discrete set
`{b*b+a : b > a}`; the second-component fiber over `b` splits
dually. The max-block `{j : max (fst (unpair j)) (snd (unpair
j)) = t}` is the interval `[t*t, t*t+2*t]`. Successor
transitions on unpair coordinates are: in the first part of a
block (`fst < snd`, not at its end) `fst` increments; at the
block midpoint (`fst + 1 = snd`) it wraps to `(snd, 0)`; in the
second part (`snd < fst`) `snd` increments; at the diagonal
(`fst = snd`) it wraps to the next block `(0, fst+1)`. These
are the coordinate transitions used by the block-coordinate
hitting analysis; no general simultaneous-hit bound is proved
from them here (see loop_sqbound_09). -/

theorem fst_unpair_eq_iff {j a : Nat} :
    j.unpair.1 = a ↔
      (∃ b ≤ a, j = a * a + a + b) ∨ (∃ b, a < b ∧ j = b * b + a) := by
  constructor
  · intro h
    obtain ⟨b, hb2⟩ : ∃ b, j.unpair.2 = b := ⟨j.unpair.2, rfl⟩
    have hpair : Nat.pair a b = j := by
      have h0 := Nat.pair_unpair j
      rw [h, hb2] at h0
      exact h0
    by_cases hb : a < b
    · right
      refine ⟨b, hb, ?_⟩
      rw [← hpair, pair_eq, if_pos hb]
    · left
      refine ⟨b, by omega, ?_⟩
      rw [← hpair, pair_eq, if_neg hb]
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have h1 : Nat.pair a b = a * a + a + b := by
        rw [pair_eq]
        simp [show ¬ a < b by omega]
      rw [← h1, Nat.unpair_pair]
    · have h1 : Nat.pair a b = b * b + a := by
        rw [pair_eq]
        simp [hb]
      rw [← h1, Nat.unpair_pair]

theorem snd_unpair_eq_iff {j b : Nat} :
    j.unpair.2 = b ↔
      (∃ a < b, j = b * b + a) ∨ (∃ a, b ≤ a ∧ j = a * a + a + b) := by
  constructor
  · intro h
    obtain ⟨a, ha1⟩ : ∃ a, j.unpair.1 = a := ⟨j.unpair.1, rfl⟩
    have hpair : Nat.pair a b = j := by
      have h0 := Nat.pair_unpair j
      rw [ha1, h] at h0
      exact h0
    by_cases ha : a < b
    · left
      refine ⟨a, ha, ?_⟩
      rw [← hpair, pair_eq, if_pos ha]
    · right
      refine ⟨a, by omega, ?_⟩
      rw [← hpair, pair_eq, if_neg ha]
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · have h1 : Nat.pair a b = b * b + a := by
        rw [pair_eq]
        simp [ha]
      rw [← h1, Nat.unpair_pair]
    · have h1 : Nat.pair a b = a * a + a + b := by
        rw [pair_eq]
        simp [show ¬ a < b by omega]
      rw [← h1, Nat.unpair_pair]

theorem max_unpair_eq_iff {j t : Nat} :
    max j.unpair.1 j.unpair.2 = t ↔ t * t ≤ j ∧ j ≤ t * t + 2 * t := by
  have hge : max j.unpair.1 j.unpair.2 * max j.unpair.1 j.unpair.2 ≤ j := by
    by_cases h : j.unpair.1 ≤ j.unpair.2
    · have hmax : max j.unpair.1 j.unpair.2 = j.unpair.2 :=
        Nat.max_eq_right h
      rw [hmax]
      have h1 := sq_snd_le_pair j.unpair.1 j.unpair.2
      rwa [Nat.pair_unpair] at h1
    · have hmax : max j.unpair.1 j.unpair.2 = j.unpair.1 :=
        Nat.max_eq_left (by omega)
      rw [hmax]
      have h1 := sq_fst_le_pair j.unpair.1 j.unpair.2
      rwa [Nat.pair_unpair] at h1
  have hle : j ≤ max j.unpair.1 j.unpair.2 * max j.unpair.1 j.unpair.2
      + 2 * max j.unpair.1 j.unpair.2 := by
    have hpair : Nat.pair j.unpair.1 j.unpair.2 = j := Nat.pair_unpair j
    rw [pair_eq] at hpair
    split_ifs at hpair with h1
    · have hmax : max j.unpair.1 j.unpair.2 = j.unpair.2 :=
        Nat.max_eq_right (by omega)
      rw [hmax]
      omega
    · have hmax : max j.unpair.1 j.unpair.2 = j.unpair.1 :=
        Nat.max_eq_left (by omega)
      rw [hmax]
      omega
  constructor
  · intro h
    rw [h] at hge hle
    exact ⟨hge, hle⟩
  · rintro ⟨h1, h2⟩
    have hle2 : max j.unpair.1 j.unpair.2 ≤ t := by
      by_contra hcon
      have hgt : t + 1 ≤ max j.unpair.1 j.unpair.2 := by omega
      have hsq : (t + 1) * (t + 1)
          ≤ max j.unpair.1 j.unpair.2 * max j.unpair.1 j.unpair.2 :=
        Nat.mul_le_mul hgt hgt
      have : t * t + 2 * t + 1 ≤ j := by
        have hexp : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by ring
        omega
      omega
    have hge2 : t ≤ max j.unpair.1 j.unpair.2 := by
      by_contra hcon
      have hlt : max j.unpair.1 j.unpair.2 ≤ t - 1 := by omega
      have hsq : max j.unpair.1 j.unpair.2 * max j.unpair.1 j.unpair.2
          + 2 * max j.unpair.1 j.unpair.2 < t * t := by
        by_cases ht0 : t = 0
        · omega
        · have h1 : max j.unpair.1 j.unpair.2 + 1 ≤ t := by omega
          have h2 : (max j.unpair.1 j.unpair.2 + 1)
              * (max j.unpair.1 j.unpair.2 + 1) ≤ t * t :=
            Nat.mul_le_mul h1 h1
          have hexp : (max j.unpair.1 j.unpair.2 + 1)
              * (max j.unpair.1 j.unpair.2 + 1)
              = max j.unpair.1 j.unpair.2 * max j.unpair.1 j.unpair.2
                + 2 * max j.unpair.1 j.unpair.2 + 1 := by ring
          omega
      omega
    omega

theorem unpair_succ_fst_lt {u s : Nat} (h : u + 1 < s) :
    (Nat.pair u s + 1).unpair = (u + 1, s) := by
  have h1 : Nat.pair u s + 1 = Nat.pair (u + 1) s := by
    rw [pair_eq, pair_eq]
    simp [h, show u < s by omega]
    ring
  rw [h1, Nat.unpair_pair]

theorem unpair_succ_fst_eq_pred {u s : Nat} (h : u + 1 = s) :
    (Nat.pair u s + 1).unpair = (s, 0) := by
  have h1 : Nat.pair u s + 1 = Nat.pair s 0 := by
    rw [pair_eq, pair_eq]
    have hlt : u < s := by omega
    simp [hlt, show ¬ s < 0 by omega]
    omega
  rw [h1, Nat.unpair_pair]

theorem unpair_succ_snd_lt {u s : Nat} (h : s < u) :
    (Nat.pair u s + 1).unpair = (u, s + 1) := by
  have h1 : Nat.pair u s + 1 = Nat.pair u (s + 1) := by
    rw [pair_eq, pair_eq]
    have h1' : ¬ u < s := by omega
    have h2' : ¬ u < s + 1 := by omega
    simp [h1', h2']
    ring
  rw [h1, Nat.unpair_pair]

theorem unpair_succ_diag {u : Nat} :
    (Nat.pair u u + 1).unpair = (0, u + 1) := by
  have h1 : Nat.pair u u + 1 = Nat.pair 0 (u + 1) := by
    rw [pair_eq, pair_eq]
    have h1' : ¬ u < u := by omega
    have h2' : 0 < u + 1 := by omega
    simp [h1', h2']
    ring
  rw [h1, Nat.unpair_pair]

/-- Units translation for the candidate pair bound: at clock
representations with search start `m <= sqrt k` and depth
`D >= 2`, the candidate `(sqrt m + D + sqrt k + 2)^(2^D)` is
already at least `k^2` (before any per-step query factor), hence
at least the gadget value `M(M+1)/2+1` scale `k^2/2` up to the
constant comparison in loop_sqbound_09: the candidate bound
cannot separate at depth `>= 2`. -/
theorem candidate_pair_bound_ge_k_sq (k : Nat) (hk : 4 ≤ k) :
    k * k ≤ (Nat.sqrt k + 2) ^ 4 := by
  have h1 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
    have h := Nat.lt_succ_sqrt k
    simpa [Nat.succ_eq_add_one] using h
  have h2 : (Nat.sqrt k + 1) * (Nat.sqrt k + 1)
      ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : k * k ≤ ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
      * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
      * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) = (Nat.sqrt k + 2) ^ 4 := by
    ring
  omega

/-! ## Depth-0 predicates: zero-condition independence

`cd0B cf` holds when `cf` uses only `zero`/`succ`/`query` leaves
with `pair`/`comp` (no `left`/`right`/`prec`/`rfind'`). For such
codes the empty output vanishing is input-independent:
`eval_zeroCond` below. In particular a pair of cd0 predicates
either vanishes at the first searched index or never, so its
simultaneous hitting time is 0 whenever a successful search
exists. This is the depth-0 base case of the block-coordinate
hitting analysis; deeper components are handled by the
triangular/square (depth 1) and cf4 (depth 3) instances proved
earlier, and the general simultaneous-solvability step for
succ-containing comps remains open (loop_sqbound_10). -/

def cd0B : OCode → Bool
  | .zero => true
  | .succ => true
  | .left => false
  | .right => false
  | .query => true
  | .pair cf cg => cd0B cf && cd0B cg
  | .comp cf cg => cd0B cf && cd0B cg
  | .prec _ _ => false
  | .rfind' _ => false

def zeroCond : OCode → Prop
  | .zero => True
  | .succ => False
  | .left => False
  | .right => False
  | .query => True
  | .pair cf cg => zeroCond cf ∧ zeroCond cg
  | .comp cf cg => zeroCond cf
  | .prec _ _ => False
  | .rfind' _ => False

theorem eval_zeroCond :
    ∀ (cf : OCode), cd0B cf = true →
      ∀ (F j y q : Nat),
        OEvalnQ (fun _ => false) F cf j = some (y, q) →
        (y = 0 ↔ zeroCond cf) := by
  intro cf
  induction cf with
  | zero =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, -⟩ := h
      simp [zeroCond]
  | succ =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, -⟩ := h
      simp [zeroCond]
  | left =>
    intro hst
    simp [cd0B] at hst
  | right =>
    intro hst
    simp [cd0B] at hst
  | query =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, -⟩ := h
      simp [zeroCond]
  | pair cf cg ihf ihg =>
    intro hst F j y q h
    simp only [cd0B, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      cases h1f : OEvalnQ (fun _ => false) (F + 1) cf j with
      | none => simp [h1f] at h
      | some pf =>
        obtain ⟨yf, qf⟩ := pf
        cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j with
        | none => simp [h1f, h1g] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          have hf := ihf hst.1 (F + 1) j yf qf h1f
          have hg := ihg hst.2 (F + 1) j yg qg h1g
          simp [OEvalnQ, hx, h1f, h1g] at h
          obtain ⟨hy, -⟩ := h
          simp only [zeroCond]
          constructor
          · intro hy0
            have hp0 : Nat.pair yf yg = 0 := by
              rw [hy]
              exact hy0
            exact ⟨hf.mp (pair_eq_zero_iff.mp hp0).1,
              hg.mp (pair_eq_zero_iff.mp hp0).2⟩
          · rintro ⟨hf0, hg0⟩
            have hp0 : Nat.pair yf yg = 0 :=
              pair_eq_zero_iff.mpr ⟨hf.mpr hf0, hg.mpr hg0⟩
            rw [← hy]
            exact hp0
  | comp cf cg ihf ihg =>
    intro hst F j y q h
    simp only [cd0B, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j with
      | none => simp [h1g] at h
      | some pg =>
        obtain ⟨yg, qg⟩ := pg
        cases h1f : OEvalnQ (fun _ => false) (F + 1) cf yg with
        | none => simp [h1g, h1f] at h
        | some pf =>
          obtain ⟨yf, qf⟩ := pf
          have hf := ihf hst.1 (F + 1) yg yf qf h1f
          simp [OEvalnQ, hx, h1g, h1f] at h
          obtain ⟨hy, -⟩ := h
          simp only [zeroCond]
          rw [← hy]
          exact hf
  | prec cf cg _ _ =>
    intro hst
    simp [cd0B] at hst
  | rfind' cf _ =>
    intro hst
    simp [cd0B] at hst

/-- Gadget values are at most `k^2` at sq1 family points
`k = M + 2` (units comparison for loop_sqbound_10 record). -/
theorem gadget_sq_le_k_sq (M k : Nat) (hk : k = M + 2) :
    M * (M + 1) / 2 + 1 ≤ k * k := by
  have h : M * (M + 1) + 2 ≤ 2 * (k * k) := by
    rw [hk]
    nlinarith [Nat.zero_le M]
  omega

/-! ## Zero-set normal form bases for straight-line codes

`eVal cf z` is the fuel-free empty-oracle value of a
straight-line code (`straightB cf`: no `prec`/`rfind'`), defined
by the same recursion as evaluation without fuel guards. For
straight-line codes it agrees with every successful fuelled
empty evaluation (`eVal_eq_of_eval`), by induction on the code.
Zero conditions then read off syntactically: `comp succ g`
never vanishes, and `comp cf succ` vanishes exactly at the
predecessor-shift of `cf`'s zero set. These are the base cases
of the zero-set normal form for straight-line predicates;
the general simultaneous-solvability recursion over blocks
(line sqbound_09 fiber lemmas) is not proved here. -/

def eVal : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, z => z + 1
  | .left, z => z.unpair.1
  | .right, z => z.unpair.2
  | .query, _ => 0
  | .pair cf cg, z => Nat.pair (eVal cf z) (eVal cg z)
  | .comp cf cg, z => eVal cf (eVal cg z)
  | .prec _ _, _ => 0
  | .rfind' _, _ => 0

theorem eVal_eq_of_eval :
    ∀ (cf : OCode), straightB cf = true →
      ∀ (F j y q : Nat),
        OEvalnQ (fun _ => false) F cf j = some (y, q) → y = eVal cf j := by
  intro cf
  induction cf with
  | zero =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx, eVal] at h
      obtain ⟨rfl, -⟩ := h
      rfl
  | succ =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx, eVal] at h
      obtain ⟨rfl, -⟩ := h
      rfl
  | left =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx, eVal] at h
      obtain ⟨rfl, -⟩ := h
      rfl
  | right =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx, eVal] at h
      obtain ⟨rfl, -⟩ := h
      rfl
  | query =>
    intro _ F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx, eVal] at h
      obtain ⟨rfl, -⟩ := h
      rfl
  | pair cf cg ihf ihg =>
    intro hst F j y q h
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      cases h1f : OEvalnQ (fun _ => false) (F + 1) cf j with
      | none => simp [h1f] at h
      | some pf =>
        obtain ⟨yf, qf⟩ := pf
        cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j with
        | none => simp [h1f, h1g] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          have hf := ihf hst.1 (F + 1) j yf qf h1f
          have hg := ihg hst.2 (F + 1) j yg qg h1g
          simp [OEvalnQ, hx, h1f, h1g] at h
          obtain ⟨hy, -⟩ := h
          simp only [eVal]
          rw [← hf, ← hg]
          exact hy.symm
  | comp cf cg ihf ihg =>
    intro hst F j y q h
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j with
      | none => simp [h1g] at h
      | some pg =>
        obtain ⟨yg, qg⟩ := pg
        cases h1f : OEvalnQ (fun _ => false) (F + 1) cf yg with
        | none => simp [h1g, h1f] at h
        | some pf =>
          obtain ⟨yf, qf⟩ := pf
          have hg := ihg hst.2 (F + 1) j yg qg h1g
          have hf := ihf hst.1 (F + 1) yg yf qf h1f
          simp [OEvalnQ, hx, h1g, h1f] at h
          obtain ⟨hy, -⟩ := h
          simp only [eVal]
          rw [← hg, ← hf]
          exact hy.symm
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

/-- `comp succ g` never vanishes (empty value form). -/
theorem eVal_comp_succ_ne_zero (g : OCode) (z : Nat) :
    eVal (.comp .succ g) z ≠ 0 := by
  simp [eVal]

/-- `comp cf succ` zero condition is the predecessor shift. -/
theorem eVal_comp_succ_eq (cf : OCode) (z : Nat) :
    eVal (.comp cf .succ) z = eVal cf (z + 1) := rfl

/-- Fuelled form: a successful `comp succ g` evaluation has
nonzero output, for any `g` (no straightness needed). -/
theorem eval_comp_succ_ne_zero {F j y q : Nat} {g : OCode}
    (h : OEvalnQ (fun _ => false) F (.comp .succ g) j = some (y, q)) :
    y ≠ 0 := by
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
    by_cases hx : j ≤ F
    · cases hg : OEvalnQ (fun _ => false) (F + 1) g j with
      | none => simp [OEvalnQ, hx, hg] at h
      | some pg =>
        obtain ⟨yg, qg⟩ := pg
        by_cases hyg : yg ≤ F <;>
          simp [OEvalnQ, hx, hg, hyg] at h
        obtain ⟨hy, -⟩ := h
        omega
    · simp [OEvalnQ, hx] at h
/-! ## Symbolic prec rounds for the sq0 oracle witness

`prec query query` under the threshold oracle
`fun n => decide (n <= 1)` at input `pair 0 t`: rounds are
symbolic (round index `t`, not literal unfolding). Round
values are 1 for `t <= 1` and 0 afterwards (the round-`t` query
input `pair 0 (pair t i)` exceeds 1 from round 2 on), with
`2t+1` queries. This replaces the sqbound_12 native chunk for
`sq0K16_oracle` by an induction on rounds. -/

theorem prec_query_query_thresh1 :
    ∀ (t f : Nat), t ≤ f →
      (∀ s ≤ t, Nat.pair 0 s ≤ f - (t - s)) →
      (∀ s < t, Nat.pair 0 (Nat.pair s (if s ≤ 1 then 1 else 0))
        ≤ f - (t - s) + 1) →
      OEvalnQ (fun n => decide (n ≤ 1)) (f + 1) (.prec .query .query)
        (Nat.pair 0 t)
        = some (if t ≤ 1 then 1 else 0, 2 * t + 1) := by
  intro t
  induction t with
  | zero =>
    intro f _ h3 _
    have hg : Nat.pair 0 0 ≤ f := by
      have := h3 0 le_rfl
      simpa using this
    simp [OEvalnQ, Nat.unpair_pair, hg]
  | succ t ih =>
    intro f ht h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ht' : t ≤ f' := by omega
    have hrec := ih f' ht' (by
      intro s hs
      have := h3 s (by omega)
      omega) (by
      intro s hs
      have := h4 s (by omega)
      omega)
    have hgouter : Nat.pair 0 (t + 1) ≤ f' + 1 := by
      have := h3 (t + 1) le_rfl
      simpa using this
    have hstep : OEvalnQ (fun n => decide (n ≤ 1)) (f' + 1 + 1)
          (.prec .query .query) (Nat.pair 0 (t + 1))
        = do
          guard (Nat.pair 0 (t + 1) ≤ f' + 1)
          let (_b, qb) ← OEvalnQ (fun n => decide (n ≤ 1)) (f' + 1 + 1) .query 0
          let (i, qi) ← OEvalnQ (fun n => decide (n ≤ 1)) (f' + 1)
            (.prec .query .query) (Nat.pair 0 t)
          let (z, qz) ← OEvalnQ (fun n => decide (n ≤ 1)) (f' + 1 + 1) .query
            (Nat.pair 0 (Nat.pair t i))
          return (z, qb + qi + qz) := by
      simp [OEvalnQ, Nat.unpair_pair, hgouter]
    by_cases ht0 : t = 0
    · subst ht0
      have hgq : Nat.pair 0 (Nat.pair 0 1) ≤ f' + 1 := by
        have := h4 0 (by omega)
        simpa using this
      have hg1 : Nat.pair 0 1 ≤ f' + 1 := by
        have h1 : Nat.pair 0 1 = 1 := by decide
        omega
      have hqeq0 : Nat.pair 0 (Nat.pair 0 1) = 1 := by decide
      rw [hstep, hrec]
      simp [OEvalnQ, hgq, hg1, hqeq0]
    · have hrec' : OEvalnQ (fun n => decide (n ≤ 1)) (f' + 1)
          (.prec .query .query) (Nat.pair 0 t)
          = some (if t ≤ 1 then 1 else 0, 2 * t + 1) := hrec
      have hgq : Nat.pair 0 (Nat.pair t (if t ≤ 1 then 1 else 0))
          ≤ f' + 1 := by
        have := h4 t (by omega)
        omega
      rw [hstep, hrec']
      by_cases ht1 : t = 1
      · subst ht1
        have hqeq : Nat.pair 0 (Nat.pair 1 1) = 9 := by decide
        have hgq1 : Nat.pair 0 (Nat.pair 1 1) ≤ f' + 1 := by
          simpa using hgq
        have hg8 : 8 ≤ f' := by
          rw [hqeq] at hgq1
          omega
        have hgouter2 : Nat.pair 0 2 ≤ f' + 1 := hgouter
        simp [OEvalnQ, hgq, hqeq, hgouter2, hg8]
      · have ht2 : 2 ≤ t := by omega
        have hgt : 1 < Nat.pair 0 (Nat.pair t 0) := by
          have hX : 6 ≤ t * t + t := by
            have h1 : 2 * 2 ≤ t * t := Nat.mul_le_mul ht2 ht2
            omega
          rw [pair_eq, pair_eq]
          simp only [show ¬ t < 0 by omega, if_false,
            show 0 < t * t + t by nlinarith [ht2], if_true, Nat.add_zero]
          have h2 : 6 * 6 ≤ (t * t + t) * (t * t + t) :=
            Nat.mul_le_mul hX hX
          omega
        have ht1' : ¬ t ≤ 1 := by omega
        have hgq0 : Nat.pair 0 (Nat.pair t 0) ≤ f' + 1 := by
          have h1 := hgq
          rwa [if_neg ht1'] at h1
        have hnot : ¬ Nat.pair 0 (Nat.pair t 0) ≤ 1 := by omega
        have hcg : OEvalnQ (fun n => decide (n ≤ 1)) (f' + 1 + 1) .query
            (Nat.pair 0 (Nat.pair t 0)) = some (0, 1) := by
          simp [OEvalnQ, hgq0, hnot]
        simp [OEvalnQ, hgq, ht1, ht1', hcg, hgouter, hgq0, hnot]
        exact ⟨ht0, by omega⟩

theorem sq0K16_oracle_kernel :
    tmCost (fun n => decide (n ≤ 1)) 16
      (.rfind' (.prec .query .query)) 0 = (16, 9) := by
  have hg0 : Nat.pair 0 0 ≤ 15 := by decide
  have hg1 : Nat.pair 0 1 ≤ 14 := by decide
  have hg2 : Nat.pair 0 2 ≤ 13 := by decide
  have hprec0 := prec_query_query_thresh1 0 15 (by norm_num) (by
    intro s hs
    interval_cases s <;> decide) (by intro s hs; omega)
  have hprec1 := prec_query_query_thresh1 1 14 (by norm_num) (by
    intro s hs
    interval_cases s <;> decide) (by
    intro s hs
    interval_cases s <;> decide)
  have hprec2 := prec_query_query_thresh1 2 13 (by norm_num) (by
    intro s hs
    interval_cases s <;> decide) (by
    intro s hs
    interval_cases s <;> decide)
  show tmCost (fun n => decide (n ≤ 1)) 16 (.rfind' (.prec .query .query))
    (Nat.pair 0 0) = (16, 9)
  cases heval : OEvalnQ (fun n => decide (n ≤ 1)) 16
      (.rfind' (.prec .query .query)) (Nat.pair 0 0) with
  | none =>
    simp [OEvalnQ, Nat.unpair_pair, hg0, hg1, hg2, hprec0, hprec1, hprec2]
      at heval
  | some r =>
    obtain ⟨y, q⟩ := r
    have heval2 := heval
    simp [OEvalnQ, Nat.unpair_pair, hg0, hg1, hg2, hprec0, hprec1, hprec2]
      at heval
    obtain ⟨rfl, rfl⟩ := heval
    simp [tmCost, heval2]
/-- Kernel derivation (sqbound_14, via prec_query_query_thresh1 rounds): threshold-oracle witness at
`(16,9)`. -/
theorem sq0K16_oracle :
    tmCost (fun n => decide (n ≤ 1)) 16
      (.rfind' (.prec .query .query)) 0 = (16, 9) :=
  sq0K16_oracle_kernel

theorem sq0K16_oracleAttains : OracleAttainsAt clockSq0 16 9 :=
  ⟨.rfind' (.prec .query .query), 0, fun n => decide (n ≤ 1),
    by decide, sq0K16_oracle⟩

theorem sq0K16_gap :
    OracleAttainsAt clockSq0 16 9 ∧ ¬ EmptyAttainsAt clockSq0 16 9 :=
  ⟨sq0K16_oracleAttains, by
    rintro ⟨c, x, hκ, hcost⟩
    exact sq0K16_empty_ne hκ hcost⟩

theorem clockSq0_not_attainable' : ¬ AttainableBreakingClock clockSq0 := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 16 9 sq0K16_oracleAttains
  exact sq0K16_empty_ne hκ hcost



/-- Capped value bound: like `vBoundU` but every component is
capped at 64, so kernel evaluation stays on small literals.
Sound for successful empty evaluations at fuel <= 64 whose
output is <= 64 (`eval_empty_output_le_vBoundC`); the cap
hypothesis is met at comp intermediates by the fuel guard. -/
def vBoundC (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, B => min 64 (B + 1)
  | .left, B => min 64 (Nat.sqrt B)
  | .right, B => min 64 (Nat.sqrt B)
  | .query, _ => 0
  | .pair cf cg, B => min 64 (Nat.pair (vBoundC F cf B) (vBoundC F cg B))
  | .comp cf cg, B => vBoundC F cf (vBoundC F cg B)
  | .prec cf cg, _ => max (vBoundC F cf F) (vBoundC F cg F)
  | .rfind' _, _ => min 64 (Nat.sqrt F)

theorem min_mono_nat {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    min a c ≤ min b d := by omega

theorem max_mono_nat {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    max a c ≤ max b d := by omega

theorem vBoundC_le (F : Nat) (c : OCode) (B : Nat) : vBoundC F c B ≤ 64 := by
  induction c generalizing B with
  | zero => simp [vBoundC]
  | succ => exact Nat.min_le_left _ _
  | left => exact Nat.min_le_left _ _
  | right => exact Nat.min_le_left _ _
  | query => simp [vBoundC]
  | pair cf cg ihf ihg =>
    exact Nat.min_le_left _ _
  | comp cf cg ihf ihg =>
    exact ihf _
  | prec cf cg ihf ihg =>
    simp only [vBoundC]
    exact Nat.max_le.mpr ⟨ihf _, ihg _⟩
  | rfind' cf _ => exact Nat.min_le_left _ _

theorem vBoundC_mono (F : Nat) (c : OCode) : Monotone (vBoundC F c) := by
  induction c with
  | zero => intro x y _; simp [vBoundC]
  | succ =>
    intro x y hxy
    simp only [vBoundC]
    exact min_mono_nat le_rfl (by omega)
  | left =>
    intro x y hxy
    simp only [vBoundC]
    exact min_mono_nat le_rfl (Nat.sqrt_le_sqrt hxy)
  | right =>
    intro x y hxy
    simp only [vBoundC]
    exact min_mono_nat le_rfl (Nat.sqrt_le_sqrt hxy)
  | pair cf cg ihf ihg =>
    intro x y hxy
    simp only [vBoundC]
    exact min_mono_nat le_rfl (pair_mono (ihf hxy) (ihg hxy))
  | query => intro x y _; simp [vBoundC]
  | comp cf cg ihf ihg =>
    intro x y hxy
    simp only [vBoundC]
    exact ihf (ihg hxy)
  | prec cf cg _ _ =>
    intro x y _
    simp [vBoundC]
  | rfind' cf _ =>
    intro x y _
    simp [vBoundC]

theorem vBoundC_mono_F (c : OCode) : ∀ {F F' B : Nat}, F ≤ F' →
    vBoundC F c B ≤ vBoundC F' c B := by
  induction c with
  | zero => intro F F' B _; simp [vBoundC]
  | succ => intro F F' B _; simp [vBoundC]
  | left => intro F F' B _; simp [vBoundC]
  | right => intro F F' B _; simp [vBoundC]
  | query => intro F F' B _; simp [vBoundC]
  | pair cf cg ihf ihg =>
    intro F F' B hFF
    simp only [vBoundC]
    exact min_mono_nat le_rfl (pair_mono (ihf hFF) (ihg hFF))
  | comp cf cg ihf ihg =>
    intro F F' B hFF
    simp only [vBoundC]
    exact le_trans (ihf hFF) ((vBoundC_mono F' cf) (ihg hFF))
  | prec cf cg ihf ihg =>
    intro F F' B hFF
    simp only [vBoundC]
    exact max_mono_nat (le_trans (ihf hFF) ((vBoundC_mono F' cf) hFF))
      (le_trans (ihg hFF) ((vBoundC_mono F' cg) hFF))
  | rfind' cf _ =>
    intro F F' B hFF
    simp only [vBoundC]
    exact min_mono_nat le_rfl (Nat.sqrt_le_sqrt hFF)

theorem eval_guard_le {O : Nat → Bool} {c : OCode} {x y q F : Nat}
    (h : OEvalnQ O F c x = some (y, q)) : x ≤ F := by
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
    have := eval_succ_guard h
    omega

theorem eval_empty_output_le_vBoundC :
    ∀ (F : Nat), F ≤ 64 → ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → y ≤ 64 → y ≤ vBoundC F c x := by
  intro F
  induction F with
  | zero =>
    intro _ c x y q h _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro hF c
    induction c with
    | zero =>
      intro x y q h _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [vBoundC]
    | succ =>
      intro x y q h hy64
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [vBoundC]
      exact Nat.le_min.mpr ⟨hy64, le_rfl⟩
    | left =>
      intro x y q h hy64
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      simp only [vBoundC]
      exact Nat.le_min.mpr ⟨hy64, fst_unpair_le_sqrt x⟩
    | right =>
      intro x y q h hy64
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      simp only [vBoundC]
      exact Nat.le_min.mpr ⟨hy64, snd_unpair_le_sqrt x⟩
    | query =>
      intro x y q h _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      simp [vBoundC, hy]
    | pair cf cg ihf ihg =>
      intro x y q h hy64
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have hyf64 : yf ≤ 64 := by
              have h1 : yf * yf ≤ Nat.pair yf yg := sq_fst_le_pair yf yg
              nlinarith [hy64, Nat.zero_le yg, Nat.zero_le yf]
            have hyg64 : yg ≤ 64 := by
              have h1 : yg * yg ≤ Nat.pair yf yg := sq_snd_le_pair yf yg
              nlinarith [hy64, Nat.zero_le yf, Nat.zero_le yg]
            have h1 := ihf x yf qf hf hyf64
            have h2 := ihg x yg qg hg hyg64
            simp only [vBoundC]
            exact Nat.le_min.mpr ⟨hy64, pair_mono h1 h2⟩
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hy64
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hyg : yg ≤ F := eval_succ_guard hf
            have h1 := ihg x yg qg hg (by omega)
            have h2 := ihf yg yf qf hf hy64
            simp only [vBoundC]
            exact le_trans h2 ((vBoundC_mono (F + 1) cf) h1)
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hy64
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have ha : a ≤ F := eval_succ_guard hf
            have h1 := ihf a yf qf hf hy64
            simp only [vBoundC]
            refine le_trans h1 ?_
            refine le_trans ((vBoundC_mono (F + 1) cf) (by omega : a ≤ F + 1)) ?_
            exact Nat.le_max_left _ _
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hz : Nat.pair a (Nat.pair m i) ≤ F :=
                  eval_succ_guard hg
                have h1 := ihg _ z qz hg hy64
                simp only [vBoundC]
                refine le_trans h1 ?_
                refine le_trans ((vBoundC_mono (F + 1) cg)
                  (by omega : Nat.pair a (Nat.pair m i) ≤ F + 1)) ?_
                exact Nat.le_max_right _ _
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h hy64
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hmle : m ≤ Nat.sqrt F := by
          rw [Nat.le_sqrt]
          have hsq := sq_snd_le_pair a m
          omega
        cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hyv : yv = 0
          · simp [OEvalnQ, hx, hf, hyv] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [vBoundC]
            exact Nat.le_min.mpr ⟨hy64, le_trans hmle (Nat.sqrt_le_sqrt (by omega))⟩
          · cases hrec : OEvalnQ (fun _ => false) F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hyv, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hyv, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hrec1 := ihF (by omega) (.rfind' cf) (Nat.pair a (m + 1)) res qr hrec hy64
              simp only [vBoundC] at hrec1 ⊢
              have hm1 : m + 1 ≤ Nat.sqrt F := by
                have hsq : (m + 1) * (m + 1) ≤ Nat.pair a (m + 1) :=
                  sq_snd_le_pair a (m + 1)
                have hguard : Nat.pair a (m + 1) ≤ F := eval_guard_le hrec
                exact Nat.le_sqrt.mpr (le_trans hsq hguard)
              exact Nat.le_min.mpr ⟨hy64, le_trans (le_trans hrec1 (Nat.min_le_right _ _))
                (Nat.sqrt_le_sqrt (by omega))⟩
      · simp [OEvalnQ, hx] at h


/-! ## Fuel-64 empty-oracle query bound `qB64` (sqbound_16)

`qB64 c B alo ahi slo shi` bounds empty-oracle queries for codes
evaluated at fuel <= 64 with input `x <= B`, `alo <= fst x <= ahi`,
`slo <= snd x <= shi`. The rfind' factor uses syntactic output
classes of the predicate code (always-zero, never-zero,
zero/nonzero only above snd>=1, above fst>=1, zero at fst=0,
output >= snd), each sound for successful empty evaluations.
Soundness is by induction on fuel in `qB64_sound` below; the
finite check over `codesUpTo 7` is arithmetic only. -/

def clsAZ : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => false
  | .right => false
  | .query => true
  | .pair f g => clsAZ f && clsAZ g
  | .comp f _ => clsAZ f
  | .prec f g => clsAZ f && clsAZ g
  | .rfind' _ => false

def clsAZ1 : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => false
  | .right => false
  | .query => true
  | .pair f g => clsAZ1 f && clsAZ1 g
  | .comp f _ => clsAZ f
  | .prec _ g => clsAZ g
  | .rfind' _ => false

def clsNZ : OCode → Bool
  | .zero => false
  | .succ => true
  | .left => false
  | .right => false
  | .query => false
  | .pair f g => clsNZ f || clsNZ g
  | .comp f _ => clsNZ f
  | .prec f g => clsNZ f && clsNZ g
  | .rfind' _ => false

def clsNZ1 : OCode → Bool
  | .zero => false
  | .succ => true
  | .left => false
  | .right => true
  | .query => false
  | .pair f g => clsNZ1 f || clsNZ1 g
  | .comp f _ => clsNZ f
  | .prec _ g => clsNZ g
  | .rfind' _ => true

def clsSNDGE : OCode → Bool
  | .zero => false
  | .succ => false
  | .left => false
  | .right => true
  | .query => false
  | .pair f g => clsSNDGE f || clsSNDGE g
  | .comp _ _ => false
  | .prec f g => clsSNDGE g && clsNZ f && clsNZ g
  | .rfind' _ => true

def clsANZ : OCode → Bool
  | .zero => false
  | .succ => true
  | .left => true
  | .right => false
  | .query => false
  | .pair f g => clsANZ f || clsANZ g
  | .comp f _ => clsNZ f
  | .prec f g => clsNZ f && clsANZ g
  | .rfind' _ => false

def clsANZ1 : OCode → Bool
  | .zero => false
  | .succ => true
  | .left => true
  | .right => false
  | .query => false
  | .pair f g => clsANZ1 f || clsANZ1 g
  | .comp f _ => clsNZ f
  | .prec _ g => clsANZ g
  | .rfind' _ => false

def clsAZ0 : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => true
  | .right => true
  | .query => true
  | .pair f g => clsAZ0 f && clsAZ0 g
  | .comp f g => clsAZ0 f && clsAZ0 g
  | .prec f _ => clsAZ0 f
  | .rfind' g => clsAZ0 g

def clsAZA0 : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => true
  | .right => false
  | .query => true
  | .pair f g => clsAZA0 f && clsAZA0 g
  | .comp f _ => clsAZ f
  | .prec f g => clsAZ0 f && clsAZA0 g
  | .rfind' _ => false

def rfFac (f : OCode) (alo ahi slo : Nat) : Nat :=
  let g := 9 - slo
  Nat.min (if clsNZ f then 0 else g)
    (Nat.min (if clsAZ f then 1 else g)
    (Nat.min (if clsSNDGE f then 1 else g)
    (Nat.min (if clsNZ1 f then (if 1 ≤ slo then 0 else 1) else g)
    (Nat.min (if clsAZ1 f then (if 1 ≤ slo then 1 else 2) else g)
    (Nat.min (if clsANZ f && decide (1 ≤ alo) then 0 else g)
    (Nat.min (if clsANZ1 f && decide (1 ≤ alo) then (if 1 ≤ slo then 0 else 1) else g)
    (Nat.min (if clsAZA0 f && decide (ahi = 0) then 1 else g) g)))))))

def qB64 : OCode → Nat → Nat → Nat → Nat → Nat → Nat
  | .zero, _, _, _, _, _ => 0
  | .succ, _, _, _, _, _ => 0
  | .left, _, _, _, _, _ => 0
  | .right, _, _, _, _, _ => 0
  | .query, _, _, _, _, _ => 1
  | .pair f g, B, alo, ahi, slo, shi =>
      qB64 f B alo ahi slo shi + qB64 g B alo ahi slo shi
  | .comp f g, B, alo, ahi, slo, shi =>
      qB64 g B alo ahi slo shi
        + qB64 f (vBoundC 64 g B) 0
            (Nat.sqrt (vBoundC 64 g B)) 0
            (Nat.sqrt (vBoundC 64 g B))
  | .prec f g, B, alo, ahi, slo, shi =>
      min (shi + 1) 4
        * (qB64 f B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
          + qB64 g 64 alo ahi 0 8)
  | .rfind' f, _, alo, ahi, slo, _ =>
      rfFac f alo ahi slo * qB64 f 64 alo ahi slo 8


theorem fst_le_pair (a b : Nat) : a ≤ Nat.pair a b := by
  have h := sq_fst_le_pair a b
  by_cases ha : a = 0
  · simp [ha]
  · nlinarith [h, Nat.zero_le b]

theorem snd_le_pair (a b : Nat) : b ≤ Nat.pair a b := by
  have h := sq_snd_le_pair a b
  by_cases hb : b = 0
  · simp [hb]
  · nlinarith [h, Nat.zero_le a]

theorem rfind'_output_ge_snd :
    ∀ (F : Nat) (cf : OCode) (a m y q : Nat),
      OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) = some (y, q) →
      m ≤ y := by
  intro F
  induction F with
  | zero =>
    intro cf a m y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro cf a m y q h
    by_cases hx : Nat.pair a m ≤ F
    · cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hyv : yv = 0
        · simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv] at h
          obtain ⟨rfl, rfl⟩ := h
          exact le_rfl
        · cases hrec : OEvalnQ (fun _ => false) F (.rfind' cf)
              (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv, hrec] at h
          | some pr =>
            obtain ⟨res, qr⟩ := pr
            simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv, hrec] at h
            obtain ⟨rfl, rfl⟩ := h
            have := ihF cf a (m + 1) res qr hrec
            omega
    · simp [OEvalnQ, Nat.unpair_pair, hx] at h

theorem clsAZ_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsAZ c = true → y = 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ =>
      intro x y q h hcls
      simp [clsAZ] at hcls
    | left =>
      intro x y q h hcls
      simp [clsAZ] at hcls
    | right =>
      intro x y q h hcls
      simp [clsAZ] at hcls
    | query =>
      intro x y q h _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      exact hy.symm
    | pair cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsAZ] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            exact pair_eq_zero_iff.mpr ⟨ihf x yf qf hf hfcls, ihg x yg qg hg hgcls⟩
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsAZ] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ihf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsAZ] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ihf a yf qf hf hfcls
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ihg _ z qz hg hgcls
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls
      simp [clsAZ] at hcls

theorem clsNZ_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsNZ c = true → y ≠ 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h hcls
      simp [clsNZ] at hcls
    | succ =>
      intro x y q h _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    | left =>
      intro x y q h hcls
      simp [clsNZ] at hcls
    | right =>
      intro x y q h hcls
      simp [clsNZ] at hcls
    | query =>
      intro x y q h hcls
      simp [clsNZ] at hcls
    | pair cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsNZ] at hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            intro h0
            have h01 := pair_eq_zero_iff.mp h0
            rcases hcls with h1 | h1
            · exact ihf x yf qf hf h1 h01.1
            · exact ihg x yg qg hg h1 h01.2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsNZ] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ihf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsNZ] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ihf a yf qf hf hfcls
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ihg _ z qz hg hgcls
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls
      simp [clsNZ] at hcls

theorem clsAZ0_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsAZ0 c = true → x = 0 → y = 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _ _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ =>
      intro x y q h hcls _
      simp [clsAZ0] at hcls
    | left =>
      intro x y q h _ hx0
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      subst hx0
      decide
    | right =>
      intro x y q h _ hx0
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      subst hx0
      decide
    | query =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      exact hy.symm
    | pair cf cg ihf ihg =>
      intro x y q h hcls hx0
      simp [clsAZ0] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            exact pair_eq_zero_iff.mpr ⟨ihf x yf qf hf hfcls hx0, ihg x yg qg hg hgcls hx0⟩
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls hx0
      simp [clsAZ0] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hyg0 : yg = 0 := ihg x yg qg hg hgcls hx0
            subst hyg0
            exact ihf 0 yf qf hf hfcls rfl
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls hx0
      simp [clsAZ0] at hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      obtain ⟨ha0, hm0⟩ := pair_eq_zero_iff.mp hx0
      subst ha0
      subst hm0
      by_cases hx : Nat.pair 0 0 ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf 0 with
        | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
        | some pf =>
          obtain ⟨yf, qf⟩ := pf
          simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ihf 0 yf qf hf hcls rfl
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls hx0
      simp [clsAZ0] at hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      obtain ⟨ha0, hm0⟩ := pair_eq_zero_iff.mp hx0
      subst ha0
      subst hm0
      have hp0 : Nat.pair 0 0 = 0 := rfl
      by_cases hx : Nat.pair 0 0 ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair 0 0) with
        | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          have hyv0 : yv = 0 := ihf (Nat.pair 0 0) yv qx hf hcls hp0
          simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv0] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h

theorem clsAZ1_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsAZ1 c = true →
      1 ≤ x.unpair.2 → y = 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _ _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ =>
      intro x y q h hcls _
      simp [clsAZ1] at hcls
    | left =>
      intro x y q h hcls _
      simp [clsAZ1] at hcls
    | right =>
      intro x y q h hcls _
      simp [clsAZ1] at hcls
    | query =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      exact hy.symm
    | pair cf cg ihf ihg =>
      intro x y q h hcls hm
      simp [clsAZ1] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            exact pair_eq_zero_iff.mpr ⟨ihf x yf qf hf hfcls hm, ihg x yg qg hg hgcls hm⟩
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls _
      simp [clsAZ1] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsAZ_sound (F + 1) cf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls hm
      simp [clsAZ1] at hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at hm
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          simp at hm
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact clsAZ_sound (F + 1) cg _ z qz hg hcls
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls _
      simp [clsAZ1] at hcls

theorem clsNZ1_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsNZ1 c = true →
      1 ≤ x.unpair.2 → y ≠ 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _ _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h hcls _
      simp [clsNZ1] at hcls
    | succ =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    | left =>
      intro x y q h hcls _
      simp [clsNZ1] at hcls
    | right =>
      intro x y q h _ hm
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      omega
    | query =>
      intro x y q h hcls _
      simp [clsNZ1] at hcls
    | pair cf cg ihf ihg =>
      intro x y q h hcls hm
      simp [clsNZ1] at hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            intro h0
            have h01 := pair_eq_zero_iff.mp h0
            rcases hcls with h1 | h1
            · exact ihf x yf qf hf h1 hm h01.1
            · exact ihg x yg qg hg h1 hm h01.2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls _
      simp [clsNZ1] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsNZ_sound (F + 1) cf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls hm
      simp [clsNZ1] at hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at hm
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          simp at hm
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact clsNZ_sound (F + 1) cg _ z qz hg hcls
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h _ hm
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at hm
      have hge := rfind'_output_ge_snd (F + 1) cf a m y q h
      omega

theorem clsSNDGE_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsSNDGE c = true →
      x.unpair.2 ≤ y := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h hcls
      simp [clsSNDGE] at hcls
    | succ =>
      intro x y q h hcls
      simp [clsSNDGE] at hcls
    | left =>
      intro x y q h hcls
      simp [clsSNDGE] at hcls
    | right =>
      intro x y q h _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      exact le_rfl
    | query =>
      intro x y q h hcls
      simp [clsSNDGE] at hcls
    | pair cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsSNDGE] at hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases hcls with h1 | h1
            · exact le_trans (ihf x yf qf hf h1) (fst_le_pair yf yg)
            · exact le_trans (ihg x yg qg hg h1) (snd_le_pair yf yg)
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls
      simp [clsSNDGE] at hcls
    | prec cf cg ihf ihg =>
      intro x y q h hcls
      have h2 : (clsSNDGE cg && clsNZ cf && clsNZ cg) = true := hcls
      obtain ⟨⟨hsg, hnf⟩, hng⟩ : (clsSNDGE cg = true ∧ clsNZ cf = true) ∧
          clsNZ cg = true := by simpa using h2
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair]
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          simp
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hnzprec : clsNZ (.prec cf cg) = true := by
                  simp [clsNZ, hnf, hng]
                have hi0 : i ≠ 0 := by
                  -- prec NZ at fuel F: use clsNZ_sound at F on hrec
                  exact clsNZ_sound F (.prec cf cg) (Nat.pair a m) i qi hrec hnzprec
                have hz1 : (Nat.pair a (Nat.pair m i)).unpair.2 ≤ z :=
                  ihg _ z qz hg hsg
                rw [Nat.unpair_pair] at hz1
                dsimp only at hz1 ⊢
                have hpair : m + 1 ≤ Nat.pair m i := by
                  have hi1 : 1 ≤ i := by omega
                  have hii : 1 ≤ i * i := by
                    calc (1 : Nat) = 1 * 1 := by norm_num
                      _ ≤ i * i := Nat.mul_le_mul hi1 hi1
                  rw [pair_eq]
                  split_ifs with hmi
                  · omega
                  · omega
                omega
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h _
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair]
      exact rfind'_output_ge_snd (F + 1) cf a m y q h

theorem clsANZ_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsANZ c = true →
      1 ≤ x.unpair.1 → y ≠ 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _ _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h hcls _
      simp [clsANZ] at hcls
    | succ =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    | left =>
      intro x y q h _ ha
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      omega
    | right =>
      intro x y q h hcls _
      simp [clsANZ] at hcls
    | query =>
      intro x y q h hcls _
      simp [clsANZ] at hcls
    | pair cf cg ihf ihg =>
      intro x y q h hcls ha
      simp [clsANZ] at hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            intro h0
            have h01 := pair_eq_zero_iff.mp h0
            rcases hcls with h1 | h1
            · exact ihf x yf qf hf h1 ha h01.1
            · exact ihg x yg qg hg h1 ha h01.2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls _
      simp [clsANZ] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsNZ_sound (F + 1) cf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls ha
      simp [clsANZ] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at ha
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsNZ_sound (F + 1) cf a yf qf hf hfcls
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ihg _ z qz hg hgcls (by rw [Nat.unpair_pair]; exact ha)
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls _
      simp [clsANZ] at hcls

theorem clsANZ1_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsANZ1 c = true →
      1 ≤ x.unpair.1 → 1 ≤ x.unpair.2 → y ≠ 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _ _ _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h hcls _ _
      simp [clsANZ1] at hcls
    | succ =>
      intro x y q h _ _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    | left =>
      intro x y q h _ ha _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      omega
    | right =>
      intro x y q h hcls _ _
      simp [clsANZ1] at hcls
    | query =>
      intro x y q h hcls _ _
      simp [clsANZ1] at hcls
    | pair cf cg ihf ihg =>
      intro x y q h hcls ha hm
      simp [clsANZ1] at hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            intro h0
            have h01 := pair_eq_zero_iff.mp h0
            rcases hcls with h1 | h1
            · exact ihf x yf qf hf h1 ha hm h01.1
            · exact ihg x yg qg hg h1 ha hm h01.2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls _ _
      simp [clsANZ1] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsNZ_sound (F + 1) cf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls ha hm
      simp [clsANZ1] at hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at ha hm
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          simp at hm
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact clsANZ_sound (F + 1) cg _ z qz hg hcls (by
                  rw [Nat.unpair_pair]; exact ha)
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls _ _
      simp [clsANZ1] at hcls

theorem clsAZA0_sound :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → clsAZA0 c = true →
      x.unpair.1 = 0 → y = 0 := by
  intro F
  induction F with
  | zero =>
    intro c x y q h _ _
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | succ =>
      intro x y q h hcls _
      simp [clsAZA0] at hcls
    | left =>
      intro x y q h _ ha
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hyeq, rfl⟩ := h
      subst hyeq
      exact ha
    | right =>
      intro x y q h hcls _
      simp [clsAZA0] at hcls
    | query =>
      intro x y q h _ _
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      exact hy.symm
    | pair cf cg ihf ihg =>
      intro x y q h hcls ha
      simp [clsAZA0] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            exact pair_eq_zero_iff.mpr ⟨ihf x yf qf hf hfcls ha, ihg x yg qg hg hgcls ha⟩
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h hcls _
      simp [clsAZA0] at hcls
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsAZ_sound (F + 1) cf yg yf qf hf hcls
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h hcls ha
      simp [clsAZA0] at hcls
      obtain ⟨hfcls, hgcls⟩ := hcls
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at ha
      subst ha
      by_cases hx : Nat.pair 0 m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf 0 with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            exact clsAZ0_sound (F + 1) cf 0 yf qf hf hfcls rfl
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf 0 with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair 0 m) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair 0 (Nat.pair m i)) with
              | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ihg _ z qz hg hgcls (by rw [Nat.unpair_pair])
      · simp [OEvalnQ, Nat.unpair_pair, hx] at h
    | rfind' cf ihf =>
      intro x y q h hcls _
      simp [clsAZA0] at hcls


theorem step_min {a1 a2 b1 b2 : Nat} (h1 : a2 + 1 ≤ a1) (h2 : b2 + 1 ≤ b1) :
    Nat.min a2 b2 + 1 ≤ Nat.min a1 b1 := by
  rcases Nat.le_total a2 b2 with h | h
  · have e1 : Nat.min a2 b2 = a2 := Nat.min_eq_left h
    rw [e1]
    exact Nat.le_min.mpr ⟨h1, le_trans (Nat.add_le_add_right h 1) h2⟩
  · have e2 : Nat.min a2 b2 = b2 := Nat.min_eq_right h
    rw [e2]
    exact Nat.le_min.mpr ⟨le_trans (Nat.add_le_add_right h 1) h1, h2⟩

theorem rfFac_antitone (f : OCode) (alo ahi : Nat) {s1 s2 : Nat} (h : s1 ≤ s2) :
    rfFac f alo ahi s2 ≤ rfFac f alo ahi s1 := by
  simp only [rfFac]
  refine min_mono_nat ?_ (min_mono_nat ?_ (min_mono_nat ?_ (min_mono_nat ?_
    (min_mono_nat ?_ (min_mono_nat ?_ (min_mono_nat ?_ (min_mono_nat ?_ ?_)))))))
  all_goals (try split_ifs) <;> omega

theorem rfFac_step_or_plateau (f : OCode) (alo ahi m : Nat) (hm8 : m ≤ 8) :
    rfFac f alo ahi (m + 1) + 1 ≤ rfFac f alo ahi m ∨ clsNZ f = true ∨
    (clsNZ1 f = true ∧ 1 ≤ m) ∨ clsSNDGE f = true ∨ (clsANZ f = true ∧ 1 ≤ alo) ∨
    (clsANZ1 f = true ∧ 1 ≤ alo ∧ 1 ≤ m) ∨ clsAZ f = true ∨
    (clsAZ1 f = true ∧ 1 ≤ m) ∨ (clsAZA0 f = true ∧ ahi = 0) := by
  by_cases hNZ : clsNZ f = true
  · exact Or.inr (Or.inl hNZ)
  by_cases hNZ1 : clsNZ1 f = true ∧ 1 ≤ m
  · exact Or.inr (Or.inr (Or.inl hNZ1))
  by_cases hSND : clsSNDGE f = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl hSND)))
  by_cases hANZ : clsANZ f = true ∧ 1 ≤ alo
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANZ))))
  by_cases hANZ1 : clsANZ1 f = true ∧ 1 ≤ alo ∧ 1 ≤ m
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hANZ1)))))
  by_cases hAZ : clsAZ f = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAZ))))))
  by_cases hAZ1 : clsAZ1 f = true ∧ 1 ≤ m
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hAZ1)))))))
  by_cases hAZA0 : clsAZA0 f = true ∧ ahi = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hAZA0)))))))
  left
  simp only [rfFac]
  refine step_min ?_ (step_min ?_ (step_min ?_ (step_min ?_ (step_min ?_
    (step_min ?_ (step_min ?_ (step_min ?_ ?_)))))))
  all_goals (try split_ifs) <;> (try simp_all) <;> omega

theorem rfFac_pos_or (f : OCode) (alo ahi m : Nat) (hm8 : m ≤ 8) :
    1 ≤ rfFac f alo ahi m ∨ clsNZ f = true ∨
    (clsNZ1 f = true ∧ 1 ≤ m) ∨ (clsANZ f = true ∧ 1 ≤ alo) ∨
    (clsANZ1 f = true ∧ 1 ≤ alo ∧ 1 ≤ m) := by
  by_cases hNZ : clsNZ f = true
  · exact Or.inr (Or.inl hNZ)
  by_cases hNZ1 : clsNZ1 f = true ∧ 1 ≤ m
  · exact Or.inr (Or.inr (Or.inl hNZ1))
  by_cases hANZ : clsANZ f = true ∧ 1 ≤ alo
  · exact Or.inr (Or.inr (Or.inr (Or.inl hANZ)))
  by_cases hANZ1 : clsANZ1 f = true ∧ 1 ≤ alo ∧ 1 ≤ m
  · exact Or.inr (Or.inr (Or.inr (Or.inr hANZ1)))
  left
  simp only [rfFac]
  refine Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_,
    Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_,
    Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try split_ifs) <;> (try simp_all) <;> omega

theorem rfind'_none_of_forall_ne (cf : OCode) (a m0 : Nat)
    (H : ∀ (f t y q : Nat), m0 ≤ t →
      OEvalnQ (fun _ => false) f cf (Nat.pair a t) = some (y, q) → y ≠ 0) :
    ∀ (f t : Nat), m0 ≤ t →
      OEvalnQ (fun _ => false) f (.rfind' cf) (Nat.pair a t) = none := by
  intro f
  induction f with
  | zero =>
    intro t _
    simp [OEvalnQ]
  | succ f ih =>
    intro t ht
    by_cases hx : Nat.pair a t ≤ f
    · cases hf : OEvalnQ (fun _ => false) (f + 1) cf (Nat.pair a t) with
      | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf]
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        have hyv : yv ≠ 0 := H (f + 1) t yv qx ht hf
        simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv, ih (t + 1) (by omega)]
    · simp [OEvalnQ, Nat.unpair_pair, hx]

theorem rfind'_empty_bound (cf : OCode) (alo ahi slo F0 : Nat) (hF0 : F0 ≤ 64)
    (Hf : ∀ (f x y q : Nat), f ≤ F0 → x ≤ 64 → alo ≤ x.unpair.1 →
      x.unpair.1 ≤ ahi → slo ≤ x.unpair.2 → x.unpair.2 ≤ 8 →
      OEvalnQ (fun _ => false) f cf x = some (y, q) →
      q ≤ qB64 cf 64 alo ahi slo 8) :
    ∀ (f : Nat), f ≤ F0 → ∀ (a m y q : Nat), alo ≤ a → a ≤ ahi → slo ≤ m →
      OEvalnQ (fun _ => false) f (.rfind' cf) (Nat.pair a m) = some (y, q) →
      q ≤ rfFac cf alo ahi m * qB64 cf 64 alo ahi slo 8 := by
  intro f
  induction f with
  | zero =>
    intro _ a m y q _ _ _ h
    simp [OEvalnQ] at h
  | succ f ih =>
    intro hf64 a m y q ha1 ha2 hm h
    have hf64' : f ≤ F0 := by omega
    by_cases hx : Nat.pair a m ≤ f
    · cases hf : OEvalnQ (fun _ => false) (f + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        have hm8 : m ≤ 8 := by
          by_contra hcon
          have h9 : 9 ≤ m := by omega
          have h81 : 9 * 9 ≤ m * m := Nat.mul_le_mul h9 h9
          have hsq := sq_snd_le_pair a m
          omega
        have hqx : qx ≤ qB64 cf 64 alo ahi slo 8 := by
          apply Hf (f + 1) (Nat.pair a m) yv qx (by omega) (by omega)
          · rw [Nat.unpair_pair]; exact ha1
          · rw [Nat.unpair_pair]; exact ha2
          · rw [Nat.unpair_pair]; exact hm
          · rw [Nat.unpair_pair]; exact hm8
          · exact hf
        by_cases hyv : yv = 0
        · simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv] at h
          obtain ⟨rfl, rfl⟩ := h
          rcases rfFac_pos_or cf alo ahi m hm8 with hpos | hNZ | hNZ1 | hANZ | hANZ1
          · calc qx ≤ qB64 cf 64 alo ahi slo 8 := hqx
              _ = 1 * qB64 cf 64 alo ahi slo 8 := by rw [one_mul]
              _ ≤ rfFac cf alo ahi m * qB64 cf 64 alo ahi slo 8 :=
                Nat.mul_le_mul_right _ hpos
          · exact absurd hyv (clsNZ_sound (f + 1) cf _ yv qx hf hNZ)
          · obtain ⟨h1, h2⟩ := hNZ1
            exact absurd hyv (clsNZ1_sound (f + 1) cf _ yv qx hf h1 (by
              rw [Nat.unpair_pair]; exact h2))
          · obtain ⟨h1, h2⟩ := hANZ
            exact absurd hyv (clsANZ_sound (f + 1) cf _ yv qx hf h1 (by
              rw [Nat.unpair_pair]; omega))
          · obtain ⟨h1, h2, h3⟩ := hANZ1
            exact absurd hyv (clsANZ1_sound (f + 1) cf _ yv qx hf h1 (by
              rw [Nat.unpair_pair]; omega) (by rw [Nat.unpair_pair]; exact h3))
        · cases hrec : OEvalnQ (fun _ => false) f (.rfind' cf)
              (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv, hrec] at h
          | some pr =>
            obtain ⟨res, qr⟩ := pr
            simp [OEvalnQ, Nat.unpair_pair, hx, hf, hyv, hrec] at h
            obtain ⟨rfl, rfl⟩ := h
            have hqr := ih hf64' a (m + 1) res qr ha1 ha2 (by omega) hrec
            rcases rfFac_step_or_plateau cf alo ahi m hm8 with
              hstep | hNZ | hNZ1 | hSND | hANZ | hANZ1 | hAZ | hAZ1 | hAZA0
            · calc qx + qr
                  ≤ qB64 cf 64 alo ahi slo 8
                    + rfFac cf alo ahi (m + 1) * qB64 cf 64 alo ahi slo 8 :=
                  Nat.add_le_add hqx hqr
                _ = (rfFac cf alo ahi (m + 1) + 1) * qB64 cf 64 alo ahi slo 8 := by
                  ring
                _ ≤ rfFac cf alo ahi m * qB64 cf 64 alo ahi slo 8 :=
                  Nat.mul_le_mul_right _ hstep
            · exfalso
              have hnone := rfind'_none_of_forall_ne cf a m
                (fun f t y q _ hev => clsNZ_sound f cf (Nat.pair a t) y q hev hNZ)
                f (m + 1) (by omega)
              rw [hrec] at hnone
              simp at hnone
            · obtain ⟨h1, h2⟩ := hNZ1
              exfalso
              have hnone := rfind'_none_of_forall_ne cf a m
                (fun f t y q ht hev => clsNZ1_sound f cf (Nat.pair a t) y q hev h1 (by
                  rw [Nat.unpair_pair]; show 1 ≤ t; omega))
                f (m + 1) (by omega)
              rw [hrec] at hnone
              simp at hnone
            · exfalso
              have hnone := rfind'_none_of_forall_ne cf a 1
                (fun f t y q ht hev => by
                  have hge := clsSNDGE_sound f cf (Nat.pair a t) y q hev hSND
                  rw [Nat.unpair_pair] at hge
                  omega)
                f (m + 1) (by omega)
              rw [hrec] at hnone
              simp at hnone
            · obtain ⟨h1, h2⟩ := hANZ
              exfalso
              have hnone := rfind'_none_of_forall_ne cf a m
                (fun f t y q _ hev => clsANZ_sound f cf (Nat.pair a t) y q hev h1 (by
                  rw [Nat.unpair_pair]; show 1 ≤ a; omega))
                f (m + 1) (by omega)
              rw [hrec] at hnone
              simp at hnone
            · obtain ⟨h1, h2, h3⟩ := hANZ1
              exfalso
              have hnone := rfind'_none_of_forall_ne cf a m
                (fun f t y q ht hev => clsANZ1_sound f cf (Nat.pair a t) y q hev h1 (by
                  rw [Nat.unpair_pair]; show 1 ≤ a; omega) (by
                  rw [Nat.unpair_pair]; show 1 ≤ t; omega))
                f (m + 1) (by omega)
              rw [hrec] at hnone
              simp at hnone
            · exact (hyv (clsAZ_sound (f + 1) cf _ yv qx hf hAZ)).elim
            · obtain ⟨h1, h2⟩ := hAZ1
              exact (hyv (clsAZ1_sound (f + 1) cf _ yv qx hf h1 (by
                rw [Nat.unpair_pair]; exact h2))).elim
            · obtain ⟨h1, h2⟩ := hAZA0
              have ha0 : a = 0 := by omega
              subst ha0
              exact (hyv (clsAZA0_sound (f + 1) cf _ yv qx hf h1 (by
                rw [Nat.unpair_pair]))).elim
    · simp [OEvalnQ, Nat.unpair_pair, hx] at h

theorem prec_empty_bound (cf cg : OCode) (B alo ahi F0 : Nat) (hF0 : F0 ≤ 64)
    (Hf : ∀ (f x y q : Nat), f ≤ F0 → x ≤ B → x.unpair.1 ≤ Nat.sqrt B →
      x.unpair.2 ≤ Nat.sqrt B →
      OEvalnQ (fun _ => false) f cf x = some (y, q) →
      q ≤ qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B))
    (Hg : ∀ (f x y q : Nat), f ≤ F0 → x ≤ 64 → alo ≤ x.unpair.1 →
      x.unpair.1 ≤ ahi → x.unpair.2 ≤ 8 →
      OEvalnQ (fun _ => false) f cg x = some (y, q) →
      q ≤ qB64 cg 64 alo ahi 0 8) :
    ∀ (f : Nat), f ≤ F0 → ∀ (a M y q : Nat), a ≤ B → alo ≤ a → a ≤ ahi →
      OEvalnQ (fun _ => false) f (.prec cf cg) (Nat.pair a M) = some (y, q) →
      q ≤ (M + 1) * (qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
        + qB64 cg 64 alo ahi 0 8) := by
  intro f
  induction f with
  | zero =>
    intro _ a M y q _ _ _ h
    simp [OEvalnQ] at h
  | succ f ih =>
    intro hf64 a M y q haB ha1 ha2 h
    have hf64' : f ≤ F0 := by omega
    by_cases hx : Nat.pair a M ≤ f
    · have hfa1 : a.unpair.1 ≤ Nat.sqrt B :=
        le_trans (fst_unpair_le_sqrt a) (Nat.sqrt_le_sqrt haB)
      have hfa2 : a.unpair.2 ≤ Nat.sqrt B :=
        le_trans (snd_unpair_le_sqrt a) (Nat.sqrt_le_sqrt haB)
      cases M with
      | zero =>
        cases hf : OEvalnQ (fun _ => false) (f + 1) cf a with
        | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
        | some pf =>
          obtain ⟨yf, qf⟩ := pf
          simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
          obtain ⟨rfl, rfl⟩ := h
          have hq := Hf (f + 1) a yf qf (by omega) haB hfa1 hfa2 hf
          calc qf ≤ qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B) := hq
            _ ≤ qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
                + qB64 cg 64 alo ahi 0 8 := Nat.le_add_right _ _
            _ = (0 + 1) * (qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
                + qB64 cg 64 alo ahi 0 8) := by ring
      | succ m =>
        cases hf : OEvalnQ (fun _ => false) (f + 1) cf a with
        | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf] at h
        | some pf =>
          obtain ⟨yf, qb⟩ := pf
          cases hrec : OEvalnQ (fun _ => false) f (.prec cf cg) (Nat.pair a m) with
          | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec] at h
          | some pr =>
            obtain ⟨i, qi⟩ := pr
            cases hg : OEvalnQ (fun _ => false) (f + 1) cg
                (Nat.pair a (Nat.pair m i)) with
            | none => simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
            | some pg =>
              obtain ⟨z, qz⟩ := pg
              simp [OEvalnQ, Nat.unpair_pair, hx, hf, hrec, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb := Hf (f + 1) a yf qb (by omega) haB hfa1 hfa2 hf
              have hqi := ih hf64' a m i qi haB ha1 ha2 hrec
              have hguard := eval_succ_guard hg
              have hmi8 : Nat.pair m i ≤ 8 := by
                by_contra hcon
                have h9 : 9 ≤ Nat.pair m i := by omega
                have h81 : 9 * 9 ≤ Nat.pair m i * Nat.pair m i :=
                  Nat.mul_le_mul h9 h9
                have hsq := sq_snd_le_pair a (Nat.pair m i)
                omega
              have hqz := Hg (f + 1) (Nat.pair a (Nat.pair m i)) z qz (by omega)
                (by omega) (by rw [Nat.unpair_pair]; exact ha1)
                (by rw [Nat.unpair_pair]; exact ha2)
                (by rw [Nat.unpair_pair]; exact hmi8) hg
              calc qb + qi + qz
                  ≤ qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
                    + (m + 1) * (qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
                      + qB64 cg 64 alo ahi 0 8)
                    + qB64 cg 64 alo ahi 0 8 :=
                  Nat.add_le_add (Nat.add_le_add hqb hqi) hqz
                _ = (m + 1 + 1) * (qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
                    + qB64 cg 64 alo ahi 0 8) := by ring
    · simp [OEvalnQ, Nat.unpair_pair, hx] at h

theorem qB64_sound :
    ∀ (F : Nat), F ≤ 64 → ∀ (c : OCode) (B alo ahi slo shi x y q : Nat),
      x ≤ B → alo ≤ x.unpair.1 → x.unpair.1 ≤ ahi → slo ≤ x.unpair.2 →
      x.unpair.2 ≤ shi → OEvalnQ (fun _ => false) F c x = some (y, q) →
      q ≤ qB64 c B alo ahi slo shi := by
  intro F
  induction F using Nat.strongRecOn with
  | _ F ihF =>
  intro hF64 c
  cases F with
  | zero =>
    intro B alo ahi slo shi x y q _ _ _ _ _ h
    simp [OEvalnQ] at h
  | succ F =>
    induction c with
    | zero =>
      intro B alo ahi slo shi x y q _ _ _ _ _ h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [qB64]
    | succ =>
      intro B alo ahi slo shi x y q _ _ _ _ _ h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [qB64]
    | left =>
      intro B alo ahi slo shi x y q _ _ _ _ _ h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [qB64]
    | right =>
      intro B alo ahi slo shi x y q _ _ _ _ _ h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [qB64]
    | query =>
      intro B alo ahi slo shi x y q _ _ _ _ _ h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [qB64]
    | pair cf cg ihf ihg =>
      intro B alo ahi slo shi x y q hxB ha1 ha2 hm1 hm2 h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf B alo ahi slo shi x yf qf hxB ha1 ha2 hm1 hm2 hf
            have h2 := ihg B alo ahi slo shi x yg qg hxB ha1 ha2 hm1 hm2 hg
            show qf + qg ≤ qB64 (.pair cf cg) B alo ahi slo shi
            simp only [qB64]
            exact Nat.add_le_add h1 h2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro B alo ahi slo shi x y q hxB ha1 ha2 hm1 hm2 h
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihg B alo ahi slo shi x yg qg hxB ha1 ha2 hm1 hm2 hg
            have hygF : yg ≤ F := eval_succ_guard hf
            have hygB : yg ≤ vBoundC 64 cg B := by
              have hv1 := eval_empty_output_le_vBoundC (F + 1) (by omega) cg x yg qg hg
                (by omega)
              exact le_trans hv1 (le_trans (vBoundC_mono_F cg (by omega : F + 1 ≤ 64))
                ((vBoundC_mono 64 cg) hxB))
            have h2 := ihf (vBoundC 64 cg B) 0 (Nat.sqrt (vBoundC 64 cg B)) 0
              (Nat.sqrt (vBoundC 64 cg B)) yg yf qf hygB (Nat.zero_le _)
              (le_trans (fst_unpair_le_sqrt yg) (Nat.sqrt_le_sqrt hygB))
              (Nat.zero_le _)
              (le_trans (snd_unpair_le_sqrt yg) (Nat.sqrt_le_sqrt hygB)) hf
            show qg + qf ≤ qB64 (.comp cf cg) B alo ahi slo shi
            simp only [qB64]
            exact Nat.add_le_add h1 h2
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro B alo ahi slo shi x y q hxB ha1 ha2 hm1 hm2 h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at ha1 ha2 hm1 hm2
      have haB : a ≤ B := le_trans (fst_le_pair a m) hxB
      have ha1' : alo ≤ a := ha1
      have ha2' : a ≤ ahi := ha2
      have hm2' : m ≤ shi := hm2
      have Hf : ∀ (f x' y' q' : Nat), f ≤ F + 1 → x' ≤ B →
          x'.unpair.1 ≤ Nat.sqrt B → x'.unpair.2 ≤ Nat.sqrt B →
          OEvalnQ (fun _ => false) f cf x' = some (y', q') →
          q' ≤ qB64 cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B) := by
        intro f x' y' q' hf64 hxB' ha1' ha2' hev
        by_cases hfeq : f = F + 1
        · subst hfeq
          exact ihf B 0 (Nat.sqrt B) 0 (Nat.sqrt B) x' y' q' hxB'
            (Nat.zero_le _) ha1' (Nat.zero_le _) ha2' hev
        · exact ihF f (by omega) (by omega) cf B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
            x' y' q' hxB' (Nat.zero_le _) ha1' (Nat.zero_le _) ha2' hev
      have Hg : ∀ (f x' y' q' : Nat), f ≤ F + 1 → x' ≤ 64 →
          alo ≤ x'.unpair.1 → x'.unpair.1 ≤ ahi → x'.unpair.2 ≤ 8 →
          OEvalnQ (fun _ => false) f cg x' = some (y', q') →
          q' ≤ qB64 cg 64 alo ahi 0 8 := by
        intro f x' y' q' hf64 hx64 ha1' ha2' hm2' hev
        by_cases hfeq : f = F + 1
        · subst hfeq
          exact ihg 64 alo ahi 0 8 x' y' q' hx64 ha1' ha2' (Nat.zero_le _) hm2' hev
        · exact ihF f (by omega) (by omega) cg 64 alo ahi 0 8 x' y' q' hx64 ha1' ha2'
            (Nat.zero_le _) hm2' hev
      have haux := prec_empty_bound cf cg B alo ahi (F + 1) hF64 Hf Hg (F + 1)
        le_rfl a m y q haB ha1' ha2' h
      have hrounds : m + 1 ≤ min (shi + 1) 4 := by
        apply Nat.le_min.mpr
        constructor
        · omega
        · cases m with
          | zero => omega
          | succ m' =>
            have hle := prec_iter_le h
            have hsqrtF : Nat.sqrt F ≤ 7 := by
              by_contra hcon
              have h8 : 8 ≤ Nat.sqrt F := by omega
              have h64 := Nat.le_sqrt.mp h8
              omega
            have hsqrt2 : Nat.sqrt (Nat.sqrt F) ≤ 2 := by
              by_contra hcon
              have h3 : 3 ≤ Nat.sqrt (Nat.sqrt F) := by omega
              have h9 := Nat.le_sqrt.mp h3
              omega
            omega
      show q ≤ qB64 (.prec cf cg) B alo ahi slo shi
      simp only [qB64]
      exact le_trans haux (Nat.mul_le_mul_right _ hrounds)
    | rfind' cf ihf =>
      intro B alo ahi slo shi x y q hxB ha1 ha2 hm1 hm2 h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      rw [Nat.unpair_pair] at ha1 ha2 hm1 hm2
      have ha1' : alo ≤ a := ha1
      have ha2' : a ≤ ahi := ha2
      have hm1' : slo ≤ m := hm1
      have Hf : ∀ (f x' y' q' : Nat), f ≤ F + 1 → x' ≤ 64 →
          alo ≤ x'.unpair.1 → x'.unpair.1 ≤ ahi → slo ≤ x'.unpair.2 →
          x'.unpair.2 ≤ 8 → OEvalnQ (fun _ => false) f cf x' = some (y', q') →
          q' ≤ qB64 cf 64 alo ahi slo 8 := by
        intro f x' y' q' hf64 hx64 ha1' ha2' hm1' hm2' hev
        by_cases hfeq : f = F + 1
        · subst hfeq
          exact ihf 64 alo ahi slo 8 x' y' q' hx64 ha1' ha2' hm1' hm2' hev
        · exact ihF f (by omega) (by omega) cf 64 alo ahi slo 8 x' y' q' hx64 ha1' ha2'
            hm1' hm2' hev
      have haux := rfind'_empty_bound cf alo ahi slo (F + 1) hF64 Hf (F + 1)
        le_rfl a m y q ha1' ha2' hm1' h
      have hanti : rfFac cf alo ahi m ≤ rfFac cf alo ahi slo :=
        rfFac_antitone cf alo ahi hm1'
      show q ≤ qB64 (.rfind' cf) B alo ahi slo shi
      simp only [qB64]
      exact le_trans haux (Nat.mul_le_mul_right _ hanti)

/-! ## Succ-boundary zero normal forms and first-hit bounds (sqbound_16)

The succ-shifted extractions have singleton zero sets in the
searched index `t` at input `pair a t`, by the four-case succ
transition split of sqbound_09 (`unpair_succ_*`): interior
increment, midpoint wrap, second-part increment, diagonal wrap.
`comp left succ` vanishes at `pair a t` iff `t = a` (first
coordinate of the successor is 0 exactly at the diagonal), and
`comp right succ` vanishes iff `t = a + 1` (second coordinate 0
exactly at the midpoint wrap). Their pair therefore never
vanishes: simultaneous solvability fails for every `a, t`, and
the `rfind'` search on that pair degrades to `none` at every
fuel (the disjoint-equation case; only the fuel term of
`psi_bound` bounds such searches). First-hit bounds are packaged
as `HitBound1` (search over `z`) and `HitBound2` (search over the
second component at fixed first component `a`, the `rfind'`
shape). Depth-0 components transfer through the fuel-free
zero-condition (`eVal_eq_zero_iff_of_cd0`, the `eVal` form of
`eval_zeroCond`). The triangular, square and cf4 predicates are
validated as `HitBound2` instances with the sqbound_04/06 bounds;
triangular and square predicates have no common hit at any
`m >= 1`, so pair composition from separate hit bounds is false
in general. -/

theorem eVal_eq_zero_iff_of_cd0 :
    ∀ (cf : OCode), cd0B cf = true → ∀ z, eVal cf z = 0 ↔ zeroCond cf := by
  intro cf
  induction cf with
  | zero => intro _ z; simp [eVal, zeroCond]
  | succ => intro _ z; simp [eVal, zeroCond]
  | left => intro hst; simp [cd0B] at hst
  | right => intro hst; simp [cd0B] at hst
  | query => intro _ z; simp [eVal, zeroCond]
  | pair cf cg ihf ihg =>
    intro hst z
    simp only [cd0B, Bool.and_eq_true] at hst
    simp only [eVal, zeroCond, pair_eq_zero_iff, ihf hst.1 z, ihg hst.2 z]
  | comp cf cg ihf ihg =>
    intro hst z
    simp only [cd0B, Bool.and_eq_true] at hst
    simp only [eVal, zeroCond, ihf hst.1 (eVal cg z)]
  | prec cf cg _ _ => intro hst; simp [cd0B] at hst
  | rfind' cf _ => intro hst; simp [cd0B] at hst

theorem eVal_comp_left_succ_pair_eq_zero {a t : Nat} :
    eVal (.comp .left .succ) (Nat.pair a t) = 0 ↔ a = t := by
  simp only [eVal]
  rcases lt_trichotomy a t with h | h | h
  · by_cases h1 : a + 1 = t
    · rw [unpair_succ_fst_eq_pred h1]
      show t = 0 ↔ a = t
      constructor <;> intro hh <;> omega
    · have hlt : a + 1 < t := by omega
      rw [unpair_succ_fst_lt hlt]
      show a + 1 = 0 ↔ a = t
      constructor <;> intro hh <;> omega
  · subst h
    rw [unpair_succ_diag]
    simp
  · rw [unpair_succ_snd_lt h]
    show a = 0 ↔ a = t
    constructor <;> intro hh <;> omega

theorem eVal_comp_right_succ_pair_eq_zero {a t : Nat} :
    eVal (.comp .right .succ) (Nat.pair a t) = 0 ↔ t = a + 1 := by
  simp only [eVal]
  rcases lt_trichotomy a t with h | h | h
  · by_cases h1 : a + 1 = t
    · rw [unpair_succ_fst_eq_pred h1]
      show 0 = 0 ↔ t = a + 1
      constructor <;> intro hh <;> omega
    · have hlt : a + 1 < t := by omega
      rw [unpair_succ_fst_lt hlt]
      show t = 0 ↔ t = a + 1
      constructor <;> intro hh <;> omega
  · subst h
    rw [unpair_succ_diag]
    show a + 1 = 0 ↔ a = a + 1
    constructor <;> intro hh <;> omega
  · rw [unpair_succ_snd_lt h]
    show t + 1 = 0 ↔ t = a + 1
    constructor <;> intro hh <;> omega

/-- The two succ-shifted extractions are disjoint: their pair
never vanishes at any searched input `pair a t`. -/
theorem eVal_pair_succ_ne_zero (a t : Nat) :
    eVal (.pair (.comp .left .succ) (.comp .right .succ)) (Nat.pair a t) ≠ 0 := by
  intro h
  have h' : Nat.pair (eVal (.comp .left .succ) (Nat.pair a t))
      (eVal (.comp .right .succ) (Nat.pair a t)) = 0 := h
  obtain ⟨h1, h2⟩ := pair_eq_zero_iff.mp h'
  rw [eVal_comp_left_succ_pair_eq_zero] at h1
  rw [eVal_comp_right_succ_pair_eq_zero] at h2
  omega

/-- Disjoint case at fuel level: the `rfind'` search for the
succ pair above never succeeds, at any fuel or start. -/
theorem rfind'_succ_pair_disjoint_none (f a m : Nat) :
    OEvalnQ (fun _ => false) f
      (.rfind' (.pair (.comp .left .succ) (.comp .right .succ)))
      (Nat.pair a m) = none := by
  apply rfind'_none_of_forall_ne _ a 0 _ f m (Nat.zero_le m)
  intro g t y q _ hev
  have hy := eVal_eq_of_eval _ (by decide) g (Nat.pair a t) y q hev
  rw [hy]
  exact eVal_pair_succ_ne_zero a t

/-- A first-hit bound over the searched index `z`. -/
def HitBound1 (P : Nat → Prop) (Φ : Nat → Nat) : Prop :=
  ∀ m, (∃ j, m ≤ j ∧ P j) → ∃ j, m ≤ j ∧ j ≤ Φ m ∧ P j

/-- A first-hit bound over the second component `t` at fixed
first component `a` (the `rfind'` search shape), with bound
`Φ a m`. -/
def HitBound2 (P : Nat → Nat → Prop) (Φ : Nat → Nat → Nat) : Prop :=
  ∀ a m, (∃ t, m ≤ t ∧ P a t) → ∃ t, m ≤ t ∧ t ≤ Φ a m ∧ P a t

/-- Succ shift for first-hit bounds over `z`: from a bound for
`P`, the shifted predicate `P (z+1)` (the `comp cf succ` zero
condition, `eVal_comp_succ_eq`) has bound `Φ (m+1) - 1`. -/
theorem hitBound1_succ_shift {P : Nat → Prop} {Φ : Nat → Nat}
    (H : HitBound1 P Φ) :
    HitBound1 (fun z => P (z + 1)) (fun m => Φ (m + 1) - 1) := by
  intro m hex
  obtain ⟨z, hz, hPz⟩ := hex
  obtain ⟨w, hw1, hw2, hPw⟩ := H (m + 1) ⟨z + 1, by omega, hPz⟩
  refine ⟨w - 1, by omega, ?_, ?_⟩
  · show w - 1 ≤ Φ (m + 1) - 1
    omega
  · show P (w - 1 + 1)
    rw [show w - 1 + 1 = w by omega]
    exact hPw

/-- Triangular predicate (`snd = 0`, i.e. `eVal .right` at
`pair a t`): first hit within `3*sqrt m + 2` steps
(sqbound_04 `exists_first_triangular`). -/
theorem hitBound2_right_triangular :
    HitBound2 (fun a t => t.unpair.2 = 0)
      (fun _ m => m + 3 * Nat.sqrt m + 2) := by
  intro a m hex
  obtain ⟨V, hmV, hVle, hV0, -⟩ := exists_first_triangular m
  exact ⟨V, hmV, hVle, hV0⟩

/-- Square predicate (`fst = 0`, i.e. `eVal .left` at `pair a t`
with `a` forgotten): first hit within `2*sqrt m + 1` steps
(sqbound_04 `exists_first_square`). -/
theorem hitBound2_left_square :
    HitBound2 (fun a t => t.unpair.1 = 0)
      (fun _ m => m + 2 * Nat.sqrt m + 1) := by
  intro a m hex
  obtain ⟨V, hmV, hVle, hV0, -⟩ := exists_first_square m
  exact ⟨V, hmV, hVle, hV0⟩

/-- Triangular and square conditions have no common solution
except `j = 0`: separate first-hit bounds for the two components
never compose into a pair bound in general. -/
theorem tri_sq_no_common_hit {m : Nat} (hm : 1 ≤ m) :
    ¬ ∃ j, m ≤ j ∧ j.unpair.1 = 0 ∧ j.unpair.2 = 0 := by
  rintro ⟨j, hj1, hj2, hj3⟩
  have hj0 : j = 0 := by
    have h := Nat.pair_unpair j
    rw [hj2, hj3] at h
    have h00 : Nat.pair 0 0 = 0 := rfl
    omega
  omega

theorem eVal_cf4_pair_eq_zero_iff (a j : Nat) :
    eVal cf4 (Nat.pair a j) = 0 ↔
      j.unpair.1 = 0 ∧ j.unpair.2.unpair.1 = 0 := by
  simp [cf4, eVal, Nat.unpair_pair, pair_eq_zero_iff]

/-- cf4 predicate: first hit within `(sqrt (sqrt m) + 1)^4`
(sqbound_06 `exists_first_fourth_power`), validating the
candidate formula `(√√m + 1)^4` at depth 3. -/
theorem hitBound2_cf4 :
    HitBound2 (fun a t => eVal cf4 (Nat.pair a t) = 0)
      (fun _ m => (Nat.sqrt (Nat.sqrt m) + 1) ^ 4) := by
  intro a m _
  obtain ⟨V, hmV, hVle, hV1, hV2, -⟩ := exists_first_fourth_power m
  exact ⟨V, hmV, hVle, (eVal_cf4_pair_eq_zero_iff a V).mpr ⟨hV1, hV2⟩⟩

/-- Pair with a depth-0 component: if `cf` is cd0 and `cg` has a
first-hit bound `Φ`, so does `pair cf cg` with the same `Φ`
(the cd0 component is either always-zero along the search, in
which case hits of `cg` are hits of the pair, or never). -/
theorem hitBound2_pair_of_cd0 {cf cg : OCode} (hcf : cd0B cf = true)
    {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cg (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t => eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t, ht1, ht2⟩ := hex
  have hzc : zeroCond cf := by
    have h1 : eVal cf (Nat.pair a t) = 0 := by
      have h := ht2
      simp only [eVal] at h
      exact (pair_eq_zero_iff.mp h).1
    exact (eVal_eq_zero_iff_of_cd0 cf hcf (Nat.pair a t)).mp h1
  have hcg : eVal cg (Nat.pair a t) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact (pair_eq_zero_iff.mp h).2
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t, ht1, hcg⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  have hcf0 : eVal cf (Nat.pair a t') = 0 :=
    (eVal_eq_zero_iff_of_cd0 cf hcf (Nat.pair a t')).mpr hzc
  simp only [eVal]
  exact pair_eq_zero_iff.mpr ⟨hcf0, ht'3⟩

theorem hitBound2_left :
    HitBound2 (fun a t => eVal .left (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t, ht1, ht2⟩ := hex
  have ha : a = 0 := by simpa [eVal] using ht2
  refine ⟨m, le_rfl, le_rfl, ?_⟩
  simp [eVal, ha]

theorem hitBound2_right :
    HitBound2 (fun a t => eVal .right (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t, ht1, ht2⟩ := hex
  have ht0 : t = 0 := by simpa [eVal] using ht2
  refine ⟨m, le_rfl, le_rfl, ?_⟩
  have hm0 : m = 0 := by omega
  simp [eVal, hm0]

theorem hitBound2_succ :
    HitBound2 (fun a t => eVal .succ (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t, -, ht2⟩ := hex
  simp [eVal] at ht2

theorem hitBound2_zero :
    HitBound2 (fun a t => eVal .zero (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m _
  exact ⟨m, le_rfl, le_rfl, rfl⟩

theorem hitBound2_query :
    HitBound2 (fun a t => eVal .query (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m _
  exact ⟨m, le_rfl, le_rfl, rfl⟩

/-- `comp left succ` at `pair a t`: the unique zero is `t = a`,
so the first hit from `m` (when one exists) is at `t = a`,
bound `Φ a m = a` (tight; beyond `a` the search is disjoint). -/
theorem hitBound2_comp_left_succ :
    HitBound2 (fun a t => eVal (.comp .left .succ) (Nat.pair a t) = 0)
      (fun a _ => a) := by
  intro a m hex
  obtain ⟨t, ht1, ht2⟩ := hex
  have hat : a = t := eVal_comp_left_succ_pair_eq_zero.mp ht2
  refine ⟨a, by omega, le_rfl, ?_⟩
  exact eVal_comp_left_succ_pair_eq_zero.mpr rfl

/-- `comp right succ` at `pair a t`: the unique zero is
`t = a + 1` (midpoint wrap), bound `Φ a m = a + 1` (tight). -/
theorem hitBound2_comp_right_succ :
    HitBound2 (fun a t => eVal (.comp .right .succ) (Nat.pair a t) = 0)
      (fun a _ => a + 1) := by
  intro a m hex
  obtain ⟨t, ht1, ht2⟩ := hex
  have ht : t = a + 1 := eVal_comp_right_succ_pair_eq_zero.mp ht2
  refine ⟨a + 1, by omega, le_rfl, ?_⟩
  exact eVal_comp_right_succ_pair_eq_zero.mpr rfl

#print axioms eVal_eq_zero_iff_of_cd0
#print axioms eVal_comp_left_succ_pair_eq_zero
#print axioms eVal_comp_right_succ_pair_eq_zero
#print axioms eVal_pair_succ_ne_zero
#print axioms rfind'_succ_pair_disjoint_none
#print axioms hitBound1_succ_shift
#print axioms hitBound2_right_triangular
#print axioms hitBound2_left_square
#print axioms tri_sq_no_common_hit
#print axioms hitBound2_cf4
#print axioms hitBound2_pair_of_cd0
#print axioms hitBound2_comp_left_succ
#print axioms hitBound2_comp_right_succ

/-! ## Prec with query head, generalized (sqbound_16)

`prec_right_query_empty` (sqbound_07) is the case `cf = right`
of the following rounds lemma: for `prec cf .query` under the
empty oracle, if `cf` at the seed `a` evaluates (at every fuel
`>= a`) to the same `(b, q)`, then round `t = 0` returns `(b, q)`
and every round `t >= 1` returns `0` with `t * (q + 1) + q`
queries (the last round is an empty query, whose output is `0`
regardless of the recursion value). Hence `rfind' (prec cf
.query)` stops within one step: at `s >= 1` immediately, at
`s = 0` after at most one further round. This is `H(prec cf
.query)` with explicit query counts; `prec cf cg` for general
`cg` is not proved here. -/

theorem prec_cf_query_empty (cf : OCode) (b q a : Nat)
    (hcf : ∀ f, a ≤ f →
      OEvalnQ (fun _ => false) (f + 1) cf a = some (b, q)) :
    ∀ (t f : Nat), t ≤ f → a ≤ f →
      (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
      (∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then b else 0))
        ≤ f - (t - s) + 1) →
      OEvalnQ (fun _ => false) (f + 1) (.prec cf .query) (Nat.pair a t)
        = if t = 0 then some (b, q) else some (0, t * (q + 1) + q) := by
  intro t
  induction t with
  | zero =>
    intro f _ ha h3 _
    have hg : Nat.pair a 0 ≤ f := by
      have := h3 0 le_rfl
      simpa using this
    simp [OEvalnQ, Nat.unpair_pair, hg, hcf f ha]
  | succ t ih =>
    intro f ht ha h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ht' : t ≤ f' := by omega
    have ha' : a ≤ f' := by
      have h1 := h3 0 (by omega)
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    have hrec := ih f' ht' ha' (by
      intro s hs
      have := h3 s (by omega)
      omega) (by
      intro s hs
      have := h4 s (by omega)
      omega)
    have hgouter : Nat.pair a (t + 1) ≤ f' + 1 := by
      have := h3 (t + 1) le_rfl
      simpa using this
    have hgq : Nat.pair a (Nat.pair t (if t = 0 then b else 0))
        ≤ f' + 1 := by
      have := h4 t (by omega)
      omega
    have hcf1 := hcf (f' + 1) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      have hgq0 : Nat.pair a (Nat.pair 0 b) ≤ f' + 1 := by
        simpa using hgq
      have hg0 : Nat.pair a 0 ≤ f' := by
        have := h3 0 (by omega)
        simpa using this
      have hcf0 := hcf f' ha'
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha, ha', hcf1, hcf0, hrec, hgq0,
        hg0] <;> ring
    · have hrec' : OEvalnQ (fun _ => false) (f' + 1) (.prec cf .query)
          (Nat.pair a t) = some (0, t * (q + 1) + q) := by
        rwa [if_neg ht0] at hrec
      have hstep : OEvalnQ (fun _ => false) (f' + 1 + 1)
            (.prec cf .query) (Nat.pair a (t + 1))
          = do
            guard (Nat.pair a (t + 1) ≤ f' + 1)
            let (_b, qb) ← OEvalnQ (fun _ => false) (f' + 1 + 1) cf a
            let (i, qi) ← OEvalnQ (fun _ => false) (f' + 1)
              (.prec cf .query) (Nat.pair a t)
            let (z, qz) ← OEvalnQ (fun _ => false) (f' + 1 + 1) .query
              (Nat.pair a (Nat.pair t i))
            return (z, qb + qi + qz) := by
        simp [OEvalnQ, Nat.unpair_pair, hgouter, ha]
      have hgq0 : Nat.pair a (Nat.pair t 0) ≤ f' + 1 := by
        rwa [if_neg ht0] at hgq
      rw [hstep, hrec']
      simp [OEvalnQ, ha, hgq0, ht0, hgouter, hcf1]
      ring

/-- `rfind' (prec cf .query)` stops within one step under the
displayed guards: at start second component `s >= 1` the prec
value is `0`; at `s = 0` the prec value is the seed value `b`,
stopping at `0` iff `b = 0` and at `1` otherwise. -/
theorem rfind'_prec_cf_query_empty (cf : OCode) (b q a2 s f : Nat)
    (hcf : ∀ g, a2 ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cf a2 = some (b, q))
    (hf : 3 ≤ f)
    (hguard0 : Nat.pair a2 s ≤ f - 1)
    (hguardA : a2 ≤ f - 2)
    (hguardB : ∀ u ≤ max s 1, Nat.pair a2 u ≤ f - 2 - max s 1)
    (hguardC : ∀ u < max s 1,
      Nat.pair a2 (Nat.pair u (if u = 0 then b else 0))
        ≤ f - 2 - max s 1)
    (hs_le : s ≤ f - 2) :
    OEvalnQ (fun _ => false) f (.rfind' (.prec cf .query))
        (Nat.pair a2 s)
      = if s = 0 then
          (if b = 0 then some (0, q) else some (1, 3 * q + 1))
        else some (s, s * (q + 1) + q) := by
  by_cases hs : s = 0
  · subst hs
    have hprec0 := prec_cf_query_empty cf b q a2 hcf 0 (f - 1) (by omega)
      (by omega) (by
        intro u hu
        have hu0 : u = 0 := by omega
        subst hu0
        have := hguardB 0 (by omega)
        simp at this ⊢
        omega) (by intro u hu; omega)
    by_cases hb : b = 0
    · have hf1 : f = (f - 1) + 1 := by omega
      rw [hf1]
      simp [OEvalnQ, Nat.unpair_pair, hguard0, hprec0, hb]
    · have hprec1 := prec_cf_query_empty cf b q a2 hcf 1 (f - 2) (by omega)
        (by omega) (by
          intro u hu
          have := hguardB u (by omega)
          omega) (by
          intro u hu
          have hu0 : u = 0 := by omega
          subst hu0
          have hcc : Nat.pair a2 (Nat.pair 0 b) ≤ f - 2 - 1 :=
            hguardC 0 (by omega)
          show Nat.pair a2 (Nat.pair 0 b) ≤ f - 2 - (1 - 0) + 1
          omega)
      have hf1 : f = (f - 1) + 1 := by omega
      have hf2 : f - 1 = (f - 2) + 1 := by omega
      have hg0' : Nat.pair a2 0 ≤ f - 2 + 1 := by omega
      have ha2' : a2 ≤ f - 2 + 1 := by omega
      have hg1' : Nat.pair a2 1 ≤ f - 2 := by
        have h1 := hguardB 1 (by omega)
        simp only [show max 0 1 = 1 from rfl] at h1
        omega
      have hcfF : OEvalnQ (fun _ => false) (f - 2 + 1 + 1) cf a2
          = some (b, q) := hcf (f - 2 + 1) (by omega)
      rw [hf1]
      simp [OEvalnQ, Nat.unpair_pair, hg0', ha2', hg1', hb, hf2, hprec1,
        hcfF] <;> ring
  · have hprec_s := prec_cf_query_empty cf b q a2 hcf s (f - 1) (by omega)
      (by omega) (by
        intro u hu
        have := hguardB u (by omega)
        omega) (by
        intro u hu
        have := hguardC u (by omega)
        omega)
    have hf1 : f = (f - 1) + 1 := by omega
    rw [hf1]
    simp [OEvalnQ, Nat.unpair_pair, hguard0, hprec_s, hs]

#print axioms prec_cf_query_empty
#print axioms rfind'_prec_cf_query_empty

/-! ## Clock-unit gap for depth-1 and cf4 families (sqbound_16)

At clock representations the proved depth-1 searches
(`empty_rfind_comp_right_steps`, queries `<= 3*sqrt m + 3`) and
the cf4 search (`empty_rfind_cf4_eval`, queries
`(V-m+1)*(L+1)` with `V <= (sqrt (sqrt m)+1)^4`) stay strictly
below the gadget values `M(M+1)/2+1` (sq1) resp.
`(M-1)M/2+1` (sq0) at `k = M+2`, for the explicit families
below (input `pair 1 m`, `m >= 4` resp. `m >= 64`; fuel guards
discharged at fuel `k^2`). This is GAP-PERSISTS for these
families, not a general `Φ < gadget` bound: the candidate
bound `(sqrt m + D + sqrt k + 2)^(2^D)` still crosses gadget
scale at depth `>= 2` (`candidate_pair_bound_ge_k_sq`), and no
general `Φ_pair` is proved. The cf4 steps bound used here,
`(sqrt (sqrt m)+1)^4 <= 16*sqrt k` whenever `m*m <= k`
(clock representations have `m*m <= pair 1 m <= k`), is tighter
in clock units than the candidate `(sqrt k + 2)^4` because
`m <= sqrt k` at clock reps, not `m <= k`. -/

theorem pair_one_le_bound16 (j : Nat) : Nat.pair 1 j ≤ j * j + j + 2 := by
  rw [pair_eq]
  split_ifs with h
  · omega
  · omega

theorem pair_one_eq {m : Nat} (hm : 2 ≤ m) : Nat.pair 1 m = m * m + 1 := by
  rw [pair_eq]
  simp [show 1 < m by omega]

theorem depth1_queries_lt_gadget_sq1 (k : Nat) (hk : 9 ≤ k) :
    3 * Nat.sqrt k + 3 < (k - 2) * (k - 1) / 2 + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 2 := ⟨k - 2, by omega⟩
  have hM : 7 ≤ M := by omega
  have h2sqrt : 2 * Nat.sqrt (M + 2) ≤ M + 2 := by
    have h2 : 2 ≤ Nat.sqrt (M + 2) := Nat.le_sqrt.mpr (by omega)
    have hsq := Nat.sqrt_le' (M + 2)
    rw [pow_two] at hsq
    exact le_trans (Nat.mul_le_mul_right _ h2) hsq
  have h7M : 7 * M ≤ M * M := Nat.mul_le_mul_right M hM
  simp only [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega]
  have key : 2 * (3 * Nat.sqrt (M + 2) + 3) ≤ M * (M + 1) := by
    nlinarith [h2sqrt, h7M, hM]
  omega

theorem depth1_queries_lt_gadget_sq0 (k : Nat) (hk : 9 ≤ k) :
    3 * Nat.sqrt k + 3 < (k - 3) * (k - 2) / 2 + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 3 := ⟨k - 3, by omega⟩
  have hM : 6 ≤ M := by omega
  have h2sqrt : 2 * Nat.sqrt (M + 3) ≤ M + 3 := by
    have h2 : 2 ≤ Nat.sqrt (M + 3) := Nat.le_sqrt.mpr (by omega)
    have hsq := Nat.sqrt_le' (M + 3)
    rw [pow_two] at hsq
    exact le_trans (Nat.mul_le_mul_right _ h2) hsq
  have h6M : 6 * M ≤ M * M := Nat.mul_le_mul_right M hM
  simp only [show M + 3 - 3 = M by omega, show M + 3 - 2 = M + 1 by omega]
  have key : 2 * (3 * Nat.sqrt (M + 3) + 3) ≤ M * (M + 1) := by
    nlinarith [h2sqrt, h6M, hM]
  omega

theorem sixteen_sqrt_mul_lt_gadget_sq1 (k : Nat) (hk : 4096 ≤ k) :
    16 * Nat.sqrt k * k < (k - 2) * (k - 1) + 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 2 := ⟨k - 2, by omega⟩
  have hM : 4094 ≤ M := by omega
  have h64 : 64 ≤ Nat.sqrt (M + 2) := Nat.le_sqrt.mpr (by omega)
  have hle : 64 * Nat.sqrt (M + 2) ≤ M + 2 := by
    have hsq := Nat.sqrt_le' (M + 2)
    rw [pow_two] at hsq
    exact le_trans (Nat.mul_le_mul_right _ h64) hsq
  have hprod := Nat.mul_le_mul_left (M + 2) hle
  simp only [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega]
  nlinarith [hprod, hM]

theorem sixteen_sqrt_mul_lt_gadget_sq0 (k : Nat) (hk : 4096 ≤ k) :
    16 * Nat.sqrt k * k < (k - 3) * (k - 2) + 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 3 := ⟨k - 3, by omega⟩
  have hM : 4093 ≤ M := by omega
  have h64 : 64 ≤ Nat.sqrt (M + 3) := Nat.le_sqrt.mpr (by omega)
  have hle : 64 * Nat.sqrt (M + 3) ≤ M + 3 := by
    have hsq := Nat.sqrt_le' (M + 3)
    rw [pow_two] at hsq
    exact le_trans (Nat.mul_le_mul_right _ h64) hsq
  have hprod := Nat.mul_le_mul_left (M + 3) hle
  simp only [show M + 3 - 3 = M by omega, show M + 3 - 2 = M + 1 by omega]
  nlinarith [hprod, hM]

/-- cf4 steps in clock units: if `m*m <= k` then
`(sqrt (sqrt m)+1)^4 <= 16*sqrt k`. -/
theorem cf4_steps_le_sqrt (k m : Nat) (hm1 : 1 ≤ m) (hm : m * m ≤ k) :
    (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 ≤ 16 * Nat.sqrt k := by
  have h1m : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  have hr1 : 1 ≤ Nat.sqrt (Nat.sqrt m) := Nat.le_sqrt.mpr (by omega)
  have hrr : Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m) ≤ Nat.sqrt m := by
    have h := Nat.sqrt_le' (Nat.sqrt m)
    rwa [pow_two] at h
  have hmk : m ≤ Nat.sqrt k := Nat.le_sqrt.mpr hm
  have hsqm : Nat.sqrt m * Nat.sqrt m ≤ m := by
    have h := Nat.sqrt_le' m
    rwa [pow_two] at h
  have hr4 : (Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))
      * (Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m)) ≤ Nat.sqrt k :=
    le_trans (Nat.mul_le_mul hrr hrr) (le_trans hsqm hmk)
  calc (Nat.sqrt (Nat.sqrt m) + 1) ^ 4
      ≤ (2 * Nat.sqrt (Nat.sqrt m)) ^ 4 :=
        Nat.pow_le_pow_left (by omega) 4
    _ = 16 * ((Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))
        * (Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))) := by ring
    _ ≤ 16 * Nat.sqrt k := Nat.mul_le_mul_left 16 hr4

theorem cf4_queries_lt_gadget_sq1 (k m L V : Nat) (hk : 4096 ≤ k)
    (hm1 : 1 ≤ m) (hmV : m ≤ V) (hm : m * m ≤ k) (hL : 2 * (L + 1) ≤ k)
    (hV : V ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 4) :
    (V - m + 1) * (L + 1) < (k - 2) * (k - 1) / 2 + 1 := by
  have hV16 := le_trans hV (cf4_steps_le_sqrt k m hm1 hm)
  have h1 : (V - m + 1) * (L + 1) ≤ V * (L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 * (V * (L + 1)) ≤ 16 * Nat.sqrt k * k := by
    calc 2 * (V * (L + 1)) = V * (2 * (L + 1)) := by ring
      _ ≤ (16 * Nat.sqrt k) * k := Nat.mul_le_mul hV16 hL
  have h4 := sixteen_sqrt_mul_lt_gadget_sq1 k hk
  have hev : ∃ t, (k - 2) * (k - 1) = 2 * t := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (k - 2)
    refine ⟨t, ?_⟩
    rw [show (k - 2) * (k - 1) = (k - 2) * ((k - 2) + 1) by congr 1; omega, ht]
    ring
  obtain ⟨t, ht⟩ := hev
  omega

theorem cf4_queries_lt_gadget_sq0 (k m L V : Nat) (hk : 4096 ≤ k)
    (hm1 : 1 ≤ m) (hmV : m ≤ V) (hm : m * m ≤ k) (hL : 2 * (L + 1) ≤ k)
    (hV : V ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 4) :
    (V - m + 1) * (L + 1) < (k - 3) * (k - 2) / 2 + 1 := by
  have hV16 := le_trans hV (cf4_steps_le_sqrt k m hm1 hm)
  have h1 : (V - m + 1) * (L + 1) ≤ V * (L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 * (V * (L + 1)) ≤ 16 * Nat.sqrt k * k := by
    calc 2 * (V * (L + 1)) = V * (2 * (L + 1)) := by ring
      _ ≤ (16 * Nat.sqrt k) * k := Nat.mul_le_mul hV16 hL
  have h4 := sixteen_sqrt_mul_lt_gadget_sq0 k hk
  have hev : ∃ t, (k - 3) * (k - 2) = 2 * t := by
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (k - 3)
    refine ⟨t, ?_⟩
    rw [show (k - 3) * (k - 2) = (k - 3) * ((k - 3) + 1) by congr 1; omega, ht]
    ring
  obtain ⟨t, ht⟩ := hev
  omega

/-- Depth-1 right family at `clockSq1`, `m >= 4`: empty queries
`<= 3*sqrt m + 3`, strictly below the sq1 gadget value at
`k = m*m+7`. -/
theorem depth1_right_sq1_gap (m : Nat) (hm : 4 ≤ m) :
    ∃ q, tmCost (fun _ => false) ((m * m + 7) ^ 2)
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 m)
        = ((m * m + 7) ^ 2, q)
      ∧ q < (m * m + 5) * (m * m + 6) / 2 + 1
      ∧ clockSq1 (.rfind' (.comp .right (.rfind' .query)), Nat.pair 1 m)
        = (m * m + 7) ^ 2 := by
  have h2sqrt : 2 * Nat.sqrt m ≤ m := by
    have h2 : 2 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
    have hsq := Nat.sqrt_le' m
    rw [pow_two] at hsq
    exact le_trans (Nat.mul_le_mul_right _ h2) hsq
  have hguard : ∀ j, m ≤ j → j ≤ m + 3 * Nat.sqrt m + 2 →
      Nat.pair 1 j ≤ (m * m + 7) ^ 2 - (j - m) - 1
        ∧ j ≤ (m * m + 7) ^ 2 - (j - m) - 1 := by
    intro j hj1 hj2
    have hj3 : j ≤ 3 * m := by omega
    have hpair := pair_one_le_bound16 j
    have hkey : j * j + j + 2 + (j - m) + 1 ≤ (m * m + 7) ^ 2 := by
      have hjj9 : j * j ≤ 9 * (m * m) := by
        calc j * j ≤ (3 * m) * (3 * m) := Nat.mul_le_mul hj3 hj3
          _ = 9 * (m * m) := by ring
      have hjm : j - m ≤ 2 * m := by omega
      have hm16 : 16 ≤ m * m := by
        have h := Nat.mul_le_mul hm hm
        omega
      have hm4 : 16 * (m * m) ≤ (m * m) * (m * m) :=
        Nat.mul_le_mul_right _ hm16
      have hm2 : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
      nlinarith [hjj9, hj3, hjm, hm4, hm2, hm]
    constructor <;> omega
  obtain ⟨V, heval, hqle⟩ :=
    empty_rfind_comp_right_steps m ((m * m + 7) ^ 2) hguard
  have hclock : clockSq1
      (.rfind' (.comp .right (.rfind' .query)), Nat.pair 1 m)
      = (m * m + 7) ^ 2 := by
    show (codeSize (.rfind' (.comp .right (.rfind' .query)))
      + Nat.pair 1 m + 1) ^ 2 = (m * m + 7) ^ 2
    rw [pair_one_eq (by omega : 2 ≤ m)]
    congr 1
    simp [codeSize] <;> ring
  refine ⟨V - m + 1, by simp [tmCost, heval], ?_, hclock⟩
  have hmle : m ≤ m * m + 7 := by
    have h4m : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  have hsqrtle := Nat.sqrt_le_sqrt hmle
  have hgad := depth1_queries_lt_gadget_sq1 (m * m + 7) (by
    have hmm : 16 ≤ m * m := by have h := Nat.mul_le_mul hm hm; omega
    omega)
  rw [show m * m + 7 - 2 = m * m + 5 by omega,
    show m * m + 7 - 1 = m * m + 6 by omega] at hgad
  omega

/-- Depth-1 right family at `clockSq0`, `m >= 4`: empty queries
strictly below the sq0 gadget value at `k = m*m+6`. -/
theorem depth1_right_sq0_gap (m : Nat) (hm : 4 ≤ m) :
    ∃ q, tmCost (fun _ => false) ((m * m + 6) ^ 2)
        (.rfind' (.comp .right (.rfind' .query))) (Nat.pair 1 m)
        = ((m * m + 6) ^ 2, q)
      ∧ q < (m * m + 3) * (m * m + 4) / 2 + 1
      ∧ clockSq0 (.rfind' (.comp .right (.rfind' .query)), Nat.pair 1 m)
        = (m * m + 6) ^ 2 := by
  have h2sqrt : 2 * Nat.sqrt m ≤ m := by
    have h2 : 2 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
    have hsq := Nat.sqrt_le' m
    rw [pow_two] at hsq
    exact le_trans (Nat.mul_le_mul_right _ h2) hsq
  have hguard : ∀ j, m ≤ j → j ≤ m + 3 * Nat.sqrt m + 2 →
      Nat.pair 1 j ≤ (m * m + 6) ^ 2 - (j - m) - 1
        ∧ j ≤ (m * m + 6) ^ 2 - (j - m) - 1 := by
    intro j hj1 hj2
    have hj3 : j ≤ 3 * m := by omega
    have hpair := pair_one_le_bound16 j
    have hkey : j * j + j + 2 + (j - m) + 1 ≤ (m * m + 6) ^ 2 := by
      have hjj9 : j * j ≤ 9 * (m * m) := by
        calc j * j ≤ (3 * m) * (3 * m) := Nat.mul_le_mul hj3 hj3
          _ = 9 * (m * m) := by ring
      have hjm : j - m ≤ 2 * m := by omega
      have hm16 : 16 ≤ m * m := by
        have h := Nat.mul_le_mul hm hm
        omega
      have hm4 : 16 * (m * m) ≤ (m * m) * (m * m) :=
        Nat.mul_le_mul_right _ hm16
      have hm2 : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
      nlinarith [hjj9, hj3, hjm, hm4, hm2, hm]
    constructor <;> omega
  obtain ⟨V, heval, hqle⟩ :=
    empty_rfind_comp_right_steps m ((m * m + 6) ^ 2) hguard
  have hclock : clockSq0
      (.rfind' (.comp .right (.rfind' .query)), Nat.pair 1 m)
      = (m * m + 6) ^ 2 := by
    show (codeSize (.rfind' (.comp .right (.rfind' .query)))
      + Nat.pair 1 m) ^ 2 = (m * m + 6) ^ 2
    rw [pair_one_eq (by omega : 2 ≤ m)]
    congr 1
    simp [codeSize] <;> ring
  refine ⟨V - m + 1, by simp [tmCost, heval], ?_, hclock⟩
  have hmle : m ≤ m * m + 6 := by
    have h4m : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega
  have hsqrtle := Nat.sqrt_le_sqrt hmle
  have hgad := depth1_queries_lt_gadget_sq0 (m * m + 6) (by
    have hmm : 16 ≤ m * m := by have h := Nat.mul_le_mul hm hm; omega
    omega)
  rw [show m * m + 6 - 3 = m * m + 3 by omega,
    show m * m + 6 - 2 = m * m + 4 by omega] at hgad
  omega

/-- cf4 family at `clockSq1` with `L = m`, `m >= 64`: empty
queries `(V-m+1)*(m+1)` strictly below the sq1 gadget value at
`k = m*m+2*m+14` (fuel guards discharged at fuel `k^2`). -/
theorem cf4_sq1_gap (m : Nat) (hm : 64 ≤ m) :
    ∃ q, tmCost (fun _ => false) ((m * m + 2 * m + 14) ^ 2)
        (.rfind' (.pair cf4 (queryTree m))) (Nat.pair 1 m)
        = ((m * m + 2 * m + 14) ^ 2, q)
      ∧ q < (m * m + 2 * m + 12) * (m * m + 2 * m + 13) / 2 + 1
      ∧ clockSq1 (.rfind' (.pair cf4 (queryTree m)), Nat.pair 1 m)
        = (m * m + 2 * m + 14) ^ 2 := by
  obtain ⟨V, hmV, hVle, hV1, hV2, hfirst⟩ := exists_first_fourth_power m
  have hr1 : 1 ≤ Nat.sqrt (Nat.sqrt m) := by
    have h1m : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hrr : Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m) ≤ Nat.sqrt m := by
    have h := Nat.sqrt_le' (Nat.sqrt m)
    rwa [pow_two] at h
  have hsqm : Nat.sqrt m * Nat.sqrt m ≤ m := by
    have h := Nat.sqrt_le' m
    rwa [pow_two] at h
  have hr16 : (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 ≤ 16 * m := by
    calc (Nat.sqrt (Nat.sqrt m) + 1) ^ 4
        ≤ (2 * Nat.sqrt (Nat.sqrt m)) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
      _ = 16 * ((Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))
          * (Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))) := by ring
      _ ≤ 16 * m := Nat.mul_le_mul_left 16
          (le_trans (Nat.mul_le_mul hrr hrr) hsqm)
  have hguard : ∀ j, m ≤ j → j ≤ V →
      Nat.pair 1 j ≤ (m * m + 2 * m + 14) ^ 2 - (j - m) - 1 := by
    intro j hj1 hj2
    have hj16 : j ≤ 16 * m := le_trans hj2 (le_trans hVle hr16)
    have hpair := pair_one_le_bound16 j
    have h256 : 256 ≤ m * m := by have h := Nat.mul_le_mul hm hm; omega
    have hm4 : 256 * (m * m) ≤ (m * m) * (m * m) :=
      Nat.mul_le_mul_right _ h256
    have hkey : j * j + j + 2 + (j - m) + 1
        ≤ (m * m + 2 * m + 14) ^ 2 := by
      have hjj256 : j * j ≤ 256 * (m * m) := by
        calc j * j ≤ (16 * m) * (16 * m) := Nat.mul_le_mul hj16 hj16
          _ = 256 * (m * m) := by ring
      have hjm : j - m ≤ 15 * m := by omega
      nlinarith [hjj256, hj16, hjm, hm4, hm]
    omega
  have heval := empty_rfind_cf4_eval 1 m V (V - m) m
    ((m * m + 2 * m + 14) ^ 2) (by omega)
    (by
      have hpos : 0 < (m * m + 2 * m + 14) ^ 2 := by positivity
      omega)
    hV1 hV2 hfirst hguard
  have hsize : codeSize (.rfind' (.pair cf4 (queryTree m))) = 2 * m + 12 := by
    simp [codeSize, cf4, queryTree_size] <;> ring
  have hclock : clockSq1 (.rfind' (.pair cf4 (queryTree m)), Nat.pair 1 m)
      = (m * m + 2 * m + 14) ^ 2 := by
    show (codeSize (.rfind' (.pair cf4 (queryTree m)))
      + Nat.pair 1 m + 1) ^ 2 = (m * m + 2 * m + 14) ^ 2
    rw [hsize, pair_one_eq (by omega : 2 ≤ m)]
    congr 1
    ring
  refine ⟨(V - m + 1) * (m + 1), by simp [tmCost, heval], ?_, hclock⟩
  have hgad := cf4_queries_lt_gadget_sq1 (m * m + 2 * m + 14) m m V (by
    have hmm : 4096 ≤ m * m := by have h := Nat.mul_le_mul hm hm; omega
    omega) (by omega) (by omega) (by omega) (by omega) hVle
  rw [show m * m + 2 * m + 14 - 2 = m * m + 2 * m + 12 by omega,
    show m * m + 2 * m + 14 - 1 = m * m + 2 * m + 13 by omega] at hgad
  exact hgad

/-- cf4 family at `clockSq0` with `L = m`, `m >= 64`: empty
queries strictly below the sq0 gadget value at
`k = m*m+2*m+13`. -/
theorem cf4_sq0_gap (m : Nat) (hm : 64 ≤ m) :
    ∃ q, tmCost (fun _ => false) ((m * m + 2 * m + 13) ^ 2)
        (.rfind' (.pair cf4 (queryTree m))) (Nat.pair 1 m)
        = ((m * m + 2 * m + 13) ^ 2, q)
      ∧ q < (m * m + 2 * m + 10) * (m * m + 2 * m + 11) / 2 + 1
      ∧ clockSq0 (.rfind' (.pair cf4 (queryTree m)), Nat.pair 1 m)
        = (m * m + 2 * m + 13) ^ 2 := by
  obtain ⟨V, hmV, hVle, hV1, hV2, hfirst⟩ := exists_first_fourth_power m
  have hr1 : 1 ≤ Nat.sqrt (Nat.sqrt m) := by
    have h1m : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hrr : Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m) ≤ Nat.sqrt m := by
    have h := Nat.sqrt_le' (Nat.sqrt m)
    rwa [pow_two] at h
  have hsqm : Nat.sqrt m * Nat.sqrt m ≤ m := by
    have h := Nat.sqrt_le' m
    rwa [pow_two] at h
  have hr16 : (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 ≤ 16 * m := by
    calc (Nat.sqrt (Nat.sqrt m) + 1) ^ 4
        ≤ (2 * Nat.sqrt (Nat.sqrt m)) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
      _ = 16 * ((Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))
          * (Nat.sqrt (Nat.sqrt m) * Nat.sqrt (Nat.sqrt m))) := by ring
      _ ≤ 16 * m := Nat.mul_le_mul_left 16
          (le_trans (Nat.mul_le_mul hrr hrr) hsqm)
  have hguard : ∀ j, m ≤ j → j ≤ V →
      Nat.pair 1 j ≤ (m * m + 2 * m + 13) ^ 2 - (j - m) - 1 := by
    intro j hj1 hj2
    have hj16 : j ≤ 16 * m := le_trans hj2 (le_trans hVle hr16)
    have hpair := pair_one_le_bound16 j
    have h256 : 256 ≤ m * m := by have h := Nat.mul_le_mul hm hm; omega
    have hm4 : 256 * (m * m) ≤ (m * m) * (m * m) :=
      Nat.mul_le_mul_right _ h256
    have hkey : j * j + j + 2 + (j - m) + 1
        ≤ (m * m + 2 * m + 13) ^ 2 := by
      have hjj256 : j * j ≤ 256 * (m * m) := by
        calc j * j ≤ (16 * m) * (16 * m) := Nat.mul_le_mul hj16 hj16
          _ = 256 * (m * m) := by ring
      have hjm : j - m ≤ 15 * m := by omega
      nlinarith [hjj256, hj16, hjm, hm4, hm]
    omega
  have heval := empty_rfind_cf4_eval 1 m V (V - m) m
    ((m * m + 2 * m + 13) ^ 2) (by omega)
    (by
      have hpos : 0 < (m * m + 2 * m + 13) ^ 2 := by positivity
      omega)
    hV1 hV2 hfirst hguard
  have hsize : codeSize (.rfind' (.pair cf4 (queryTree m))) = 2 * m + 12 := by
    simp [codeSize, cf4, queryTree_size] <;> ring
  have hclock : clockSq0 (.rfind' (.pair cf4 (queryTree m)), Nat.pair 1 m)
      = (m * m + 2 * m + 13) ^ 2 := by
    show (codeSize (.rfind' (.pair cf4 (queryTree m)))
      + Nat.pair 1 m) ^ 2 = (m * m + 2 * m + 13) ^ 2
    rw [hsize, pair_one_eq (by omega : 2 ≤ m)]
    congr 1
    ring
  refine ⟨(V - m + 1) * (m + 1), by simp [tmCost, heval], ?_, hclock⟩
  have hgad := cf4_queries_lt_gadget_sq0 (m * m + 2 * m + 13) m m V (by
    have hmm : 4096 ≤ m * m := by have h := Nat.mul_le_mul hm hm; omega
    omega) (by omega) (by omega) (by omega) (by omega) hVle
  rw [show m * m + 2 * m + 13 - 3 = m * m + 2 * m + 10 by omega,
    show m * m + 2 * m + 13 - 2 = m * m + 2 * m + 11 by omega] at hgad
  exact hgad

#print axioms cf4_steps_le_sqrt
#print axioms cf4_queries_lt_gadget_sq1
#print axioms cf4_queries_lt_gadget_sq0
#print axioms depth1_right_sq1_gap
#print axioms depth1_right_sq0_gap
#print axioms cf4_sq1_gap
#print axioms cf4_sq0_gap

/-- Fuel-first clone of `qB64` (sqbound_17): recursion on fuel
first, mirroring `evalB`, so kernel evaluation follows the
fuel recursion. Measured (sqbound_17, VM `#eval` over
`codesUpTo 7` at the actual clock parameters
`alo=ahi=fst(7-size)`, `slo=shi=snd(7-size)`): max value 1332,
far above 21, so `qB64_sound` cannot exclude `(64,22)` at
K=64 — the bound is too weak at prec/rfind' resets
(`shi:=8`), independently of decidability. Kept only as the
measurement artifact; the native chunk is not superseded by
this route. -/
def qB64F : Nat → OCode → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _ => 0
  | _ + 1, .zero, _, _, _, _, _ => 0
  | _ + 1, .succ, _, _, _, _, _ => 0
  | _ + 1, .left, _, _, _, _, _ => 0
  | _ + 1, .right, _, _, _, _, _ => 0
  | _ + 1, .query, _, _, _, _, _ => 1
  | f + 1, .pair a b, B, alo, ahi, slo, shi =>
      qB64F f a B alo ahi slo shi + qB64F f b B alo ahi slo shi
  | f + 1, .comp a b, B, alo, ahi, slo, shi =>
      qB64F f b B alo ahi slo shi
        + qB64F f a (vBoundC 64 b B) 0
            (Nat.sqrt (vBoundC 64 b B)) 0
            (Nat.sqrt (vBoundC 64 b B))
  | f + 1, .prec a b, B, alo, ahi, slo, shi =>
      min (shi + 1) 4
        * (qB64F f a B 0 (Nat.sqrt B) 0 (Nat.sqrt B)
          + qB64F f b 64 alo ahi 0 8)
  | f + 1, .rfind' a, _, alo, ahi, slo, _ =>
      rfFac a alo ahi slo * qB64F f a 64 alo ahi slo 8

theorem qB64F_eq_qB64 :
    ∀ (fuel : Nat) (c : OCode), codeSize c ≤ fuel →
      ∀ (B alo ahi slo shi : Nat),
        qB64F fuel c B alo ahi slo shi = qB64 c B alo ahi slo shi := by
  intro fuel
  induction fuel with
  | zero =>
    intro c hc B alo ahi slo shi
    exfalso
    have h1 := codeSize_pos c
    omega
  | succ fuel ih =>
    intro c hc B alo ahi slo shi
    cases c with
    | zero => simp [qB64F, qB64]
    | succ => simp [qB64F, qB64]
    | left => simp [qB64F, qB64]
    | right => simp [qB64F, qB64]
    | query => simp [qB64F, qB64]
    | pair cf cg =>
      have hcf : codeSize cf ≤ fuel := by
        simp only [codeSize] at hc
        have h1 := codeSize_pos cg
        omega
      have hcg : codeSize cg ≤ fuel := by
        simp only [codeSize] at hc
        have h1 := codeSize_pos cf
        omega
      simp only [qB64F, qB64]
      rw [ih cf hcf B alo ahi slo shi, ih cg hcg B alo ahi slo shi]
    | comp cf cg =>
      have hcf : codeSize cf ≤ fuel := by
        simp only [codeSize] at hc
        have h1 := codeSize_pos cg
        omega
      have hcg : codeSize cg ≤ fuel := by
        simp only [codeSize] at hc
        have h1 := codeSize_pos cf
        omega
      simp only [qB64F, qB64]
      rw [ih cg hcg B alo ahi slo shi,
        ih cf hcf (vBoundC 64 cg B) 0 (Nat.sqrt (vBoundC 64 cg B)) 0
          (Nat.sqrt (vBoundC 64 cg B))]
    | prec cf cg =>
      have hcf : codeSize cf ≤ fuel := by
        simp only [codeSize] at hc
        have h1 := codeSize_pos cg
        omega
      have hcg : codeSize cg ≤ fuel := by
        simp only [codeSize] at hc
        have h1 := codeSize_pos cf
        omega
      simp only [qB64F, qB64]
      rw [ih cf hcf B 0 (Nat.sqrt B) 0 (Nat.sqrt B),
        ih cg hcg 64 alo ahi 0 8]
    | rfind' cf =>
      have hcf : codeSize cf ≤ fuel := by
        simp only [codeSize] at hc
        omega
      simp only [qB64F, qB64]
      rw [ih cf hcf 64 alo ahi slo 8]

theorem qB64F_eq_qB64_of_size_le (c : OCode) (hc : codeSize c ≤ 8)
    (B alo ahi slo shi : Nat) :
    qB64F 8 c B alo ahi slo shi = qB64 c B alo ahi slo shi :=
  qB64F_eq_qB64 8 c hc B alo ahi slo shi

#print axioms qB64F_eq_qB64

/-! ## Exact straight-code query bound and clock persistence (sqbound_17)

For straight-line codes (no `prec`/`rfind'`) the exact query
count of any successful evaluation is at most the code size:
each leaf costs at most one query, `pair`/`comp` add. This is
the exact-step content of ClockFreePhiShadow's
`PhiStep_straight_le`/`sq1_straight_persistence` (loop
clockfreephi_05/06, read this loop) in `tmCost` terms, and it
is stronger than `psi_bound` on straight codes: at squared
clock representations the actual empty query count is
`< (k-2)(k-1)/2+1` (sq1) resp. `< (k-3)(k-2)/2+1` (sq0) for
every straight code and `k>=4` resp. `k>=6`. Also
`HitBound2` for `comp cf cg` with cd0 outer `cf` (bound `m`):
the outer zero condition is input-independent. -/

theorem oevalnq_query_le_codeSize_of_straight :
    ∀ (cf : OCode), straightB cf = true →
      ∀ (O : Nat → Bool) (F j y q : Nat),
        OEvalnQ O F cf j = some (y, q) → q ≤ codeSize cf := by
  intro cf
  induction cf with
  | zero =>
    intro _ O F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize]
  | succ =>
    intro _ O F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize]
  | left =>
    intro _ O F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize]
  | right =>
    intro _ O F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize]
  | query =>
    intro _ O F j y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize]
  | pair cf cg ihf ihg =>
    intro hst O F j y q h
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      cases h1f : OEvalnQ O (F + 1) cf j with
      | none => simp [h1f] at h
      | some pf =>
        obtain ⟨yf, qf⟩ := pf
        cases h1g : OEvalnQ O (F + 1) cg j with
        | none => simp [h1f, h1g] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          have hf := ihf hst.1 O (F + 1) j yf qf h1f
          have hg := ihg hst.2 O (F + 1) j yg qg h1g
          simp [OEvalnQ, hx, h1f, h1g] at h
          obtain ⟨-, hq⟩ := h
          simp only [codeSize]
          omega
  | comp cf cg ihf ihg =>
    intro hst O F j y q h
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : j ≤ F <;> simp [OEvalnQ, hx] at h
      cases h1g : OEvalnQ O (F + 1) cg j with
      | none => simp [h1g] at h
      | some pg =>
        obtain ⟨yg, qg⟩ := pg
        cases h1f : OEvalnQ O (F + 1) cf yg with
        | none => simp [h1g, h1f] at h
        | some pf =>
          obtain ⟨yf, qf⟩ := pf
          have hg := ihg hst.2 O (F + 1) j yg qg h1g
          have hf := ihf hst.1 O (F + 1) yg yf qf h1f
          simp [OEvalnQ, hx, h1g, h1f] at h
          obtain ⟨-, hq⟩ := h
          simp only [codeSize]
          omega
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

theorem tmCost_query_le_codeSize_of_straight (O : Nat → Bool) (F : Nat)
    (cf : OCode) (x q : Nat) (hst : straightB cf = true)
    (h : tmCost O F cf x = (F, q)) : q ≤ codeSize cf := by
  cases he : OEvalnQ O F cf x with
  | none =>
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact oevalnq_query_le_codeSize_of_straight cf hst O F x y _ he

theorem sq1_straight_tmCost_lt_gadget {c : OCode} {x k q : Nat}
    (hst : straightB c = true) (hk : codeSize c + x + 1 = k) (hk4 : 4 ≤ k)
    (h : tmCost (fun _ => false) (k * k) c x = (k * k, q)) :
    q < (k - 2) * (k - 1) / 2 + 1 := by
  have hq := tmCost_query_le_codeSize_of_straight _ _ c x q hst h
  have hfact : 2 * (k - 1) ≤ (k - 2) * (k - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem sq0_straight_tmCost_lt_gadget {c : OCode} {x k q : Nat}
    (hst : straightB c = true) (hk : codeSize c + x = k) (hk6 : 6 ≤ k)
    (h : tmCost (fun _ => false) (k * k) c x = (k * k, q)) :
    q < (k - 3) * (k - 2) / 2 + 1 := by
  have hq := tmCost_query_le_codeSize_of_straight _ _ c x q hst h
  have hfact : 3 * (k - 2) ≤ (k - 3) * (k - 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem hitBound2_comp_of_cd0 {cf cg : OCode} (hcf : cd0B cf = true) :
    HitBound2 (fun a t => eVal (.comp cf cg) (Nat.pair a t) = 0)
      (fun _ m => m) := by
  intro a m hex
  obtain ⟨t, ht1, ht2⟩ := hex
  have hzc : zeroCond cf :=
    (eVal_eq_zero_iff_of_cd0 cf hcf (eVal cg (Nat.pair a t))).mp ht2
  refine ⟨m, le_rfl, le_rfl, ?_⟩
  exact (eVal_eq_zero_iff_of_cd0 cf hcf (eVal cg (Nat.pair a m))).mpr hzc

#print axioms oevalnq_query_le_codeSize_of_straight
#print axioms tmCost_query_le_codeSize_of_straight
#print axioms sq1_straight_tmCost_lt_gadget
#print axioms sq0_straight_tmCost_lt_gadget
#print axioms hitBound2_comp_of_cd0

/-! ## General pair bound for path-chain components (sqbound_17)

For components that are comp-chains of `left`/`right` only
(`pathCode p`, empty value `pathVal p`), simultaneous solvability
is decidable by head case-split: a path through the first
component of `pair a t` becomes a condition on `a` alone, a path
through the second becomes a condition on `t`, solved by the
nest construction `nestPath` (sibling coordinate `m`, other
coordinate recursive), and two paths through `t` by
`nestPairBound` (same-head recursion, mixed heads split into
independent nestPaths). This gives an explicit first-hit bound
`nestPairBound2 p q a m` for `pair (pathCode p) (pathCode q)` at
every searched input `pair a t`, for all path lists `p q` — the
coordinate-defined restriction that excludes syndetic-set
freedom: zero conditions are iterated unpair path equations in
`(a,t)`, solved by prescribing coordinates, not arbitrary
subsets of `Nat`. At cf4's paths `[false,true]`,
`[false,false,true]` the bound is `pair 0 (pair 0 m) = m^4`
(`m>=1`), consistent with but weaker than the sharp
`(sqrt(sqrt m)+1)^4` of sqbound_06. Succ-containing components
are not path chains (succ is not a coordinate projection); the
succ singleton/disjoint cases are sqbound_16 D1/D2. -/

def pathIdCode : OCode := .pair .left .right

def pathCode : List Bool → OCode
  | [] => pathIdCode
  | true :: r => .comp (pathCode r) .left
  | false :: r => .comp (pathCode r) .right

def nestPath : List Bool → Nat → Nat
  | [], _ => 0
  | true :: r, m => Nat.pair (nestPath r m) m
  | false :: r, m => Nat.pair m (nestPath r m)

def nestPairBound : List Bool → List Bool → Nat → Nat
  | [], _, _ => 0
  | (true :: _), [], _ => 0
  | (false :: _), [], _ => 0
  | (true :: p'), (true :: q'), m =>
      Nat.pair (nestPairBound p' q' m) m
  | (true :: p'), (false :: q'), m =>
      Nat.pair (nestPath p' m) (nestPath q' m)
  | (false :: p'), (true :: q'), m =>
      Nat.pair (nestPath q' m) (nestPath p' m)
  | (false :: p'), (false :: q'), m =>
      Nat.pair m (nestPairBound p' q' m)

def nestPairBound2 : List Bool → List Bool → Nat → Nat → Nat
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | (true :: _), (true :: _), _, m => m
  | (true :: _), (false :: q'), _, m => nestPath q' m
  | (false :: p'), (true :: _), _, m => nestPath p' m
  | (false :: p'), (false :: q'), _, m => nestPairBound p' q' m

theorem eVal_pathIdCode (z : Nat) : eVal pathIdCode z = z :=
  Nat.pair_unpair z

theorem eVal_pathCode : ∀ (p : List Bool) (z : Nat),
    eVal (pathCode p) z = pathVal p z := by
  intro p
  induction p with
  | nil =>
    intro z
    simp only [pathCode, pathVal]
    exact eVal_pathIdCode z
  | cons b r ih =>
    cases b with
    | false =>
      intro z
      simp only [pathCode, eVal, pathVal]
      exact ih z.unpair.2
    | true =>
      intro z
      simp only [pathCode, eVal, pathVal]
      exact ih z.unpair.1

theorem straightB_pathCode : ∀ p : List Bool, straightB (pathCode p) = true := by
  intro p
  induction p with
  | nil => simp [pathCode, pathIdCode, straightB]
  | cons b r ih =>
    cases b <;> simp [pathCode, straightB, ih]

theorem coordDepth_pathCode : ∀ p : List Bool,
    coordDepth (pathCode p) = p.length + 1 := by
  intro p
  induction p with
  | nil => simp [pathCode, pathIdCode, coordDepth]
  | cons b r ih =>
    cases b <;> simp [pathCode, coordDepth, ih] <;> omega

theorem pathVal_zero : ∀ p : List Bool, pathVal p 0 = 0 := by
  intro p
  induction p with
  | nil => rfl
  | cons b r ih =>
    cases b <;>
      simp [pathVal, ih, show (0 : Nat).unpair = (0, 0) from by decide]

theorem pathVal_nestPath : ∀ (p : List Bool) (m : Nat),
    pathVal p (nestPath p m) = 0 := by
  intro p
  induction p with
  | nil => intro m; rfl
  | cons b r ih =>
    cases b with
    | false =>
      intro m
      simp [pathVal, nestPath, Nat.unpair_pair, ih m]
    | true =>
      intro m
      simp [pathVal, nestPath, Nat.unpair_pair, ih m]

theorem nestPath_ge {p : List Bool} (hp : p ≠ []) (m : Nat) :
    m ≤ nestPath p m := by
  cases p with
  | nil => simp at hp
  | cons b r =>
    cases b with
    | false =>
      simp only [nestPath]
      exact fst_le_pair m _
    | true =>
      simp only [nestPath]
      exact snd_le_pair _ m

theorem nestPairBound_zero : ∀ (p q : List Bool) (m : Nat),
    pathVal p (nestPairBound p q m) = 0
      ∧ pathVal q (nestPairBound p q m) = 0 := by
  intro p
  induction p with
  | nil =>
    intro q m
    simp [nestPairBound, pathVal_zero]
  | cons b r ih =>
    cases b with
    | false =>
      intro q m
      cases q with
      | nil => simp [nestPairBound, pathVal_zero]
      | cons b2 q' =>
        cases b2 with
        | false =>
          have hih := ih q' m
          simp [nestPairBound, pathVal, Nat.unpair_pair, hih.1, hih.2]
        | true =>
          simp [nestPairBound, pathVal, Nat.unpair_pair, pathVal_nestPath]
    | true =>
      intro q m
      cases q with
      | nil => simp [nestPairBound, pathVal_zero]
      | cons b2 q' =>
        cases b2 with
        | false =>
          simp [nestPairBound, pathVal, Nat.unpair_pair, pathVal_nestPath]
        | true =>
          have hih := ih q' m
          simp [nestPairBound, pathVal, Nat.unpair_pair, hih.1, hih.2]

theorem nestPairBound_ge : ∀ (p q : List Bool) (m : Nat),
    (∃ t, m ≤ t ∧ pathVal p t = 0 ∧ pathVal q t = 0) →
    m ≤ nestPairBound p q m := by
  intro p
  induction p with
  | nil =>
    intro q m hex
    obtain ⟨t, ht1, ht2, -⟩ := hex
    have ht00 : t = 0 := ht2
    simp [nestPairBound]
    omega
  | cons b r ih =>
    cases b with
    | false =>
      intro q m hex
      cases q with
      | nil =>
        obtain ⟨t, ht1, -, ht3⟩ := hex
        have ht00 : t = 0 := ht3
        simp [nestPairBound]
        omega
      | cons b2 q' =>
        cases b2 with
        | false =>
          simp only [nestPairBound]
          exact fst_le_pair m _
        | true =>
          obtain ⟨t, ht1, ht2, ht3⟩ := hex
          by_cases hr : r = []
          · by_cases hq : q' = []
            · subst hr
              subst hq
              have ht0 : t = 0 := by
                have h1 : t.unpair.2 = 0 := by simpa [pathVal] using ht2
                have h2 : t.unpair.1 = 0 := by simpa [pathVal] using ht3
                have hpair := Nat.pair_unpair t
                rw [h2, h1] at hpair
                have h00 : Nat.pair 0 0 = 0 := rfl
                rw [h00] at hpair
                exact hpair.symm
              simp [nestPairBound, nestPath]
              omega
            · simp only [nestPairBound]
              exact le_trans (nestPath_ge hq m) (fst_le_pair _ _)
          · simp only [nestPairBound]
            exact le_trans (nestPath_ge hr m) (snd_le_pair _ _)
    | true =>
      intro q m hex
      cases q with
      | nil =>
        obtain ⟨t, ht1, -, ht3⟩ := hex
        have ht00 : t = 0 := ht3
        simp [nestPairBound]
        omega
      | cons b2 q' =>
        cases b2 with
        | true =>
          simp only [nestPairBound]
          exact snd_le_pair _ m
        | false =>
          obtain ⟨t, ht1, ht2, ht3⟩ := hex
          by_cases hr : r = []
          · by_cases hq : q' = []
            · subst hr
              subst hq
              have ht0 : t = 0 := by
                have h1 : t.unpair.1 = 0 := by simpa [pathVal] using ht2
                have h2 : t.unpair.2 = 0 := by simpa [pathVal] using ht3
                have hpair := Nat.pair_unpair t
                rw [h1, h2] at hpair
                have h00 : Nat.pair 0 0 = 0 := rfl
                rw [h00] at hpair
                exact hpair.symm
              simp [nestPairBound, nestPath]
              omega
            · simp only [nestPairBound]
              exact le_trans (nestPath_ge hq m) (snd_le_pair _ _)
          · simp only [nestPairBound]
            exact le_trans (nestPath_ge hr m) (fst_le_pair _ _)

theorem hitBound1_pathPair (p q : List Bool) :
    HitBound1 (fun t => pathVal p t = 0 ∧ pathVal q t = 0)
      (nestPairBound p q) := by
  intro m hex
  exact ⟨nestPairBound p q m, nestPairBound_ge p q m hex, le_rfl,
    nestPairBound_zero p q m⟩

theorem eVal_pair_pathCode_iff (p q : List Bool) (z : Nat) :
    eVal (.pair (pathCode p) (pathCode q)) z = 0 ↔
      pathVal p z = 0 ∧ pathVal q z = 0 := by
  simp [eVal, eVal_pathCode, pair_eq_zero_iff]

/-- General pair first-hit bound for path-chain components:
at searched input `pair a t`, the first simultaneous hit from
`m` (when one exists) is at most `nestPairBound2 p q a m`. -/
theorem hitBound2_pair_pathCode (p q : List Bool) :
    HitBound2 (fun a t =>
        eVal (.pair (pathCode p) (pathCode q)) (Nat.pair a t) = 0)
      (fun a m => nestPairBound2 p q a m) := by
  intro a m hex
  obtain ⟨t0, hm0, h0⟩ := hex
  simp only [eVal_pair_pathCode_iff] at h0
  obtain ⟨hp0, hq0⟩ := h0
  cases p with
  | nil =>
    have h01 : a = 0 ∧ t0 = 0 := pair_eq_zero_iff.mp hp0
    refine ⟨0, by omega, le_rfl, ?_⟩
    simp only [eVal_pair_pathCode_iff]
    have hpair0 : Nat.pair a 0 = 0 := by rw [h01.1]; exact rfl
    rw [hpair0]
    exact ⟨pathVal_zero _, pathVal_zero _⟩
  | cons b r =>
    cases b with
    | false =>
      cases q with
      | nil =>
        have h01 : a = 0 ∧ t0 = 0 := pair_eq_zero_iff.mp hq0
        refine ⟨0, by omega, le_rfl, ?_⟩
        simp only [eVal_pair_pathCode_iff]
        have hpair0 : Nat.pair a 0 = 0 := by rw [h01.1]; exact rfl
        rw [hpair0]
        exact ⟨pathVal_zero _, pathVal_zero _⟩
      | cons b2 q' =>
        cases b2 with
        | false =>
          have hp0' : pathVal r t0 = 0 := by
            simpa [pathVal] using hp0
          have hq0' : pathVal q' t0 = 0 := by
            simpa [pathVal] using hq0
          refine ⟨nestPairBound r q' m,
            nestPairBound_ge r q' m ⟨t0, hm0, hp0', hq0'⟩, le_rfl, ?_⟩
          simp only [eVal_pair_pathCode_iff]
          have hz := nestPairBound_zero r q' m
          simp only [pathVal, Nat.unpair_pair]
          exact hz
        | true =>
          have hp0' : pathVal r t0 = 0 := by
            simpa [pathVal] using hp0
          have hq0' : pathVal q' a = 0 := by
            simpa [pathVal] using hq0
          refine ⟨nestPath r m, ?_, le_rfl, ?_⟩
          · cases r with
            | nil =>
              have ht00 : t0 = 0 := hp0'
              simp only [nestPath]
              omega
            | cons _ _ => exact nestPath_ge (by simp) m
          · simp only [eVal_pair_pathCode_iff]
            simp only [pathVal, Nat.unpair_pair]
            exact ⟨pathVal_nestPath r m, hq0'⟩
    | true =>
      cases q with
      | nil =>
        have h01 : a = 0 ∧ t0 = 0 := pair_eq_zero_iff.mp hq0
        refine ⟨0, by omega, le_rfl, ?_⟩
        simp only [eVal_pair_pathCode_iff]
        have hpair0 : Nat.pair a 0 = 0 := by rw [h01.1]; exact rfl
        rw [hpair0]
        exact ⟨pathVal_zero _, pathVal_zero _⟩
      | cons b2 q' =>
        cases b2 with
        | true =>
          have hp0' : pathVal r a = 0 := by
            simpa [pathVal] using hp0
          have hq0' : pathVal q' a = 0 := by
            simpa [pathVal] using hq0
          refine ⟨m, le_rfl, le_rfl, ?_⟩
          simp only [eVal_pair_pathCode_iff]
          simp only [pathVal, Nat.unpair_pair]
          exact ⟨hp0', hq0'⟩
        | false =>
          have hp0' : pathVal r a = 0 := by
            simpa [pathVal] using hp0
          have hq0' : pathVal q' t0 = 0 := by
            simpa [pathVal] using hq0
          refine ⟨nestPath q' m, ?_, le_rfl, ?_⟩
          · cases q' with
            | nil =>
              have ht00 : t0 = 0 := hq0'
              simp only [nestPath]
              omega
            | cons _ _ => exact nestPath_ge (by simp) m
          · simp only [eVal_pair_pathCode_iff]
            simp only [pathVal, Nat.unpair_pair]
            exact ⟨hp0', pathVal_nestPath q' m⟩

#print axioms eVal_pathCode
#print axioms straightB_pathCode
#print axioms coordDepth_pathCode
#print axioms pathVal_nestPath
#print axioms nestPairBound_zero
#print axioms nestPairBound_ge
#print axioms hitBound1_pathPair
#print axioms hitBound2_pair_pathCode

/-! ## Fuel persistence (sqbound_17, replayed from ClockFreePhiShadow)

OEvalnQ_succ_persist below is replayed verbatim (local names
eval_succ_guard_local/pair_eq_local/pair_mono_local renamed to
this file's eval_succ_guard/pair_eq/pair_mono) from
ClockFreePhiShadow.lean lines 956-1114 (loop clockfreephi_05
replay of collapse persistence; that file is read-only here and
its PhiRec/stopIdx machinery is not duplicated). One extra
fuel step preserves any successful evaluation, at any oracle. -/

theorem OEvalnQ_succ_persist : ∀ (O : Nat → Bool) (F : Nat),
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) → OEvalnQ O (F + 1) c x = some (y, q) := by
  intro O F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | left =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | right =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | query =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx] at h
        obtain ⟨hy, rfl⟩ := h
        simp [OEvalnQ, hx1, hy]
      · simp [OEvalnQ, hx] at h
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        cases hf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ihf x yf qf hf
            have hg' := ihg x yg qg hg
            simp [OEvalnQ, hx1, hf', hg']
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        cases hg : OEvalnQ O (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hg' := ihg x yg qg hg
            have hf' := ihf yg yf qf hf
            simp [OEvalnQ, hx1, hg', hf']
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hx1 : Nat.pair a m ≤ F + 1 := by omega
        cases m with
        | zero =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ihf a yf qb hf
            simp [OEvalnQ, hx1, hf']
        | succ m =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ O (F + 1) cg (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hf' := ihf a yf qb hf
                have hrec' := ihF (.prec cf cg) (Nat.pair a m) i qi hrec
                have hg' := ihg _ z qz hg
                have ha_le : a ≤ F + 1 := by
                  have h1 : a ≤ Nat.pair a (m + 1) := by
                    rw [pair_eq]
                    split_ifs with hh <;> omega
                  omega
                have hpairm_le : Nat.pair a m ≤ F :=
                  le_trans (pair_mono (le_refl a) (Nat.le_succ m)) hx
                have hcg_le : Nat.pair a (Nat.pair m i) ≤ F + 1 := by
                  have hcc := eval_succ_guard hg
                  omega
                rw [OEvalnQ]
                simp [hx1, ha_le, hpairm_le, hcg_le, hf', hrec', hg']
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hx1 : Nat.pair a m ≤ F + 1 := by omega
        cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ihf _ yv qx hf
            simp [OEvalnQ, hx1, hf', hy]
          · cases hrec : OEvalnQ O F (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hf' := ihf _ yv qx hf
              have hrec' := ihF (.rfind' cf) (Nat.pair a (m + 1)) res qr hrec
              simp [OEvalnQ, hx1, hf', hy, hrec']
      · simp [OEvalnQ, hx] at h

theorem OEvalnQ_persist_le {O : Nat → Bool} {F G c_x y q : Nat} {c : OCode}
    (hFG : F ≤ G) (h : OEvalnQ O F c c_x = some (y, q)) :
    OEvalnQ O G c c_x = some (y, q) := by
  obtain ⟨d, rfl⟩ : ∃ d, G = F + d := ⟨G - F, by omega⟩
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [show F + (d + 1) = (F + d) + 1 by ring]
    exact OEvalnQ_succ_persist O (F + d) c c_x y q (ih (by omega))

/-- Every straight-line code evaluates successfully at some
fuel (empty oracle; fuel chosen from intermediate values). -/
theorem straight_eval_exists :
    ∀ (cf : OCode), straightB cf = true → ∀ x,
      ∃ F y q, OEvalnQ (fun _ => false) F cf x = some (y, q) := by
  intro cf
  induction cf with
  | zero =>
    intro _ x
    exact ⟨x + 1, 0, 0, by simp [OEvalnQ]⟩
  | succ =>
    intro _ x
    exact ⟨x + 1, x + 1, 0, by simp [OEvalnQ]⟩
  | left =>
    intro _ x
    exact ⟨x + 1, x.unpair.1, 0, by simp [OEvalnQ]⟩
  | right =>
    intro _ x
    exact ⟨x + 1, x.unpair.2, 0, by simp [OEvalnQ]⟩
  | query =>
    intro _ x
    exact ⟨x + 1, 0, 1, by simp [OEvalnQ]⟩
  | pair cf cg ihf ihg =>
    intro hst x
    simp only [straightB, Bool.and_eq_true] at hst
    obtain ⟨F1, yf, qf, hf⟩ := ihf hst.1 x
    obtain ⟨F2, yg, qg, hg⟩ := ihg hst.2 x
    obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, F1 ≤ M + 1 ∧ F2 ≤ M + 1 ∧ x ≤ M :=
      ⟨max (max F1 F2) (x + 1) - 1,
        by omega, by omega, by omega⟩
    refine ⟨M + 1, Nat.pair yf yg, qf + qg, ?_⟩
    have hf' := OEvalnQ_persist_le hM1 hf
    have hg' := OEvalnQ_persist_le hM2 hg
    simp [OEvalnQ, hM3, hf', hg']
  | comp cf cg ihf ihg =>
    intro hst x
    simp only [straightB, Bool.and_eq_true] at hst
    obtain ⟨F1, yg, qg, hg⟩ := ihg hst.2 x
    obtain ⟨F2, y, qf, hf⟩ := ihf hst.1 yg
    obtain ⟨M, hM1, hM2, hM3, hM4⟩ :
        ∃ M, F1 ≤ M + 1 ∧ F2 ≤ M + 1 ∧ x ≤ M ∧ yg ≤ M :=
      ⟨max (max (max F1 F2) (x + 1)) (yg + 1) - 1,
        by omega, by omega, by omega, by omega⟩
    refine ⟨M + 1, y, qg + qf, ?_⟩
    have hg' := OEvalnQ_persist_le hM1 hg
    have hf' := OEvalnQ_persist_le hM2 hf
    simp [OEvalnQ, hM3, hM4, hg', hf']
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

/-- Threshold form of `prec_cf_query_empty` (sqbound_16): the
seed evaluation of `cf` is only needed at fuels `>= F0`. -/
theorem prec_cf_query_empty_from (cf : OCode) (b q a F0 : Nat)
    (hcf : ∀ g, F0 ≤ g → a ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cf a = some (b, q)) :
    ∀ (t f : Nat), F0 + t ≤ f →
      (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
      (∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then b else 0))
        ≤ f - (t - s) + 1) →
      OEvalnQ (fun _ => false) (f + 1) (.prec cf .query) (Nat.pair a t)
        = if t = 0 then some (b, q) else some (0, t * (q + 1) + q) := by
  intro t
  induction t with
  | zero =>
    intro f hFt h3 _
    have ha : a ≤ f := by
      have h1 := h3 0 le_rfl
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    have hg : Nat.pair a 0 ≤ f := by
      have := h3 0 le_rfl
      simpa using this
    simp [OEvalnQ, Nat.unpair_pair, hg, hcf f (by omega) ha]
  | succ t ih =>
    intro f hFt h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ha' : a ≤ f' := by
      have h1 := h3 0 (by omega)
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    have hrec := ih f' (by omega) (by
      intro s hs
      have := h3 s (by omega)
      omega) (by
      intro s hs
      have := h4 s (by omega)
      omega)
    have hgouter : Nat.pair a (t + 1) ≤ f' + 1 := by
      have := h3 (t + 1) le_rfl
      simpa using this
    have hgq : Nat.pair a (Nat.pair t (if t = 0 then b else 0))
        ≤ f' + 1 := by
      have := h4 t (by omega)
      omega
    have hcf1 := hcf (f' + 1) (by omega) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      have hgq0 : Nat.pair a (Nat.pair 0 b) ≤ f' + 1 := by
        simpa using hgq
      have hg0 : Nat.pair a 0 ≤ f' := by
        have := h3 0 (by omega)
        simpa using this
      have hcf0 := hcf f' (by omega) ha'
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha', hcf1, hcf0, hrec, hgq0,
        hg0] <;> ring
    · have hrec' : OEvalnQ (fun _ => false) (f' + 1) (.prec cf .query)
          (Nat.pair a t) = some (0, t * (q + 1) + q) := by
        rwa [if_neg ht0] at hrec
      have hstep : OEvalnQ (fun _ => false) (f' + 1 + 1)
            (.prec cf .query) (Nat.pair a (t + 1))
          = do
            guard (Nat.pair a (t + 1) ≤ f' + 1)
            let (_b, qb) ← OEvalnQ (fun _ => false) (f' + 1 + 1) cf a
            let (i, qi) ← OEvalnQ (fun _ => false) (f' + 1)
              (.prec cf .query) (Nat.pair a t)
            let (z, qz) ← OEvalnQ (fun _ => false) (f' + 1 + 1) .query
              (Nat.pair a (Nat.pair t i))
            return (z, qb + qi + qz) := by
        have ha1 : a ≤ f' + 1 := by omega
        simp [OEvalnQ, Nat.unpair_pair, hgouter, ha1]
      have hgq0 : Nat.pair a (Nat.pair t 0) ≤ f' + 1 := by
        rwa [if_neg ht0] at hgq
      rw [hstep, hrec']
      have ha1 : a ≤ f' + 1 := by omega
      simp [OEvalnQ, ha1, hgq0, ht0, hgouter, hcf1] <;> ring

/-- `H(prec cf .query)` for straight-line `cf`: seed evaluation
is fuel-uniform above the existence threshold (persistence),
so the prec rounds lemma applies with `F0 + t <= f`. -/
theorem prec_cf_query_empty_of_straight (cf : OCode)
    (hst : straightB cf = true) (a : Nat) :
    ∃ (F0 b q : Nat),
      (∀ g, F0 ≤ g → a ≤ g →
        OEvalnQ (fun _ => false) (g + 1) cf a = some (b, q)) ∧
      ∀ (t f : Nat), F0 + t ≤ f →
        (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
        (∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then b else 0))
          ≤ f - (t - s) + 1) →
        OEvalnQ (fun _ => false) (f + 1) (.prec cf .query) (Nat.pair a t)
          = if t = 0 then some (b, q) else some (0, t * (q + 1) + q) := by
  obtain ⟨F1, b, q, h1⟩ := straight_eval_exists cf hst a
  refine ⟨F1, b, q, fun g hg _ => OEvalnQ_persist_le (by omega) h1, ?_⟩
  intro t f hFt h3 h4
  have ha : a ≤ f := by
    have h1' := h3 0 (by omega)
    simp at h1'
    have h2 : a ≤ Nat.pair a 0 := by
      have hsq := sq_fst_le_pair a 0
      by_cases ha0 : a = 0
      · omega
      · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
        simp at hsq ⊢
        omega
    omega
  exact prec_cf_query_empty_from cf b q a F1
    (fun g hg _ => OEvalnQ_persist_le (by omega) h1) t f hFt h3 h4

#print axioms OEvalnQ_succ_persist
#print axioms OEvalnQ_persist_le
#print axioms straight_eval_exists
#print axioms prec_cf_query_empty_from
#print axioms prec_cf_query_empty_of_straight

#print axioms query_bound
#print axioms tmCost_query_bound
#print axioms conjBound_false_sq1
#print axioms conjBound_false_sq0
#print axioms sq1K64_table
#print axioms sq1K64_gap
#print axioms clockSq1_not_attainable'
#print axioms sq0K16_table
#print axioms sq0K16_gap
#print axioms clockSq0_not_attainable'
#print axioms psi_bound
#print axioms psi_tmCost_bound
#print axioms prec_iter_le
#print axioms rfind_query_threshold
#print axioms gadget2b_eval_from
#print axioms gadget2b_family_sq1
#print axioms gadget2b_family_sq0
#print axioms empty_rfind_query
#print axioms empty_comp_right_rfind_query
#print axioms empty_rfind_comp_right_eval
#print axioms empty_rfind_comp_left_eval
#print axioms empty_hitting_long

#print axioms hitDepth_le_size
#print axioms exists_first_triangular
#print axioms exists_first_square
#print axioms empty_rfind_comp_right_steps
#print axioms empty_rfind_comp_left_steps

#print axioms vBoundU_mono
#print axioms eval_empty_output_le_vBoundU

#print axioms queryTree_empty_eval
#print axioms cf4_eval
#print axioms cf4_pair_eval
#print axioms exists_first_fourth_power
#print axioms empty_rfind_cf4_eval

#print axioms prec_right_query_empty
#print axioms rfind_prec_right_query_empty
#print axioms comp_rfind_prec_right_eval
#print axioms empty_rfind_comp_rfind_prec_eval
#print axioms empty_hitting_long

#print axioms eval_value_determined
#print axioms coordDepth_pair_le

#print axioms fst_unpair_eq_iff
#print axioms snd_unpair_eq_iff
#print axioms max_unpair_eq_iff
#print axioms unpair_succ_fst_lt
#print axioms unpair_succ_fst_eq_pred
#print axioms unpair_succ_snd_lt
#print axioms unpair_succ_diag
#print axioms candidate_pair_bound_ge_k_sq

#print axioms eval_zeroCond
#print axioms gadget_sq_le_k_sq

#print axioms eVal_eq_of_eval
#print axioms eval_zeroCond
#print axioms prec_query_query_thresh1
#print axioms sq0K16_oracle_kernel
#print axioms sq0K16_oracle

#print axioms prec_succ_queryTree_empty

/-! ## Abstract rfind'/comp triangular assembly (sqbound_18)

`rfind'_abstract_eval` abstracts the sqbound_07 triangular
composition (`empty_rfind_comp_rfind_prec_eval`): given per-step
empty evaluations `v j, q j` of the searched code `cf` at
`pair a j` (at the exact decreasing fuels), the first zero `V`
of `v` is reached with total queries `phiSum q m d`. The
`comp` form discharges the per-step evaluations from a `cg`
step value `w j` (bounded in applications by `vBoundU`,
`eval_empty_output_le_vBoundU`) followed by a `cf` step at
`w j`; for straight `cf cg` both steps exist at all large
fuels (`straight_comp_step_eval_uniform`, values forced to
`eVal` by `eVal_eq_of_eval`, query counts chosen once per
input by `choose`). -/

theorem rfind'_abstract_eval {cf : OCode} {a V : Nat} {v q : Nat → Nat} :
    ∀ (d m f : Nat), m + d = V →
      (∀ j, m ≤ j → j ≤ V → Nat.pair a j ≤ f - (j - m) - 1) →
      (∀ j, m ≤ j → j ≤ V →
        OEvalnQ (fun _ => false) (f - (j - m)) cf (Nat.pair a j)
          = some (v j, q j)) →
      (∀ j, m ≤ j → j < V → v j ≠ 0) → v V = 0 →
      OEvalnQ (fun _ => false) f (.rfind' cf) (Nat.pair a m)
        = some (V, phiSum q m d) := by
  intro d
  induction d with
  | zero =>
    intro m f hm hg hstep _ hvV
    have hmV : m = V := by omega
    subst m
    have hf1 : 1 ≤ f := by
      by_contra hc
      have hf0 : f = 0 := by omega
      subst hf0
      have h := hstep V le_rfl le_rfl
      simp [OEvalnQ] at h
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair a V ≤ f' := by
      have h1 := hg V le_rfl le_rfl
      simp only [Nat.sub_self, Nat.sub_zero] at h1
      omega
    have hstepV : OEvalnQ (fun _ => false) (f' + 1) cf (Nat.pair a V)
        = some (v V, q V) := by
      have h := hstep V le_rfl le_rfl
      simpa using h
    simp [OEvalnQ, Nat.unpair_pair, hg1', hstepV, hvV, phiSum]
  | succ d ih =>
    intro m f hm hg hstep hbefore hvV
    have hf1 : 1 ≤ f := by
      by_contra hc
      have hf0 : f = 0 := by omega
      subst hf0
      have h := hstep m le_rfl (by omega)
      simp [OEvalnQ] at h
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hg1' : Nat.pair a m ≤ f' := by
      have h1 := hg m le_rfl (by omega)
      simp only [Nat.sub_self, Nat.sub_zero] at h1
      omega
    have hstepm : OEvalnQ (fun _ => false) (f' + 1) cf (Nat.pair a m)
        = some (v m, q m) := by
      have h := hstep m le_rfl (by omega)
      simpa using h
    have hne : v m ≠ 0 := hbefore m le_rfl (by omega)
    have hrec := ih (m + 1) f' (by omega) (by
      intro j hj1 hj2
      have h1 := hg j (by omega) hj2
      omega) (by
      intro j hj1 hj2
      have h1 := hstep j (by omega) hj2
      have hfeq : (f' + 1) - (j - m) = f' - (j - (m + 1)) := by omega
      rwa [hfeq] at h1) (by
      intro j hj1 hj2
      exact hbefore j (by omega) hj2) hvV
    simp [OEvalnQ, Nat.unpair_pair, hg1', hstepm, hne, hrec, phiSum]

theorem comp_step_eval {cf cg : OCode} {g j w v qc qf : Nat}
    (hj : j ≤ g)
    (hg : OEvalnQ (fun _ => false) (g + 1) cg j = some (w, qc))
    (hf : OEvalnQ (fun _ => false) (g + 1) cf w = some (v, qf)) :
    OEvalnQ (fun _ => false) (g + 1) (.comp cf cg) j = some (v, qc + qf) := by
  simp [OEvalnQ, hj, hg, hf]

/-- Straight `comp` step, uniform in fuel above a per-input
threshold: the value is forced to `eVal (.comp cf cg) j`. -/
theorem straight_comp_step_eval_uniform {cf cg : OCode}
    (hcf : straightB cf = true) (hcg : straightB cg = true) (j : Nat) :
    ∃ (F0 qc qf : Nat), ∀ g, F0 ≤ g → j ≤ g →
      OEvalnQ (fun _ => false) (g + 1) (.comp cf cg) j
        = some (eVal (.comp cf cg) j, qc + qf) := by
  obtain ⟨F1, w, qc, hg⟩ := straight_eval_exists cg hcg j
  obtain ⟨F2, v, qf, hf⟩ := straight_eval_exists cf hcf w
  have hw : w = eVal cg j := eVal_eq_of_eval cg hcg F1 j w qc hg
  have hv : v = eVal cf w := eVal_eq_of_eval cf hcf F2 w v qf hf
  refine ⟨max F1 F2, qc, qf, fun g hgF hj => ?_⟩
  have hg' := OEvalnQ_persist_le (show F1 ≤ g + 1 by omega) hg
  have hf' := OEvalnQ_persist_le (show F2 ≤ g + 1 by omega) hf
  have hcomp : eVal (.comp cf cg) j = v := by
    simp only [eVal]
    rw [← hw]
    exact hv.symm
  rw [hcomp]
  simp [OEvalnQ, hj, hg', hf']

/-- Per-input choice of straight-comp step query counts and
fuel thresholds (the `qc j + qf j` of `rfind'_comp_straight`). -/
theorem straight_comp_steps_choice {cf cg : OCode}
    (hcf : straightB cf = true) (hcg : straightB cg = true) :
    ∃ qc qf thr : Nat → Nat, ∀ x g, thr x ≤ g → x ≤ g →
      OEvalnQ (fun _ => false) (g + 1) (.comp cf cg) x
        = some (eVal (.comp cf cg) x, qc x + qf x) := by
  have h : ∀ x, ∃ F0 qc qf, ∀ g, F0 ≤ g → x ≤ g →
      OEvalnQ (fun _ => false) (g + 1) (.comp cf cg) x
        = some (eVal (.comp cf cg) x, qc + qf) :=
    fun x => straight_comp_step_eval_uniform hcf hcg x
  choose thr qc qf hstep using h
  exact ⟨qc, qf, thr, fun x g hg hx => hstep x g hg hx⟩

/-- `H(comp cf cg)` inside an `rfind'` search, abstract form:
per-step `cg` values `w j` (in applications bounded by
`vBoundU F cg (pair a j)` via `eval_empty_output_le_vBoundU`)
feed per-step `cf` evaluations; the search stops at the
first zero of the composite step values. -/
theorem rfind'_comp_abstract_eval {cf cg : OCode} {a V : Nat}
    {w qc qf v : Nat → Nat} :
    ∀ (d m f : Nat), m + d = V →
      (∀ j, m ≤ j → j ≤ V → Nat.pair a j ≤ f - (j - m) - 1) →
      (∀ j, m ≤ j → j ≤ V →
        OEvalnQ (fun _ => false) (f - (j - m)) cg (Nat.pair a j)
          = some (w j, qc j)) →
      (∀ j, m ≤ j → j ≤ V →
        OEvalnQ (fun _ => false) (f - (j - m)) cf (w j)
          = some (v j, qf j)) →
      (∀ j, m ≤ j → j < V → v j ≠ 0) → v V = 0 →
      OEvalnQ (fun _ => false) f (.rfind' (.comp cf cg)) (Nat.pair a m)
        = some (V, phiSum (fun j => qc j + qf j) m d) := by
  intro d m f hm hg hcgstep hcfstep hbefore hvV
  have hstep : ∀ j, m ≤ j → j ≤ V →
      OEvalnQ (fun _ => false) (f - (j - m)) (.comp cf cg) (Nat.pair a j)
        = some (v j, qc j + qf j) := by
    intro j hj1 hj2
    have hF1 : 1 ≤ f - (j - m) := by
      by_contra hc
      have h0 : f - (j - m) = 0 := by omega
      have h := hcgstep j hj1 hj2
      rw [h0] at h
      simp [OEvalnQ] at h
    obtain ⟨g, hgeq⟩ : ∃ g, f - (j - m) = g + 1 :=
      ⟨f - (j - m) - 1, by omega⟩
    have hjg : Nat.pair a j ≤ g := by
      have h1 := hg j hj1 hj2
      omega
    have hcgj := hcgstep j hj1 hj2
    have hcfj := hcfstep j hj1 hj2
    rw [hgeq] at hcgj hcfj
    have hcomp := comp_step_eval hjg hcgj hcfj
    rwa [hgeq]
  exact rfind'_abstract_eval d m f hm hg hstep hbefore hvV

/-- `H(comp cf cg)` for straight components inside `rfind'`:
stops at the first zero of `eVal (.comp cf cg) (pair a ·)`,
provided the fuel covers the per-step thresholds (`hthr`)
and guards. Thresholds exist per input
(`straight_comp_steps_choice`); a uniform bound on them in
terms of `pair a j` is not proved here. -/
theorem rfind'_comp_straight_eval {cf cg : OCode}
    (hcf : straightB cf = true) (hcg : straightB cg = true) {a V : Nat}
    {qf thr : Nat → Nat} {qc : Nat → Nat}
    (hsteps : ∀ x g, thr x ≤ g → x ≤ g →
      OEvalnQ (fun _ => false) (g + 1) (.comp cf cg) x
        = some (eVal (.comp cf cg) x, qc x + qf x)) :
    ∀ (d m f : Nat), m + d = V →
      (∀ j, m ≤ j → j ≤ V → Nat.pair a j ≤ f - (j - m) - 1) →
      (∀ j, m ≤ j → j ≤ V → 1 ≤ f - (j - m)) →
      (∀ j, m ≤ j → j ≤ V → thr (Nat.pair a j) ≤ f - (j - m) - 1) →
      (∀ j, m ≤ j → j < V → eVal (.comp cf cg) (Nat.pair a j) ≠ 0) →
      eVal (.comp cf cg) (Nat.pair a V) = 0 →
      OEvalnQ (fun _ => false) f (.rfind' (.comp cf cg)) (Nat.pair a m)
        = some (V, phiSum (fun j => qc (Nat.pair a j) + qf (Nat.pair a j)) m d) := by
  intro d m f hm hg hF1 hthr hbefore hvV
  have hstep : ∀ j, m ≤ j → j ≤ V →
      OEvalnQ (fun _ => false) (f - (j - m)) (.comp cf cg) (Nat.pair a j)
        = some (eVal (.comp cf cg) (Nat.pair a j),
          qc (Nat.pair a j) + qf (Nat.pair a j)) := by
    intro j hj1 hj2
    obtain ⟨g, hg2⟩ : ∃ g, f - (j - m) = g + 1 :=
      ⟨f - (j - m) - 1, by have h1 := hF1 j hj1 hj2; omega⟩
    have hthrg : thr (Nat.pair a j) ≤ g := by
      have h1 := hthr j hj1 hj2
      omega
    have hjg : Nat.pair a j ≤ g := by
      have h1 := hg j hj1 hj2
      omega
    rw [hg2]
    exact hsteps (Nat.pair a j) g hthrg hjg
  exact rfind'_abstract_eval d m f hm hg hstep hbefore hvV

#print axioms rfind'_abstract_eval
#print axioms comp_step_eval
#print axioms straight_comp_step_eval_uniform
#print axioms straight_comp_steps_choice
#print axioms rfind'_comp_abstract_eval
#print axioms rfind'_comp_straight_eval

/-! ## Prec rounds for general straight `cg` (sqbound_18)

`prec_cf_query_empty` (sqbound_16) is the case `cg = .query`
of the following rounds lemma. Round values for straight
`cg` are `precRoundVal cg a b` (`eVal cg` at the round input
`pair a (pair s (previous value))`), round query counts are
`precRoundQ q rq` (seed count `q` charged at every round,
plus the previous total, plus that round's `cg` count).
The abstract form (`prec_rounds_eval`) takes the `cg` step
evaluations as hypotheses with per-round fuel thresholds
`thr s`; the straight corollary discharges them by
`straight_eval_exists` + persistence (`OEvalnQ_persist_le`)
with values forced to `precRoundVal` by `eVal_eq_of_eval`
and counts bounded by `codeSize cg`
(`oevalnq_query_le_codeSize_of_straight`). Composing with
`rfind'_abstract_eval` gives `H(rfind' (prec cf cg))` in
triangular form (`rfind'_prec_abstract_eval`). -/

def precRoundVal (cg : OCode) (a b : Nat) : Nat → Nat
  | 0 => b
  | s + 1 => eVal cg (Nat.pair a (Nat.pair s (precRoundVal cg a b s)))

def precRoundQ (q : Nat) (rq : Nat → Nat) : Nat → Nat
  | 0 => q
  | s + 1 => q + precRoundQ q rq s + rq s

theorem precRoundQ_le {q C : Nat} {rq : Nat → Nat}
    (hq : ∀ s, rq s ≤ C) (t : Nat) :
    precRoundQ q rq t ≤ (t + 1) * (q + C) := by
  induction t with
  | zero => simp [precRoundQ]
  | succ t ih =>
    have hrq := hq t
    have hexp : (t + 1 + 1) * (q + C) = (t + 1) * (q + C) + (q + C) := by ring
    simp only [precRoundQ]
    omega

theorem prec_rounds_eval {cf cg : OCode} {a b q F0 : Nat}
    {rq thr rv : Nat → Nat}
    (hcf : ∀ g, F0 ≤ g → a ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cf a = some (b, q))
    (hrv0 : rv 0 = b)
    (hcg : ∀ s g, thr s ≤ g → Nat.pair a (Nat.pair s (rv s)) ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cg (Nat.pair a (Nat.pair s (rv s)))
        = some (rv (s + 1), rq s)) :
    ∀ (t f : Nat), F0 + t ≤ f →
      (∀ s ≤ t, thr s ≤ f - (t - s)) →
      (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
      (∀ s < t, Nat.pair a (Nat.pair s (rv s)) ≤ f - (t - s) + 1) →
      OEvalnQ (fun _ => false) (f + 1) (.prec cf cg) (Nat.pair a t)
        = some (rv t, precRoundQ q rq t) := by
  intro t
  induction t with
  | zero =>
    intro f hFt _ h3 _
    have hg : Nat.pair a 0 ≤ f := by
      have h1 := h3 0 le_rfl
      simpa using h1
    have ha : a ≤ f := by
      have h1 := h3 0 le_rfl
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    simp [OEvalnQ, Nat.unpair_pair, hg, hcf f (by omega) ha, hrv0, precRoundQ]
  | succ t ih =>
    intro f hFt hthr h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ha' : a ≤ f' := by
      have h1 := h3 0 (by omega)
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := by
        have hsq := sq_fst_le_pair a 0
        by_cases ha0 : a = 0
        · omega
        · have h3' : a ≤ a * a := Nat.le_mul_of_pos_right a (by omega)
          simp at hsq ⊢
          omega
      omega
    have hrec := ih f' (by omega) (by
      intro s hs
      have h1 := hthr s (by omega)
      omega) (by
      intro s hs
      have h1 := h3 s (by omega)
      omega) (by
      intro s hs
      have h1 := h4 s (by omega)
      omega)
    have hgouter : Nat.pair a (t + 1) ≤ f' + 1 := by
      have h1 := h3 (t + 1) le_rfl
      simpa using h1
    have ha1 : a ≤ f' + 1 := by omega
    have hcf1 := hcf (f' + 1) (by omega) ha1
    have hgq : Nat.pair a (Nat.pair t (rv t)) ≤ f' + 1 := by
      have h1 := h4 t (by omega)
      omega
    have hthr_t : thr t ≤ f' + 1 := by
      have h1 := hthr t (by omega)
      omega
    have hcg_t := hcg t (f' + 1) hthr_t hgq
    have hstep : OEvalnQ (fun _ => false) (f' + 1 + 1)
          (.prec cf cg) (Nat.pair a (t + 1))
        = do
          guard (Nat.pair a (t + 1) ≤ f' + 1)
          let (_b, qb) ← OEvalnQ (fun _ => false) (f' + 1 + 1) cf a
          let (i, qi) ← OEvalnQ (fun _ => false) (f' + 1)
            (.prec cf cg) (Nat.pair a t)
          let (z, qz) ← OEvalnQ (fun _ => false) (f' + 1 + 1) cg
            (Nat.pair a (Nat.pair t i))
          return (z, qb + qi + qz) := by
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha1]
    rw [hstep]
    simp [hrec, hcf1, hcg_t, precRoundQ, hgouter]

/-- `H(prec cf cg)` for straight `cf cg`: rounds values are
`precRoundVal cg a b`, total queries `precRoundQ q rq t`
with `rq s ≤ codeSize cg`, hence
`queries ≤ (t+1) * (q + codeSize cg)` (`precRoundQ_le`). -/
theorem prec_rounds_eval_straight {cf cg : OCode}
    (hcf : straightB cf = true) (hcg : straightB cg = true) (a : Nat) :
    ∃ (F0 b q : Nat) (rq thr : Nat → Nat),
      (∀ s, rq s ≤ codeSize cg) ∧
      ∀ (t f : Nat), F0 + t ≤ f →
        (∀ s ≤ t, thr s ≤ f - (t - s)) →
        (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
        (∀ s < t, Nat.pair a (Nat.pair s (precRoundVal cg a b s))
          ≤ f - (t - s) + 1) →
        OEvalnQ (fun _ => false) (f + 1) (.prec cf cg) (Nat.pair a t)
          = some (precRoundVal cg a b t, precRoundQ q rq t) := by
  obtain ⟨F1, b, q, h1⟩ := straight_eval_exists cf hcf a
  have hcfu : ∀ g, F1 ≤ g → a ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cf a = some (b, q) :=
    fun g hg _ => OEvalnQ_persist_le (by omega) h1
  have hround : ∀ s, ∃ F0 qq, qq ≤ codeSize cg ∧
      ∀ g, F0 ≤ g → Nat.pair a (Nat.pair s (precRoundVal cg a b s)) ≤ g →
        OEvalnQ (fun _ => false) (g + 1) cg
          (Nat.pair a (Nat.pair s (precRoundVal cg a b s)))
          = some (precRoundVal cg a b (s + 1), qq) := by
    intro s
    obtain ⟨F, y, qq, h⟩ := straight_eval_exists cg hcg
      (Nat.pair a (Nat.pair s (precRoundVal cg a b s)))
    have hy : y = precRoundVal cg a b (s + 1) := by
      simp only [precRoundVal]
      exact eVal_eq_of_eval cg hcg F _ y qq h
    have hqq : qq ≤ codeSize cg :=
      oevalnq_query_le_codeSize_of_straight cg hcg (fun _ => false) F _ y qq h
    refine ⟨F, qq, hqq, fun g hg _ => ?_⟩
    have h' := OEvalnQ_persist_le (show F ≤ g + 1 by omega) h
    rwa [hy] at h'
  choose thr rq hrq using hround
  refine ⟨F1, b, q, rq, thr, fun s => (hrq s).1, fun t f hFt hthr h3 h4 =>
    prec_rounds_eval hcfu (by simp [precRoundVal])
      (fun s g hg1 hg2 => (hrq s).2 g hg1 hg2) t f hFt hthr h3 h4⟩

/-- `H(rfind' (prec cf cg))` triangular composition: the
abstract `rfind'` assembly (`rfind'_abstract_eval`) with
per-step evaluations from `prec_rounds_eval`. -/
theorem rfind'_prec_abstract_eval {cf cg : OCode} {a V b q F0 : Nat}
    {rq thr rv : Nat → Nat}
    (hcf : ∀ g, F0 ≤ g → a ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cf a = some (b, q))
    (hrv0 : rv 0 = b)
    (hcg : ∀ s g, thr s ≤ g → Nat.pair a (Nat.pair s (rv s)) ≤ g →
      OEvalnQ (fun _ => false) (g + 1) cg (Nat.pair a (Nat.pair s (rv s)))
        = some (rv (s + 1), rq s)) :
    ∀ (d m f : Nat), m + d = V →
      (∀ j, m ≤ j → j ≤ V → Nat.pair a j ≤ f - (j - m) - 1) →
      (∀ j, m ≤ j → j ≤ V → 1 ≤ f - (j - m)) →
      (∀ j, m ≤ j → j ≤ V → F0 + j ≤ f - (j - m) - 1) →
      (∀ j s, m ≤ j → j ≤ V → s ≤ j →
        thr s ≤ (f - (j - m) - 1) - (j - s)) →
      (∀ j s, m ≤ j → j ≤ V → s ≤ j →
        Nat.pair a s ≤ (f - (j - m) - 1) - (j - s)) →
      (∀ j s, m ≤ j → j ≤ V → s < j →
        Nat.pair a (Nat.pair s (rv s)) ≤ (f - (j - m) - 1) - (j - s) + 1) →
      (∀ j, m ≤ j → j < V → rv j ≠ 0) → rv V = 0 →
      OEvalnQ (fun _ => false) f (.rfind' (.prec cf cg)) (Nat.pair a m)
        = some (V, phiSum (precRoundQ q rq) m d) := by
  intro d m f hm hg hF1 hF0 hthr hpair hround hbefore hvV
  have hstep : ∀ j, m ≤ j → j ≤ V →
      OEvalnQ (fun _ => false) (f - (j - m)) (.prec cf cg) (Nat.pair a j)
        = some (rv j, precRoundQ q rq j) := by
    intro j hj1 hj2
    have h1 := hF1 j hj1 hj2
    have hfeq : (f - (j - m) - 1) + 1 = f - (j - m) := by omega
    have hprec := prec_rounds_eval hcf hrv0 hcg j (f - (j - m) - 1)
      (hF0 j hj1 hj2)
      (fun s hs => hthr j s hj1 hj2 hs)
      (fun s hs => hpair j s hj1 hj2 hs)
      (fun s hs => hround j s hj1 hj2 hs)
    rwa [hfeq] at hprec
  exact rfind'_abstract_eval d m f hm hg hstep hbefore hvV

#print axioms precRoundQ_le
#print axioms prec_rounds_eval
#print axioms prec_rounds_eval_straight
#print axioms rfind'_prec_abstract_eval

/-! ## Pair assembly: explicit `liftPath` pullback + head cases (sqbound_18)

The syndetic obstruction (sqbound_14/16: separate first-hit
bounds with small gaps do not compose) is avoided here only
where the coordinate equations themselves compose:

- `hitBound1_comp_pathCode`: pullback along a path chain on
  the right of `comp`. `liftPath p w m` prescribes
  `pathVal p · = w` with sibling coordinates `m`
  (generalising `nestPath`, which is `liftPath p 0 m`).
  Explicit tower bound `liftPath_add_one_le`.
- `hitBound2_pair_pathCode_true_head` (+ left/no-head
  variants): a path through the first component of
  `pair a t` is a condition on `a` alone, so any `cf`-hit
  works — same `Φ`.
- `exists_hitBound2_of_decidable`: for ANY decidable
  predicate a least-hit `Φ` exists by choice. This gives
  `H(cf)` in existential form for every straight `cf`
  (and `pair`/`comp` instances) but the bound-form is the
  least hit itself: NO explicit form, NO clock comparison
  is claimed from it. The false-head simultaneous case for
  general straight `cf` (coordinate surgery on a `cf`-hit
  does not preserve `cf`-zeros — the surgery breaks, cf.
  record) remains open in explicit form. -/

def liftPath : List Bool → Nat → Nat → Nat
  | [], w, _ => w
  | true :: r, w, m => Nat.pair (liftPath r w m) m
  | false :: r, w, m => Nat.pair m (liftPath r w m)

theorem pathVal_liftPath : ∀ (p : List Bool) (w m : Nat),
    pathVal p (liftPath p w m) = w := by
  intro p
  induction p with
  | nil => intro w m; rfl
  | cons b r ih =>
    cases b with
    | false =>
      intro w m
      simp [liftPath, pathVal, Nat.unpair_pair, ih]
    | true =>
      intro w m
      simp [liftPath, pathVal, Nat.unpair_pair, ih]

theorem liftPath_ge {p : List Bool} (hp : p ≠ []) (w m : Nat) :
    m ≤ liftPath p w m := by
  cases p with
  | nil => simp at hp
  | cons b r =>
    cases b with
    | false => simp only [liftPath]; exact fst_le_pair m _
    | true => simp only [liftPath]; exact snd_le_pair _ m

theorem liftPath_mono : ∀ (p : List Bool) {w w' : Nat},
    w ≤ w' → ∀ m, liftPath p w m ≤ liftPath p w' m := by
  intro p
  induction p with
  | nil => intro w w' h m; exact h
  | cons b r ih =>
    cases b with
    | false =>
      intro w w' h m
      simp only [liftPath]
      exact pair_mono (le_refl m) (ih h m)
    | true =>
      intro w w' h m
      simp only [liftPath]
      exact pair_mono (ih h m) (le_refl m)

theorem pair_add_one_le (u v : Nat) :
    Nat.pair u v + 1 ≤ (max u v + 1) ^ 2 := by
  rw [pair_eq]
  split_ifs with h
  · have hmax : max u v = v := Nat.max_eq_right (by omega)
    have hexp : (v + 1) ^ 2 = v * v + 2 * v + 1 := by ring
    rw [hmax, hexp]
    omega
  · have hmax : max u v = u := Nat.max_eq_left (by omega)
    have hexp : (u + 1) ^ 2 = u * u + 2 * u + 1 := by ring
    rw [hmax, hexp]
    omega

theorem liftPath_add_one_le : ∀ (p : List Bool) (w m : Nat),
    liftPath p w m + 1 ≤ (max w m + 2) ^ (2 ^ p.length) := by
  intro p
  induction p with
  | nil =>
    intro w m
    show w + 1 ≤ (max w m + 2) ^ (2 ^ 0)
    simp only [pow_zero, pow_one]
    omega
  | cons b r ih =>
    intro w m
    have hpow1 : max w m + 2 ≤ (max w m + 2) ^ (2 ^ r.length) := by
      have h1 : (1 : Nat) ≤ 2 ^ r.length := Nat.one_le_pow _ _ (by norm_num)
      have h2 := Nat.pow_le_pow_right (show 1 ≤ max w m + 2 by omega) h1
      simpa using h2
    have hmax1 : max (liftPath r w m) m + 1 ≤ (max w m + 2) ^ (2 ^ r.length) := by
      have h1 := ih w m
      have h2 : m + 1 ≤ (max w m + 2) ^ (2 ^ r.length) := by omega
      omega
    have hle : Nat.pair (liftPath r w m) m + 1
        ≤ (max w m + 2) ^ (2 ^ (r.length + 1)) := by
      have h1 := pair_add_one_le (liftPath r w m) m
      have h2 : (max (liftPath r w m) m + 1) ^ 2
          ≤ (max w m + 2) ^ (2 ^ (r.length + 1)) := by
        have h3 : (2 : Nat) ^ (r.length + 1) = 2 ^ r.length * 2 := by
          rw [pow_succ]
        rw [h3, pow_mul]
        exact Nat.pow_le_pow_left hmax1 2
      omega
    have hle2 : Nat.pair m (liftPath r w m) + 1
        ≤ (max w m + 2) ^ (2 ^ (r.length + 1)) := by
      have h1 := pair_add_one_le m (liftPath r w m)
      have hmax1' : max m (liftPath r w m) + 1
          ≤ (max w m + 2) ^ (2 ^ r.length) := by
        have e1 : max m (liftPath r w m) = max (liftPath r w m) m := by omega
        rw [e1]; exact hmax1
      have h2 : (max m (liftPath r w m) + 1) ^ 2
          ≤ (max w m + 2) ^ (2 ^ (r.length + 1)) := by
        have h3 : (2 : Nat) ^ (r.length + 1) = 2 ^ r.length * 2 := by
          rw [pow_succ]
        rw [h3, pow_mul]
        exact Nat.pow_le_pow_left hmax1' 2
      omega
    cases b with
    | false =>
      simpa [liftPath] using hle2
    | true =>
      simpa [liftPath] using hle

/-- Explicit pullback: `HitBound1` for `comp cf (pathCode p)`
from `HitBound1` for `cf`, with bound `liftPath p (max …) m`
(tower form in `liftPath_add_one_le`). -/
theorem hitBound1_comp_pathCode {cf : OCode} {Φ : Nat → Nat}
    (H : HitBound1 (fun z => eVal cf z = 0) Φ) (p : List Bool) :
    HitBound1 (fun z => eVal (.comp cf (pathCode p)) z = 0)
      (fun m => liftPath p (max (max (Φ m) (Φ 0)) m) m) := by
  intro m hex
  obtain ⟨z0, hz0, h0⟩ := hex
  have h0' : eVal cf (pathVal p z0) = 0 := by
    have heq : eVal (.comp cf (pathCode p)) z0 = eVal cf (pathVal p z0) := by
      simp [eVal, eVal_pathCode]
    rwa [heq] at h0
  cases p with
  | nil =>
    obtain ⟨w, hw1, hw2, hw3⟩ := H m ⟨z0, hz0, by simpa [pathVal] using h0'⟩
    refine ⟨w, hw1, ?_, ?_⟩
    · show w ≤ liftPath [] (max (max (Φ m) (Φ 0)) m) m
      simp [liftPath]
      omega
    · show eVal (.comp cf (pathCode [])) w = 0
      simp [eVal, eVal_pathCode, pathVal]
      exact hw3
  | cons b r =>
    obtain ⟨w, -, hw2, hw3⟩ := H 0 ⟨pathVal (b :: r) z0, Nat.zero_le _, h0'⟩
    refine ⟨liftPath (b :: r) w m, liftPath_ge (by simp) w m, ?_, ?_⟩
    · show liftPath (b :: r) w m
        ≤ liftPath (b :: r) (max (max (Φ m) (Φ 0)) m) m
      apply liftPath_mono
      omega
    · have heq : eVal (.comp cf (pathCode (b :: r))) (liftPath (b :: r) w m)
          = eVal cf (pathVal (b :: r) (liftPath (b :: r) w m)) := by
        simp [eVal, eVal_pathCode]
      show eVal (.comp cf (pathCode (b :: r))) (liftPath (b :: r) w m) = 0
      rw [heq, pathVal_liftPath]
      exact hw3

/-- Pair with a true-head path component on the right: the
path condition at `pair a t` is on `a` alone (`pathVal r a`),
so the first `cf`-hit is a pair-hit with the same `Φ`. -/
theorem hitBound2_pair_pathCode_true_head {cf : OCode} {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ) (r : List Bool) :
    HitBound2 (fun a t =>
        eVal (.pair cf (pathCode (true :: r))) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal (pathCode (true :: r)) (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  have hpath : pathVal r a = 0 := by
    rw [eVal_pathCode] at hboth
    simp only [pathVal, Nat.unpair_pair] at hboth
    exact hboth.2
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.1⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨ht'3, ?_⟩
  rw [eVal_pathCode]
  simp only [pathVal, Nat.unpair_pair]
  exact hpath

/-- Pair with a true-head path component on the left. -/
theorem hitBound2_pair_pathCode_true_head_left {cf : OCode}
    {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ) (r : List Bool) :
    HitBound2 (fun a t =>
        eVal (.pair (pathCode (true :: r)) cf) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal (pathCode (true :: r)) (Nat.pair a t0) = 0 ∧
      eVal cf (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  have hpath : pathVal r a = 0 := by
    rw [eVal_pathCode] at hboth
    simp only [pathVal, Nat.unpair_pair] at hboth
    exact hboth.1
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.2⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨?_, ht'3⟩
  rw [eVal_pathCode]
  simp only [pathVal, Nat.unpair_pair]
  exact hpath

/-- Pair with the identity path component on the right:
existence forces `a = t0 = m = 0`; bound `Φ' a m = m`. -/
theorem hitBound2_pair_pathIdCode {cf : OCode} {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf (pathCode [])) (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal (pathCode []) (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  rw [eVal_pathCode] at hboth
  simp only [pathVal] at hboth
  obtain ⟨ha, ht0⟩ := pair_eq_zero_iff.mp hboth.2
  have hm0 : m = 0 := by omega
  refine ⟨0, by omega, by omega, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨?_, ?_⟩
  · rw [ht0] at hboth
    exact hboth.1
  · rw [eVal_pathCode]
    show Nat.pair a 0 = 0
    rw [ha]
    rfl

/-- Least-hit existential assembly (DISCLOSED bound-form):
for any decidable predicate some `Φ` bounds the first hit —
by choice, the least hit itself. Applied to `eVal cf` this
is `H(cf)` for every code `cf` in existential form only;
no explicit `Φ`, no clock-units comparison follows. For
`prec`/`rfind'` the `eVal` clauses are dummy `0`, so the
fuelled assembly is `rfind'_abstract_eval` /
`prec_rounds_eval` above, not this theorem. -/
theorem exists_hitBound2_of_decidable (P : Nat → Nat → Prop)
    (hP : ∀ a t, Decidable (P a t)) : ∃ Φ, HitBound2 P Φ := by
  classical
  refine ⟨fun a m => if h : ∃ t, m ≤ t ∧ P a t then Nat.find h else m,
    fun a m hex => ?_⟩
  obtain ⟨t0, ht0⟩ := hex
  have h1 : ∃ t, m ≤ t ∧ P a t := ⟨t0, ht0⟩
  refine ⟨Nat.find h1, (Nat.find_spec h1).1, ?_, (Nat.find_spec h1).2⟩
  show Nat.find h1
    ≤ (if h : ∃ t, m ≤ t ∧ P a t then Nat.find h else m)
  rw [dif_pos h1]

theorem exists_hitBound2_eVal (cf : OCode) :
    ∃ Φ, HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ :=
  exists_hitBound2_of_decidable _ (fun a t => Nat.decEq _ _)

theorem exists_hitBound2_pair_eVal (cf cg : OCode) :
    ∃ Φ, HitBound2 (fun a t => eVal (.pair cf cg) (Nat.pair a t) = 0) Φ :=
  exists_hitBound2_eVal _

theorem exists_hitBound2_comp_eVal (cf cg : OCode) :
    ∃ Φ, HitBound2 (fun a t => eVal (.comp cf cg) (Nat.pair a t) = 0) Φ :=
  exists_hitBound2_eVal _

#print axioms liftPath_add_one_le
#print axioms hitBound1_comp_pathCode
#print axioms hitBound2_pair_pathCode_true_head
#print axioms hitBound2_pair_pathCode_true_head_left
#print axioms hitBound2_pair_pathIdCode
#print axioms exists_hitBound2_of_decidable
#print axioms exists_hitBound2_eVal

/-! ## Φ clock-units integration + fuel-64 prec cap (sqbound_18)

Bound-form crossing (kernel arithmetic only): the sq1
gadget value `(k-2)(k-1)/2+1` at `k=M+2` is at most
`(√k+2)^(2^D)` for every `D ≥ 2` — the tower shape of
`liftPath_add_one_le` therefore cannot separate from the
gadget by bound-form at depth `≥ 2` (cf.
`candidate_pair_bound_ge_k_sq`, sqbound_09). This is a
bound-form statement, not an attainment: actual empty
attainment below gadget for straight codes is
`sq1/sq0_straight_tmCost_lt_gadget` (sqbound_17, all
`k ≥ 4`/`k ≥ 6`), depth-1/cf4 families are sqbound_16,
and the oracle gadget attainment is
`gadget2b_family_sq1/sq0`. No empty attainment family
`≥` gadget is proved in this file; general-`Φ` vs gadget
remains UNKNOWN with the exact terms named in the record. -/

theorem gadget_sq1_le_tower {k D : Nat} (hk : 4 ≤ k) (hD : 2 ≤ D) :
    (k - 2) * (k - 1) / 2 + 1 ≤ (Nat.sqrt k + 2) ^ (2 ^ D) := by
  have hg := gadget_sq_le_k_sq (k - 2) k (by omega)
  have hsub : k - 2 + 1 = k - 1 := by omega
  rw [hsub] at hg
  have hpow : (Nat.sqrt k + 2) ^ 4 ≤ (Nat.sqrt k + 2) ^ (2 ^ D) := by
    apply Nat.pow_le_pow_right (by omega)
    have h1 : (2 : Nat) ^ 2 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
    norm_num at h1 ⊢
    exact h1
  have hkk := candidate_pair_bound_ge_k_sq k hk
  omega

/-- Fuel-64 prec cap from `prec_iter_le`: a successful prec
evaluation at fuel 64 (`63+1`) at input `pair a (m+1)` has
`m ≤ √(√63) = 2`. This is the fuel-aware rounds cap noted
for the native-finish route; alone it does not imply the
`qB64` bound `≤ 21` at K=64 params (banked VM max 1332,
sqbound_17), so `sq1K64_table` remains native. -/
theorem prec_iter_le_fuel64 {cf cg : OCode} {a m y q : Nat}
    (h : OEvalnQ (fun _ => false) 64 (.prec cf cg) (Nat.pair a (m + 1))
      = some (y, q)) : m ≤ 2 := by
  have h1 := prec_iter_le h
  have e1 : Nat.sqrt 63 = 7 := by
    apply le_antisymm
    · by_contra hcon
      have h5 : 8 ≤ Nat.sqrt 63 := by omega
      have h6 := Nat.le_sqrt.mp h5
      norm_num at h6
    · exact Nat.le_sqrt.mpr (by norm_num)
  have e2 : Nat.sqrt 7 = 2 := by
    apply le_antisymm
    · by_contra hcon
      have h5 : 3 ≤ Nat.sqrt 7 := by omega
      have h6 := Nat.le_sqrt.mp h5
      norm_num at h6
    · exact Nat.le_sqrt.mpr (by norm_num)
  rw [e1, e2] at h1
  exact h1

#print axioms gadget_sq1_le_tower
#print axioms prec_iter_le_fuel64

/-! ## fstOnly/sndOnly straight classes: general true-head pair (sqbound_19)

ZOOM decision (loop sqbound_19): the blocker is structural
(simultaneous solvability in block coordinates), so this loop
zooms into head-shape coordinate structure rather than dialing
constants in the candidate bound.

`fstOnlyB cf`: the empty value at `pair a t` is independent of
`t` (depends only on `a`). Syntactically: `left`/`zero`/`query`
leaves, `pair` of fstOnly components, and `comp f g` with
`g` fstOnly (`f` arbitrary — succ in outer position is fine:
its input is already `t`-independent). This generalises
sqbound_18's true-head path case (`pathCode (true::r)` is
fstOnly since its inner leaf is `left`) to arbitrary straight
fstOnly components, e.g. `comp (comp left succ) left`.
`eVal_fstOnlyB_indep` by induction on `cf` (comp case rewrites
the inner `g` value). Hence `hitBound2_of_fstOnlyB` (`Phi=m`)
and pair transfer with the same `Phi`, either side.

Dually `sndOnlyB cf`: value at `pair a t` independent of `a`;
`hitBound2_of_sndOnlyB_transfer` moves a `HitBound1` bound on
the `t`-predicate `eVal cf (pair 0 t)=0` to `HitBound2` at
fixed `a`. False-head general pairs remain open beyond the
path/comp-path cases (S3 below); the exact obstruction is
recorded at `nest2Val`/`compatP` (S2). -/

def fstOnlyB : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => true
  | .right => false
  | .query => true
  | .pair f g => fstOnlyB f && fstOnlyB g
  | .comp _ g => fstOnlyB g
  | .prec _ _ => false
  | .rfind' _ => false

def sndOnlyB : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => false
  | .right => true
  | .query => true
  | .pair f g => sndOnlyB f && sndOnlyB g
  | .comp _ g => sndOnlyB g
  | .prec _ _ => false
  | .rfind' _ => false

theorem eVal_fstOnlyB_indep : ∀ (cf : OCode), fstOnlyB cf = true →
    ∀ (a t t' : Nat),
      eVal cf (Nat.pair a t) = eVal cf (Nat.pair a t') := by
  intro cf
  induction cf with
  | zero => intro _ a t t'; rfl
  | succ => intro hst; simp [fstOnlyB] at hst
  | left => intro _ a t t'; simp [eVal]
  | right => intro hst; simp [fstOnlyB] at hst
  | query => intro _ a t t'; rfl
  | pair cf cg ihf ihg =>
    intro hst a t t'
    simp only [fstOnlyB, Bool.and_eq_true] at hst
    simp only [eVal, ihf hst.1 a t t', ihg hst.2 a t t']
  | comp cf cg ihf ihg =>
    intro hst a t t'
    have hg : fstOnlyB cg = true := hst
    show eVal cf (eVal cg (Nat.pair a t)) = eVal cf (eVal cg (Nat.pair a t'))
    rw [ihg hg a t t']
  | prec cf cg _ _ => intro hst; simp [fstOnlyB] at hst
  | rfind' cf _ => intro hst; simp [fstOnlyB] at hst

theorem eVal_sndOnlyB_indep : ∀ (cf : OCode), sndOnlyB cf = true →
    ∀ (t a a' : Nat),
      eVal cf (Nat.pair a t) = eVal cf (Nat.pair a' t) := by
  intro cf
  induction cf with
  | zero => intro _ t a a'; rfl
  | succ => intro hst; simp [sndOnlyB] at hst
  | left => intro hst; simp [sndOnlyB] at hst
  | right => intro _ t a a'; simp [eVal]
  | query => intro _ t a a'; rfl
  | pair cf cg ihf ihg =>
    intro hst t a a'
    simp only [sndOnlyB, Bool.and_eq_true] at hst
    simp only [eVal, ihf hst.1 t a a', ihg hst.2 t a a']
  | comp cf cg ihf ihg =>
    intro hst t a a'
    have hg : sndOnlyB cg = true := hst
    show eVal cf (eVal cg (Nat.pair a t)) = eVal cf (eVal cg (Nat.pair a' t))
    rw [ihg hg t a a']
  | prec cf cg _ _ => intro hst; simp [sndOnlyB] at hst
  | rfind' cf _ => intro hst; simp [sndOnlyB] at hst

theorem hitBound2_of_fstOnlyB {cf : OCode} (hst : fstOnlyB cf = true) :
    HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  exact ⟨m, le_rfl, le_rfl,
    (eVal_fstOnlyB_indep cf hst a m t0).trans h0⟩

/-- Pair with a fstOnly component on the right (generalised
true-head): same `Phi`. -/
theorem hitBound2_pair_fstOnlyB_right {cf cg : OCode}
    (hcg : fstOnlyB cg = true) {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal cg (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.1⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨ht'3, ?_⟩
  exact (eVal_fstOnlyB_indep cg hcg a t' t0).trans hboth.2

/-- Pair with a fstOnly component on the left. -/
theorem hitBound2_pair_fstOnlyB_left {cf cg : OCode}
    (hcf : fstOnlyB cf = true) {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cg (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal cg (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.2⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨?_, ht'3⟩
  exact (eVal_fstOnlyB_indep cf hcf a t' t0).trans hboth.1

/-- SndOnly transfer: a `HitBound1` bound on the
`t`-predicate at `a=0` gives a `HitBound2` bound at every
fixed `a` (`Phi` independent of `a`). -/
theorem hitBound2_of_sndOnlyB_transfer {cf : OCode}
    (hst : sndOnlyB cf = true) {Φ : Nat → Nat}
    (H : HitBound1 (fun t => eVal cf (Nat.pair 0 t) = 0) Φ) :
    HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0)
      (fun _ m => Φ m) := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have h0' : eVal cf (Nat.pair 0 t0) = 0 :=
    (eVal_sndOnlyB_indep cf hst t0 a 0).symm.trans ht2
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H m ⟨t0, ht1, h0'⟩
  exact ⟨t', ht'1, ht'2,
    (eVal_sndOnlyB_indep cf hst t' 0 a).symm.trans ht'3⟩

#print axioms eVal_fstOnlyB_indep
#print axioms eVal_sndOnlyB_indep
#print axioms hitBound2_of_fstOnlyB
#print axioms hitBound2_pair_fstOnlyB_right
#print axioms hitBound2_pair_fstOnlyB_left
#print axioms hitBound2_of_sndOnlyB_transfer

/-! ## Simultaneous path prescription with compatibility (sqbound_19)

`nest2Val p q u v m` prescribes `pathVal p t = u` and
`pathVal q t = v` simultaneously, with sibling fill `m`.
Prescription is not always possible: if one path is a prefix
of the other, the prescribed values must agree along it.
`compatP p q u v` is exactly that prefix-compatibility
(recursive: shared heads recurse, mixed heads are free,
`[]` cases are the remaining path equation). Under
`compatP`, `nest2Val_spec` gives both prescriptions at the
constructed `t`; `nest2Val_ge` bounds `t >= m` from any
compatible hit at `t0 >= m`. `compatP_of_hit`: values taken
from a common `t` are always compatible. This isolates where
syndetic freedom is excluded for false-head pairs: separate
first-hit bounds for the two components give values
`u in Z(cf)`, `v in Z(cg)` with no compat guarantee, so no
`Phi` in `(a,m)` follows from component bounds alone (cf.
sqbound_16 D4 disjoint examples). -/

def compatP : List Bool → List Bool → Nat → Nat → Prop
  | [], q, u, v => pathVal q u = v
  | (b :: p'), [], u, v => pathVal (b :: p') v = u
  | (true :: p'), (true :: q'), u, v => compatP p' q' u v
  | (false :: p'), (false :: q'), u, v => compatP p' q' u v
  | _, _, _, _ => True

def nest2Val : List Bool → List Bool → Nat → Nat → Nat → Nat
  | [], _, u, _, _ => u
  | (_ :: _), [], _, v, _ => v
  | (true :: p'), (true :: q'), u, v, m =>
      Nat.pair (nest2Val p' q' u v m) m
  | (true :: p'), (false :: q'), u, v, m =>
      Nat.pair (liftPath p' u m) (liftPath q' v m)
  | (false :: p'), (true :: q'), u, v, m =>
      Nat.pair (liftPath q' v m) (liftPath p' u m)
  | (false :: p'), (false :: q'), u, v, m =>
      Nat.pair m (nest2Val p' q' u v m)

theorem compatP_of_hit : ∀ (p q : List Bool) (t : Nat),
    compatP p q (pathVal p t) (pathVal q t) := by
  intro p
  induction p with
  | nil => intro q t; exact rfl
  | cons b r ih =>
    cases b with
    | false =>
      intro q t
      cases q with
      | nil => exact rfl
      | cons b2 q' =>
        cases b2 with
        | false => exact ih q' t.unpair.2
        | true => exact trivial
    | true =>
      intro q t
      cases q with
      | nil => exact rfl
      | cons b2 q' =>
        cases b2 with
        | true => exact ih q' t.unpair.1
        | false => exact trivial

theorem nest2Val_spec : ∀ (p q : List Bool) (u v m : Nat),
    compatP p q u v →
    pathVal p (nest2Val p q u v m) = u
      ∧ pathVal q (nest2Val p q u v m) = v := by
  intro p
  induction p with
  | nil =>
    intro q u v m hc
    exact ⟨rfl, hc⟩
  | cons b r ih =>
    cases b with
    | false =>
      intro q u v m hc
      cases q with
      | nil => exact ⟨hc, rfl⟩
      | cons b2 q' =>
        cases b2 with
        | false =>
          have hih := ih q' u v m hc
          simp [nest2Val, pathVal, Nat.unpair_pair, hih.1, hih.2]
        | true =>
          simp [nest2Val, pathVal, Nat.unpair_pair, pathVal_liftPath]
    | true =>
      intro q u v m hc
      cases q with
      | nil => exact ⟨hc, rfl⟩
      | cons b2 q' =>
        cases b2 with
        | true =>
          have hih := ih q' u v m hc
          simp [nest2Val, pathVal, Nat.unpair_pair, hih.1, hih.2]
        | false =>
          simp [nest2Val, pathVal, Nat.unpair_pair, pathVal_liftPath]

theorem nest2Val_ge : ∀ (p q : List Bool) (u v m : Nat),
    compatP p q u v →
    (∃ t, m ≤ t ∧ pathVal p t = u ∧ pathVal q t = v) →
    m ≤ nest2Val p q u v m := by
  intro p
  induction p with
  | nil =>
    intro q u v m _ hex
    obtain ⟨t, ht1, ht2, -⟩ := hex
    have ht0 : t = u := ht2
    simp only [nest2Val]
    omega
  | cons b r ih =>
    cases b with
    | false =>
      intro q u v m _ hex
      cases q with
      | nil =>
        obtain ⟨t, ht1, -, ht3⟩ := hex
        have ht0 : t = v := ht3
        simp only [nest2Val]
        omega
      | cons b2 q' =>
        cases b2 with
        | false =>
          simp only [nest2Val]
          exact fst_le_pair m _
        | true =>
          obtain ⟨t, ht1, ht2, ht3⟩ := hex
          by_cases hr : r = []
          · by_cases hq : q' = []
            · subst hr
              subst hq
              have h1 : t.unpair.2 = u := by
                simpa [pathVal] using ht2
              have h2 : t.unpair.1 = v := by
                simpa [pathVal] using ht3
              have ht0 : t = Nat.pair v u := by
                calc t = Nat.pair t.unpair.1 t.unpair.2 :=
                      (Nat.pair_unpair t).symm
                  _ = Nat.pair v u := by rw [h2, h1]
              simp [nest2Val, liftPath]
              omega
            · simp only [nest2Val]
              exact le_trans (liftPath_ge hq v m) (fst_le_pair _ _)
          · simp only [nest2Val]
            exact le_trans (liftPath_ge hr u m) (snd_le_pair _ _)
    | true =>
      intro q u v m _ hex
      cases q with
      | nil =>
        obtain ⟨t, ht1, -, ht3⟩ := hex
        have ht0 : t = v := ht3
        simp only [nest2Val]
        omega
      | cons b2 q' =>
        cases b2 with
        | true =>
          simp only [nest2Val]
          exact snd_le_pair _ m
        | false =>
          obtain ⟨t, ht1, ht2, ht3⟩ := hex
          by_cases hr : r = []
          · by_cases hq : q' = []
            · subst hr
              subst hq
              have h1 : t.unpair.1 = u := by
                simpa [pathVal] using ht2
              have h2 : t.unpair.2 = v := by
                simpa [pathVal] using ht3
              have ht0 : t = Nat.pair u v := by
                calc t = Nat.pair t.unpair.1 t.unpair.2 :=
                      (Nat.pair_unpair t).symm
                  _ = Nat.pair u v := by rw [h1, h2]
              simp [nest2Val, liftPath]
              omega
            · simp only [nest2Val]
              exact le_trans (liftPath_ge hq v m) (snd_le_pair _ _)
          · simp only [nest2Val]
            exact le_trans (liftPath_ge hr u m) (fst_le_pair _ _)

#print axioms compatP_of_hit
#print axioms nest2Val_spec
#print axioms nest2Val_ge

theorem exists_hitBound1_of_decidable (P : Nat → Prop)
    (hP : ∀ t, Decidable (P t)) : ∃ Φ, HitBound1 P Φ := by
  classical
  refine ⟨fun m => if h : ∃ t, m ≤ t ∧ P t then Nat.find h else m,
    fun m hex => ?_⟩
  obtain ⟨t0, ht0⟩ := hex
  have h1 : ∃ t, m ≤ t ∧ P t := ⟨t0, ht0⟩
  refine ⟨Nat.find h1, (Nat.find_spec h1).1, ?_, (Nat.find_spec h1).2⟩
  show Nat.find h1 ≤ (if h : ∃ t, m ≤ t ∧ P t then Nat.find h else m)
  rw [dif_pos h1]

/-- Bound for `comp cf (pathCode p)` at searched inputs:
`[]` needs `HitBound2 cf`; true-head is `a`-only (`m`);
`[false]` is `HitBound1 cf` at `m`; longer false-heads lift a
`cf`-hit `u <= Phi 0` along the tail path. -/
def compPathΦ (Φ : Nat → Nat) (Φ2 : Nat → Nat → Nat) :
    List Bool → Nat → Nat → Nat
  | [], a, m => Φ2 a m
  | (true :: _), _, m => m
  | (false :: []), _, m => Φ m
  | (false :: _ :: r), _, m => (max (Φ 0) m + 2) ^ (2 ^ (r.length + 1))

/-- `H(comp cf (pathCode p))` at searched inputs, explicit
`Phi` from `HitBound1/HitBound2` of `cf` (false-head case via
`liftPath` pullback along the tail path, values bounded by
`Phi 0` — no gap argument, no nest-rebuild of a hit: the
prescribed value `u` is a fresh `cf`-hit from `HitBound1 cf`
at `0`, then lifted). -/
theorem hitBound2_comp_pathCode {cf : OCode} {Φ : Nat → Nat}
    {Φ2 : Nat → Nat → Nat}
    (H1 : HitBound1 (fun z => eVal cf z = 0) Φ)
    (H2 : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ2)
    (p : List Bool) :
    HitBound2 (fun a t =>
        eVal (.comp cf (pathCode p)) (Nat.pair a t) = 0)
      (fun a m => compPathΦ Φ Φ2 p a m) := by
  intro a m hex
  obtain ⟨t0, hm0, h0⟩ := hex
  have h : eVal cf (pathVal p (Nat.pair a t0)) = 0 := by
    have hh := h0
    simp only [eVal, eVal_pathCode] at hh
    exact hh
  cases p with
  | nil =>
    have hf0 : eVal cf (Nat.pair a t0) = 0 := h
    obtain ⟨t', ht'1, ht'2, ht'3⟩ := H2 a m ⟨t0, hm0, hf0⟩
    refine ⟨t', ht'1, ht'2, ?_⟩
    simp only [eVal, eVal_pathCode, pathVal]
    exact ht'3
  | cons b r =>
    cases b with
    | false =>
      cases r with
      | nil =>
        have hf0 : eVal cf t0 = 0 := by
          simpa [pathVal] using h
        obtain ⟨t', ht'1, ht'2, ht'3⟩ := H1 m ⟨t0, hm0, hf0⟩
        refine ⟨t', ht'1, ht'2, ?_⟩
        simp only [eVal, eVal_pathCode, pathVal, Nat.unpair_pair]
        exact ht'3
      | cons b2 r' =>
        have hf0 : eVal cf (pathVal (b2 :: r') t0) = 0 := by
          simpa [pathVal] using h
        obtain ⟨u, -, hu2, hu3⟩ :=
          H1 0 ⟨pathVal (b2 :: r') t0, Nat.zero_le _, hf0⟩
        refine ⟨liftPath (b2 :: r') u m, liftPath_ge (by simp) u m, ?_, ?_⟩
        · have hle := liftPath_add_one_le (b2 :: r') u m
          simp only [List.length_cons] at hle
          have hmono : (max u m + 2) ^ (2 ^ (r'.length + 1))
              ≤ (max (Φ 0) m + 2) ^ (2 ^ (r'.length + 1)) :=
            Nat.pow_le_pow_left (by omega) _
          show liftPath (b2 :: r') u m
            ≤ (max (Φ 0) m + 2) ^ (2 ^ (r'.length + 1))
          omega
        · simp only [eVal, eVal_pathCode, pathVal, Nat.unpair_pair]
          rw [pathVal_liftPath]
          exact hu3
    | true =>
      have hf0 : eVal cf (pathVal r a) = 0 := by
        simpa [pathVal] using h
      refine ⟨m, le_rfl, le_rfl, ?_⟩
      simp only [eVal, eVal_pathCode, pathVal, Nat.unpair_pair]
      exact hf0

/-- Existential form for arbitrary `cf` (values from the
least-hit choice bounds of sqbound_18 D5, here also
`HitBound1`): `comp cf (pathCode p)` has a `HitBound2`. -/
theorem exists_hitBound2_comp_pathCode (cf : OCode) (p : List Bool) :
    ∃ Φ2, HitBound2 (fun a t =>
        eVal (.comp cf (pathCode p)) (Nat.pair a t) = 0) Φ2 := by
  obtain ⟨Φ1, H1⟩ := exists_hitBound1_of_decidable
    (fun z => eVal cf z = 0) (fun z => Nat.decEq _ _)
  obtain ⟨Φ2, H2⟩ := exists_hitBound2_eVal cf
  exact ⟨fun a m => compPathΦ Φ1 Φ2 p a m,
    hitBound2_comp_pathCode H1 H2 p⟩

#print axioms exists_hitBound1_of_decidable
#print axioms hitBound2_comp_pathCode
#print axioms exists_hitBound2_comp_pathCode

theorem nestPath_eq_liftPath : ∀ (p : List Bool) (m : Nat),
    nestPath p m = liftPath p 0 m := by
  intro p
  induction p with
  | nil => intro m; rfl
  | cons b r ih =>
    cases b <;> simp [nestPath, liftPath, ih]

/-- Tower bound for the nest construction (bound form):
`nestPairBound p q m + 1 <= (m+2)^(2^(|p|+|q|))`. -/
theorem nestPairBound_add_one_le : ∀ (p q : List Bool) (m : Nat),
    nestPairBound p q m + 1 ≤ (m + 2) ^ (2 ^ (p.length + q.length)) := by
  intro p
  induction p with
  | nil =>
    intro q m
    simp only [nestPairBound]
    exact Nat.one_le_pow _ _ (by omega)
  | cons b r ih =>
    cases b with
    | false =>
      intro q m
      cases q with
      | nil =>
        simp only [nestPairBound]
        exact Nat.one_le_pow _ _ (by omega)
      | cons b2 q' =>
        cases b2 with
        | false =>
          have hih := ih q' m
          have hP1 : m + 2 ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) := by
            have h1 : 1 ≤ 2 ^ (r.length + q'.length) :=
              Nat.one_le_pow _ _ (by norm_num)
            have h2 := Nat.pow_le_pow_right (show 1 ≤ m + 2 by omega) h1
            simpa using h2
          have hmax : max m (nestPairBound r q' m) + 1
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) := by omega
          have h1 := pair_add_one_le m (nestPairBound r q' m)
          have h2 : (max m (nestPairBound r q' m) + 1) ^ 2
              ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) := by
            calc (max m (nestPairBound r q' m) + 1) ^ 2
                ≤ ((m + 2) ^ (2 ^ (r.length + q'.length))) ^ 2 :=
                  Nat.pow_le_pow_left hmax 2
              _ = (m + 2) ^ (2 ^ (r.length + q'.length + 1)) := by
                  rw [← pow_mul, ← pow_succ]
              _ ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) :=
                  Nat.pow_le_pow_right (by omega)
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
          simp only [nestPairBound, List.length_cons]
          omega
        | true =>
          have hr1 := liftPath_add_one_le r 0 m
          have hq1 := liftPath_add_one_le q' 0 m
          have e1 : max (0 : Nat) m = m :=
            Nat.max_eq_right (Nat.zero_le m)
          rw [e1] at hr1 hq1
          have hp1 : (m + 2) ^ (2 ^ r.length)
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) :=
            Nat.pow_le_pow_right (by omega)
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hp2 : (m + 2) ^ (2 ^ q'.length)
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) :=
            Nat.pow_le_pow_right (by omega)
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hmax : max (liftPath q' 0 m) (liftPath r 0 m) + 1
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) := by omega
          have h1 := pair_add_one_le (liftPath q' 0 m) (liftPath r 0 m)
          have h2 : (max (liftPath q' 0 m) (liftPath r 0 m) + 1) ^ 2
              ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) := by
            calc (max (liftPath q' 0 m) (liftPath r 0 m) + 1) ^ 2
                ≤ ((m + 2) ^ (2 ^ (r.length + q'.length))) ^ 2 :=
                  Nat.pow_le_pow_left hmax 2
              _ = (m + 2) ^ (2 ^ (r.length + q'.length + 1)) := by
                  rw [← pow_mul, ← pow_succ]
              _ ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) :=
                  Nat.pow_le_pow_right (by omega)
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
          simp only [nestPairBound, List.length_cons, nestPath_eq_liftPath]
          omega
    | true =>
      intro q m
      cases q with
      | nil =>
        simp only [nestPairBound]
        exact Nat.one_le_pow _ _ (by omega)
      | cons b2 q' =>
        cases b2 with
        | true =>
          have hih := ih q' m
          have hP1 : m + 2 ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) := by
            have h1 : 1 ≤ 2 ^ (r.length + q'.length) :=
              Nat.one_le_pow _ _ (by norm_num)
            have h2 := Nat.pow_le_pow_right (show 1 ≤ m + 2 by omega) h1
            simpa using h2
          have hmax : max (nestPairBound r q' m) m + 1
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) := by omega
          have h1 := pair_add_one_le (nestPairBound r q' m) m
          have h2 : (max (nestPairBound r q' m) m + 1) ^ 2
              ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) := by
            calc (max (nestPairBound r q' m) m + 1) ^ 2
                ≤ ((m + 2) ^ (2 ^ (r.length + q'.length))) ^ 2 :=
                  Nat.pow_le_pow_left hmax 2
              _ = (m + 2) ^ (2 ^ (r.length + q'.length + 1)) := by
                  rw [← pow_mul, ← pow_succ]
              _ ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) :=
                  Nat.pow_le_pow_right (by omega)
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
          simp only [nestPairBound, List.length_cons]
          omega
        | false =>
          have hr1 := liftPath_add_one_le r 0 m
          have hq1 := liftPath_add_one_le q' 0 m
          have e1 : max (0 : Nat) m = m :=
            Nat.max_eq_right (Nat.zero_le m)
          rw [e1] at hr1 hq1
          have hp1 : (m + 2) ^ (2 ^ r.length)
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) :=
            Nat.pow_le_pow_right (by omega)
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hp2 : (m + 2) ^ (2 ^ q'.length)
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) :=
            Nat.pow_le_pow_right (by omega)
              (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hmax : max (liftPath r 0 m) (liftPath q' 0 m) + 1
              ≤ (m + 2) ^ (2 ^ (r.length + q'.length)) := by omega
          have h1 := pair_add_one_le (liftPath r 0 m) (liftPath q' 0 m)
          have h2 : (max (liftPath r 0 m) (liftPath q' 0 m) + 1) ^ 2
              ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) := by
            calc (max (liftPath r 0 m) (liftPath q' 0 m) + 1) ^ 2
                ≤ ((m + 2) ^ (2 ^ (r.length + q'.length))) ^ 2 :=
                  Nat.pow_le_pow_left hmax 2
              _ = (m + 2) ^ (2 ^ (r.length + q'.length + 1)) := by
                  rw [← pow_mul, ← pow_succ]
              _ ≤ (m + 2) ^ (2 ^ ((r.length + 1) + (q'.length + 1))) :=
                  Nat.pow_le_pow_right (by omega)
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
          simp only [nestPairBound, List.length_cons, nestPath_eq_liftPath]
          omega

/-- Bound-form arithmetic (no instantiation): at clock reps
(`m <= sqrt k`) the `L<=1` tower bound times a per-step cap
of 9 stays below the sq1 gadget for `k>=64`. -/
theorem tower_small_le_gadget_sq1 (k : Nat) (hk : 64 ≤ k) :
    (Nat.sqrt k + 2) ^ 2 * 9 < (k - 2) * (k - 1) / 2 + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 2 := ⟨k - 2, by omega⟩
  have hge : 8 ≤ Nat.sqrt (M + 2) := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt (M + 2) * Nat.sqrt (M + 2) ≤ M + 2 := by
    have h := Nat.sqrt_le' (M + 2)
    rwa [pow_two] at h
  have h8 : 8 * Nat.sqrt (M + 2) ≤ M + 2 :=
    le_trans (Nat.mul_le_mul_right _ hge) hsq
  have hkk : 64 * (M + 2) ≤ (M + 2) * (M + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega]
  have hX : 2 * ((Nat.sqrt (M + 2) + 2) ^ 2 * 9) < M * (M + 1) + 2 := by
    nlinarith [h8, hsq, hkk]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self M
  omega

/-- Bound-form arithmetic, sq0 analogue. -/
theorem tower_small_le_gadget_sq0 (k : Nat) (hk : 64 ≤ k) :
    (Nat.sqrt k + 2) ^ 2 * 9 < (k - 3) * (k - 2) / 2 + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M + 3 := ⟨k - 3, by omega⟩
  have hge : 8 ≤ Nat.sqrt (M + 3) := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt (M + 3) * Nat.sqrt (M + 3) ≤ M + 3 := by
    have h := Nat.sqrt_le' (M + 3)
    rwa [pow_two] at h
  have h8 : 8 * Nat.sqrt (M + 3) ≤ M + 3 :=
    le_trans (Nat.mul_le_mul_right _ hge) hsq
  have hkk : 64 * (M + 3) ≤ (M + 3) * (M + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [show M + 3 - 3 = M by omega, show M + 3 - 2 = M + 1 by omega]
  have hX : 2 * ((Nat.sqrt (M + 3) + 2) ^ 2 * 9) < M * (M + 1) + 2 := by
    nlinarith [h8, hsq, hkk]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self M
  omega

#print axioms nestPairBound_add_one_le
#print axioms tower_small_le_gadget_sq1
#print axioms tower_small_le_gadget_sq0

/-! ## Zero-equation normal form and succ transitions (sqbound_20)

ZOOM (loop sqbound_20): compat-realisation stratum.
`zeroEq cf a t` is the zero condition of `cf` at `pair a t`
written as equations in the two coordinates (comp case:
`zeroEq` of the outer code at the unpair coordinates of the
inner value). `eVal_pair_zeroEq` reads it off syntactically.
`zeroEq_comp_succ_cases` is the predecessor-shift form for
`comp cf succ`: the shifted point's coordinates by the four
`unpair_succ_*` cases (interior increment / midpoint wrap /
second-part increment / diagonal wrap) — succ shifts are
handled as cases on `(a,t)`, never by rebuilding nest values
(sqbound_18 D4 obstruction). `prec`/`rfind'` clauses are
`True` (dummy `eVal` 0; straight codes exclude them). -/

def zeroEq : OCode → Nat → Nat → Prop
  | .zero, _, _ => True
  | .succ, _, _ => False
  | .left, a, _ => a = 0
  | .right, _, t => t = 0
  | .query, _, _ => True
  | .pair f g, a, t => zeroEq f a t ∧ zeroEq g a t
  | .comp f g, a, t =>
      zeroEq f (eVal g (Nat.pair a t)).unpair.1
        (eVal g (Nat.pair a t)).unpair.2
  | .prec _ _, _, _ => True
  | .rfind' _, _, _ => True

theorem eVal_pair_zeroEq : ∀ (cf : OCode) (a t : Nat),
    eVal cf (Nat.pair a t) = 0 ↔ zeroEq cf a t := by
  intro cf
  induction cf with
  | zero => intro a t; simp [eVal, zeroEq]
  | succ => intro a t; simp [eVal, zeroEq]
  | left => intro a t; simp [eVal, zeroEq]
  | right => intro a t; simp [eVal, zeroEq]
  | query => intro a t; simp [eVal, zeroEq]
  | pair cf cg ihf ihg =>
    intro a t
    simp only [eVal, zeroEq, pair_eq_zero_iff, ihf a t, ihg a t]
  | comp cf cg ihf ihg =>
    intro a t
    simp only [eVal, zeroEq]
    rw [← ihf (eVal cg (Nat.pair a t)).unpair.1
      (eVal cg (Nat.pair a t)).unpair.2,
      Nat.pair_unpair (eVal cg (Nat.pair a t))]
  | prec cf cg _ _ => intro a t; simp [eVal, zeroEq]
  | rfind' cf _ => intro a t; simp [eVal, zeroEq]

/-- Predecessor-shift form: `comp cf succ` zero condition is
`zeroEq cf` at the successor point's coordinates. -/
theorem zeroEq_comp_succ (cf : OCode) (a t : Nat) :
    zeroEq (.comp cf .succ) a t ↔
      zeroEq cf (Nat.pair a t + 1).unpair.1
        (Nat.pair a t + 1).unpair.2 := by
  simp only [zeroEq, eVal]

/-- Succ boundary case split of the shifted point
(`unpair_succ_*`): interior increment, midpoint wrap,
second-part increment, diagonal wrap. -/
theorem zeroEq_comp_succ_cases (cf : OCode) (a t : Nat) :
    zeroEq (.comp cf .succ) a t ↔
      (a + 1 < t → zeroEq cf (a + 1) t)
        ∧ (a + 1 = t → zeroEq cf t 0)
        ∧ (t < a → zeroEq cf a (t + 1))
        ∧ (a = t → zeroEq cf 0 (a + 1)) := by
  rw [zeroEq_comp_succ]
  constructor
  · intro h
    refine ⟨fun h1 => by rw [unpair_succ_fst_lt h1] at h; exact h,
      fun h1 => by rw [unpair_succ_fst_eq_pred h1] at h; exact h,
      fun h1 => by rw [unpair_succ_snd_lt h1] at h; exact h,
      fun h1 => by subst h1; rw [unpair_succ_diag] at h; exact h⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_trichotomy a t with hlt | heq | hgt
    · by_cases h1' : a + 1 = t
      · rw [unpair_succ_fst_eq_pred h1']
        exact h2 h1'
      · have hlt' : a + 1 < t := by omega
        rw [unpair_succ_fst_lt hlt']
        exact h1 hlt'
    · subst heq
      rw [unpair_succ_diag]
      exact h4 rfl
    · rw [unpair_succ_snd_lt hgt]
      exact h3 hgt

#print axioms eVal_pair_zeroEq
#print axioms zeroEq_comp_succ_cases

/-! ## Dependency paths: which coordinates a straight code reads (sqbound_20)

`depB cf p`: the empty value of `cf` can depend on the
coordinate `pathVal p z`. Syntactic over-approximation:
`succ` reads the root (`[]`), `left`/`right` read `[true]`/
`[false]`, `pair` unions, `comp f g` reads what `g` reads
unless `f` is constant (`constB`). Unlike sqbound_08's
`eval_value_determined` (whose hypothesis at `p=[]` forces
`z1=z2`), `eVal_determined_depB` is the usable form: values
agree whenever all depB coordinates agree.
`depB_length_le`: depB paths have length `<= coordDepth cf`.
`pathVal_le`: coordinates are `<= z`. -/

def constB : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => false
  | .right => false
  | .query => true
  | .pair f g => constB f && constB g
  | .comp f g => constB f || constB g
  | .prec _ _ => true
  | .rfind' _ => true

def depB : OCode → List Bool → Bool
  | .zero, _ => false
  | .succ, [] => true
  | .succ, _ :: _ => false
  | .left, [true] => true
  | .left, _ => false
  | .right, [false] => true
  | .right, _ => false
  | .query, _ => false
  | .pair f g, p => depB f p || depB g p
  | .comp f g, p => !constB f && depB g p
  | .prec _ _, _ => false
  | .rfind' _, _ => false

theorem eVal_constB : ∀ (cf : OCode), constB cf = true →
    ∀ z z', eVal cf z = eVal cf z' := by
  intro cf
  induction cf with
  | zero => intro _ z z'; rfl
  | succ => intro hst; simp [constB] at hst
  | left => intro hst; simp [constB] at hst
  | right => intro hst; simp [constB] at hst
  | query => intro _ z z'; rfl
  | pair cf cg ihf ihg =>
    intro hst z z'
    simp only [constB, Bool.and_eq_true] at hst
    simp only [eVal, ihf hst.1 z z', ihg hst.2 z z']
  | comp cf cg ihf ihg =>
    intro hst z z'
    simp only [constB, Bool.or_eq_true] at hst
    cases hst with
    | inl hf =>
      show eVal cf (eVal cg z) = eVal cf (eVal cg z')
      exact ihf hf _ _
    | inr hg =>
      show eVal cf (eVal cg z) = eVal cf (eVal cg z')
      rw [ihg hg z z']
  | prec cf cg _ _ => intro _ z z'; rfl
  | rfind' cf _ => intro _ z z'; rfl

theorem eVal_determined_depB : ∀ (cf : OCode), straightB cf = true →
    ∀ z1 z2, (∀ p, depB cf p = true → pathVal p z1 = pathVal p z2) →
      eVal cf z1 = eVal cf z2 := by
  intro cf
  induction cf with
  | zero => intro _ z1 z2 _; rfl
  | succ =>
    intro _ z1 z2 h
    exact congrArg (· + 1) (h [] rfl)
  | left =>
    intro _ z1 z2 h
    exact h [true] rfl
  | right =>
    intro _ z1 z2 h
    exact h [false] rfl
  | query => intro _ z1 z2 _; rfl
  | pair cf cg ihf ihg =>
    intro hst z1 z2 h
    simp only [straightB, Bool.and_eq_true] at hst
    simp only [eVal]
    rw [ihf hst.1 z1 z2 (fun p hp => h p (by simp [depB, hp])),
      ihg hst.2 z1 z2 (fun p hp => h p (by simp [depB, hp]))]
  | comp cf cg ihf ihg =>
    intro hst z1 z2 h
    simp only [straightB, Bool.and_eq_true] at hst
    by_cases hc : constB cf = true
    · show eVal cf (eVal cg z1) = eVal cf (eVal cg z2)
      exact eVal_constB cf hc _ _
    · have hcf : constB cf = false := by
        cases hcc : constB cf with
        | false => rfl
        | true => exact absurd hcc hc
      have hg : eVal cg z1 = eVal cg z2 :=
        ihg hst.2 z1 z2 (fun p hp => h p (by simp [depB, hcf, hp]))
      show eVal cf (eVal cg z1) = eVal cf (eVal cg z2)
      rw [hg]
  | prec cf cg _ _ => intro hst; simp [straightB] at hst
  | rfind' cf _ => intro hst; simp [straightB] at hst

theorem depB_length_le : ∀ (cf : OCode) (p : List Bool),
    depB cf p = true → p.length ≤ coordDepth cf := by
  intro cf
  induction cf with
  | zero => intro p h; simp [depB] at h
  | succ =>
    intro p h
    cases p with
    | nil => simp [coordDepth]
    | cons b r => simp [depB] at h
  | left =>
    intro p h
    cases p with
    | nil => simp [depB] at h
    | cons b r =>
      cases b with
      | false => simp [depB] at h
      | true =>
        cases r with
        | nil => simp [coordDepth]
        | cons _ _ => simp [depB] at h
  | right =>
    intro p h
    cases p with
    | nil => simp [depB] at h
    | cons b r =>
      cases b with
      | true => simp [depB] at h
      | false =>
        cases r with
        | nil => simp [coordDepth]
        | cons _ _ => simp [depB] at h
  | query => intro p h; simp [depB] at h
  | pair cf cg ihf ihg =>
    intro p h
    simp only [depB, Bool.or_eq_true] at h
    simp only [coordDepth]
    cases h with
    | inl hf => have := ihf p hf; omega
    | inr hg => have := ihg p hg; omega
  | comp cf cg ihf ihg =>
    intro p h
    simp only [depB, Bool.and_eq_true] at h
    have hle := ihg p h.2
    simp only [coordDepth]
    omega
  | prec cf cg _ _ => intro p h; simp [depB] at h
  | rfind' cf _ => intro p h; simp [depB] at h

theorem pathVal_le : ∀ (p : List Bool) (z : Nat), pathVal p z ≤ z := by
  intro p
  induction p with
  | nil => intro z; exact le_rfl
  | cons b r ih =>
    intro z
    cases b with
    | false =>
      have h1 : z.unpair.2 ≤ z := by
        have h := snd_le_pair z.unpair.1 z.unpair.2
        rwa [Nat.pair_unpair] at h
      exact le_trans (ih z.unpair.2) h1
    | true =>
      have h1 : z.unpair.1 ≤ z := by
        have h := fst_le_pair z.unpair.1 z.unpair.2
        rwa [Nat.pair_unpair] at h
      exact le_trans (ih z.unpair.1) h1

#print axioms eVal_constB
#print axioms eVal_determined_depB
#print axioms depB_length_le
#print axioms pathVal_le

/-! ## Coordinate-tree prescription (sqbound_20)

`buildCoord d F` builds the value whose depth-`d` coordinate
tree is prescribed by `F` (children of node `p` are
`p++[true]`, `p++[false]`). `coordConsistent d F` is the
tree-consistency of the assignment; `pathVal · z` is
consistent for every `z` (`pathVal_consistent_point`, via
`pathVal_append`). `buildCoord_spec`: under consistency,
`pathVal q (buildCoord d F) = F q` for `|q|<=d`.
`buildCoord_spec_ne`: the same for nonempty paths under
consistency only at nonempty nodes (root value free — the
form used by the preservation theorem below).
`buildCoord_add_one_le`: tower bound from frontier values. -/

def buildCoord : Nat → (List Bool → Nat) → Nat
  | 0, F => F []
  | d + 1, F =>
      Nat.pair (buildCoord d (fun q => F (true :: q)))
        (buildCoord d (fun q => F (false :: q)))

def coordConsistent (d : Nat) (F : List Bool → Nat) : Prop :=
  ∀ p, p.length < d →
    F p = Nat.pair (F (p ++ [true])) (F (p ++ [false]))

theorem pathVal_append : ∀ (p : List Bool) (b : Bool) (z : Nat),
    pathVal (p ++ [b]) z = pathVal [b] (pathVal p z) := by
  intro p
  induction p with
  | nil => intro b z; cases b <;> rfl
  | cons c p ih =>
    intro b z
    cases b <;> cases c <;> simp [pathVal, ih]

theorem pathVal_consistent_point (z : Nat) (d : Nat) :
    coordConsistent d (fun p => pathVal p z) := by
  intro p _
  have h1 : pathVal (p ++ [true]) z = (pathVal p z).unpair.1 :=
    pathVal_append p true z
  have h2 : pathVal (p ++ [false]) z = (pathVal p z).unpair.2 :=
    pathVal_append p false z
  calc pathVal p z
      = Nat.pair (pathVal p z).unpair.1 (pathVal p z).unpair.2 :=
        (Nat.pair_unpair _).symm
    _ = Nat.pair (pathVal (p ++ [true]) z) (pathVal (p ++ [false]) z) := by
        rw [h1, h2]

theorem buildCoord_spec : ∀ (d : Nat) (F : List Bool → Nat),
    coordConsistent d F → ∀ q, q.length ≤ d →
      pathVal q (buildCoord d F) = F q := by
  intro d
  induction d with
  | zero =>
    intro F _ q hq
    cases q with
    | nil => rfl
    | cons b r => simp at hq
  | succ d ih =>
    intro F hc q hq
    have hcons_t : coordConsistent d (fun q => F (true :: q)) :=
      fun p hp => hc (true :: p) (by
        simp only [List.length_cons]; omega)
    have hcons_f : coordConsistent d (fun q => F (false :: q)) :=
      fun p hp => hc (false :: p) (by
        simp only [List.length_cons]; omega)
    cases q with
    | nil =>
      have ht : buildCoord d (fun q => F (true :: q)) = F [true] :=
        ih _ hcons_t [] (Nat.zero_le _)
      have hf : buildCoord d (fun q => F (false :: q)) = F [false] :=
        ih _ hcons_f [] (Nat.zero_le _)
      show buildCoord (d + 1) F = F []
      simp only [buildCoord]
      rw [ht, hf]
      exact (hc [] (by simp)).symm
    | cons b q' =>
      cases b with
      | false =>
        simp only [buildCoord, pathVal, Nat.unpair_pair]
        exact ih _ hcons_f q' (by
          simp only [List.length_cons] at hq; omega)
      | true =>
        simp only [buildCoord, pathVal, Nat.unpair_pair]
        exact ih _ hcons_t q' (by
          simp only [List.length_cons] at hq; omega)

theorem buildCoord_spec_ne : ∀ (d : Nat) (F : List Bool → Nat),
    (∀ p, 0 < p.length → p.length < d →
      F p = Nat.pair (F (p ++ [true])) (F (p ++ [false]))) →
    ∀ q, 0 < q.length → q.length ≤ d →
      pathVal q (buildCoord d F) = F q := by
  intro d
  induction d with
  | zero =>
    intro F _ q h0 hq
    exfalso
    omega
  | succ d ih =>
    intro F hc q h0 hq
    cases q with
    | nil => simp at h0
    | cons b q' =>
      cases b with
      | false =>
        simp only [buildCoord, pathVal, Nat.unpair_pair]
        cases q' with
        | nil =>
          have hcons : coordConsistent d (fun q => F (false :: q)) :=
            fun p hp => hc (false :: p) (by simp) (by
              simp only [List.length_cons]; omega)
          have hEq : buildCoord d (fun q => F (false :: q)) = F [false] :=
            buildCoord_spec d _ hcons [] (Nat.zero_le _)
          exact hEq
        | cons b2 q'' =>
          have hcons : ∀ p, 0 < p.length → p.length < d →
              (fun q => F (false :: q)) p
                = Nat.pair ((fun q => F (false :: q)) (p ++ [true]))
                    ((fun q => F (false :: q)) (p ++ [false])) :=
            fun p hp0 hp => hc (false :: p) (by simp)
              (by simp only [List.length_cons]; omega)
          exact ih _ hcons (b2 :: q'') (by simp) (by
            simp only [List.length_cons] at hq ⊢; omega)
      | true =>
        simp only [buildCoord, pathVal, Nat.unpair_pair]
        cases q' with
        | nil =>
          have hcons : coordConsistent d (fun q => F (true :: q)) :=
            fun p hp => hc (true :: p) (by simp) (by
              simp only [List.length_cons]; omega)
          have hEq : buildCoord d (fun q => F (true :: q)) = F [true] :=
            buildCoord_spec d _ hcons [] (Nat.zero_le _)
          exact hEq
        | cons b2 q'' =>
          have hcons : ∀ p, 0 < p.length → p.length < d →
              (fun q => F (true :: q)) p
                = Nat.pair ((fun q => F (true :: q)) (p ++ [true]))
                    ((fun q => F (true :: q)) (p ++ [false])) :=
            fun p hp0 hp => hc (true :: p) (by simp)
              (by simp only [List.length_cons]; omega)
          exact ih _ hcons (b2 :: q'') (by simp) (by
            simp only [List.length_cons] at hq ⊢; omega)

theorem buildCoord_add_one_le : ∀ (d : Nat) (F : List Bool → Nat)
    (M : Nat), (∀ p, p.length ≤ d → F p ≤ M) →
    buildCoord d F + 1 ≤ (M + 2) ^ (2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro F M hM
    have h0 := hM [] (by simp)
    show F [] + 1 ≤ (M + 2) ^ (1 : Nat)
    simp only [pow_one]
    omega
  | succ d ih =>
    intro F M hM
    have h1 := ih (fun q => F (true :: q)) M (fun p hp =>
      hM (true :: p) (by simp only [List.length_cons]; omega))
    have h2 := ih (fun q => F (false :: q)) M (fun p hp =>
      hM (false :: p) (by simp only [List.length_cons]; omega))
    have hmax : max (buildCoord d (fun q => F (true :: q)))
        (buildCoord d (fun q => F (false :: q))) + 1
        ≤ (M + 2) ^ (2 ^ d) := by omega
    have hp1 := pair_add_one_le (buildCoord d (fun q => F (true :: q)))
      (buildCoord d (fun q => F (false :: q)))
    have hpow : (max (buildCoord d (fun q => F (true :: q)))
        (buildCoord d (fun q => F (false :: q))) + 1) ^ 2
        ≤ (M + 2) ^ (2 ^ (d + 1)) := by
      calc (max (buildCoord d (fun q => F (true :: q)))
            (buildCoord d (fun q => F (false :: q))) + 1) ^ 2
          ≤ ((M + 2) ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left hmax 2
        _ = (M + 2) ^ (2 ^ (d + 1)) := by rw [← pow_mul, ← pow_succ]
    simp only [buildCoord]
    omega

#print axioms pathVal_consistent_point
#print axioms buildCoord_spec
#print axioms buildCoord_spec_ne
#print axioms buildCoord_add_one_le

/-! ## Root-free preservation (sqbound_20)

Preservation form of compat-realisation: if neither
component reads the root coordinate `[]` nor the
second-coordinate root `[false]` (`depB` hypotheses), then
from a simultaneous hit at `pair a t0` the rebuilt index
`t' = buildCoord D F'` (`F' p = pathVal p t0` for nonempty
`p`, `F' [] = m`) is again a simultaneous hit, with
`t' <= (max m t0 + 2)^(2^D)`, `D = max coordDepth + 1`.
The bound depends on the given hit `t0` (frontier values
are `t0`'s coordinates), so this is **not** a `HitBound2`
`Phi(a,m)`; solving frontier values from the zero equations
(fresh values, as in `hitBound2_comp_pathCode`) is the
remaining compat-realisation step for general pairs. -/

theorem pair_preserve_hit_of_rootfree {cf1 cf2 : OCode}
    (h1 : straightB cf1 = true) (h2 : straightB cf2 = true)
    (hd1 : depB cf1 [] = false) (hd2 : depB cf2 [] = false)
    (hd1f : depB cf1 [false] = false) (hd2f : depB cf2 [false] = false)
    (a m t0 : Nat)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', eVal cf1 (Nat.pair a t') = 0 ∧ eVal cf2 (Nat.pair a t') = 0
      ∧ t' ≤ (max m t0 + 2)
          ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2) + 1)) := by
  set D := max (coordDepth cf1) (coordDepth cf2) + 1 with hDdef
  set F' : List Bool → Nat :=
    fun p => if p = [] then m else pathVal p t0 with hF'def
  have hF : ∀ p, p ≠ [] → F' p = pathVal p t0 := by
    intro p hp
    simp [hF'def, hp]
  have hcons : ∀ p, 0 < p.length → p.length < D →
      F' p = Nat.pair (F' (p ++ [true])) (F' (p ++ [false])) := by
    intro p hp0 hpD
    have hpne : p ≠ [] := by
      cases p with
      | nil => simp at hp0
      | cons b r => simp
    rw [hF p hpne, hF (p ++ [true]) (by
      cases p with
      | nil => simp at hp0
      | cons b r => simp),
      hF (p ++ [false]) (by
      cases p with
      | nil => simp at hp0
      | cons b r => simp)]
    exact pathVal_consistent_point t0 D p hpD
  have hspec : ∀ q, 0 < q.length → q.length ≤ D →
      pathVal q (buildCoord D F') = pathVal q t0 := by
    intro q hq0 hqD
    have h := buildCoord_spec_ne D F' hcons q hq0 hqD
    rw [h]
    exact hF q (by
      cases q with
      | nil => simp at hq0
      | cons b r => simp)
  have hdet1 : eVal cf1 (Nat.pair a (buildCoord D F'))
      = eVal cf1 (Nat.pair a t0) := by
    apply eVal_determined_depB cf1 h1
    intro p hp
    cases p with
    | nil =>
      rw [hd1] at hp
      simp at hp
    | cons b p' =>
      cases b with
      | true =>
        simp only [pathVal, Nat.unpair_pair]
      | false =>
        cases p' with
        | nil =>
          rw [hd1f] at hp
          simp at hp
        | cons b2 p'' =>
          have hle := depB_length_le cf1 (false :: b2 :: p'') hp
          simp only [pathVal, Nat.unpair_pair]
          exact hspec (b2 :: p'') (by simp) (by
            simp only [List.length_cons] at hle ⊢
            omega)
  have hdet2 : eVal cf2 (Nat.pair a (buildCoord D F'))
      = eVal cf2 (Nat.pair a t0) := by
    apply eVal_determined_depB cf2 h2
    intro p hp
    cases p with
    | nil =>
      rw [hd2] at hp
      simp at hp
    | cons b p' =>
      cases b with
      | true =>
        simp only [pathVal, Nat.unpair_pair]
      | false =>
        cases p' with
        | nil =>
          rw [hd2f] at hp
          simp at hp
        | cons b2 p'' =>
          have hle := depB_length_le cf2 (false :: b2 :: p'') hp
          simp only [pathVal, Nat.unpair_pair]
          exact hspec (b2 :: p'') (by simp) (by
            simp only [List.length_cons] at hle ⊢
            omega)
  refine ⟨buildCoord D F', hdet1.trans hz1, hdet2.trans hz2, ?_⟩
  have hb := buildCoord_add_one_le D F' (max m t0) (by
    intro p _
    by_cases hp0 : p = []
    · subst hp0
      show F' [] ≤ max m t0
      simp only [hF'def]
      exact le_max_left _ _
    · rw [hF p hp0]
      exact le_trans (pathVal_le p t0) (le_max_right _ _))
  omega

#print axioms pair_preserve_hit_of_rootfree

/-! ## Comp with fstOnly inner, rfind'-pair tmCost bound (sqbound_21)

ZOOM (loop sqbound_21): frontier-solving stratum.
`hitBound2_comp_fstOnly_inner`: if the inner code `cg` is
fstOnly, `comp cf cg` at `pair a t` is independent of `t`
(the inner value depends only on `a`), so any hit gives the
hit at `m` itself — `Phi = m` for arbitrary outer `cf`
(succ-outer included). `rfind'_pair_tmCost_le_of_guards`:
for a straight pair predicate with a `HitBound2` bound
`Phi` and per-step fuel guards, a successful `rfind'`
search has queries `<= (Phi a m - m + 1) * codeSize (pair
...)` (first hit `V <= Phi a m` via `Nat.find`, per-step
counts by the exact straight bound, `phiSum` bound); with
no simultaneous hit the search is `none` with `0` queries
(`rfind'_pair_none_of_no_hit`, via sqbound_14
`rfind'_none_of_forall_ne` + `eVal_eq_of_eval`). Together:
the min-form — bound when compat hit exists, fuel/none
term otherwise. Guard discharge at clock reps is the
`L<=1` path-pair instantiation below (S3). -/

theorem hitBound2_comp_fstOnly_inner {cf cg : OCode}
    (hg : fstOnlyB cg = true) :
    HitBound2 (fun a t => eVal (.comp cf cg) (Nat.pair a t) = 0)
      (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  refine ⟨m, le_rfl, le_rfl, ?_⟩
  show eVal cf (eVal cg (Nat.pair a m)) = 0
  rw [eVal_fstOnlyB_indep cg hg a m t0]
  exact h0

theorem phiSum_le_of_forall_le : ∀ (phi : Nat → Nat) (C m d : Nat),
    (∀ j, m ≤ j → j ≤ m + d → phi j ≤ C) →
    phiSum phi m d ≤ (d + 1) * C := by
  intro phi C m d
  induction d generalizing m with
  | zero =>
    intro h
    simp only [phiSum]
    have h0 := h m le_rfl (by omega)
    omega
  | succ d ih =>
    intro h
    simp only [phiSum]
    have h0 := h m le_rfl (by omega)
    have hrec := ih (m + 1) (fun j hj1 hj2 => h j (by omega) (by omega))
    calc phi m + phiSum phi (m + 1) d
        ≤ C + (d + 1) * C := Nat.add_le_add h0 hrec
      _ = (d + 2) * C := by ring

/-- No simultaneous hit above `m0`: the `rfind'` search on
the pair predicate never succeeds (disjoint case). -/
theorem rfind'_pair_none_of_no_hit {cf1 cf2 : OCode}
    (h1 : straightB cf1 = true) (h2 : straightB cf2 = true)
    (a m0 : Nat)
    (hno : ∀ t, m0 ≤ t →
      eVal (.pair cf1 cf2) (Nat.pair a t) ≠ 0) :
    ∀ (f t : Nat), m0 ≤ t →
      OEvalnQ (fun _ => false) f
        (.rfind' (.pair cf1 cf2)) (Nat.pair a t) = none := by
  have hst : straightB (.pair cf1 cf2) = true := by
    simp [straightB, h1, h2]
  apply rfind'_none_of_forall_ne _ a m0 _ 
  intro g t y q ht hev
  have hy := eVal_eq_of_eval _ hst g (Nat.pair a t) y q hev
  rw [hy]
  exact hno t ht

/-- Successful `rfind'` pair search under a `HitBound2`
bound and per-step guards: queries bounded by
`(Phi a m - m + 1) * codeSize (pair ...)` (first hit via
`Nat.find`, per-step evals at the exact decreasing fuels). -/
theorem rfind'_pair_tmCost_le_of_guards {cf1 cf2 : OCode}
    (h1 : straightB cf1 = true) (h2 : straightB cf2 = true)
    {Φ : Nat → Nat → Nat}
    (HΦ : HitBound2 (fun a t =>
      eVal (.pair cf1 cf2) (Nat.pair a t) = 0) Φ)
    (a m f : Nat)
    (hpair : ∀ j, m ≤ j → j ≤ Φ a m →
      Nat.pair a j ≤ f - (j - m) - 1)
    (hguard : ∀ j, m ≤ j → j ≤ Φ a m →
      ∃ y q, OEvalnQ (fun _ => false) (f - (j - m))
          (.pair cf1 cf2) (Nat.pair a j) = some (y, q)
        ∧ y = eVal (.pair cf1 cf2) (Nat.pair a j)
        ∧ q ≤ codeSize (.pair cf1 cf2))
    (hHit : ∃ t, m ≤ t ∧
      eVal (.pair cf1 cf2) (Nat.pair a t) = 0) :
    ∃ q, tmCost (fun _ => false) f (.rfind' (.pair cf1 cf2))
        (Nat.pair a m) = (f, q)
      ∧ q ≤ (Φ a m - m + 1) * codeSize (.pair cf1 cf2) := by
  classical
  have hex1 : ∃ j, m ≤ j ∧
      eVal (.pair cf1 cf2) (Nat.pair a j) = 0 := hHit
  set V := Nat.find hex1 with hVdef
  have hVspec := Nat.find_spec hex1
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := HΦ a m hHit
  have hVle : V ≤ Φ a m := by
    have hle : V ≤ t' :=
      Nat.find_min' hex1 ⟨le_trans ht'1 (by omega), ht'3⟩
    omega
  have hfirst : ∀ j, m ≤ j → j < V →
      eVal (.pair cf1 cf2) (Nat.pair a j) ≠ 0 := by
    intro j hj1 hj2 hj0
    have hle : V ≤ j := Nat.find_min' hex1 ⟨hj1, hj0⟩
    omega
  have hstep : ∀ j, m ≤ j → j ≤ V →
      ∃ y q, OEvalnQ (fun _ => false) (f - (j - m))
          (.pair cf1 cf2) (Nat.pair a j) = some (y, q)
        ∧ y = eVal (.pair cf1 cf2) (Nat.pair a j)
        ∧ q ≤ codeSize (.pair cf1 cf2) :=
    fun j hj1 hj2 => hguard j hj1 (le_trans hj2 hVle)
  have hstep2 : ∀ j, ∃ y q, m ≤ j → j ≤ V →
      OEvalnQ (fun _ => false) (f - (j - m))
          (.pair cf1 cf2) (Nat.pair a j) = some (y, q)
        ∧ y = eVal (.pair cf1 cf2) (Nat.pair a j)
        ∧ q ≤ codeSize (.pair cf1 cf2) := by
    intro j
    by_cases hj : m ≤ j ∧ j ≤ V
    · obtain ⟨yy, qq, hyy⟩ := hstep j hj.1 hj.2
      exact ⟨yy, qq, fun _ _ => hyy⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose y q hq using hstep2
  have heval := rfind'_abstract_eval (cf := .pair cf1 cf2) (a := a)
    (V := V) (v := y) (q := q) (V - m) m f (by omega)
    (fun j hj1 hj2 => hpair j hj1 (le_trans hj2 hVle))
    (fun j hj1 hj2 => (hq j hj1 hj2).1)
    (fun j hj1 hj2 => by
      rw [(hq j hj1 (by omega : j ≤ V)).2.1]
      exact hfirst j hj1 hj2)
    (by rw [(hq V hVspec.1 le_rfl).2.1]; exact hVspec.2)
  refine ⟨phiSum q m (V - m), by simp [tmCost, heval], ?_⟩
  have hphi := phiSum_le_of_forall_le q (codeSize (.pair cf1 cf2)) m (V - m)
    (fun j hj1 hj2 => (hq j hj1 (by omega)).2.2)
  have hle : V - m + 1 ≤ Φ a m - m + 1 := by omega
  calc phiSum q m (V - m)
      ≤ (V - m + 1) * codeSize (.pair cf1 cf2) := hphi
    _ ≤ (Φ a m - m + 1) * codeSize (.pair cf1 cf2) :=
        Nat.mul_le_mul_right _ hle

#print axioms hitBound2_comp_fstOnly_inner
#print axioms phiSum_le_of_forall_le
#print axioms rfind'_pair_none_of_no_hit

theorem codeSize_pathCode : ∀ p : List Bool,
    codeSize (pathCode p) = 2 * p.length + 3 := by
  intro p
  induction p with
  | nil => simp [pathCode, pathIdCode, codeSize]
  | cons b r ih =>
    cases b <;> simp only [pathCode, codeSize, ih, List.length_cons] <;> omega

/-- `L<=1` path-pair gap at `clockSq1`: for `|p|+|q|<=1` and
`m>=8`, the first component path value at `pair 1 t`
(`t>=m`) is never `0` (empty path: `pair 1 t`; `[true]`: `1`;
`[false]`: `t>=8`), so the pair search never succeeds and
empty queries are `0`, below the sq1 gadget. -/
theorem sq1_pathpair_L1_gap {p q : List Bool}
    (hL : p.length + q.length ≤ 1) (m : Nat) (hm : 8 ≤ m) :
    ∃ qq, tmCost (fun _ => false)
        ((m * m + 2 * (p.length + q.length) + 10) ^ 2)
        (.rfind' (.pair (pathCode p) (pathCode q))) (Nat.pair 1 m)
        = ((m * m + 2 * (p.length + q.length) + 10) ^ 2, qq)
      ∧ qq < (m * m + 2 * (p.length + q.length) + 8)
          * (m * m + 2 * (p.length + q.length) + 9) / 2 + 1
      ∧ clockSq1 (.rfind' (.pair (pathCode p) (pathCode q)),
          Nat.pair 1 m)
        = (m * m + 2 * (p.length + q.length) + 10) ^ 2 := by
  have hpath_ne : ∀ t, m ≤ t → pathVal p (Nat.pair 1 t) ≠ 0 := by
    intro t ht hcon
    cases p with
    | nil =>
      have h1 : (1 : Nat) = 0 := (pair_eq_zero_iff.mp hcon).1
      exact one_ne_zero h1
    | cons b r =>
      cases r with
      | nil =>
        cases b with
        | false =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          omega
        | true =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          exact one_ne_zero hcon
      | cons _ _ =>
        simp only [List.length_cons] at hL
        omega
  have hno : ∀ t, m ≤ t →
      eVal (.pair (pathCode p) (pathCode q)) (Nat.pair 1 t) ≠ 0 := by
    intro t ht hcon
    exact hpath_ne t ht ((eVal_pair_pathCode_iff p q _).mp hcon).1
  have hnone := rfind'_pair_none_of_no_hit (straightB_pathCode p)
    (straightB_pathCode q) 1 m hno
    ((m * m + 2 * (p.length + q.length) + 10) ^ 2) m le_rfl
  refine ⟨0, by simp [tmCost, hnone], by omega, ?_⟩
  show (codeSize (.rfind' (.pair (pathCode p) (pathCode q)))
    + Nat.pair 1 m + 1) ^ 2
    = (m * m + 2 * (p.length + q.length) + 10) ^ 2
  rw [pair_one_eq (by omega : 2 ≤ m)]
  congr 1
  simp only [codeSize, codeSize_pathCode]
  ring

/-- `L<=1` path-pair gap at `clockSq0` (same no-hit argument). -/
theorem sq0_pathpair_L1_gap {p q : List Bool}
    (hL : p.length + q.length ≤ 1) (m : Nat) (hm : 8 ≤ m) :
    ∃ qq, tmCost (fun _ => false)
        ((m * m + 2 * (p.length + q.length) + 9) ^ 2)
        (.rfind' (.pair (pathCode p) (pathCode q))) (Nat.pair 1 m)
        = ((m * m + 2 * (p.length + q.length) + 9) ^ 2, qq)
      ∧ qq < (m * m + 2 * (p.length + q.length) + 6)
          * (m * m + 2 * (p.length + q.length) + 7) / 2 + 1
      ∧ clockSq0 (.rfind' (.pair (pathCode p) (pathCode q)),
          Nat.pair 1 m)
        = (m * m + 2 * (p.length + q.length) + 9) ^ 2 := by
  have hpath_ne : ∀ t, m ≤ t → pathVal p (Nat.pair 1 t) ≠ 0 := by
    intro t ht hcon
    cases p with
    | nil =>
      have h1 : (1 : Nat) = 0 := (pair_eq_zero_iff.mp hcon).1
      exact one_ne_zero h1
    | cons b r =>
      cases r with
      | nil =>
        cases b with
        | false =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          omega
        | true =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          exact one_ne_zero hcon
      | cons _ _ =>
        simp only [List.length_cons] at hL
        omega
  have hno : ∀ t, m ≤ t →
      eVal (.pair (pathCode p) (pathCode q)) (Nat.pair 1 t) ≠ 0 := by
    intro t ht hcon
    exact hpath_ne t ht ((eVal_pair_pathCode_iff p q _).mp hcon).1
  have hnone := rfind'_pair_none_of_no_hit (straightB_pathCode p)
    (straightB_pathCode q) 1 m hno
    ((m * m + 2 * (p.length + q.length) + 9) ^ 2) m le_rfl
  refine ⟨0, by simp [tmCost, hnone], by omega, ?_⟩
  show (codeSize (.rfind' (.pair (pathCode p) (pathCode q)))
    + Nat.pair 1 m) ^ 2
    = (m * m + 2 * (p.length + q.length) + 9) ^ 2
  rw [pair_one_eq (by omega : 2 ≤ m)]
  congr 1
  simp only [codeSize, codeSize_pathCode]
  ring

#print axioms codeSize_pathCode
#print axioms sq1_pathpair_L1_gap
#print axioms sq0_pathpair_L1_gap

/-! ## depB paths have length <= 1; semantic fstOnly (sqbound_22)

ZOOM frontier stratum. The sqbound_20 `depB` is coarse:
`comp` strips to the inner code, so by induction every
depB path has length `<= 1` (`depB_length_le_one`). Hence
sqbound_20's root-free hypotheses (`depB cf [] = false`,
`depB cf [false] = false`) force semantic `t`-independence:
all depB paths of a straight `cf` lie in `{[true]}`, so
`eVal_determined_depB` gives `eVal cf (pair a t)` independent
of `t` — strictly generalising syntactic `fstOnlyB`
(sqbound_19; e.g. `comp zero right` qualifies semantically).
Corollaries: `hitBound2_of_depB_rootfree` (`Phi = m`) and
pair transfer with the same `Phi` either side. The sqbound_20
preservation theorem under the same hypotheses is thereby
subsumed (its rebuild bound `(max m t0+2)^(2^D)` improves to
`Phi = m`); frontier-value solving for genuinely
depth-`>=2` coordinates needs a refined depB (comp-stripping
loses depth: `comp right right` reads `[false,false]`, depB
records only `[false]`) — recorded as the exact remaining
term in loop_sqbound_22. -/

theorem depB_length_le_one : ∀ (cf : OCode) (p : List Bool),
    depB cf p = true → p.length ≤ 1 := by
  intro cf
  induction cf with
  | zero => intro p h; simp [depB] at h
  | succ =>
    intro p h
    cases p with
    | nil => simp
    | cons b r => simp [depB] at h
  | left =>
    intro p h
    cases p with
    | nil => simp [depB] at h
    | cons b r =>
      cases b with
      | false => simp [depB] at h
      | true =>
        cases r with
        | nil => simp
        | cons _ _ => simp [depB] at h
  | right =>
    intro p h
    cases p with
    | nil => simp [depB] at h
    | cons b r =>
      cases b with
      | true => simp [depB] at h
      | false =>
        cases r with
        | nil => simp
        | cons _ _ => simp [depB] at h
  | query => intro p h; simp [depB] at h
  | pair cf cg ihf ihg =>
    intro p h
    simp only [depB, Bool.or_eq_true] at h
    cases h with
    | inl hf => exact ihf p hf
    | inr hg => exact ihg p hg
  | comp cf cg ihf ihg =>
    intro p h
    simp only [depB, Bool.and_eq_true] at h
    exact ihg p h.2
  | prec cf cg _ _ => intro p h; simp [depB] at h
  | rfind' cf _ => intro p h; simp [depB] at h

theorem eVal_indep_of_depB_rootfree {cf : OCode}
    (hst : straightB cf = true) (hd0 : depB cf [] = false)
    (hd1 : depB cf [false] = false) :
    ∀ (a t t' : Nat),
      eVal cf (Nat.pair a t) = eVal cf (Nat.pair a t') := by
  intro a t t'
  apply eVal_determined_depB cf hst
  intro p hp
  have hlen := depB_length_le_one cf p hp
  cases p with
  | nil =>
    rw [hd0] at hp
    simp at hp
  | cons b r =>
    cases b with
    | true =>
      cases r with
      | nil => simp [pathVal]
      | cons _ _ =>
        simp only [List.length_cons] at hlen
        omega
    | false =>
      cases r with
      | nil =>
        rw [hd1] at hp
        simp at hp
      | cons _ _ =>
        simp only [List.length_cons] at hlen
        omega

theorem hitBound2_of_depB_rootfree {cf : OCode}
    (hst : straightB cf = true) (hd0 : depB cf [] = false)
    (hd1 : depB cf [false] = false) :
    HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  exact ⟨m, le_rfl, le_rfl,
    (eVal_indep_of_depB_rootfree hst hd0 hd1 a m t0).trans h0⟩

theorem hitBound2_pair_depB_rootfree_right {cf cg : OCode}
    (hcg_st : straightB cg = true) (hd0 : depB cg [] = false)
    (hd1 : depB cg [false] = false) {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal cg (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.1⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨ht'3, ?_⟩
  exact (eVal_indep_of_depB_rootfree hcg_st hd0 hd1 a t' t0).trans hboth.2

theorem hitBound2_pair_depB_rootfree_left {cf cg : OCode}
    (hcf_st : straightB cf = true) (hd0 : depB cf [] = false)
    (hd1 : depB cf [false] = false) {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cg (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal cg (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.2⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨?_, ht'3⟩
  exact (eVal_indep_of_depB_rootfree hcf_st hd0 hd1 a t' t0).trans hboth.1

#print axioms depB_length_le_one
#print axioms eVal_indep_of_depB_rootfree
#print axioms hitBound2_of_depB_rootfree
#print axioms hitBound2_pair_depB_rootfree_right
#print axioms hitBound2_pair_depB_rootfree_left

/-! ## L<=3 path-pair clock gap by min-component no-hit (sqbound_22)

Extension of sqbound_21 S3: for `|p|+|q|<=3` one component
has length `<=1` (pigeonhole), and that component's path
value at `pair 1 t` (`t>=m>=8`) is never `0`, so the pair
search never succeeds: queries `0`, below gadget, both
clocks. Trivial-family GAP only (no-hit), as sqbound_21. -/

theorem sq1_pathpair_L3_gap {p q : List Bool}
    (hL : p.length + q.length ≤ 3) (m : Nat) (hm : 8 ≤ m) :
    ∃ qq, tmCost (fun _ => false)
        ((m * m + 2 * (p.length + q.length) + 10) ^ 2)
        (.rfind' (.pair (pathCode p) (pathCode q))) (Nat.pair 1 m)
        = ((m * m + 2 * (p.length + q.length) + 10) ^ 2, qq)
      ∧ qq < (m * m + 2 * (p.length + q.length) + 8)
          * (m * m + 2 * (p.length + q.length) + 9) / 2 + 1
      ∧ clockSq1 (.rfind' (.pair (pathCode p) (pathCode q)),
          Nat.pair 1 m)
        = (m * m + 2 * (p.length + q.length) + 10) ^ 2 := by
  have hpath_ne : ∀ (r : List Bool), r.length ≤ 1 →
      ∀ t, m ≤ t → pathVal r (Nat.pair 1 t) ≠ 0 := by
    intro r hr t ht hcon
    cases r with
    | nil =>
      have h1 : (1 : Nat) = 0 := (pair_eq_zero_iff.mp hcon).1
      exact one_ne_zero h1
    | cons b r' =>
      cases r' with
      | nil =>
        cases b with
        | false =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          omega
        | true =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          exact one_ne_zero hcon
      | cons _ _ =>
        simp only [List.length_cons] at hr
        omega
  have hno : ∀ t, m ≤ t →
      eVal (.pair (pathCode p) (pathCode q)) (Nat.pair 1 t) ≠ 0 := by
    intro t ht hcon
    obtain ⟨hp0, hq0⟩ := (eVal_pair_pathCode_iff p q _).mp hcon
    by_cases hp : p.length ≤ 1
    · exact hpath_ne p hp t ht hp0
    · have hq1 : q.length ≤ 1 := by omega
      exact hpath_ne q hq1 t ht hq0
  have hnone := rfind'_pair_none_of_no_hit (straightB_pathCode p)
    (straightB_pathCode q) 1 m hno
    ((m * m + 2 * (p.length + q.length) + 10) ^ 2) m le_rfl
  refine ⟨0, by simp [tmCost, hnone], by omega, ?_⟩
  show (codeSize (.rfind' (.pair (pathCode p) (pathCode q)))
    + Nat.pair 1 m + 1) ^ 2
    = (m * m + 2 * (p.length + q.length) + 10) ^ 2
  rw [pair_one_eq (by omega : 2 ≤ m)]
  congr 1
  simp only [codeSize, codeSize_pathCode]
  ring

theorem sq0_pathpair_L3_gap {p q : List Bool}
    (hL : p.length + q.length ≤ 3) (m : Nat) (hm : 8 ≤ m) :
    ∃ qq, tmCost (fun _ => false)
        ((m * m + 2 * (p.length + q.length) + 9) ^ 2)
        (.rfind' (.pair (pathCode p) (pathCode q))) (Nat.pair 1 m)
        = ((m * m + 2 * (p.length + q.length) + 9) ^ 2, qq)
      ∧ qq < (m * m + 2 * (p.length + q.length) + 6)
          * (m * m + 2 * (p.length + q.length) + 7) / 2 + 1
      ∧ clockSq0 (.rfind' (.pair (pathCode p) (pathCode q)),
          Nat.pair 1 m)
        = (m * m + 2 * (p.length + q.length) + 9) ^ 2 := by
  have hpath_ne : ∀ (r : List Bool), r.length ≤ 1 →
      ∀ t, m ≤ t → pathVal r (Nat.pair 1 t) ≠ 0 := by
    intro r hr t ht hcon
    cases r with
    | nil =>
      have h1 : (1 : Nat) = 0 := (pair_eq_zero_iff.mp hcon).1
      exact one_ne_zero h1
    | cons b r' =>
      cases r' with
      | nil =>
        cases b with
        | false =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          omega
        | true =>
          simp only [pathVal, Nat.unpair_pair] at hcon
          exact one_ne_zero hcon
      | cons _ _ =>
        simp only [List.length_cons] at hr
        omega
  have hno : ∀ t, m ≤ t →
      eVal (.pair (pathCode p) (pathCode q)) (Nat.pair 1 t) ≠ 0 := by
    intro t ht hcon
    obtain ⟨hp0, hq0⟩ := (eVal_pair_pathCode_iff p q _).mp hcon
    by_cases hp : p.length ≤ 1
    · exact hpath_ne p hp t ht hp0
    · have hq1 : q.length ≤ 1 := by omega
      exact hpath_ne q hq1 t ht hq0
  have hnone := rfind'_pair_none_of_no_hit (straightB_pathCode p)
    (straightB_pathCode q) 1 m hno
    ((m * m + 2 * (p.length + q.length) + 9) ^ 2) m le_rfl
  refine ⟨0, by simp [tmCost, hnone], by omega, ?_⟩
  show (codeSize (.rfind' (.pair (pathCode p) (pathCode q)))
    + Nat.pair 1 m) ^ 2
    = (m * m + 2 * (p.length + q.length) + 9) ^ 2
  rw [pair_one_eq (by omega : 2 ≤ m)]
  congr 1
  simp only [codeSize, codeSize_pathCode]
  ring

#print axioms sq1_pathpair_L3_gap
#print axioms sq0_pathpair_L3_gap

/-! ## Refined depth-sensitive dependency (sqbound_23)

ZOOM (loop sqbound_23): `depB2` tracks path composition
through comp exactly: `depB2 (comp right right) [false,false]`
and `depB2 (comp left (comp right right)) [false,false,true]`
hold (sqbound_22 coarse depB records only `[false]`).
Naive depPV mutual recursion loops on `comp left g`
(`depB2 (comp left g)` unfolds to itself via depPV `[true]`);
the fix used here is fuel-first mutual definitions
`depPV2f`/`depThroughPVf` (structural on fuel; every
recursive call decreases fuel, including the comp-through
push `comp a b ↦ comp b h` on the inner code). The measure
for soundness is the weight `wgt` (codeSize + compCount):
determination is stated with explicit fuel bounds
`wgt g + |q| <= fuel` (resp. through-form), proved by
fuel induction in the next section. `eVal` is the empty-
oracle value throughout (query/prec/rfind' dummy clauses
are constant there, dependency `false`). -/

def wgt : OCode → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .query => 1
  | .pair f g => 1 + wgt f + wgt g
  | .comp f g => 2 + wgt f + wgt g
  | .prec f g => 1 + wgt f + wgt g
  | .rfind' f => 1 + wgt f

theorem wgt_pos : ∀ cf : OCode, 1 ≤ wgt cf := by
  intro cf
  cases cf <;> simp [wgt] <;> omega

mutual
/-- `depPV2f fuel g q p`: `pathVal q (eVal g z)` depends on
coordinate `pathVal p z` (fuel-first syntactic form). -/
def depPV2f : Nat → OCode → List Bool → List Bool → Bool
  | 0, _, _, _ => false
  | _ + 1, .zero, _, _ => false
  | _ + 1, .query, _, _ => false
  | _ + 1, .succ, [], p => p == []
  | _ + 1, .succ, _ :: _, p => p == [true] || p == [false]
  | _ + 1, .left, q, p => p == (true :: q)
  | _ + 1, .right, q, p => p == (false :: q)
  | f + 1, .pair a b, [], p => depPV2f f a [] p || depPV2f f b [] p
  | f + 1, .pair a b, true :: q, p => depPV2f f a q p
  | f + 1, .pair a b, false :: q, p => depPV2f f b q p
  | f + 1, .comp a b, q, p => depThroughPVf f q a b p
  | _ + 1, .prec _ _, _, _ => false
  | _ + 1, .rfind' _, _, _ => false
termination_by fuel g _ _ => fuel * (wgt g + 1) + wgt g
decreasing_by all_goals (simp only [wgt]; first
  | nlinarith [Nat.zero_le f, Nat.zero_le (wgt a), Nat.zero_le (wgt b),
      Nat.zero_le (wgt h)]
  | nlinarith [Nat.zero_le f, Nat.zero_le (wgt a), Nat.zero_le (wgt b)]
  | nlinarith [Nat.zero_le f, Nat.zero_le (wgt a)]
  | nlinarith [Nat.zero_le f])
/-- `depThroughPVf fuel q f h p`: `pathVal q (eVal f
(eVal h z))` depends on coordinate `pathVal p z`. -/
def depThroughPVf : Nat → List Bool → OCode → OCode → List Bool → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, .zero, _, _ => false
  | _ + 1, _, .query, _, _ => false
  | f + 1, [], .succ, h, p => depPV2f f h [] p
  | f + 1, _ :: _, .succ, h, p =>
      depPV2f f h [true] p || depPV2f f h [false] p
  | f + 1, q, .left, h, p => depPV2f f h (true :: q) p
  | f + 1, q, .right, h, p => depPV2f f h (false :: q) p
  | f + 1, [], .pair a b, h, p =>
      depThroughPVf f [] a h p || depThroughPVf f [] b h p
  | f + 1, true :: q, .pair a b, h, p => depThroughPVf f q a h p
  | f + 1, false :: q, .pair a b, h, p => depThroughPVf f q b h p
  | f + 1, q, .comp a b, h, p => depThroughPVf (f + 1) q a (.comp b h) p
  | _ + 1, _, .prec _ _, _, _ => false
  | _ + 1, _, .rfind' _, _, _ => false
termination_by fuel _ f h _ => fuel * (wgt f + wgt h + 1) + wgt f
decreasing_by all_goals (simp only [wgt]; first
  | nlinarith [Nat.zero_le f, Nat.zero_le (wgt a), Nat.zero_le (wgt b),
      Nat.zero_le (wgt h)]
  | nlinarith [Nat.zero_le f, Nat.zero_le (wgt a), Nat.zero_le (wgt b)]
  | nlinarith [Nat.zero_le f, Nat.zero_le (wgt a)]
  | nlinarith [Nat.zero_le f])
end

/-- Number of `comp` nodes (charged in determination
fuel bounds: comp-through pushes transfer weight between
outer and inner codes). -/
def compCount : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair f g => compCount f + compCount g
  | .comp f g => 1 + compCount f + compCount g
  | .prec f g => compCount f + compCount g
  | .rfind' f => compCount f

/-- Depth-sensitive dependency of the empty value:
`depB2 cf p` at the determination fuel bound
`wgt cf + compCount cf` (proved in the next section). -/
def depB2 (cf : OCode) (p : List Bool) : Bool :=
  depPV2f (wgt cf + compCount cf) cf [] p

theorem depB2_comp_right_right :
    depB2 (.comp .right .right) [false, false] = true := by
  simp [depB2, depPV2f, depThroughPVf, wgt, compCount]

theorem depB2_comp_left_comp_right_right :
    depB2 (.comp .left (.comp .right .right)) [false, false, true]
      = true := by
  simp [depB2, depPV2f, depThroughPVf, wgt, compCount]

/-- Fuel monotonicity of the refined dependency predicates
(mutual, by fuel induction; more fuel only unfolds more). -/
theorem depPV2f_and_depThroughPVf_mono : ∀ fuel : Nat,
    (∀ (g : OCode) (q p : List Bool),
      depPV2f fuel g q p = true → depPV2f (fuel + 1) g q p = true) ∧
    (∀ (q : List Bool) (f h : OCode) (p : List Bool),
      depThroughPVf fuel q f h p = true →
      depThroughPVf (fuel + 1) q f h p = true) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro g q p hh
      simp [depPV2f] at hh
    · intro q f h p hh
      simp [depThroughPVf] at hh
  | succ fuel ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro g q p hh
      cases g with
      | zero => simp [depPV2f] at hh
      | query => simp [depPV2f] at hh
      | succ =>
        cases q <;> simp only [depPV2f] at hh ⊢ <;> exact hh
      | left =>
        simp only [depPV2f] at hh ⊢
        exact hh
      | right =>
        simp only [depPV2f] at hh ⊢
        exact hh
      | pair a b =>
        cases q with
        | nil =>
          simp only [depPV2f] at hh ⊢
          obtain (hf | hg) : _ ∨ _ := by simpa using hh
          · simp [ih1 a [] p hf]
          · simp [ih1 b [] p hg]
        | cons b3 q' =>
          cases b3 with
          | false =>
            simp only [depPV2f] at hh ⊢
            exact ih1 b q' p hh
          | true =>
            simp only [depPV2f] at hh ⊢
            exact ih1 a q' p hh
      | comp a b =>
        simp only [depPV2f] at hh ⊢
        exact ih2 q a b p hh
      | prec a b => simp [depPV2f] at hh
      | rfind' a => simp [depPV2f] at hh
    · intro q f h p
      induction f generalizing q h with
      | zero =>
        intro hh
        simp [depThroughPVf] at hh
      | succ =>
        intro hh
        cases q with
        | nil =>
          simp only [depThroughPVf] at hh ⊢
          exact ih1 h [] p hh
        | cons b q' =>
          simp only [depThroughPVf] at hh ⊢
          obtain (hf | hg) : _ ∨ _ := by simpa using hh
          · simp [ih1 h [true] p hf]
          · simp [ih1 h [false] p hg]
      | left =>
        intro hh
        simp only [depThroughPVf] at hh ⊢
        exact ih1 h (true :: q) p hh
      | right =>
        intro hh
        simp only [depThroughPVf] at hh ⊢
        exact ih1 h (false :: q) p hh
      | query =>
        intro hh
        simp [depThroughPVf] at hh
      | pair f1 f2 ihf1 ihf2 =>
        intro hh
        cases q with
        | nil =>
          simp only [depThroughPVf] at hh ⊢
          obtain (hf | hg) : _ ∨ _ := by simpa using hh
          · simp [ih2 [] f1 h p hf]
          · simp [ih2 [] f2 h p hg]
        | cons b q' =>
          cases b with
          | false =>
            simp only [depThroughPVf] at hh ⊢
            exact ih2 q' f2 h p hh
          | true =>
            simp only [depThroughPVf] at hh ⊢
            exact ih2 q' f1 h p hh
      | comp f1 f2 ihf1 ihf2 =>
        intro hh
        simp only [depThroughPVf] at hh ⊢
        exact ihf1 q (.comp f2 h) hh
      | prec f1 f2 _ _ =>
        intro hh
        simp [depThroughPVf] at hh
      | rfind' f _ =>
        intro hh
        simp [depThroughPVf] at hh

/-- Determination for the refined dependency predicate
(mutual, by fuel induction; the through part by induction
on the outer code at each fuel step, comp case via the
f-induction hypothesis at the same fuel — the comp-through
push preserves total weight, so symmetric bounds
`wgt + compCount` close). Bounds:
`wgt g + compCount g + |q| <= fuel` resp.
`wgt f + wgt h + compCount f + compCount h + |q| + 1 <= fuel`. -/
theorem depPV2f_and_depThroughPVf_determined : ∀ fuel : Nat,
    (∀ (g : OCode) (q : List Bool) (z1 z2 : Nat),
      wgt g + compCount g + q.length ≤ fuel → straightB g = true →
      (∀ p, depPV2f fuel g q p = true → pathVal p z1 = pathVal p z2) →
      pathVal q (eVal g z1) = pathVal q (eVal g z2)) ∧
    (∀ (q : List Bool) (f h : OCode) (z1 z2 : Nat),
      wgt f + wgt h + compCount f + compCount h + q.length + 1
        ≤ fuel →
      straightB f = true → straightB h = true →
      (∀ p, depThroughPVf fuel q f h p = true →
        pathVal p z1 = pathVal p z2) →
      pathVal q (eVal f (eVal h z1))
        = pathVal q (eVal f (eVal h z2))) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro g q z1 z2 hb _ _
      exfalso
      have h1 := wgt_pos g
      omega
    · intro q f h z1 z2 hb _ _ _
      exfalso
      have h1 := wgt_pos f
      omega
  | succ fuel ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro g q z1 z2 hb hst hpaths
      cases g with
      | zero => simp [eVal]
      | query => simp [eVal]
      | succ =>
        cases q with
        | nil =>
          have hz : z1 = z2 := hpaths [] (by simp [depPV2f])
          show z1 + 1 = z2 + 1
          rw [hz]
        | cons b q' =>
          have hf : z1.unpair.1 = z2.unpair.1 :=
            hpaths [true] (by simp [depPV2f])
          have hs : z1.unpair.2 = z2.unpair.2 :=
            hpaths [false] (by simp [depPV2f])
          have hz : z1 = z2 := by
            calc z1 = Nat.pair z1.unpair.1 z1.unpair.2 :=
                  (Nat.pair_unpair _).symm
              _ = Nat.pair z2.unpair.1 z2.unpair.2 := by rw [hf, hs]
              _ = z2 := Nat.pair_unpair _
          show pathVal (b :: q') (z1 + 1) = pathVal (b :: q') (z2 + 1)
          rw [hz]
      | left =>
        exact hpaths (true :: q) (by simp [depPV2f])
      | right =>
        exact hpaths (false :: q) (by simp [depPV2f])
      | pair f h =>
        simp only [straightB, Bool.and_eq_true] at hst
        cases q with
        | nil =>
          have e1 := ih1 f [] z1 z2 (by
            simp only [wgt, compCount, List.length_nil] at hb ⊢; omega)
            hst.1 (fun p hp => hpaths p (by simp [depPV2f, hp]))
          have e2 := ih1 h [] z1 z2 (by
            simp only [wgt, compCount, List.length_nil] at hb ⊢; omega)
            hst.2 (fun p hp => hpaths p (by simp [depPV2f, hp]))
          have e1' : eVal f z1 = eVal f z2 := e1
          have e2' : eVal h z1 = eVal h z2 := e2
          simp only [eVal, pathVal]
          rw [e1', e2']
        | cons b q' =>
          cases b with
          | false =>
            simp only [eVal, pathVal, Nat.unpair_pair]
            exact ih1 h q' z1 z2 (by
              simp only [wgt, compCount, List.length_cons] at hb ⊢; omega)
              hst.2 (fun p hp => hpaths p (by
                simp only [depPV2f]; exact hp))
          | true =>
            simp only [eVal, pathVal, Nat.unpair_pair]
            exact ih1 f q' z1 z2 (by
              simp only [wgt, compCount, List.length_cons] at hb ⊢; omega)
              hst.1 (fun p hp => hpaths p (by
                simp only [depPV2f]; exact hp))
      | comp f h =>
        simp only [straightB, Bool.and_eq_true] at hst
        exact ih2 q f h z1 z2 (by
          simp only [wgt, compCount] at hb ⊢; omega)
          hst.1 hst.2 (fun p hp => hpaths p (by
            simp only [depPV2f]; exact hp))
      | prec f h => simp [straightB] at hst
      | rfind' f => simp [straightB] at hst
    · intro q f h z1 z2
      induction f generalizing q h with
      | zero =>
        intro _ _ _ _
        simp [eVal]
      | succ =>
        intro hb _ hsth hpaths
        cases q with
        | nil =>
          have he := ih1 h [] z1 z2 (by
            simp only [wgt, compCount, List.length_nil] at hb ⊢; omega) hsth
            (fun p hp => hpaths p (by
              simp only [depThroughPVf]; exact hp))
          have he' : eVal h z1 = eVal h z2 := he
          show eVal h z1 + 1 = eVal h z2 + 1
          rw [he']
        | cons b q' =>
          have ht : (eVal h z1).unpair.1 = (eVal h z2).unpair.1 :=
            ih1 h [true] z1 z2 (by
              simp only [wgt, compCount, List.length_cons, List.length_nil]
                at hb ⊢; omega) hsth
              (fun p hp => hpaths p (by
                simp [depThroughPVf, hp]))
          have hs : (eVal h z1).unpair.2 = (eVal h z2).unpair.2 :=
            ih1 h [false] z1 z2 (by
              simp only [wgt, compCount, List.length_cons, List.length_nil]
                at hb ⊢; omega) hsth
              (fun p hp => hpaths p (by
                simp [depThroughPVf, hp]))
          have hw : eVal h z1 = eVal h z2 := by
            calc eVal h z1
                = Nat.pair (eVal h z1).unpair.1 (eVal h z1).unpair.2 :=
                  (Nat.pair_unpair _).symm
              _ = Nat.pair (eVal h z2).unpair.1 (eVal h z2).unpair.2 := by
                  rw [ht, hs]
              _ = eVal h z2 := Nat.pair_unpair _
          show pathVal (b :: q') (eVal h z1 + 1)
            = pathVal (b :: q') (eVal h z2 + 1)
          rw [hw]
      | left =>
        intro hb _ hsth hpaths
        exact ih1 h (true :: q) z1 z2 (by
          simp only [wgt, compCount, List.length_cons] at hb ⊢; omega) hsth
          (fun p hp => hpaths p (by
            simp only [depThroughPVf]; exact hp))
      | right =>
        intro hb _ hsth hpaths
        exact ih1 h (false :: q) z1 z2 (by
          simp only [wgt, compCount, List.length_cons] at hb ⊢; omega) hsth
          (fun p hp => hpaths p (by
            simp only [depThroughPVf]; exact hp))
      | query =>
        intro _ _ _ _
        simp [eVal]
      | pair f1 f2 ihf1 ihf2 =>
        intro hb hstf hsth hpaths
        simp only [straightB, Bool.and_eq_true] at hstf
        cases q with
        | nil =>
          have e1 := ih2 [] f1 h z1 z2 (by
            simp only [wgt, compCount, List.length_nil] at hb ⊢; omega)
            hstf.1 hsth
            (fun p hp => hpaths p (by
              simp [depThroughPVf, hp]))
          have e2 := ih2 [] f2 h z1 z2 (by
            simp only [wgt, compCount, List.length_nil] at hb ⊢; omega)
            hstf.2 hsth
            (fun p hp => hpaths p (by
              simp [depThroughPVf, hp]))
          have e1' : eVal f1 (eVal h z1) = eVal f1 (eVal h z2) := e1
          have e2' : eVal f2 (eVal h z1) = eVal f2 (eVal h z2) := e2
          simp only [eVal, pathVal]
          rw [e1', e2']
        | cons b q' =>
          cases b with
          | false =>
            simp only [eVal, pathVal, Nat.unpair_pair]
            exact ih2 q' f2 h z1 z2 (by
              simp only [wgt, compCount, List.length_cons] at hb ⊢; omega)
              hstf.2 hsth (fun p hp => hpaths p (by
                simp only [depThroughPVf]; exact hp))
          | true =>
            simp only [eVal, pathVal, Nat.unpair_pair]
            exact ih2 q' f1 h z1 z2 (by
              simp only [wgt, compCount, List.length_cons] at hb ⊢; omega)
              hstf.1 hsth (fun p hp => hpaths p (by
                simp only [depThroughPVf]; exact hp))
      | comp f1 f2 ihf1 ihf2 =>
        intro hb hstf hsth hpaths
        simp only [straightB, Bool.and_eq_true] at hstf
        have hf2st : straightB f2 = true := hstf.2
        have hcompst : straightB (.comp f2 h) = true := by
          simp [straightB, hf2st, hsth]
        exact ihf1 q (.comp f2 h) (by
          simp only [wgt, compCount] at hb ⊢; omega) hstf.1 hcompst
          (fun p hp => hpaths p (by
            simp only [depThroughPVf]; exact hp))
      | prec f1 f2 _ _ =>
        intro _ hstf _ _
        simp [straightB] at hstf
      | rfind' f _ =>
        intro _ hstf _ _
        simp [straightB] at hstf

/-- `depB2` determination: equal depB2 coordinates imply
equal empty values (straight codes). -/
theorem eVal_determined_depB2 {cf : OCode} (hst : straightB cf = true)
    (z1 z2 : Nat)
    (h : ∀ p, depB2 cf p = true → pathVal p z1 = pathVal p z2) :
    eVal cf z1 = eVal cf z2 :=
  (depPV2f_and_depThroughPVf_determined (wgt cf + compCount cf)).1
    cf [] z1 z2 le_rfl hst h

#print axioms depPV2f_and_depThroughPVf_determined
#print axioms eVal_determined_depB2

#print axioms depB2_comp_right_right
#print axioms depB2_comp_left_comp_right_right


/-! ## depB2 true-head transfer; rootfree insufficiency (sqbound_23)

`depB2`-truehead components (every depB2 path starts with
`true`) are `t`-independent at `pair a t` by determination:
all their depB2 coordinates are paths into `a`. Hence
`Phi = m` and pair transfer with the same `Phi`, either
side — the depth-sensitive form of sqbound_19/22 fstOnly.
Plain depB2-rootfree (`depB2 cf [] = depB2 cf [false] =
false`) does **not** suffice: `comp left (comp right right)`
is depB2-rootfree but depends on `[false,false,true]`
(counterexample below, kernel computations). -/

theorem eVal_indep_of_depB2_truehead {cf : OCode}
    (hst : straightB cf = true)
    (hdep : ∀ p, depB2 cf p = true → ∃ q, p = true :: q) :
    ∀ (a t t' : Nat),
      eVal cf (Nat.pair a t) = eVal cf (Nat.pair a t') := by
  intro a t t'
  apply eVal_determined_depB2 hst
  intro p hp
  obtain ⟨q, rfl⟩ := hdep p hp
  simp [pathVal]

theorem hitBound2_of_depB2_truehead {cf : OCode}
    (hst : straightB cf = true)
    (hdep : ∀ p, depB2 cf p = true → ∃ q, p = true :: q) :
    HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  exact ⟨m, le_rfl, le_rfl,
    (eVal_indep_of_depB2_truehead hst hdep a m t0).trans h0⟩

theorem hitBound2_pair_depB2_truehead_right {cf cg : OCode}
    (hcg_st : straightB cg = true)
    (hdep : ∀ p, depB2 cg p = true → ∃ q, p = true :: q)
    {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal cg (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.1⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨ht'3, ?_⟩
  exact (eVal_indep_of_depB2_truehead hcg_st hdep a t' t0).trans hboth.2

theorem hitBound2_pair_depB2_truehead_left {cf cg : OCode}
    (hcf_st : straightB cf = true)
    (hdep : ∀ p, depB2 cf p = true → ∃ q, p = true :: q)
    {Φ : Nat → Nat → Nat}
    (H : HitBound2 (fun a t => eVal cg (Nat.pair a t) = 0) Φ) :
    HitBound2 (fun a t =>
        eVal (.pair cf cg) (Nat.pair a t) = 0) Φ := by
  intro a m hex
  obtain ⟨t0, ht1, ht2⟩ := hex
  have hboth : eVal cf (Nat.pair a t0) = 0 ∧
      eVal cg (Nat.pair a t0) = 0 := by
    have h := ht2
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht'1, ht'2, ht'3⟩ := H a m ⟨t0, ht1, hboth.2⟩
  refine ⟨t', ht'1, ht'2, ?_⟩
  simp only [eVal]
  refine pair_eq_zero_iff.mpr ⟨?_, ht'3⟩
  exact (eVal_indep_of_depB2_truehead hcf_st hdep a t' t0).trans hboth.1

/-- depB2-rootfree does not imply `t`-independence:
`comp left (comp right right)` is depB2-rootfree but its
value at `pair 0 t` varies (`t=0` vs `t=16`). -/
theorem depB2_comp_left_comp_right_right_rootfree :
    depB2 (.comp .left (.comp .right .right)) [] = false
      ∧ depB2 (.comp .left (.comp .right .right)) [false] = false := by
  constructor <;> simp [depB2, depPV2f, depThroughPVf, wgt, compCount]

theorem depB2_rootfree_not_indep :
    ¬ ∀ t t', eVal (.comp .left (.comp .right .right))
        (Nat.pair 0 t)
      = eVal (.comp .left (.comp .right .right))
        (Nat.pair 0 t') := by
  intro h
  have h1 : eVal (.comp .left (.comp .right .right))
      (Nat.pair 0 0) = 0 := by decide
  have h2 : eVal (.comp .left (.comp .right .right))
      (Nat.pair 0 4) = 1 := by
    simp only [eVal, Nat.unpair_pair]
    rw [show (4 : Nat) = Nat.pair 0 2 from by decide, Nat.unpair_pair,
      show (2 : Nat) = Nat.pair 1 0 from by decide, Nat.unpair_pair]
  have h3 := h 0 4
  rw [h1, h2] at h3
  exact one_ne_zero h3.symm

#print axioms eVal_indep_of_depB2_truehead
#print axioms hitBound2_of_depB2_truehead
#print axioms hitBound2_pair_depB2_truehead_right
#print axioms hitBound2_pair_depB2_truehead_left
#print axioms depB2_rootfree_not_indep

/-! ## depB2 length bound and depB2-rootfree preservation (sqbound_24)

ZOOM frontier stratum. `depB2_length_le_one` analogue for
the refined predicate: depB2 paths have length
`<= coordDepth cf` (`depPV2f`/`depThroughPVf` length bounds
by mutual fuel induction; through-comp case by induction
on the outer code). `pair_preserve_hit_of_depB2_rootfree`:
preservation (sqbound_20 form) under depB2-rootfree
hypotheses (`depB2 cf [] = depB2 cf [false] = false`),
strictly wider than the coarse-depB version — e.g.
`comp left (comp right right)` qualifies depB2-wise
(sqbound_23 computations) but not coarse-depB-wise.
Bound remains via the given hit `(max m t0 + 2)^(2^D)`,
disclosed not a `Phi(a,m)`; fresh frontier-value solving
at depth>=2 under depB2 remains the exact open term. -/

theorem depPV2f_and_depThroughPVf_length_le : ∀ fuel : Nat,
    (∀ (g : OCode) (q p : List Bool),
      depPV2f fuel g q p = true → p.length ≤ q.length + coordDepth g) ∧
    (∀ (q : List Bool) (f h : OCode) (p : List Bool),
      depThroughPVf fuel q f h p = true →
      p.length ≤ q.length + coordDepth f + coordDepth h) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro g q p h
      simp [depPV2f] at h
    · intro q f h p h
      simp [depThroughPVf] at h
  | succ fuel ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro g q p hh
      cases g with
      | zero => simp [depPV2f] at hh
      | query => simp [depPV2f] at hh
      | succ =>
        cases q with
        | nil =>
          simp only [depPV2f] at hh
          have : p = [] := by
            cases p with
            | nil => rfl
            | cons b r =>
              simp at hh
          simp [this, coordDepth]
        | cons b q' =>
          simp only [depPV2f] at hh
          obtain (hf | hg) : _ ∨ _ := by simpa using hh
          · have hp : p = [true] := by
              cases p with
              | nil => simp at hf
              | cons b1 r =>
                cases b1 with
                | false => simp at hf
                | true =>
                  cases r with
                  | nil => rfl
                  | cons _ _ => simp at hf
            simp [hp, coordDepth]
          · have hp : p = [false] := by
              cases p with
              | nil => simp at hg
              | cons b1 r =>
                cases b1 with
                | true => simp at hg
                | false =>
                  cases r with
                  | nil => rfl
                  | cons _ _ => simp at hg
            simp [hp, coordDepth]
      | left =>
        have hp : p = true :: q := by
          simp only [depPV2f] at hh
          cases p with
          | nil => simp at hh
          | cons b r =>
            cases b with
            | false => simp at hh
            | true =>
              have h2 : (true :: r) = (true :: q) := by
                simpa using hh
              cases h2
              rfl
        simp [hp, coordDepth]
      | right =>
        have hp : p = false :: q := by
          simp only [depPV2f] at hh
          cases p with
          | nil => simp at hh
          | cons b r =>
            cases b with
            | true => simp at hh
            | false =>
              have h2 : (false :: r) = (false :: q) := by
                simpa using hh
              cases h2
              rfl
        simp [hp, coordDepth]
      | pair a b =>
        cases q with
        | nil =>
          have hh' : depPV2f fuel a [] p = true
              ∨ depPV2f fuel b [] p = true := by
            simpa [depPV2f] using hh
          cases hh' with
          | inl hf =>
            have := ih1 a [] p hf
            simp only [coordDepth]
            omega
          | inr hg =>
            have := ih1 b [] p hg
            simp only [coordDepth]
            omega
        | cons b3 q' =>
          cases b3 with
          | false =>
            simp only [depPV2f] at hh
            have := ih1 b q' p hh
            simp only [coordDepth, List.length_cons]
            omega
          | true =>
            simp only [depPV2f] at hh
            have := ih1 a q' p hh
            simp only [coordDepth, List.length_cons]
            omega
      | comp a b =>
        simp only [depPV2f] at hh
        have := ih2 q a b p hh
        simp only [coordDepth] at this ⊢
        omega
      | prec a b => simp [depPV2f] at hh
      | rfind' a => simp [depPV2f] at hh
    · intro q f h p hh
      induction f generalizing q h with
      | zero => simp [depThroughPVf] at hh
      | succ =>
        cases q with
        | nil =>
          simp only [depThroughPVf] at hh
          have := ih1 h [] p hh
          simp only [coordDepth] at this ⊢
          omega
        | cons b q' =>
          have hh' : depPV2f fuel h [true] p = true
              ∨ depPV2f fuel h [false] p = true := by
            simpa [depThroughPVf] using hh
          cases hh' with
          | inl hf =>
            have := ih1 h [true] p hf
            simp only [coordDepth, List.length_cons, List.length_nil] at this ⊢
            omega
          | inr hg =>
            have := ih1 h [false] p hg
            simp only [coordDepth, List.length_cons, List.length_nil] at this ⊢
            omega
      | left =>
        simp only [depThroughPVf] at hh
        have := ih1 h (true :: q) p hh
        simp only [coordDepth, List.length_cons] at this ⊢
        omega
      | right =>
        simp only [depThroughPVf] at hh
        have := ih1 h (false :: q) p hh
        simp only [coordDepth, List.length_cons] at this ⊢
        omega
      | query => simp [depThroughPVf] at hh
      | pair f1 f2 ihf1 ihf2 =>
        cases q with
        | nil =>
          have hh' : depThroughPVf fuel [] f1 h p = true
              ∨ depThroughPVf fuel [] f2 h p = true := by
            simpa [depThroughPVf] using hh
          cases hh' with
          | inl hf =>
            have := ih2 [] f1 h p hf
            simp only [coordDepth, List.length_nil] at this ⊢
            omega
          | inr hg =>
            have := ih2 [] f2 h p hg
            simp only [coordDepth, List.length_nil] at this ⊢
            omega
        | cons b q' =>
          cases b with
          | false =>
            simp only [depThroughPVf] at hh
            have := ih2 q' f2 h p hh
            simp only [coordDepth, List.length_cons] at this ⊢
            omega
          | true =>
            simp only [depThroughPVf] at hh
            have := ih2 q' f1 h p hh
            simp only [coordDepth, List.length_cons] at this ⊢
            omega
      | comp f1 f2 ihf1 ihf2 =>
        simp only [depThroughPVf] at hh
        have := ihf1 q (.comp f2 h) hh
        simp only [coordDepth] at this ⊢
        omega
      | prec f1 f2 _ _ => simp [depThroughPVf] at hh
      | rfind' f _ => simp [depThroughPVf] at hh

theorem depB2_length_le_coordDepth {cf : OCode} {p : List Bool}
    (h : depB2 cf p = true) : p.length ≤ coordDepth cf := by
  have h1 := (depPV2f_and_depThroughPVf_length_le
    (wgt cf + compCount cf)).1 cf [] p h
  simpa using h1

/-- Preservation under depB2-rootfree hypotheses (bound via
the given hit, disclosed not a `Phi(a,m)`). -/
theorem pair_preserve_hit_of_depB2_rootfree {cf1 cf2 : OCode}
    (h1 : straightB cf1 = true) (h2 : straightB cf2 = true)
    (hd1 : depB2 cf1 [] = false) (hd2 : depB2 cf2 [] = false)
    (hd1f : depB2 cf1 [false] = false)
    (hd2f : depB2 cf2 [false] = false)
    (a m t0 : Nat)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', eVal cf1 (Nat.pair a t') = 0 ∧ eVal cf2 (Nat.pair a t') = 0
      ∧ t' ≤ (max m t0 + 2)
          ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2) + 1)) := by
  set D := max (coordDepth cf1) (coordDepth cf2) + 1 with hDdef
  set F' : List Bool → Nat :=
    fun p => if p = [] then m else pathVal p t0 with hF'def
  have hF : ∀ p, p ≠ [] → F' p = pathVal p t0 := by
    intro p hp
    simp [hF'def, hp]
  have hcons : ∀ p, 0 < p.length → p.length < D →
      F' p = Nat.pair (F' (p ++ [true])) (F' (p ++ [false])) := by
    intro p hp0 hpD
    have hpne : p ≠ [] := by
      cases p with
      | nil => simp at hp0
      | cons b r => simp
    rw [hF p hpne, hF (p ++ [true]) (by
      cases p with
      | nil => simp at hp0
      | cons b r => simp),
      hF (p ++ [false]) (by
      cases p with
      | nil => simp at hp0
      | cons b r => simp)]
    exact pathVal_consistent_point t0 D p hpD
  have hspec : ∀ q, 0 < q.length → q.length ≤ D →
      pathVal q (buildCoord D F') = pathVal q t0 := by
    intro q hq0 hqD
    have h := buildCoord_spec_ne D F' hcons q hq0 hqD
    rw [h]
    exact hF q (by
      cases q with
      | nil => simp at hq0
      | cons b r => simp)
  have hdet1 : eVal cf1 (Nat.pair a (buildCoord D F'))
      = eVal cf1 (Nat.pair a t0) := by
    apply eVal_determined_depB2 h1
    intro p hp
    cases p with
    | nil =>
      rw [hd1] at hp
      simp at hp
    | cons b p' =>
      cases b with
      | true =>
        simp only [pathVal, Nat.unpair_pair]
      | false =>
        cases p' with
        | nil =>
          rw [hd1f] at hp
          simp at hp
        | cons b2 p'' =>
          have hle := depB2_length_le_coordDepth (cf := cf1) hp
          simp only [pathVal, Nat.unpair_pair]
          exact hspec (b2 :: p'') (by simp) (by
            simp only [List.length_cons] at hle ⊢
            omega)
  have hdet2 : eVal cf2 (Nat.pair a (buildCoord D F'))
      = eVal cf2 (Nat.pair a t0) := by
    apply eVal_determined_depB2 h2
    intro p hp
    cases p with
    | nil =>
      rw [hd2] at hp
      simp at hp
    | cons b p' =>
      cases b with
      | true =>
        simp only [pathVal, Nat.unpair_pair]
      | false =>
        cases p' with
        | nil =>
          rw [hd2f] at hp
          simp at hp
        | cons b2 p'' =>
          have hle := depB2_length_le_coordDepth (cf := cf2) hp
          simp only [pathVal, Nat.unpair_pair]
          exact hspec (b2 :: p'') (by simp) (by
            simp only [List.length_cons] at hle ⊢
            omega)
  refine ⟨buildCoord D F', hdet1.trans hz1, hdet2.trans hz2, ?_⟩
  have hb := buildCoord_add_one_le D F' (max m t0) (by
    intro p _
    by_cases hp0 : p = []
    · subst hp0
      show F' [] ≤ max m t0
      simp only [hF'def]
      exact le_max_left _ _
    · rw [hF p hp0]
      exact le_trans (pathVal_le p t0) (le_max_right _ _))
  omega

#print axioms depPV2f_and_depThroughPVf_length_le
#print axioms depB2_length_le_coordDepth
#print axioms pair_preserve_hit_of_depB2_rootfree

/-! ## Comp with depB2-truehead inner; depB2 maximal-coord
unboundedness (sqbound_25)

ZOOM frontier stratum. `hitBound2_comp_depB2_truehead_inner`:
inner code with depB2-truehead dependency (every depB2 path
starts with `true`) is `t`-independent at `pair a t`
(sqbound_23), so the comp value is `t`-independent and
`Phi = m` for arbitrary outer `cf` — depth-sensitive form
of sqbound_21's fstOnly-inner theorem (syntactic fstOnly
implies depB2-truehead? Not claimed: depB2 paths of a
fstOnly code are true-start by the same induction, but the
converse inclusion is strict, e.g. `comp (comp left right)
left` is depB2-truehead via `[true,true]`).

Negative result: depB2 maximal-coordinate bounding is
**false**. `depB2_maximal_coord_unbounded`: for
`cf = comp left (comp right right)`, the depB2 path
`[false,true,true]` is maximal (depB2 computations sqbound_23
give `[false,false,true]` true and extensions false by the
same unfolding) yet its coordinate value is unbounded at
zeros of `cf` (witness `pair 0 (pair (pair 0 B) (pair 0 0))`
for every `B`). DepB2 over-approximates via pair-disjuncts
in `depThroughPVf`, creating spurious maximal paths;
frontier solving needs essential (determination-minimal)
coordinates, not syntactic maximal depB2 paths. -/

theorem hitBound2_comp_depB2_truehead_inner {cf cg : OCode}
    (hcg_st : straightB cg = true)
    (hdep : ∀ p, depB2 cg p = true → ∃ q, p = true :: q) :
    HitBound2 (fun a t => eVal (.comp cf cg) (Nat.pair a t) = 0)
      (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  refine ⟨m, le_rfl, le_rfl, ?_⟩
  show eVal cf (eVal cg (Nat.pair a m)) = 0
  rw [eVal_indep_of_depB2_truehead hcg_st hdep a m t0]
  exact h0

/-- Spurious depB2 maximal path: coordinate `[false,true]`
of `comp left (comp right right)` is unbounded at zeros
(every `B` attained at `pair 0 (pair B (pair 0 0))`).
Kernel computation by simp on symbolic pairs. -/
theorem depB2_maximal_coord_unbounded (B : Nat) :
    ∃ z, eVal (.comp .left (.comp .right .right)) z = 0
      ∧ pathVal [false, true] z = B := by
  refine ⟨Nat.pair 0 (Nat.pair B (Nat.pair 0 0)), ?_, ?_⟩
  · have h0 : (0 : Nat).unpair = (0, 0) := by decide
    simp only [eVal, Nat.unpair_pair, h0]
  · simp only [pathVal, Nat.unpair_pair]

#print axioms hitBound2_comp_depB2_truehead_inner
#print axioms depB2_maximal_coord_unbounded

/-! ## depB2 singleton for `comp left (comp right right)` (sqbound_26)

Correction to sqbound_25 D2 framing: coordinate
`[false,true]` for `cf = comp left (comp right right)` is
**not** a depB2 path (computation below: depB2 is the
singleton `{[false,false,true]}`), so
`depB2_maximal_coord_unbounded` (sqbound_25) exhibits an
unbounded non-depB2 coordinate at zeros — it does not refute
maximal depB2 coordinate bounding. The unique maximal depB2
coordinate `[false,false,true]` vanishes at zeros
(validation instance below). Essential-coordinate frontier
solving remains open in exactly this sense: depB2 paths are
sound determinations (sqbound_23), maximal-coordinate
bounding at zeros is plausible but unproved in general,
and fresh frontier-value solving needs essential paths. -/

/-- depB2 of `comp left (comp right right)` is the singleton
`{[false,false,true]}` (kernel computation by simp
unfolding the fuel-first defs at the canonical fuel). -/
theorem depB2_comp_left_comp_right_right_eq (r : List Bool) :
    depB2 (.comp .left (.comp .right .right)) r = true ↔
      r = [false, false, true] := by
  simp only [depB2, depPV2f, depThroughPVf, wgt, compCount]
  constructor
  · intro h
    simpa using h
  · intro h
    rw [h]
    rfl

/-- Validation instance: the unique depB2 coordinate of
`comp left (comp right right)` vanishes at its zeros
(it is the value itself). -/
theorem depB2_comp_left_comp_right_right_maximal_zero
    (z : Nat)
    (hz : eVal (.comp .left (.comp .right .right)) z = 0) :
    pathVal [false, false, true] z = 0 := by
  have heq : pathVal [false, false, true] z
      = eVal (.comp .left (.comp .right .right)) z := by
    simp [eVal, pathVal]
  rw [heq]
  exact hz

#print axioms depB2_comp_left_comp_right_right_eq
#print axioms depB2_comp_left_comp_right_right_maximal_zero

/-! ## Essential coordinates: minimal determining subsets (sqbound_27)

ZOOM essential-coordinate stratum. `determinesE cf S`:
`eVal cf` is determined by the coordinates in the finite
list `S`. `essDepB2 cf S`: `S` is an inclusion-minimal
determining subset of depB2 paths (every member is
load-bearing given the others: erasing any member breaks
determination). Existence for every straight `cf`:
the full depB2 path list `S0` (paths of length
`<= coordDepth cf` with `depB2 cf p = true`) determines
`cf` (sqbound_23 determination + sqbound_24 length bound),
and finite minimisation (induction on list length) yields
a minimal determining subset. `pair_preserve_hit_via_ess`:
preservation for arbitrary straight pairs along their
essential sets (no rootfree restriction), bound via the
given hit — disclosed not a `Phi(a,m)`; fresh essential
frontier values bounded in `(a,m,code)` remain the exact
open term. -/

def pathsLE : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => [] :: (pathsLE d).map (fun q => true :: q)
      ++ (pathsLE d).map (fun q => false :: q)

theorem mem_pathsLE : ∀ (p : List Bool) (d : Nat),
    p ∈ pathsLE d ↔ p.length ≤ d := by
  intro p
  induction p with
  | nil =>
    intro d
    cases d <;> simp [pathsLE]
  | cons b p ih =>
    intro d
    cases d with
    | zero => simp [pathsLE]
    | succ d =>
      cases b with
      | false =>
        constructor
        · intro hmem
          cases List.mem_cons.mp hmem with
          | inl h => simp at h
          | inr h =>
            cases List.mem_append.mp h with
            | inl h =>
              obtain ⟨q, hq, hqq⟩ := List.mem_map.mp h
              simp at hqq
            | inr h =>
              obtain ⟨q, hq, hqq⟩ := List.mem_map.mp h
              have hqp : q = p := by
                injection hqq with _ hreq
              rw [hqp] at hq
              have := (ih d).mp hq
              simp only [List.length_cons]
              omega
        · intro hle
          have hp : p ∈ pathsLE d := (ih d).mpr (by
            simp only [List.length_cons] at hle
            omega)
          exact List.mem_cons_of_mem _
            (List.mem_append_right _
              (List.mem_map.mpr ⟨p, hp, rfl⟩))
      | true =>
        constructor
        · intro hmem
          cases List.mem_cons.mp hmem with
          | inl h => simp at h
          | inr h =>
            cases List.mem_append.mp h with
            | inl h =>
              obtain ⟨q, hq, hqq⟩ := List.mem_map.mp h
              have hqp : q = p := by
                injection hqq with _ hreq
              rw [hqp] at hq
              have := (ih d).mp hq
              simp only [List.length_cons]
              omega
            | inr h =>
              obtain ⟨q, hq, hqq⟩ := List.mem_map.mp h
              simp at hqq
        · intro hle
          have hp : p ∈ pathsLE d := (ih d).mpr (by
            simp only [List.length_cons] at hle
            omega)
          exact List.mem_cons_of_mem _
            (List.mem_append_left _
              (List.mem_map.mpr ⟨p, hp, rfl⟩))

def determinesE (cf : OCode) (S : List (List Bool)) : Prop :=
  ∀ z1 z2, (∀ p ∈ S, pathVal p z1 = pathVal p z2) →
    eVal cf z1 = eVal cf z2

theorem exists_minimal_determines_aux : ∀ (n : Nat) (cf : OCode)
    (S : List (List Bool)), S.length ≤ n → determinesE cf S →
    ∃ T, (∀ p ∈ T, p ∈ S) ∧ determinesE cf T
      ∧ ∀ p ∈ T, ¬ determinesE cf (T.erase p) := by
  intro n
  induction n with
  | zero =>
    intro cf S hlen hdet
    have hS : S = [] := by
      cases S with
      | nil => rfl
      | cons b r => simp at hlen
    subst hS
    exact ⟨[], fun p hp => by simp at hp, hdet, fun p hp => by simp at hp⟩
  | succ n ih =>
    intro cf S hlen hdet
    by_cases hmin : ∀ p ∈ S, ¬ determinesE cf (S.erase p)
    · exact ⟨S, fun p hp => hp, hdet, hmin⟩
    · push_neg at hmin
      obtain ⟨p, hpS, hpdet⟩ := hmin
      have hlen' : (S.erase p).length ≤ n := by
        have h1 := List.length_erase_of_mem hpS
        omega
      obtain ⟨T, hTS, hTdet, hTmin⟩ := ih cf (S.erase p) hlen' hpdet
      exact ⟨T, fun q hq => List.mem_of_mem_erase (hTS q hq),
        hTdet, hTmin⟩

/-- Essential coordinates exist for every straight code: a
minimal determining subset of its depB2 paths. -/
theorem exists_essDepB2 {cf : OCode} (hst : straightB cf = true) :
    ∃ S, (∀ p ∈ S, depB2 cf p = true) ∧ determinesE cf S
      ∧ ∀ p ∈ S, ¬ determinesE cf (S.erase p) := by
  set S0 := (pathsLE (coordDepth cf)).filter (fun p => depB2 cf p)
    with hS0def
  have hS0det : determinesE cf S0 := by
    intro z1 z2 hagree
    apply eVal_determined_depB2 hst
    intro p hp
    exact hagree p (by
      simp only [hS0def, List.mem_filter]
      exact ⟨(mem_pathsLE p _).mpr (depB2_length_le_coordDepth hp), hp⟩)
  obtain ⟨T, hTS, hTdet, hTmin⟩ :=
    exists_minimal_determines_aux S0.length cf S0 le_rfl hS0det
  refine ⟨T, ?_, hTdet, hTmin⟩
  intro p hp
  have hp0 := hTS p hp
  simp only [hS0def, List.mem_filter] at hp0
  exact hp0.2

/-- Preservation along essential sets, arbitrary straight
pairs (no rootfree restriction): from a simultaneous hit
at `pair a t0`, the rebuilt index `buildCoord D (pathVal
· t0)` is again a simultaneous hit, with bound via `t0`
(disclosed not a `Phi(a,m)`). -/
theorem pair_preserve_hit_via_ess {cf1 cf2 : OCode}
    {S1 S2 : List (List Bool)}
    (h1 : straightB cf1 = true) (h2 : straightB cf2 = true)
    (hdet1 : determinesE cf1 S1) (hdet2 : determinesE cf2 S2)
    (hdep1 : ∀ p ∈ S1, depB2 cf1 p = true)
    (hdep2 : ∀ p ∈ S2, depB2 cf2 p = true)
    (a m t0 : Nat)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', eVal cf1 (Nat.pair a t') = 0 ∧ eVal cf2 (Nat.pair a t') = 0
      ∧ t' ≤ (max m t0 + 2)
          ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2) + 1)) := by
  set D := max (coordDepth cf1) (coordDepth cf2) + 1 with hDdef
  have hcons : coordConsistent D (fun p => pathVal p t0) :=
    pathVal_consistent_point t0 D
  have hspec : ∀ q, q.length ≤ D →
      pathVal q (buildCoord D (fun p => pathVal p t0)) = pathVal q t0 :=
    fun q hq => buildCoord_spec D _ hcons q hq
  have ht' : buildCoord D (fun p => pathVal p t0) = t0 := hspec [] (by simp)
  have hdet1' : eVal cf1 (Nat.pair a (buildCoord D (fun p => pathVal p t0)))
      = eVal cf1 (Nat.pair a t0) := by
    apply hdet1
    intro p hp
    have hpdep := hdep1 p hp
    have hlen := depB2_length_le_coordDepth hpdep
    cases p with
    | nil =>
      simp only [pathVal]
      rw [ht']
    | cons b p' =>
      cases b with
      | true =>
        simp only [pathVal, Nat.unpair_pair]
      | false =>
        simp only [pathVal, Nat.unpair_pair]
        exact hspec p' (by
          simp only [List.length_cons] at hlen ⊢
          omega)
  have hdet2' : eVal cf2 (Nat.pair a (buildCoord D (fun p => pathVal p t0)))
      = eVal cf2 (Nat.pair a t0) := by
    apply hdet2
    intro p hp
    have hpdep := hdep2 p hp
    have hlen := depB2_length_le_coordDepth hpdep
    cases p with
    | nil =>
      simp only [pathVal]
      rw [ht']
    | cons b p' =>
      cases b with
      | true =>
        simp only [pathVal, Nat.unpair_pair]
      | false =>
        simp only [pathVal, Nat.unpair_pair]
        exact hspec p' (by
          simp only [List.length_cons] at hlen ⊢
          omega)
  refine ⟨buildCoord D (fun p => pathVal p t0),
    hdet1'.trans hz1, hdet2'.trans hz2, ?_⟩
  have hb := buildCoord_add_one_le D (fun p => pathVal p t0)
    (max m t0) (by
    intro p _
    exact le_trans (pathVal_le p t0) (le_max_right _ _))
  omega

#print axioms mem_pathsLE
#print axioms exists_minimal_determines_aux
#print axioms exists_essDepB2
#print axioms pair_preserve_hit_via_ess

/-! ## depB2 maximal path for `comp (pathCode [true]) (comp right right)` (sqbound_28)

ZOOM essential-coordinate stratum. Corrects the sqbound_25
witness path: for `cf' = comp (pathCode [true])
(comp right right)` (value `fst (snd (snd z))`), depB2
computation at canonical fuel gives the maximal path
`[false,false,true,true]` (both one-step extensions false),
and its coordinate vanishes at zeros (instance of maximal
depB2 coordinate bounding). The sqbound_25 coordinate
`[false,true]` is not depB2 for its code (sqbound_26), and
`[false,true,true]` is not depB2 for `cf'` either (simp
computation); maximal depB2 bounding in general remains
open, instance-validated here. Semantic essentiality
(`essDepB2`) is strictly stronger than depB2 membership:
essential paths are depB2 paths (`essDepB2_subset_depB2`
below, by determination). -/

/-- Maximal depB2 path of `comp (pathCode [true])
(comp right right)` is `[false,false,true,true]`, and it
vanishes at zeros (kernel simp computations). -/
theorem depB2_comp_pathCode_comp_right_right_maximal :
    depB2 (.comp (pathCode [true]) (.comp .right .right))
        [false, false, true, true] = true
      ∧ (∀ b : Bool,
          depB2 (.comp (pathCode [true]) (.comp .right .right))
            ([false, false, true, true] ++ [b]) = false)
      ∧ ∀ z, eVal (.comp (pathCode [true]) (.comp .right .right)) z
          = 0 → pathVal [false, false, true, true] z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [depB2, depPV2f, depThroughPVf, wgt, compCount,
      pathCode, pathIdCode]
  · intro b
    cases b <;>
      simp [depB2, depPV2f, depThroughPVf, wgt, compCount,
        pathCode, pathIdCode]
  · intro z hz
    have h1 : (z.unpair.2).unpair.2.unpair.1 = 0 := by
      simpa [eVal, pathCode, pathIdCode] using hz
    simp only [pathVal, Nat.unpair_pair]
    rw [h1, show (0 : Nat).unpair = (0, 0) from by decide]

/-- Semantic single-path essentiality relative to the
depB2 coordinate set. -/
def essDepB2 (cf : OCode) (p : List Bool) : Prop :=
  ∃ z1 z2, (∀ q, depB2 cf q = true → q ≠ p →
      pathVal q z1 = pathVal q z2)
    ∧ pathVal p z1 ≠ pathVal p z2 ∧ eVal cf z1 ≠ eVal cf z2

/-- Essential paths are depB2 paths (by determination). -/
theorem essDepB2_subset_depB2 {cf : OCode} (hst : straightB cf = true)
    {p : List Bool} (h : essDepB2 cf p) : depB2 cf p = true := by
  by_contra hdep
  have hfalse : depB2 cf p = false := by
    cases h2 : depB2 cf p with
    | false => rfl
    | true => exact absurd h2 hdep
  obtain ⟨z1, z2, hagree, -, hevaldiff⟩ := h
  exact hevaldiff (eVal_determined_depB2 hst z1 z2 (fun q hq =>
    hagree q hq (fun hqp => by
      subst hqp
      rw [hfalse] at hq
      simp at hq)))

#print axioms depB2_comp_pathCode_comp_right_right_maximal
#print axioms essDepB2_subset_depB2

#print axioms essDepB2_subset_depB2

/-! ## headsB: possible first coordinates of depB2 paths (sqbound_29)

ZOOM essential-coordinate stratum. A single head coordinate
does not suffice: pair paths start with a head of either
component. `headsB cf` is the list of possible first steps
of depB2 paths of `cf` of length `>= 2` (pair: append of
component heads; comp: inner code's heads; succ exempt via
the length disjunct, its singleton paths have length `1`).
Theorem `depPV2f_and_depThroughPVf_heads` (mutual, fuel
induction; through case by induction on the outer code):
every depB2 path is `[]`, of length `<= 1`, or starts with
an element of `headsB` of the inner code. Corollaries:
`depB2_head_eq` (all heads equal `b0` + length `>= 2` forces
the `b0` head) with instances `pathCode (true :: r)`
(head `true`), `cf4` (head `false`), and the sqbound_28
maximal instance (head `false`). -/

def headsB : OCode → List Bool
  | .left => [true]
  | .right => [false]
  | .succ => [true]
  | .zero => []
  | .query => []
  | .pair f g => headsB f ++ headsB g
  | .comp _ g => headsB g
  | .prec _ _ => []
  | .rfind' _ => []

theorem depPV2f_and_depThroughPVf_heads : ∀ fuel : Nat,
    (∀ (g : OCode) (q p : List Bool),
      depPV2f fuel g q p = true →
      p = [] ∨ p.length ≤ 1 ∨
        ∃ b, b ∈ headsB g ∧ ∃ sfx, p = b :: sfx) ∧
    (∀ (q : List Bool) (f h : OCode) (p : List Bool),
      depThroughPVf fuel q f h p = true →
      p = [] ∨ p.length ≤ 1 ∨
        ∃ b, b ∈ headsB h ∧ ∃ sfx, p = b :: sfx) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro g q p hh
      simp [depPV2f] at hh
    · intro q f h p hh
      simp [depThroughPVf] at hh
  | succ fuel ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro g q p hh
      cases g with
      | zero => simp [depPV2f] at hh
      | query => simp [depPV2f] at hh
      | succ =>
        cases q with
        | nil =>
          left
          have hp0 : p = [] := by simpa [depPV2f] using hh
          exact hp0
        | cons b q' =>
          right
          left
          have hp : p = [true] ∨ p = [false] := by
            simpa [depPV2f] using hh
          cases hp with
          | inl hp => rw [hp]; simp
          | inr hp => rw [hp]; simp
      | left =>
        right
        right
        have hp : p = true :: q := by simpa [depPV2f] using hh
        exact ⟨true, by simp [headsB], q, hp⟩
      | right =>
        right
        right
        have hp : p = false :: q := by simpa [depPV2f] using hh
        exact ⟨false, by simp [headsB], q, hp⟩
      | pair a b =>
        cases q with
        | nil =>
          have hh' : depPV2f fuel a [] p = true
              ∨ depPV2f fuel b [] p = true := by
            simpa [depPV2f] using hh
          cases hh' with
          | inl hf =>
            have hih := ih1 a [] p hf
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead =>
                obtain ⟨bb, hb, sfx, hsfx⟩ := hhead
                exact Or.inr (Or.inr ⟨bb, List.mem_append_left _ hb, sfx, hsfx⟩)
          | inr hg =>
            have hih := ih1 b [] p hg
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead =>
                obtain ⟨bb, hb, sfx, hsfx⟩ := hhead
                exact Or.inr (Or.inr ⟨bb, List.mem_append_right _ hb, sfx, hsfx⟩)
        | cons b3 q' =>
          cases b3 with
          | false =>
            simp only [depPV2f] at hh
            have hih := ih1 b q' p hh
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead =>
                obtain ⟨bb, hb, sfx, hsfx⟩ := hhead
                exact Or.inr (Or.inr ⟨bb, List.mem_append_right _ hb, sfx, hsfx⟩)
          | true =>
            simp only [depPV2f] at hh
            have hih := ih1 a q' p hh
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead =>
                obtain ⟨bb, hb, sfx, hsfx⟩ := hhead
                exact Or.inr (Or.inr ⟨bb, List.mem_append_left _ hb, sfx, hsfx⟩)
      | comp a b =>
        simp only [depPV2f] at hh
        have hih := ih2 q a b p hh
        cases hih with
        | inl h0 => exact Or.inl h0
        | inr hrest =>
          cases hrest with
          | inl hlen => exact Or.inr (Or.inl hlen)
          | inr hhead => exact Or.inr (Or.inr hhead)
      | prec a b => simp [depPV2f] at hh
      | rfind' a => simp [depPV2f] at hh
    · intro q f h p
      induction f generalizing q h with
      | zero =>
        intro hh
        simp [depThroughPVf] at hh
      | succ =>
        intro hh
        cases q with
        | nil =>
          simp only [depThroughPVf] at hh
          have hih := ih1 h [] p hh
          cases hih with
          | inl h0 => exact Or.inl h0
          | inr hrest =>
            cases hrest with
            | inl hlen => exact Or.inr (Or.inl hlen)
            | inr hhead => exact Or.inr (Or.inr hhead)
        | cons b q' =>
          have hh' : depPV2f fuel h [true] p = true
              ∨ depPV2f fuel h [false] p = true := by
            simpa [depThroughPVf] using hh
          cases hh' with
          | inl hf =>
            have hih := ih1 h [true] p hf
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead => exact Or.inr (Or.inr hhead)
          | inr hg =>
            have hih := ih1 h [false] p hg
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead => exact Or.inr (Or.inr hhead)
      | left =>
        intro hh
        simp only [depThroughPVf] at hh
        have hih := ih1 h (true :: q) p hh
        cases hih with
        | inl h0 => exact Or.inl h0
        | inr hrest =>
          cases hrest with
          | inl hlen => exact Or.inr (Or.inl hlen)
          | inr hhead => exact Or.inr (Or.inr hhead)
      | right =>
        intro hh
        simp only [depThroughPVf] at hh
        have hih := ih1 h (false :: q) p hh
        cases hih with
        | inl h0 => exact Or.inl h0
        | inr hrest =>
          cases hrest with
          | inl hlen => exact Or.inr (Or.inl hlen)
          | inr hhead => exact Or.inr (Or.inr hhead)
      | query =>
        intro hh
        simp [depThroughPVf] at hh
      | pair f1 f2 _ _ =>
        intro hh
        cases q with
        | nil =>
          have hh' : depThroughPVf fuel [] f1 h p = true
              ∨ depThroughPVf fuel [] f2 h p = true := by
            simpa [depThroughPVf] using hh
          cases hh' with
          | inl hf =>
            have hih := ih2 [] f1 h p hf
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead => exact Or.inr (Or.inr hhead)
          | inr hg =>
            have hih := ih2 [] f2 h p hg
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead => exact Or.inr (Or.inr hhead)
        | cons b q' =>
          cases b with
          | false =>
            simp only [depThroughPVf] at hh
            have hih := ih2 q' f2 h p hh
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead => exact Or.inr (Or.inr hhead)
          | true =>
            simp only [depThroughPVf] at hh
            have hih := ih2 q' f1 h p hh
            cases hih with
            | inl h0 => exact Or.inl h0
            | inr hrest =>
              cases hrest with
              | inl hlen => exact Or.inr (Or.inl hlen)
              | inr hhead => exact Or.inr (Or.inr hhead)
      | comp f1 f2 ihf1 _ =>
        intro hh
        simp only [depThroughPVf] at hh
        have hih := ihf1 q (.comp f2 h) hh
        cases hih with
        | inl h0 => exact Or.inl h0
        | inr hrest =>
          cases hrest with
          | inl hlen => exact Or.inr (Or.inl hlen)
          | inr hhead => exact Or.inr (Or.inr hhead)
      | prec f1 f2 _ _ =>
        intro hh
        simp [depThroughPVf] at hh
      | rfind' f _ =>
        intro hh
        simp [depThroughPVf] at hh

/-- Every depB2 path of length `>= 2` starts with a head in
`headsB cf`; if all heads equal `b0`, the path starts
with `b0`. -/
theorem depB2_head_eq {cf : OCode} {b0 : Bool}
    (hheads : ∀ b, b ∈ headsB cf → b = b0)
    {p : List Bool} (hlen : 2 ≤ p.length)
    (h : depB2 cf p = true) : ∃ sfx, p = b0 :: sfx := by
  have hih := (depPV2f_and_depThroughPVf_heads (wgt cf + compCount cf)).1
    cf [] p h
  cases hih with
  | inl h0 =>
    rw [h0] at hlen
    simp at hlen
  | inr hrest =>
    cases hrest with
    | inl hl =>
      omega
    | inr hhead =>
      obtain ⟨bb, hb, sfx, hsfx⟩ := hhead
      rw [hheads bb hb] at hsfx
      exact ⟨sfx, hsfx⟩

/-- depB2 paths of `pathCode (true :: r)` of length `>= 2`
start with `true` (the true-start constraint, sqbound_25). -/
theorem depB2_pathCode_true_head {r p : List Bool}
    (hlen : 2 ≤ p.length)
    (h : depB2 (pathCode (true :: r)) p = true) :
    ∃ sfx, p = true :: sfx :=
  depB2_head_eq (cf := pathCode (true :: r)) (b0 := true)
    (by intro b hb; simp [pathCode, headsB] at hb; exact hb) hlen h

/-- depB2 paths of `cf4` of length `>= 2` start with `false`
(validation: cf4 quadruple-power shape, heads `[false,false]`). -/
theorem depB2_cf4_head {p : List Bool}
    (hlen : 2 ≤ p.length) (h : depB2 cf4 p = true) :
    ∃ sfx, p = false :: sfx :=
  depB2_head_eq (cf := cf4) (b0 := false)
    (by intro b hb; simp [cf4, headsB] at hb; tauto) hlen h

/-- Validation on the sqbound_28 maximal instance:
`headsB` of `comp (pathCode [true]) (comp right right)` is
`[false]`, so its maximal depB2 path starts with `false`. -/
theorem depB2_sq28_maximal_head :
    ∃ sfx, [false, false, true, true] = false :: sfx :=
  depB2_head_eq (cf := .comp (pathCode [true]) (.comp .right .right))
    (b0 := false)
    (by intro b hb; simp [headsB] at hb; exact hb)
    (by simp)
    depB2_comp_pathCode_comp_right_right_maximal.1

#print axioms depPV2f_and_depThroughPVf_heads
#print axioms depB2_head_eq
#print axioms depB2_pathCode_true_head
#print axioms depB2_cf4_head
#print axioms depB2_sq28_maximal_head

/-! ## Essential-coordinate head classification + fixed-coordinate
independence (sqbound_29 S2)

ZOOM essential-coordinate stratum. At a searched input
`pair a t`, a true-head coordinate `true :: q` reads only
`a` (`pathVal_true_cons_pair`) and a false-head coordinate
reads only `t` (`pathVal_false_cons_pair`). Consequences
for essential (minimal determining) sets `S`
(sqbound_27 `exists_essDepB2`):

- `essential_heads_classification`: every essential
  coordinate of length `>= 2` starts with a head in
  `headsB cf` (S1), so the head split a/t applies to all
  long essential coordinates.
- If every essential coordinate is true-headed, `eVal` at
  `pair a t` is independent of `t`: `Phi = m`
  (`hitBound2_of_trueHead_ess`), and `comp` with such an
  inner code has `Phi = m` for arbitrary outer code
  (`hitBound2_comp_trueHead_ess_inner`, semantic form of
  sqbound_21's syntactic fstOnly inner).
- If every essential coordinate is false-headed, `eVal`
  at `pair a t` is independent of `a`, and a `HitBound1`
  bound at `a = 0` transfers to `HitBound2` at all `a`
  (`hitBound2_of_falseHead_ess_transfer`).

Mixed essential sets (both heads present among length
`<= 1` coordinates, which the length-`>= 2` classification
does not control) remain the exact open prescription term.
Instances: `pathCode (true :: r)` essential long
coordinates are true-headed, hence `a`-fixed at zeros;
`cf4` essential long coordinates are false-headed, hence
`t`-read. -/

theorem pathVal_true_cons_pair (q : List Bool) (a t : Nat) :
    pathVal (true :: q) (Nat.pair a t) = pathVal q a := by
  simp [pathVal, Nat.unpair_pair]

theorem pathVal_false_cons_pair (q : List Bool) (a t : Nat) :
    pathVal (false :: q) (Nat.pair a t) = pathVal q t := by
  simp [pathVal, Nat.unpair_pair]

/-- depB2 paths are `[]`, short, or start with a `headsB`
head (S1 corollary at canonical fuel). -/
theorem depB2_heads_mem {cf : OCode} {p : List Bool}
    (h : depB2 cf p = true) :
    p = [] ∨ p.length ≤ 1 ∨
      ∃ b, b ∈ headsB cf ∧ ∃ sfx, p = b :: sfx :=
  (depPV2f_and_depThroughPVf_heads (wgt cf + compCount cf)).1 cf [] p h

/-- Essential sets exist with the head classification:
long essential coordinates start with a `headsB` head. -/
theorem essential_heads_classification {cf : OCode}
    (hst : straightB cf = true) :
    ∃ S, (∀ p ∈ S, depB2 cf p = true) ∧ determinesE cf S
      ∧ (∀ p ∈ S, ¬ determinesE cf (S.erase p))
      ∧ ∀ p ∈ S, 2 ≤ p.length →
        ∃ b, b ∈ headsB cf ∧ ∃ sfx, p = b :: sfx := by
  obtain ⟨S, hdep, hdet, hmin⟩ := exists_essDepB2 hst
  refine ⟨S, hdep, hdet, hmin, ?_⟩
  intro p hpS hlen
  have hd := depB2_heads_mem (hdep p hpS)
  cases hd with
  | inl h0 =>
    rw [h0] at hlen
    simp at hlen
  | inr hrest =>
    cases hrest with
    | inl hl => omega
    | inr hhead => exact hhead

/-- All-true-head essential sets: `eVal` at `pair a t` does
not depend on `t`. -/
theorem eVal_indep_of_trueHead_ess {cf : OCode} {S : List (List Bool)}
    (hdet : determinesE cf S)
    (htrue : ∀ p ∈ S, ∃ q, p = true :: q) (a t t' : Nat) :
    eVal cf (Nat.pair a t) = eVal cf (Nat.pair a t') := by
  apply hdet
  intro p hp
  obtain ⟨q, rfl⟩ := htrue p hp
  simp only [pathVal_true_cons_pair]

/-- All-false-head essential sets: `eVal` at `pair a t` does
not depend on `a`. -/
theorem eVal_indep_a_of_falseHead_ess {cf : OCode} {S : List (List Bool)}
    (hdet : determinesE cf S)
    (hfalse : ∀ p ∈ S, ∃ q, p = false :: q) (a a' t : Nat) :
    eVal cf (Nat.pair a t) = eVal cf (Nat.pair a' t) := by
  apply hdet
  intro p hp
  obtain ⟨q, rfl⟩ := hfalse p hp
  simp only [pathVal_false_cons_pair]

/-- All-true-head essential inner: hit bound `Phi = m`. -/
theorem hitBound2_of_trueHead_ess {cf : OCode} {S : List (List Bool)}
    (hdet : determinesE cf S)
    (htrue : ∀ p ∈ S, ∃ q, p = true :: q) :
    HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0) (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  exact ⟨m, le_rfl, le_rfl,
    (eVal_indep_of_trueHead_ess hdet htrue a m t0).trans h0⟩

/-- `comp` with an all-true-head essential inner code: hit
bound `Phi = m` for arbitrary outer code (semantic form of
the sqbound_21 fstOnly inner). -/
theorem hitBound2_comp_trueHead_ess_inner {cf cg : OCode}
    {S : List (List Bool)} (hdet : determinesE cg S)
    (htrue : ∀ p ∈ S, ∃ q, p = true :: q) :
    HitBound2 (fun a t => eVal (.comp cf cg) (Nat.pair a t) = 0)
      (fun _ m => m) := by
  intro a m hex
  obtain ⟨t0, -, h0⟩ := hex
  refine ⟨m, le_rfl, le_rfl, ?_⟩
  show eVal cf (eVal cg (Nat.pair a m)) = 0
  rw [eVal_indep_of_trueHead_ess hdet htrue a m t0]
  exact h0

/-- All-false-head essential sets: a one-dimensional bound
at `a = 0` transfers to all fixed `a`. -/
theorem hitBound2_of_falseHead_ess_transfer {cf : OCode}
    {S : List (List Bool)} (hdet : determinesE cf S)
    (hfalse : ∀ p ∈ S, ∃ q, p = false :: q)
    {Φ : Nat → Nat}
    (H1 : HitBound1 (fun t => eVal cf (Nat.pair 0 t) = 0) Φ) :
    HitBound2 (fun a t => eVal cf (Nat.pair a t) = 0)
      (fun _ m => Φ m) := by
  intro a m hex
  obtain ⟨t0, hm, h0⟩ := hex
  have h0' : eVal cf (Nat.pair 0 t0) = 0 :=
    (eVal_indep_a_of_falseHead_ess hdet hfalse 0 a t0).trans h0
  obtain ⟨t', hm', ht'le, ht'0⟩ := H1 m ⟨t0, hm, h0'⟩
  exact ⟨t', hm', ht'le,
    (eVal_indep_a_of_falseHead_ess hdet hfalse a 0 t').trans ht'0⟩

/-- Instance: essential long coordinates of
`pathCode (true :: r)` are true-headed, hence fixed by
`a` alone at searched inputs (the true-start obstruction,
quantified over essential sets). -/
theorem ess_pathCode_true_head_fixed (r : List Bool) :
    ∃ S, (∀ p ∈ S, depB2 (pathCode (true :: r)) p = true)
      ∧ determinesE (pathCode (true :: r)) S
      ∧ ∀ p ∈ S, 2 ≤ p.length →
        ∃ q, p = true :: q ∧
          ∀ a t, pathVal p (Nat.pair a t) = pathVal q a := by
  obtain ⟨S, hdep, hdet, -, -⟩ :=
    essential_heads_classification (straightB_pathCode (true :: r))
  refine ⟨S, hdep, hdet, ?_⟩
  intro p hpS hlen
  obtain ⟨q, hq⟩ := depB2_pathCode_true_head hlen (hdep p hpS)
  exact ⟨q, hq, fun a t => by rw [hq]; exact pathVal_true_cons_pair q a t⟩

/-- Instance: essential long coordinates of `cf4` are
false-headed, hence read `t` alone at searched inputs. -/
theorem ess_cf4_false_head_t_or_path :
    ∃ S, (∀ p ∈ S, depB2 cf4 p = true) ∧ determinesE cf4 S
      ∧ ∀ p ∈ S, 2 ≤ p.length →
        ∃ q, p = false :: q ∧
          ∀ a t, pathVal p (Nat.pair a t) = pathVal q t := by
  have hst : straightB cf4 = true := by simp [cf4, straightB]
  obtain ⟨S, hdep, hdet, -, -⟩ := essential_heads_classification hst
  refine ⟨S, hdep, hdet, ?_⟩
  intro p hpS hlen
  obtain ⟨q, hq⟩ := depB2_cf4_head hlen (hdep p hpS)
  exact ⟨q, hq, fun a t => by rw [hq]; exact pathVal_false_cons_pair q a t⟩

#print axioms depB2_heads_mem
#print axioms essential_heads_classification
#print axioms eVal_indep_of_trueHead_ess
#print axioms eVal_indep_a_of_falseHead_ess
#print axioms hitBound2_of_trueHead_ess
#print axioms hitBound2_comp_trueHead_ess_inner
#print axioms hitBound2_of_falseHead_ess_transfer
#print axioms ess_pathCode_true_head_fixed
#print axioms ess_cf4_false_head_t_or_path

/-! ## Prec rounds under essential head hypotheses + sq26
validation (sqbound_29 S3)

Assembly pieces feeding `prec_rounds_eval` (sqbound_18:
round values `precRoundVal cg a b`, discharged for straight
`cg` by `prec_rounds_eval_straight`):

- True-head essential `cg`: round values are constant from
  step `1` on — `precRoundVal cg a b (s+1) = eVal cg (pair a 0)`
  for every `s`, because the round input's second component
  is irrelevant (S2 `eVal_indep_of_trueHead_ess`).
- False-head essential `cg`: round values are independent
  of the seed parameter `a`
  (`precRoundVal_a_indep_of_falseHead_ess`, by induction on
  rounds), so the prec iteration at fixed `a` is the `a = 0`
  iteration.

Validation: the sqbound_26 singleton maximal coordinate
`[false,false,true]` of `comp left (comp right right)`
starts with `false`, as forced by `headsB = [false]`
(S1 `depB2_head_eq` applied to the banked depB2
computation). -/

theorem precRoundVal_succ_of_trueHead_ess {cg : OCode}
    {S : List (List Bool)} (hdet : determinesE cg S)
    (htrue : ∀ p ∈ S, ∃ q, p = true :: q) (a b s : Nat) :
    precRoundVal cg a b (s + 1) = eVal cg (Nat.pair a 0) := by
  simp only [precRoundVal]
  exact eVal_indep_of_trueHead_ess hdet htrue a
    (Nat.pair s (precRoundVal cg a b s)) 0

theorem precRoundVal_of_pos_of_trueHead_ess {cg : OCode}
    {S : List (List Bool)} (hdet : determinesE cg S)
    (htrue : ∀ p ∈ S, ∃ q, p = true :: q) (a b s : Nat)
    (hs : 1 ≤ s) :
    precRoundVal cg a b s = eVal cg (Nat.pair a 0) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  exact precRoundVal_succ_of_trueHead_ess hdet htrue a b s'

theorem precRoundVal_a_indep_of_falseHead_ess {cg : OCode}
    {S : List (List Bool)} (hdet : determinesE cg S)
    (hfalse : ∀ p ∈ S, ∃ q, p = false :: q) (b s a a' : Nat) :
    precRoundVal cg a b s = precRoundVal cg a' b s := by
  induction s generalizing a a' with
  | zero => rfl
  | succ s ih =>
    simp only [precRoundVal]
    rw [ih a a']
    exact eVal_indep_a_of_falseHead_ess hdet hfalse a a' _

/-- sqbound_26 singleton validation via heads: the maximal
depB2 coordinate `[false,false,true]` of
`comp left (comp right right)` starts with `false`. -/
theorem depB2_sq26_singleton_head :
    ∃ sfx, [false, false, true] = false :: sfx :=
  depB2_head_eq
    (cf := .comp .left (.comp .right .right)) (b0 := false)
    (by intro b hb; simp [headsB] at hb; exact hb)
    (by simp)
    depB2_comp_left_comp_right_right

#print axioms precRoundVal_succ_of_trueHead_ess
#print axioms precRoundVal_of_pos_of_trueHead_ess
#print axioms precRoundVal_a_indep_of_falseHead_ess
#print axioms depB2_sq26_singleton_head

/-! ## Short-coordinate split determination at searched inputs (sqbound_30 S1)

ZOOM short-coordinate stratum. At a searched input
`pair a t` the length-`<=1` coordinates read
`pathVal [] = pair a t` (the whole input, coupling `a`
and `t`), `pathVal [true] = a`, `pathVal [false] = t`.
Together with sqbound_29's head split (true-head long
coordinates read `a` alone, false-head long coordinates
read `t` alone), determination by an essential set `S`
at searched inputs splits into three independent
agreement conditions: the `[]` condition, the true-side
condition (`pathVal q a` for `true::q ∈ S`), and the
false-side condition (`pathVal q t` for `false::q ∈ S`).

`eVal_pair_eq_of_split_agree`: agreement on the three
sides forces equal `eVal`. Same-`a` corollary
(`eVal_pair_eq_of_false_agree_same_a`): the true side is
automatic, so at fixed `a` only the `[]` condition
(if `[] ∈ S`, it forces `t' = t0` — the root-coordinate
rigidity) and the false-side values matter. Hit transfer
(`pair_hit_of_false_agree_same_a`): a simultaneous hit at
`t0` transfers to any `t'` matching `t0` on all false-side
essential coordinates (and `t' = t0` if `[]` is essential
for either component). This is the prescription-admissible
class for block descent: fresh `t'` are constrained only
on the false-side essentials; the remaining solving term
(fresh values on those coordinates meeting both zeroEq
systems, bounded in `(a,m,code)`) is D4 of the record. -/

theorem pathVal_pair_true_singleton (a t : Nat) :
    pathVal [true] (Nat.pair a t) = a := by
  simp [pathVal, Nat.unpair_pair]

theorem pathVal_pair_false_singleton (a t : Nat) :
    pathVal [false] (Nat.pair a t) = t := by
  simp [pathVal, Nat.unpair_pair]

theorem snd_eq_of_pair_eq_pair {a t t' : Nat}
    (h : Nat.pair a t' = Nat.pair a t) : t' = t := by
  have hh := congrArg (fun z => z.unpair.2) h
  simpa [Nat.unpair_pair] using hh

/-- Split determination at searched inputs: `[]`-, true-
side and false-side agreement on an essential set forces
equal values. -/
theorem eVal_pair_eq_of_split_agree {cf : OCode} {S : List (List Bool)}
    (hdet : determinesE cf S) {a1 t1 a2 t2 : Nat}
    (hnil : [] ∈ S → Nat.pair a1 t1 = Nat.pair a2 t2)
    (htrue : ∀ q, (true :: q) ∈ S → pathVal q a1 = pathVal q a2)
    (hfalse : ∀ q, (false :: q) ∈ S → pathVal q t1 = pathVal q t2) :
    eVal cf (Nat.pair a1 t1) = eVal cf (Nat.pair a2 t2) := by
  apply hdet
  intro p hp
  cases p with
  | nil =>
    simp only [pathVal]
    exact hnil hp
  | cons b q =>
    cases b with
    | true =>
      rw [pathVal_true_cons_pair, pathVal_true_cons_pair]
      exact htrue q hp
    | false =>
      rw [pathVal_false_cons_pair, pathVal_false_cons_pair]
      exact hfalse q hp

/-- Same-`a` split: true side automatic; only the `[]`
condition (`t1 = t2` if `[] ∈ S`) and false-side values
constrain values at fixed `a`. -/
theorem eVal_pair_eq_of_false_agree_same_a {cf : OCode}
    {S : List (List Bool)} (hdet : determinesE cf S) (a t1 t2 : Nat)
    (hnil : [] ∈ S → t1 = t2)
    (hfalse : ∀ q, (false :: q) ∈ S →
      pathVal q t1 = pathVal q t2) :
    eVal cf (Nat.pair a t1) = eVal cf (Nat.pair a t2) :=
  eVal_pair_eq_of_split_agree hdet
    (fun hmem => by rw [hnil hmem]) (fun q _ => rfl) hfalse

/-- Simultaneous-hit transfer at fixed `a`: a hit at `t0`
transfers to any `t'` agreeing on both false-side
essential systems (and equal to `t0` if `[]` is essential
for either component). -/
theorem pair_hit_of_false_agree_same_a {cf1 cf2 : OCode}
    {S1 S2 : List (List Bool)}
    (hd1 : determinesE cf1 S1) (hd2 : determinesE cf2 S2)
    (a t0 t' : Nat)
    (hnil1 : [] ∈ S1 → t' = t0) (hnil2 : [] ∈ S2 → t' = t0)
    (hf1 : ∀ q, (false :: q) ∈ S1 →
      pathVal q t' = pathVal q t0)
    (hf2 : ∀ q, (false :: q) ∈ S2 →
      pathVal q t' = pathVal q t0)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    eVal cf1 (Nat.pair a t') = 0 ∧ eVal cf2 (Nat.pair a t') = 0 :=
  ⟨(eVal_pair_eq_of_false_agree_same_a hd1 a t' t0 hnil1 hf1).trans hz1,
   (eVal_pair_eq_of_false_agree_same_a hd2 a t' t0 hnil2 hf2).trans hz2⟩

#print axioms eVal_pair_eq_of_split_agree
#print axioms eVal_pair_eq_of_false_agree_same_a
#print axioms pair_hit_of_false_agree_same_a

/-! ## Disjoint short-coordinate systems: no-hit validations (sqbound_30 S2)

When the two essential systems are disjoint, no
simultaneous hit exists and the `rfind'` search is `none`
(min-form fuel term, sqbound_21
`rfind'_pair_none_of_no_hit`). Kernel validations at
searched inputs `pair a t`:

- `pair_left_right_no_hit`: the short coordinates
  `[true]`/`[false]` with zero demands `a = 0`, `t = 0`
  jointly force `pair a t = 0`, so no hit at any `t >= 1`
  (the pair form of sqbound_16 `tri_sq_no_common_hit`);
  integrated to the `rfind'` none form
  (`rfind'_pair_left_right_none`) via the sqbound_21
  min-form lemma.
- `tri_sq_pair_no_common`: same disjointness in
  component form.
- `succ_pair_no_common_zeroEq` / `..._zeroEq`: the
  sqbound_16 succ boundary splits (`t = a` vs
  `t = a + 1`, via `zeroEq_comp_succ_cases` /
  `eVal_comp_left_succ_pair_eq_zero`) are disjoint; stated
  here in both `eVal` and `zeroEq` forms over the
  banked `eVal_pair_succ_ne_zero`. -/

theorem pair_left_right_no_hit (a t : Nat) (ht : 1 ≤ t) :
    eVal (.pair .left .right) (Nat.pair a t) ≠ 0 := by
  intro h
  have h0 : Nat.pair a t = 0 := by
    simpa [eVal, Nat.unpair_pair] using h
  have ht0 : t = 0 := (pair_eq_zero_iff.mp h0).2
  omega

theorem rfind'_pair_left_right_none (a f t : Nat) (ht : 1 ≤ t) :
    OEvalnQ (fun _ => false) f
      (.rfind' (.pair .left .right)) (Nat.pair a t) = none :=
  rfind'_pair_none_of_no_hit (by decide) (by decide) a 1
    (fun t ht => pair_left_right_no_hit a t ht) f t ht

theorem tri_sq_pair_no_common {a t : Nat} (ht : 1 ≤ t) :
    ¬ (eVal .left (Nat.pair a t) = 0 ∧ eVal .right (Nat.pair a t) = 0) := by
  rintro ⟨-, h2⟩
  have ht0 : t = 0 := by simpa [eVal, Nat.unpair_pair] using h2
  omega

theorem succ_pair_no_common_zeroEq (a t : Nat) :
    ¬ (eVal (.comp .left .succ) (Nat.pair a t) = 0 ∧
       eVal (.comp .right .succ) (Nat.pair a t) = 0) := by
  rintro ⟨h1, h2⟩
  apply eVal_pair_succ_ne_zero a t
  simp only [eVal]
  exact pair_eq_zero_iff.mpr ⟨h1, h2⟩

theorem succ_pair_no_common_zeroEq' (a t : Nat) :
    ¬ (zeroEq (.comp .left .succ) a t ∧
       zeroEq (.comp .right .succ) a t) := by
  intro h
  exact succ_pair_no_common_zeroEq a t
    ⟨(eVal_pair_zeroEq (.comp .left .succ) a t).mpr h.1,
     (eVal_pair_zeroEq (.comp .right .succ) a t).mpr h.2⟩

#print axioms pair_left_right_no_hit
#print axioms rfind'_pair_left_right_none
#print axioms tri_sq_pair_no_common
#print axioms succ_pair_no_common_zeroEq
#print axioms succ_pair_no_common_zeroEq'

/-! ## cf4 short-coord solving: essential set is all-false-headed (sqbound_30 S3)

Validation of the short-coord stratum on the cf4
quadruple-power shape. depB2 computations (kernel simp at
canonical fuel): all three short coordinates are
non-depB2 — `depB2 cf4 [] = false`,
`depB2 cf4 [true] = false`, `depB2 cf4 [false] = false`
(`cf4` reads `[false,true]`-style coordinates, not
`[false]` itself). Hence there is no length-`<=1`
depB2 coordinate of `cf4` at all (`cf4_depB2_short` is
vacuous), and every long depB2
coordinate is false-headed (sqbound_29 `depB2_cf4_head`).
So `cf4` has an essential set that is all-false-headed
(`ess_cf4_all_false_headed`): the `[]`-rigidity and
true-side conditions of S1 are vacuous, and the sqbound_29
false-head transfer applies. The one-dimensional bound at
`a = 0` (`hitBound1_cf4_zero`, from
`exists_first_fourth_power` via
`eVal_cf4_pair_eq_zero_iff`) therefore gives
`hitBound2_cf4_via_ess` with
`Phi(a,m) = (sqrt (sqrt m) + 1)^4` — the banked cf4 bound
re-derived through essential short-coord solving. -/

theorem depB2_cf4_nil : depB2 cf4 [] = false := by
  simp [depB2, depPV2f, depThroughPVf, wgt, compCount, cf4]

theorem depB2_cf4_true_singleton : depB2 cf4 [true] = false := by
  simp [depB2, depPV2f, depThroughPVf, wgt, compCount, cf4]

theorem depB2_cf4_false_singleton : depB2 cf4 [false] = false := by
  simp [depB2, depPV2f, depThroughPVf, wgt, compCount, cf4]

theorem cf4_depB2_short {p : List Bool}
    (h : depB2 cf4 p = true) (hl : p.length ≤ 1) : p = [false] := by
  cases p with
  | nil =>
    rw [depB2_cf4_nil] at h
    simp at h
  | cons b q =>
    cases q with
    | nil =>
      cases b with
      | true =>
        rw [depB2_cf4_true_singleton] at h
        simp at h
      | false => rfl
    | cons b2 q2 =>
      simp only [List.length_cons] at hl
      omega

/-- `cf4` has an essential set that is all-false-headed:
there are no short coordinates, long coordinates are
false-headed (sqbound_29). -/
theorem ess_cf4_all_false_headed :
    ∃ S, (∀ p ∈ S, depB2 cf4 p = true) ∧ determinesE cf4 S
      ∧ ∀ p ∈ S, ∃ q, p = false :: q := by
  have hst : straightB cf4 = true := by simp [cf4, straightB]
  obtain ⟨S, hdep, hdet, -, -⟩ := essential_heads_classification hst
  refine ⟨S, hdep, hdet, ?_⟩
  intro p hp
  by_cases hlen : 2 ≤ p.length
  · exact depB2_cf4_head hlen (hdep p hp)
  · have hl : p.length ≤ 1 := by omega
    rw [cf4_depB2_short (hdep p hp) hl]
    exact ⟨[], rfl⟩

theorem hitBound1_cf4_zero :
    HitBound1 (fun t => eVal cf4 (Nat.pair 0 t) = 0)
      (fun m => (Nat.sqrt (Nat.sqrt m) + 1) ^ 4) := by
  intro m _
  obtain ⟨V, hmV, hVle, hV1, hV2, -⟩ := exists_first_fourth_power m
  exact ⟨V, hmV, hVle, (eVal_cf4_pair_eq_zero_iff 0 V).mpr ⟨hV1, hV2⟩⟩

/-- cf4 Phi via essential short-coord solving: all-false-
head essential set + one-dimensional bound at `a = 0`. -/
theorem hitBound2_cf4_via_ess :
    HitBound2 (fun a t => eVal cf4 (Nat.pair a t) = 0)
      (fun _ m => (Nat.sqrt (Nat.sqrt m) + 1) ^ 4) := by
  obtain ⟨S, -, hdet, hfalse⟩ := ess_cf4_all_false_headed
  exact hitBound2_of_falseHead_ess_transfer hdet hfalse hitBound1_cf4_zero

#print axioms depB2_cf4_nil
#print axioms cf4_depB2_short
#print axioms ess_cf4_all_false_headed
#print axioms hitBound2_cf4_via_ess

/-! ## Fresh prescription on the false side at fixed `a` (sqbound_31 S1)

ZOOM false-side essential stratum. Split determination
(sqbound_30 S1) says that at fixed `a`, `eVal cf (pair a t)`
is governed by the true-side values `pathVal q a` (fixed),
the false-side values `pathVal q t` for `false::q` in the
essential set, and — only if `[]` is essential — the whole
input `pair a t` (rigidity: `t` is then forced).

`pair_hit_fresh_of_prescribed` (no-`[]` case): given a
consistent prescription `phi` on coordinates (depth
`D = max coordDepth + 1`), bounded by `B` at depth `<= D`,
with `phi [] >= m`, matching a given simultaneous hit
`t0` on all false-side essential projections, the rebuilt
index `t' = buildCoord D phi` is again a simultaneous hit
at `a`, with `m <= t' <= (B+2)^(2^D)` — the tower bound of
`buildCoord_add_one_le` in terms of the PRESCRIBED bound
`B`, not the given hit `t0`. True-side coordinates need no
prescription (a-fixed); false-side coordinates are read
off `buildCoord_spec`.

`pair_hit_fresh_or_nil`: dropping the no-`[]` hypothesis,
the same conclusion holds with the bound disjunct
`t' <= (B+2)^(2^D)` OR `t' = t0` (the `[]`-essential
rigidity subcase; bound via the given hit, disclosed).
The remaining exact term is the existence of a consistent
`phi <= B(a,m,code)` matching both zeroEq systems on the
false-side essentials (fresh solving, D4 of the record);
transfer from a given hit is this theorem. -/

theorem pair_hit_fresh_of_prescribed {cf1 cf2 : OCode}
    {S1 S2 : List (List Bool)}
    (hd1 : determinesE cf1 S1) (hd2 : determinesE cf2 S2)
    (hdep1 : ∀ p ∈ S1, depB2 cf1 p = true)
    (hdep2 : ∀ p ∈ S2, depB2 cf2 p = true)
    (hnil1 : [] ∉ S1) (hnil2 : [] ∉ S2)
    (a m B t0 : Nat) (phi : List Bool → Nat)
    (hcons : coordConsistent
      (max (coordDepth cf1) (coordDepth cf2) + 1) phi)
    (hB : ∀ p, p.length ≤ max (coordDepth cf1) (coordDepth cf2) + 1 →
      phi p ≤ B)
    (hm : m ≤ phi [])
    (hmatch1 : ∀ q, (false :: q) ∈ S1 → phi q = pathVal q t0)
    (hmatch2 : ∀ q, (false :: q) ∈ S2 → phi q = pathVal q t0)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (B + 2) ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2) + 1))
      ∧ eVal cf1 (Nat.pair a t') = 0
      ∧ eVal cf2 (Nat.pair a t') = 0 := by
  set D := max (coordDepth cf1) (coordDepth cf2) + 1 with hDdef
  have hspec : ∀ q, q.length ≤ D →
      pathVal q (buildCoord D phi) = phi q :=
    fun q hq => buildCoord_spec D phi hcons q hq
  have ht' : buildCoord D phi = phi [] := by
    have h := hspec [] (by simp [hDdef])
    simpa [pathVal] using h
  have hf1 : ∀ q, (false :: q) ∈ S1 →
      pathVal q (buildCoord D phi) = pathVal q t0 := by
    intro q hqmem
    have hlen := depB2_length_le_coordDepth (hdep1 (false :: q) hqmem)
    simp only [List.length_cons] at hlen
    have hle : q.length ≤ D := by
      simp only [hDdef]
      omega
    rw [hspec q hle]
    exact hmatch1 q hqmem
  have hf2 : ∀ q, (false :: q) ∈ S2 →
      pathVal q (buildCoord D phi) = pathVal q t0 := by
    intro q hqmem
    have hlen := depB2_length_le_coordDepth (hdep2 (false :: q) hqmem)
    simp only [List.length_cons] at hlen
    have hle : q.length ≤ D := by
      simp only [hDdef]
      omega
    rw [hspec q hle]
    exact hmatch2 q hqmem
  have hbound := buildCoord_add_one_le D phi B hB
  obtain ⟨hz1', hz2'⟩ := pair_hit_of_false_agree_same_a hd1 hd2 a t0
    (buildCoord D phi)
    (fun hmem => absurd hmem hnil1) (fun hmem => absurd hmem hnil2)
    hf1 hf2 hz1 hz2
  exact ⟨buildCoord D phi, by omega, by omega, hz1', hz2'⟩

/-- Fresh prescription with the `[]`-essential subcase:
bound by the prescribed tower, or `t' = t0` forced when
`[]` is essential for either component. -/
theorem pair_hit_fresh_or_nil {cf1 cf2 : OCode}
    {S1 S2 : List (List Bool)}
    (hd1 : determinesE cf1 S1) (hd2 : determinesE cf2 S2)
    (hdep1 : ∀ p ∈ S1, depB2 cf1 p = true)
    (hdep2 : ∀ p ∈ S2, depB2 cf2 p = true)
    (a m B t0 : Nat) (phi : List Bool → Nat)
    (hcons : coordConsistent
      (max (coordDepth cf1) (coordDepth cf2) + 1) phi)
    (hB : ∀ p, p.length ≤ max (coordDepth cf1) (coordDepth cf2) + 1 →
      phi p ≤ B)
    (hm : m ≤ phi [])
    (hm0 : m ≤ t0)
    (hmatch1 : ∀ q, (false :: q) ∈ S1 → phi q = pathVal q t0)
    (hmatch2 : ∀ q, (false :: q) ∈ S2 → phi q = pathVal q t0)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ (t' ≤ (B + 2) ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2) + 1))
        ∨ t' = t0)
      ∧ eVal cf1 (Nat.pair a t') = 0
      ∧ eVal cf2 (Nat.pair a t') = 0 := by
  by_cases hnil : [] ∈ S1 ∨ [] ∈ S2
  · exact ⟨t0, hm0, Or.inr rfl, hz1, hz2⟩
  · push_neg at hnil
    obtain ⟨t', ht1, ht2, hz1', hz2'⟩ :=
      pair_hit_fresh_of_prescribed hd1 hd2 hdep1 hdep2 hnil.1 hnil.2
        a m B t0 phi hcons hB hm hmatch1 hmatch2 hz1 hz2
    exact ⟨t', ht1, Or.inl ht2, hz1', hz2'⟩

#print axioms pair_hit_fresh_of_prescribed
#print axioms pair_hit_fresh_or_nil

/-! ## Assembly from fresh prescription: comp pullback + prec rounds (sqbound_31 S2)

- `comp_hit_fresh_of_prescribed`: `comp cf cg` hits
  transfer to the fresh false-side rebuild `t'` with the
  prescribed tower bound, for arbitrary outer `cf` and
  essential inner `cg` with `[] ∉ S`: the inner value at
  `pair a t'` equals the inner value at the given hit
  `t0` by same-`a` split agreement (S1/sq30), and the
  outer code is unchanged.
- `precRoundVal_eq_of_true_agree`: prec round values for
  a mixed essential inner `cg` (`[] ∉ S`) depend on the
  seed parameter `a` only through the true-side values
  `pathVal q a` for `true::q ∈ S`: if two seeds agree on
  the true side, all round values agree (induction on
  rounds; the round input's second component agrees by
  the induction hypothesis). This generalises sqbound_29's
  all-false-head `a`-independence (true side vacuous) to
  mixed essential sets, with the true-side agreement as
  the exact remaining hypothesis. -/

theorem comp_hit_fresh_of_prescribed {cf cg : OCode}
    {S : List (List Bool)}
    (hdet : determinesE cg S)
    (hdep : ∀ p ∈ S, depB2 cg p = true) (hnil : [] ∉ S)
    (a m B t0 : Nat) (phi : List Bool → Nat)
    (hcons : coordConsistent (coordDepth cg + 1) phi)
    (hB : ∀ p, p.length ≤ coordDepth cg + 1 → phi p ≤ B)
    (hm : m ≤ phi [])
    (hmatch : ∀ q, (false :: q) ∈ S → phi q = pathVal q t0)
    (hz : eVal (.comp cf cg) (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t' ∧ t' ≤ (B + 2) ^ (2 ^ (coordDepth cg + 1))
      ∧ eVal (.comp cf cg) (Nat.pair a t') = 0 := by
  have hspec : ∀ q, q.length ≤ coordDepth cg + 1 →
      pathVal q (buildCoord (coordDepth cg + 1) phi) = phi q :=
    fun q hq => buildCoord_spec _ phi hcons q hq
  have ht' : buildCoord (coordDepth cg + 1) phi = phi [] := by
    have h := hspec [] (by simp)
    simpa [pathVal] using h
  have hf : ∀ q, (false :: q) ∈ S →
      pathVal q (buildCoord (coordDepth cg + 1) phi) = pathVal q t0 := by
    intro q hqmem
    have hlen := depB2_length_le_coordDepth (hdep (false :: q) hqmem)
    simp only [List.length_cons] at hlen
    rw [hspec q (by omega)]
    exact hmatch q hqmem
  have hval : eVal cg (Nat.pair a (buildCoord (coordDepth cg + 1) phi))
      = eVal cg (Nat.pair a t0) :=
    eVal_pair_eq_of_false_agree_same_a hdet a _ t0
      (fun hmem => absurd hmem hnil) hf
  have hbound := buildCoord_add_one_le (coordDepth cg + 1) phi B hB
  refine ⟨buildCoord (coordDepth cg + 1) phi, by omega, by omega, ?_⟩
  show eVal cf (eVal cg (Nat.pair a (buildCoord (coordDepth cg + 1) phi))) = 0
  rw [hval]
  exact hz

theorem precRoundVal_eq_of_true_agree {cg : OCode}
    {S : List (List Bool)} (hdet : determinesE cg S) (hnil : [] ∉ S)
    {a1 a2 b : Nat}
    (hagree : ∀ q, (true :: q) ∈ S → pathVal q a1 = pathVal q a2)
    (s : Nat) :
    precRoundVal cg a1 b s = precRoundVal cg a2 b s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [precRoundVal]
    rw [ih]
    exact eVal_pair_eq_of_split_agree hdet
      (fun hmem => absurd hmem hnil) hagree (fun q _ => rfl)

#print axioms comp_hit_fresh_of_prescribed
#print axioms precRoundVal_eq_of_true_agree

/-! ## Fresh-prescription instances: cf4 + sq26 singleton (sqbound_31 S3)

Validations of S1's fresh form on the named families
(bound here disclosed via the given hit's values
`pathVal p t0 <= t0`; the unconditional cf4 bound
`Phi = (sqrt (sqrt m) + 1)^4` is sqbound_30):

- `cf4_hit_fresh_instance`: cf4's essential set is
  all-false-headed and `[]`-free (sqbound_30), so the
  fresh theorem applies with `phi = pathVal . t0`.
- `singleton_hit_fresh_instance`: for
  `comp left (comp right right)`, the singleton
  `{[false,false,true]}` determines the value
  (`eVal` is that coordinate), is depB2 (sqbound_26),
  and is `[]`-free and false-headed, so the fresh
  theorem applies directly. -/

theorem cf4_hit_fresh_instance {a m t0 : Nat} (hm0 : m ≤ t0)
    (hz : eVal cf4 (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t' ∧ t' ≤ (t0 + 2) ^ (2 ^ (coordDepth cf4 + 1))
      ∧ eVal cf4 (Nat.pair a t') = 0 := by
  obtain ⟨S, hdep, hdet, hfalse⟩ := ess_cf4_all_false_headed
  have hnil : [] ∉ S := by
    intro hmem
    obtain ⟨q, hq⟩ := hfalse [] hmem
    simp at hq
  obtain ⟨t', ht1, ht2, hz1', -⟩ :=
    pair_hit_fresh_of_prescribed hdet hdet hdep hdep hnil hnil
      a m t0 t0 (fun p => pathVal p t0)
      (pathVal_consistent_point t0 _)
      (fun p _ => pathVal_le p t0) hm0
      (fun q _ => rfl) (fun q _ => rfl) hz hz
  exact ⟨t', ht1, by simpa using ht2, hz1'⟩

theorem singleton_hit_fresh_instance {a m t0 : Nat} (hm0 : m ≤ t0)
    (hz : eVal (.comp .left (.comp .right .right)) (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (t0 + 2)
          ^ (2 ^ (coordDepth (.comp .left (.comp .right .right)) + 1))
      ∧ eVal (.comp .left (.comp .right .right)) (Nat.pair a t') = 0 := by
  have hev : ∀ z, eVal (.comp .left (.comp .right .right)) z
      = pathVal [false, false, true] z := fun z => by simp [eVal, pathVal]
  have hdet : determinesE (.comp .left (.comp .right .right))
      [[false, false, true]] := by
    intro z1 z2 hagree
    have h := hagree [false, false, true] (by simp)
    rw [hev z1, hev z2, h]
  have hdep : ∀ p ∈ [[false, false, true]],
      depB2 (.comp .left (.comp .right .right)) p = true := by
    intro p hp
    simp only [List.mem_singleton] at hp
    rw [hp]
    exact depB2_comp_left_comp_right_right
  have hnil : [] ∉ [[false, false, true]] := by simp
  have hmatch : ∀ q, (false :: q) ∈ [[false, false, true]] →
      (fun p => pathVal p t0) q = pathVal q t0 := fun q _ => rfl
  obtain ⟨t', ht1, ht2, hz1', -⟩ :=
    pair_hit_fresh_of_prescribed hdet hdet hdep hdep hnil hnil
      a m t0 t0 (fun p => pathVal p t0)
      (pathVal_consistent_point t0 _) (fun p _ => pathVal_le p t0) hm0
      hmatch hmatch hz hz
  exact ⟨t', ht1, by simpa using ht2, hz1'⟩

#print axioms cf4_hit_fresh_instance
#print axioms singleton_hit_fresh_instance

/-! ## Least consistent prescription: descent termination (sqbound_32 S1)

ZOOM prescription-existence stratum. Given a simultaneous
hit `t0 >= m`, the assignments `phi p = pathVal p t0` is a
consistent prescription (depth `D`) whose rebuilt index
is `t0` itself. Block descent over essential coordinates
is formalised as well-ordering on the measure
`presMeasure D phi = sum of phi over pathsLE D`: the set
of admissible prescriptions (consistent, `phi [] >= m`,
both values zero at the rebuilt index `buildCoord D phi`)
is nonempty, hence has a least-measure element
(`exists_least_presAdm`, via `Nat.find`). The measure
bounds every prescribed coordinate (`le_presMeasure`),
and the given hit's measure is at most
`(pathsLE D).length * t0` (`presMeasure_le_of_point`).
The least prescription is thus a consistent solution of
both zeroEq systems (in rebuilt-index form) with all
values `<= presMeasure`; bounding that measure in
`(a,m,code)` — uniformly over the given hit — is the
remaining exact term (D4). -/

def presAdm (cf1 cf2 : OCode) (a m D : Nat) (phi : List Bool → Nat) : Prop :=
  coordConsistent D phi ∧ m ≤ phi []
    ∧ eVal cf1 (Nat.pair a (buildCoord D phi)) = 0
    ∧ eVal cf2 (Nat.pair a (buildCoord D phi)) = 0

def presMeasure (D : Nat) (phi : List Bool → Nat) : Nat :=
  ((pathsLE D).map phi).sum

theorem le_map_sum_aux : ∀ (l : List (List Bool)) (f : List Bool → Nat)
    (p : List Bool), p ∈ l → f p ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    intro f p hp
    simp at hp
  | cons q l ih =>
    intro f p hp
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hp with
    | inl h =>
      rw [← h]
      omega
    | inr h =>
      have hle := ih f p h
      omega

theorem le_presMeasure_of_mem {D : Nat} {phi : List Bool → Nat}
    {p : List Bool} (hp : p ∈ pathsLE D) :
    phi p ≤ presMeasure D phi :=
  le_map_sum_aux (pathsLE D) phi p hp

theorem presMeasure_le_of_point (D t0 : Nat) :
    presMeasure D (fun p => pathVal p t0)
      ≤ (pathsLE D).length * t0 := by
  have hgen : ∀ (l : List (List Bool)) (f : List Bool → Nat) (B : Nat),
      (∀ p ∈ l, f p ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro l
    induction l with
    | nil => intro f B _; simp
    | cons q l ih =>
      intro f B hB
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := ih f B (fun p hp => hB p (List.mem_cons_of_mem q hp))
      have h2 := hB q (by simp)
      calc f q + (l.map f).sum ≤ B + l.length * B :=
            Nat.add_le_add h2 h1
        _ = (l.length + 1) * B := by ring
  exact hgen (pathsLE D) _ t0 (fun p _ => pathVal_le p t0)

/-- Descent termination: a least-measure admissible
prescription exists whenever a simultaneous hit
`t0 >= m` is given. -/
theorem exists_least_presAdm {cf1 cf2 : OCode} {a m D t0 : Nat}
    (hm : m ≤ t0)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ phi, presAdm cf1 cf2 a m D phi
      ∧ ∀ phi', presAdm cf1 cf2 a m D phi' →
        presMeasure D phi ≤ presMeasure D phi' := by
  classical
  have hbuild : buildCoord D (fun p => pathVal p t0) = t0 := by
    have h := buildCoord_spec D (fun p => pathVal p t0)
      (pathVal_consistent_point t0 D) [] (by simp)
    simpa [pathVal] using h
  have hadm0 : presAdm cf1 cf2 a m D (fun p => pathVal p t0) :=
    ⟨pathVal_consistent_point t0 D, hm, by rw [hbuild]; exact hz1,
     by rw [hbuild]; exact hz2⟩
  have hex : ∃ n, ∃ phi, presAdm cf1 cf2 a m D phi
      ∧ presMeasure D phi = n :=
    ⟨presMeasure D _, _, hadm0, rfl⟩
  obtain ⟨phi, hadm, hmeas⟩ := Nat.find_spec hex
  refine ⟨phi, hadm, fun phi' hadm' => ?_⟩
  have hle := Nat.find_min' hex (m := presMeasure D phi')
    ⟨phi', hadm', rfl⟩
  omega

#print axioms exists_least_presAdm
#print axioms presMeasure_le_of_point

/-! ## Phi_pair from the least prescription (sqbound_32 S2)

Composition of S1 with `buildCoord_add_one_le`: the least
admissible prescription `phi*` (depth
`D = max coordDepth + 1`) rebuilds to a simultaneous hit
`t' = buildCoord D phi*` with `m <= t'`, all prescribed
values `<= B* := presMeasure D phi*` (S1
`le_presMeasure_of_mem` via `mem_pathsLE`), hence
`t' <= (B*+2)^(2^D)`; and `B* <= (pathsLE D).length * t0`
for the given hit `t0` (minimality vs `pathVal . t0`).
So `Phi_pair(cf1,cf2,a,m) <= ((pathsLE D).length*t0+2)^(2^D)`
whenever a simultaneous hit `t0 >= m` exists — explicit
in `(code, t0)`, with the `(a,m,code)`-uniform bound on
`t0`/`B*` as the remaining exact term (D4). Disjoint
systems have no `t0`, hence no admissible prescription:
the `none` min-form (sqbound_21/30) is the complementary
case. -/

theorem pair_hit_least_prescription {cf1 cf2 : OCode} {a m t0 : Nat}
    (hm : m ≤ t0)
    (hz1 : eVal cf1 (Nat.pair a t0) = 0)
    (hz2 : eVal cf2 (Nat.pair a t0) = 0) :
    ∃ (t' : Nat) (phi : List Bool → Nat),
      presAdm cf1 cf2 a m (max (coordDepth cf1) (coordDepth cf2) + 1) phi
      ∧ (∀ phi', presAdm cf1 cf2 a m
          (max (coordDepth cf1) (coordDepth cf2) + 1) phi' →
        presMeasure (max (coordDepth cf1) (coordDepth cf2) + 1) phi
          ≤ presMeasure (max (coordDepth cf1) (coordDepth cf2) + 1) phi')
      ∧ t' = buildCoord (max (coordDepth cf1) (coordDepth cf2) + 1) phi
      ∧ m ≤ t'
      ∧ t' ≤ ((pathsLE (max (coordDepth cf1) (coordDepth cf2) + 1)).length
          * t0 + 2)
        ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2) + 1))
      ∧ eVal cf1 (Nat.pair a t') = 0
      ∧ eVal cf2 (Nat.pair a t') = 0 := by
  set D := max (coordDepth cf1) (coordDepth cf2) + 1 with hDdef
  obtain ⟨phi, hadm, hmin⟩ := exists_least_presAdm hm hz1 hz2 (D := D)
  have hbuild : buildCoord D (fun p => pathVal p t0) = t0 := by
    have h := buildCoord_spec D (fun p => pathVal p t0)
      (pathVal_consistent_point t0 D) [] (by simp)
    simpa [pathVal] using h
  have hadm0 : presAdm cf1 cf2 a m D (fun p => pathVal p t0) :=
    ⟨pathVal_consistent_point t0 D, hm, by rw [hbuild]; exact hz1,
     by rw [hbuild]; exact hz2⟩
  have hBstar : presMeasure D phi ≤ (pathsLE D).length * t0 :=
    le_trans (hmin _ hadm0) (presMeasure_le_of_point D t0)
  have hcoord : ∀ p, p.length ≤ D → phi p ≤ (pathsLE D).length * t0 := by
    intro p hp
    exact le_trans (le_presMeasure_of_mem ((mem_pathsLE p D).mpr hp))
      hBstar
  have hbound := buildCoord_add_one_le D phi _ hcoord
  have ht' : buildCoord D phi = phi [] := by
    have h := buildCoord_spec D phi hadm.1 [] (by simp)
    simpa [pathVal] using h
  exact ⟨buildCoord D phi, phi, hadm, hmin, rfl, by omega, by omega,
    hadm.2.2.1, hadm.2.2.2⟩

#print axioms pair_hit_least_prescription

/-! ## cf4 least-prescription bound in `(m,code)` (sqbound_32 S3)

Instance of S2 on the cf4 family where the given hit is
itself explicit in `m`: the first fourth-power hit
`V <= (sqrt (sqrt m) + 1)^4` (`exists_first_fourth_power`,
hit by `eVal_cf4_pair_eq_zero_iff`). Here
`coordDepth cf4 = 3`, so `D = 4` and
`(pathsLE 4).length = 31`; the least-prescription bound
becomes `t' <= (31 * (sqrt (sqrt m) + 1)^4 + 2)^16` —
explicit in `(m, code)`, unconditional (no given-hit
term). This is a hit-index bound (weaker than the sharp
sqbound_30 `Phi = (sqrt (sqrt m) + 1)^4`); its role is to
validate the least-prescription route end-to-end on a
named family. Clock verdicts are D5 of the record. -/

theorem cf4_hit_least_bound (a m : Nat) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (31 * ((Nat.sqrt (Nat.sqrt m) + 1) ^ 4) + 2) ^ 16
      ∧ eVal cf4 (Nat.pair a t') = 0 := by
  obtain ⟨V, hmV, hVle, hV1, hV2, -⟩ := exists_first_fourth_power m
  have hzV : eVal cf4 (Nat.pair a V) = 0 :=
    (eVal_cf4_pair_eq_zero_iff a V).mpr ⟨hV1, hV2⟩
  obtain ⟨t', -, -, -, ht1, ht2, hz1', -⟩ :=
    pair_hit_least_prescription hmV hzV hzV (cf1 := cf4) (cf2 := cf4)
  have hlen : (pathsLE (max (coordDepth cf4) (coordDepth cf4) + 1)).length
      = 31 := by decide
  have hb1 : t' ≤ (31 * V + 2) ^ 16 := by
    rw [hlen] at ht2
    simpa using ht2
  exact ⟨t', ht1,
    le_trans hb1 (Nat.pow_le_pow_left (by omega) 16), hz1'⟩

#print axioms cf4_hit_least_bound

/-! ## Zero-coordinate normal form for plain codes (sqbound_33 S1)

ZOOM measure stratum. For succ-free straight codes
(`plainB`: no `succ`/`prec`/`rfind'`), the zero condition
is a finite conjunction of coordinate-vanishing
conditions: there is a list `zeroCoords cf` with
`eVal cf z = 0 <-> forall p in zeroCoords cf,
pathVal p z = 0`. The pullback `pullZ g p` lists the
input coordinates equivalent to `pathVal p (eVal g z) = 0`
(`pullZ_correct`, induction on `g`): `left`/`right`
prepend the head, `pair` splits by `p`'s head (`p = []`
conjoins both components), `comp` composes pullbacks,
`zero`/`query` are vacuous (their values are `0`).
Lengths: pullback paths grow by at most `coordDepth g`
(`pullZ_length_le`), and `zeroCoords` paths lie within
`coordDepth cf` (`zeroCoords_length_le`). Succ codes are
excluded here: their shifted coordinates are the
sqbound_20 `zeroEq_comp_succ_cases`, named as the
remaining extension term in the record. -/

def plainB : OCode → Bool
  | .zero => true
  | .succ => false
  | .left => true
  | .right => true
  | .query => true
  | .pair f g => plainB f && plainB g
  | .comp f g => plainB f && plainB g
  | .prec _ _ => false
  | .rfind' _ => false

def pullZ : OCode → List Bool → List (List Bool)
  | .zero, _ => []
  | .query, _ => []
  | .left, p => [true :: p]
  | .right, p => [false :: p]
  | .succ, _ => []
  | .pair f g, [] => pullZ f [] ++ pullZ g []
  | .pair f g, true :: q => pullZ f q
  | .pair f g, false :: q => pullZ g q
  | .comp f g, p => (pullZ f p).flatMap (fun r => pullZ g r)
  | .prec _ _, _ => []
  | .rfind' _, _ => []

theorem pullZ_correct : ∀ (g : OCode), plainB g = true →
    ∀ (p : List Bool) (z : Nat),
    pathVal p (eVal g z) = 0 ↔ ∀ q ∈ pullZ g p, pathVal q z = 0 := by
  intro g
  induction g with
  | zero =>
    intro _ p z
    simp [pullZ, eVal, pathVal_zero]
  | query =>
    intro _ p z
    simp [pullZ, eVal, pathVal_zero]
  | left =>
    intro _ p z
    simp [pullZ, eVal, pathVal]
  | right =>
    intro _ p z
    simp [pullZ, eVal, pathVal]
  | succ =>
    intro hg
    simp [plainB] at hg
  | pair f g ihf ihg =>
    intro hg p z
    simp only [plainB, Bool.and_eq_true] at hg
    cases p with
    | nil =>
      simp only [pullZ, eVal, pathVal, pair_eq_zero_iff]
      constructor
      · intro h q hq
        cases List.mem_append.mp hq with
        | inl hq =>
          exact (ihf hg.1 [] z).mp h.1 q hq
        | inr hq =>
          exact (ihg hg.2 [] z).mp h.2 q hq
      · intro h
        constructor
        · exact (ihf hg.1 [] z).mpr
            (fun q hq => h q (List.mem_append_left _ hq))
        · exact (ihg hg.2 [] z).mpr
            (fun q hq => h q (List.mem_append_right _ hq))
    | cons b q =>
      cases b with
      | true =>
        simpa [pullZ, eVal, pathVal, Nat.unpair_pair] using
          ihf hg.1 q z
      | false =>
        simpa [pullZ, eVal, pathVal, Nat.unpair_pair] using
          ihg hg.2 q z
  | comp f g ihf ihg =>
    intro hg p z
    simp only [plainB, Bool.and_eq_true] at hg
    simp only [pullZ, eVal]
    rw [ihf hg.1 p (eVal g z)]
    constructor
    · intro h q hq
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
      exact (ihg hg.2 r z).mp (h r hr) q hqr
    · intro h r hr
      exact (ihg hg.2 r z).mpr
        (fun q hq => h q (List.mem_flatMap.mpr ⟨r, hr, hq⟩))
  | prec f g _ _ =>
    intro hg
    simp [plainB] at hg
  | rfind' f _ =>
    intro hg
    simp [plainB] at hg

def zeroCoords : OCode → List (List Bool)
  | .zero => []
  | .query => []
  | .left => [[true]]
  | .right => [[false]]
  | .succ => []
  | .pair f g => zeroCoords f ++ zeroCoords g
  | .comp f g => (zeroCoords f).flatMap (fun r => pullZ g r)
  | .prec _ _ => []
  | .rfind' _ => []

theorem eVal_eq_zero_iff_zeroCoords : ∀ (cf : OCode),
    plainB cf = true → ∀ z,
    eVal cf z = 0 ↔ ∀ p ∈ zeroCoords cf, pathVal p z = 0 := by
  intro cf
  induction cf with
  | zero =>
    intro _ z
    simp [zeroCoords, eVal]
  | query =>
    intro _ z
    simp [zeroCoords, eVal]
  | left =>
    intro _ z
    simp [zeroCoords, eVal, pathVal]
  | right =>
    intro _ z
    simp [zeroCoords, eVal, pathVal]
  | succ =>
    intro hg
    simp [plainB] at hg
  | pair f g ihf ihg =>
    intro hg z
    simp only [plainB, Bool.and_eq_true] at hg
    simp only [zeroCoords, eVal, pair_eq_zero_iff]
    constructor
    · intro h q hq
      cases List.mem_append.mp hq with
      | inl hq => exact (ihf hg.1 z).mp h.1 q hq
      | inr hq => exact (ihg hg.2 z).mp h.2 q hq
    · intro h
      constructor
      · exact (ihf hg.1 z).mpr
          (fun q hq => h q (List.mem_append_left _ hq))
      · exact (ihg hg.2 z).mpr
          (fun q hq => h q (List.mem_append_right _ hq))
  | comp f g ihf ihg =>
    intro hg z
    simp only [plainB, Bool.and_eq_true] at hg
    simp only [zeroCoords, eVal]
    rw [ihf hg.1 (eVal g z)]
    constructor
    · intro h q hq
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
      exact (pullZ_correct g hg.2 r z).mp (h r hr) q hqr
    · intro h r hr
      exact (pullZ_correct g hg.2 r z).mpr
        (fun q hq => h q (List.mem_flatMap.mpr ⟨r, hr, hq⟩))
  | prec f g _ _ =>
    intro hg
    simp [plainB] at hg
  | rfind' f _ =>
    intro hg
    simp [plainB] at hg

theorem pullZ_length_le : ∀ (g : OCode) (p q : List Bool),
    q ∈ pullZ g p → q.length ≤ p.length + coordDepth g := by
  intro g
  induction g with
  | zero =>
    intro p q hq
    simp [pullZ] at hq
  | query =>
    intro p q hq
    simp [pullZ] at hq
  | left =>
    intro p q hq
    simp only [pullZ, List.mem_singleton] at hq
    rw [hq]
    simp [coordDepth]
  | right =>
    intro p q hq
    simp only [pullZ, List.mem_singleton] at hq
    rw [hq]
    simp [coordDepth]
  | succ =>
    intro p q hq
    simp [pullZ] at hq
  | pair f g ihf ihg =>
    intro p q hq
    cases p with
    | nil =>
      simp only [pullZ, coordDepth] at hq ⊢
      cases List.mem_append.mp hq with
      | inl hq =>
        have h := ihf [] q hq
        simp only [List.length_nil, Nat.zero_add] at h
        omega
      | inr hq =>
        have h := ihg [] q hq
        simp only [List.length_nil, Nat.zero_add] at h
        omega
    | cons b p' =>
      cases b with
      | true =>
        have h := ihf p' q hq
        simp only [coordDepth, List.length_cons] at h ⊢
        omega
      | false =>
        have h := ihg p' q hq
        simp only [coordDepth, List.length_cons] at h ⊢
        omega
  | comp f g ihf ihg =>
    intro p q hq
    simp only [pullZ, coordDepth] at hq ⊢
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
    have h1 := ihf p r hr
    have h2 := ihg r q hqr
    omega
  | prec f g _ _ =>
    intro p q hq
    simp [pullZ] at hq
  | rfind' f _ =>
    intro p q hq
    simp [pullZ] at hq

theorem zeroCoords_length_le : ∀ (cf : OCode) (p : List Bool),
    p ∈ zeroCoords cf → p.length ≤ coordDepth cf := by
  intro cf
  induction cf with
  | zero =>
    intro p hp
    simp [zeroCoords] at hp
  | query =>
    intro p hp
    simp [zeroCoords] at hp
  | left =>
    intro p hp
    simp only [zeroCoords, List.mem_singleton] at hp
    rw [hp]
    simp [coordDepth]
  | right =>
    intro p hp
    simp only [zeroCoords, List.mem_singleton] at hp
    rw [hp]
    simp [coordDepth]
  | succ =>
    intro p hp
    simp [zeroCoords] at hp
  | pair f g ihf ihg =>
    intro p hp
    simp only [zeroCoords, coordDepth] at hp ⊢
    cases List.mem_append.mp hp with
    | inl hp =>
      have h := ihf p hp
      omega
    | inr hp =>
      have h := ihg p hp
      omega
  | comp f g ihf ihg =>
    intro p hp
    simp only [zeroCoords, coordDepth] at hp ⊢
    obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
    have h1 := ihf r hr
    have h2 := pullZ_length_le g r p hpr
    omega
  | prec f g _ _ =>
    intro p hp
    simp [zeroCoords] at hp
  | rfind' f _ =>
    intro p hp
    simp [zeroCoords] at hp

#print axioms pullZ_correct
#print axioms eVal_eq_zero_iff_zeroCoords
#print axioms zeroCoords_length_le

/-! ## zeroPoint: uniform hit construction at depth `D` (sqbound_33 S2)

Given a finite list `F` of coordinate paths (the
false-side projections of the zero-coordinate lists) and
a lower bound `m`, `zeroPoint D F m` is an index `t` at
depth `D` with `pathVal q t = 0` for every `q ∈ F` of
length `<= D` (`zeroPoint_spec`), built by recursion on
`D` splitting `F` by head. Its size is uniform in the
depth only: `zeroPoint D F m + 1 <= (m+2)^(2^D)`
(`zeroPoint_bound`, via `pair_add_one_le`). Lower bound:
either `m <= zeroPoint D F m`, or `zeroPoint D F m = 0`
(`zeroPoint_ge_or_zero`); in the latter case every index
satisfying the `F`-conditions is forced `0` unless
`m = 0` (`zeroPoint_zero_forces`: components vanish
recursively), which the given hit in S3 discharges. -/

def zeroPoint : Nat → List (List Bool) → Nat → Nat
  | 0, F, m => if [] ∈ F then 0 else m
  | d + 1, F, m =>
      if [] ∈ F then 0
      else Nat.pair
        (zeroPoint d
          (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
        (zeroPoint d
          (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m)

theorem zeroPoint_spec : ∀ (d : Nat) (F : List (List Bool)) (m : Nat)
    (p : List Bool), p ∈ F → p.length ≤ d →
    pathVal p (zeroPoint d F m) = 0 := by
  intro d
  induction d with
  | zero =>
    intro F m p hpF hlen
    cases p with
    | nil =>
      have h0 : zeroPoint 0 F m = 0 := by simp [zeroPoint, hpF]
      rw [h0]
      rfl
    | cons b q =>
      simp at hlen
  | succ d ih =>
    intro F m p hpF hlen
    by_cases hnil : [] ∈ F
    · have h0 : zeroPoint (d + 1) F m = 0 := by simp [zeroPoint, hnil]
      rw [h0]
      exact pathVal_zero p 0
    · have hz : zeroPoint (d + 1) F m = Nat.pair
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
          (zeroPoint d (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m) := by
        simp [zeroPoint, hnil]
      cases p with
      | nil =>
        exact absurd hpF hnil
      | cons b q =>
        cases b with
        | true =>
          rw [hz]
          simp only [pathVal, Nat.unpair_pair]
          apply ih _ _ _ _ (by
            simp only [List.length_cons] at hlen
            omega)
          exact List.mem_filterMap.mpr ⟨true :: q, hpF, rfl⟩
        | false =>
          rw [hz]
          simp only [pathVal, Nat.unpair_pair]
          apply ih _ _ _ _ (by
            simp only [List.length_cons] at hlen
            omega)
          exact List.mem_filterMap.mpr ⟨false :: q, hpF, rfl⟩

theorem zeroPoint_bound : ∀ (d : Nat) (F : List (List Bool)) (m : Nat),
    zeroPoint d F m + 1 ≤ (m + 2) ^ (2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro F m
    by_cases hnil : [] ∈ F <;> simp [zeroPoint, hnil]
  | succ d ih =>
    intro F m
    by_cases hnil : [] ∈ F
    · have h0 : zeroPoint (d + 1) F m = 0 := by simp [zeroPoint, hnil]
      rw [h0]
      have hpos : 0 < (m + 2) ^ (2 ^ (d + 1)) := by positivity
      omega
    · have hz : zeroPoint (d + 1) F m = Nat.pair
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
          (zeroPoint d (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m) := by
        simp [zeroPoint, hnil]
      rw [hz]
      have hx := ih _ m
      have hy := ih _ m
      have hpair := pair_add_one_le
        (zeroPoint d (F.filterMap (fun p => match p with
          | true :: q => some q
          | _ => none)) m)
        (zeroPoint d (F.filterMap (fun p => match p with
          | false :: q => some q
          | _ => none)) m)
      have hmax : max
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
          (zeroPoint d (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m) + 1 ≤ (m + 2) ^ (2 ^ d) := by omega
      calc Nat.pair _ _ + 1
          ≤ (max _ _ + 1) ^ 2 := hpair
        _ ≤ ((m + 2) ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left hmax 2
        _ = (m + 2) ^ (2 ^ (d + 1)) := by
            rw [← pow_mul]
            congr 1
            rw [pow_succ]

theorem zeroPoint_ge_or_zero : ∀ (d : Nat) (F : List (List Bool))
    (m : Nat),
    m ≤ zeroPoint d F m ∨ zeroPoint d F m = 0 := by
  intro d
  induction d with
  | zero =>
    intro F m
    by_cases hnil : [] ∈ F <;> simp [zeroPoint, hnil]
  | succ d ih =>
    intro F m
    by_cases hnil : [] ∈ F
    · exact Or.inr (by simp [zeroPoint, hnil])
    · have hz : zeroPoint (d + 1) F m = Nat.pair
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
          (zeroPoint d (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m) := by
        simp [zeroPoint, hnil]
      rw [hz]
      cases ih _ m with
      | inl hx =>
        refine Or.inl (le_trans hx ?_)
        have h1 := sq_fst_le_pair
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
          (zeroPoint d (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m)
        rcases Nat.eq_zero_or_pos
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m) with h0 | hpos
        · omega
        · exact le_trans (Nat.le_mul_of_pos_right _ hpos) h1
      | inr hx =>
        cases ih _ m with
        | inl hy =>
          refine Or.inl (le_trans hy ?_)
          have h1 := sq_snd_le_pair
            (zeroPoint d (F.filterMap (fun p => match p with
              | true :: q => some q
              | _ => none)) m)
            (zeroPoint d (F.filterMap (fun p => match p with
              | false :: q => some q
              | _ => none)) m)
          rcases Nat.eq_zero_or_pos
            (zeroPoint d (F.filterMap (fun p => match p with
              | false :: q => some q
              | _ => none)) m) with h0 | hpos
          · omega
          · exact le_trans (Nat.le_mul_of_pos_right _ hpos) h1
        | inr hy =>
          exact Or.inr (by rw [hx, hy]; rfl)

theorem zeroPoint_zero_forces : ∀ (d : Nat) (F : List (List Bool))
    (m t : Nat), zeroPoint d F m = 0 →
    (∀ q ∈ F, q.length ≤ d → pathVal q t = 0) →
    m = 0 ∨ t = 0 := by
  intro d
  induction d with
  | zero =>
    intro F m t hz hcond
    by_cases hnil : [] ∈ F
    · right
      have h := hcond [] hnil (by simp)
      simpa [pathVal] using h
    · left
      have : zeroPoint 0 F m = m := by simp [zeroPoint, hnil]
      omega
  | succ d ih =>
    intro F m t hz hcond
    by_cases hnil : [] ∈ F
    · right
      have h := hcond [] hnil (by simp)
      simpa [pathVal] using h
    · have hz' : Nat.pair
          (zeroPoint d (F.filterMap (fun p => match p with
            | true :: q => some q
            | _ => none)) m)
          (zeroPoint d (F.filterMap (fun p => match p with
            | false :: q => some q
            | _ => none)) m) = 0 := by
        have hze : zeroPoint (d + 1) F m = Nat.pair
            (zeroPoint d (F.filterMap (fun p => match p with
              | true :: q => some q
              | _ => none)) m)
            (zeroPoint d (F.filterMap (fun p => match p with
              | false :: q => some q
              | _ => none)) m) := by
          simp [zeroPoint, hnil]
        rw [← hze]
        exact hz
      obtain ⟨hx, hy⟩ := pair_eq_zero_iff.mp hz'
      have ht1 : m = 0 ∨ t.unpair.1 = 0 :=
        ih _ m t.unpair.1 hx (fun q hq hlen => by
          have hmem : (true :: q) ∈ F :=
            by obtain ⟨p, hp, rfl⟩ := List.mem_filterMap.mp hq; exact hp
          have h := hcond (true :: q) hmem (by
            simp only [List.length_cons]
            omega)
          simpa [pathVal] using h)
      have ht2 : m = 0 ∨ t.unpair.2 = 0 :=
        ih _ m t.unpair.2 hy (fun q hq hlen => by
          have hmem : (false :: q) ∈ F :=
            by obtain ⟨p, hp, rfl⟩ := List.mem_filterMap.mp hq; exact hp
          have h := hcond (false :: q) hmem (by
            simp only [List.length_cons]
            omega)
          simpa [pathVal] using h)
      cases ht1 with
      | inl hm => exact Or.inl hm
      | inr hf =>
        cases ht2 with
        | inl hm => exact Or.inl hm
        | inr hs =>
          right
          have h := Nat.pair_unpair t
          rw [hf, hs] at h
          simpa using h

#print axioms zeroPoint_spec
#print axioms zeroPoint_bound
#print axioms zeroPoint_ge_or_zero
#print axioms zeroPoint_zero_forces

/-! ## Uniform Phi_pair for plain pairs (sqbound_33 S3)

Main theorem: for plain (succ-free straight) `cf1 cf2`,
given any simultaneous hit `t0 >= m`, there is a
simultaneous hit `t'` with
`t' <= (m+2)^(2^D)`, `D = max coordDepth` — bound
explicit in `(m, codeDepth)` only, no `t0` and no `a`
dependence (`pair_hit_bound_plain`). Proof: zero-
coordinate conditions (S1) at `pair a t0`; true-side
conditions are `a`-fixed, the `[]` condition forces
`a = t0 = m = 0` (subcase `t' = 0`), and false-side
conditions are met by `zeroPoint D F m` (S2), whose lower
bound holds via `zeroPoint_ge_or_zero` +
`zeroPoint_zero_forces` against the given hit.
Corollary `hitBound2_pair_plain`: unconditional
`HitBound2` for plain pairs with
`Phi(a,m) = (m+2)^(2^D)`. Instance: `plainB_cf4`
(`cf4` is plain; bound weaker than the sharp sqbound_30
`(sqrt (sqrt m)+1)^4`, validation only). Succ-containing
straight codes remain the extension term (sqbound_20
succ splits), named in the record. -/

theorem pair_hit_bound_plain {cf1 cf2 : OCode}
    (h1 : plainB cf1 = true) (h2 : plainB cf2 = true) (a m : Nat)
    (hex : ∃ t0, m ≤ t0 ∧ eVal cf1 (Nat.pair a t0) = 0
      ∧ eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (m + 2) ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2)))
      ∧ eVal cf1 (Nat.pair a t') = 0
      ∧ eVal cf2 (Nat.pair a t') = 0 := by
  obtain ⟨t0, hm0, hz1, hz2⟩ := hex
  have hZ1 : ∀ p ∈ zeroCoords cf1, pathVal p (Nat.pair a t0) = 0 :=
    (eVal_eq_zero_iff_zeroCoords cf1 h1 _).mp hz1
  have hZ2 : ∀ p ∈ zeroCoords cf2, pathVal p (Nat.pair a t0) = 0 :=
    (eVal_eq_zero_iff_zeroCoords cf2 h2 _).mp hz2
  set Z := zeroCoords cf1 ++ zeroCoords cf2 with hZdef
  have hZ : ∀ p ∈ Z, pathVal p (Nat.pair a t0) = 0 := by
    intro p hp
    rw [hZdef] at hp
    cases List.mem_append.mp hp with
    | inl hp => exact hZ1 p hp
    | inr hp => exact hZ2 p hp
  by_cases hnilZ : [] ∈ Z
  · have hpair0 : Nat.pair a t0 = 0 := by
      have h := hZ [] hnilZ
      simpa [pathVal] using h
    obtain ⟨ha0, ht00⟩ := pair_eq_zero_iff.mp hpair0
    have hm00 : m = 0 := by omega
    refine ⟨0, by omega, Nat.zero_le _, ?_, ?_⟩
    · apply (eVal_eq_zero_iff_zeroCoords cf1 h1 _).mpr
      intro p _
      have h00 : Nat.pair (0 : Nat) 0 = 0 := rfl
      rw [ha0, ht00, h00]
      exact pathVal_zero p 0
    · apply (eVal_eq_zero_iff_zeroCoords cf2 h2 _).mpr
      intro p _
      have h00 : Nat.pair (0 : Nat) 0 = 0 := rfl
      rw [ha0, ht00, h00]
      exact pathVal_zero p 0
  · set F := Z.filterMap (fun p => match p with
      | false :: q => some q
      | _ => none) with hFdef
    set D := max (coordDepth cf1) (coordDepth cf2) with hDdef
    have hFcond : ∀ q ∈ F, q.length ≤ D → pathVal q t0 = 0 := by
      intro q hq _
      rw [hFdef] at hq
      obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
      cases p with
      | nil => simp at hpeq
      | cons b p' =>
        cases b with
        | true => simp at hpeq
        | false =>
          obtain rfl : p' = q := Option.some.inj hpeq
          have h := hZ (false :: q) hpZ
          rwa [pathVal_false_cons_pair] at h
    have hhit1 : eVal cf1 (Nat.pair a (zeroPoint D F m)) = 0 := by
      apply (eVal_eq_zero_iff_zeroCoords cf1 h1 _).mpr
      intro p hp
      have hpZ : p ∈ Z := List.mem_append_left _ hp
      cases p with
      | nil =>
        exact absurd hpZ hnilZ
      | cons b q =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hZ (true :: q) hpZ
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr ⟨false :: q, hpZ, rfl⟩
          · have hlen := zeroCoords_length_le cf1 (false :: q) hp
            simp only [List.length_cons] at hlen
            simp only [hDdef]
            omega
    have hhit2 : eVal cf2 (Nat.pair a (zeroPoint D F m)) = 0 := by
      apply (eVal_eq_zero_iff_zeroCoords cf2 h2 _).mpr
      intro p hp
      have hpZ : p ∈ Z := List.mem_append_right _ hp
      cases p with
      | nil =>
        exact absurd hpZ hnilZ
      | cons b q =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hZ (true :: q) hpZ
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr ⟨false :: q, hpZ, rfl⟩
          · have hlen := zeroCoords_length_le cf2 (false :: q) hp
            simp only [List.length_cons] at hlen
            simp only [hDdef]
            omega
    have hmle : m ≤ zeroPoint D F m := by
      cases zeroPoint_ge_or_zero D F m with
      | inl h => exact h
      | inr hz0 =>
        cases zeroPoint_zero_forces D F m t0 hz0 hFcond with
        | inl hm00 => omega
        | inr ht00 => omega
    have hbound : zeroPoint D F m
        ≤ (m + 2) ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2))) := by
      have h := zeroPoint_bound D F m
      simp only [hDdef] at h ⊢
      omega
    exact ⟨zeroPoint D F m, hmle, hbound, hhit1, hhit2⟩

theorem hitBound2_pair_plain {cf1 cf2 : OCode}
    (h1 : plainB cf1 = true) (h2 : plainB cf2 = true) :
    HitBound2 (fun a t => eVal (.pair cf1 cf2) (Nat.pair a t) = 0)
      (fun _ m => (m + 2) ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2)))) := by
  intro a m hex
  obtain ⟨t0, hm0, hz⟩ := hex
  have hz' : eVal cf1 (Nat.pair a t0) = 0
      ∧ eVal cf2 (Nat.pair a t0) = 0 := by
    have h := hz
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht1, ht2, h1', h2'⟩ :=
    pair_hit_bound_plain h1 h2 a m ⟨t0, hm0, hz'.1, hz'.2⟩
  refine ⟨t', ht1, ht2, ?_⟩
  simp only [eVal]
  exact pair_eq_zero_iff.mpr ⟨h1', h2'⟩

theorem plainB_cf4 : plainB cf4 = true := by decide

#print axioms pair_hit_bound_plain
#print axioms hitBound2_pair_plain

/-! ## Succ boundary regimes: shifted-coordinate characterization (sqbound_34 S1)

ZOOM regime-wise zeroPoint stratum. At a searched input
`pair a t`, the shifted point `pair a t + 1` lies in
exactly one of four regimes (`pair_succ_cases`, from the
sqbound_09 `unpair_succ_*` lemmas): interior
(`a+1 < t`: shifted point `pair (a+1) t`), midpoint wrap
(`a+1 = t`: `pair t 0`), second-part increment
(`t < a`: `pair a (t+1)`), diagonal wrap (`a = t`:
`pair 0 (a+1)`). `pathVal_pair_succ_cases`: shifted
coordinate vanishing is the conjunction of the four
regime implications. `eVal_comp_succ_plain_cases`: for
plain `f`, the zero condition of `comp f succ` is the
four-regime conjunction over `zeroCoords f` at the
shifted points. Lengths: succ adds no coordDepth
(`coordDepth .succ = 0`), so regime conditions stay
within the same depth bound (S3). -/

theorem pair_succ_cases (a t : Nat) :
    (a + 1 < t ∧ Nat.pair a t + 1 = Nat.pair (a + 1) t)
    ∨ (a + 1 = t ∧ Nat.pair a t + 1 = Nat.pair t 0)
    ∨ (t < a ∧ Nat.pair a t + 1 = Nat.pair a (t + 1))
    ∨ (a = t ∧ Nat.pair a t + 1 = Nat.pair 0 (a + 1)) := by
  rcases lt_trichotomy a t with h | h | h
  · by_cases h1 : a + 1 = t
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      have h2 := Nat.pair_unpair (Nat.pair a t + 1)
      rw [unpair_succ_fst_eq_pred h1] at h2
      exact h2.symm
    · have hlt : a + 1 < t := by omega
      refine Or.inl ⟨hlt, ?_⟩
      have h2 := Nat.pair_unpair (Nat.pair a t + 1)
      rw [unpair_succ_fst_lt hlt] at h2
      exact h2.symm
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
    have h2 := Nat.pair_unpair (Nat.pair a t + 1)
    rw [h] at h2
    rw [unpair_succ_diag] at h2
    exact h2.symm
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    have h2 := Nat.pair_unpair (Nat.pair a t + 1)
    rw [unpair_succ_snd_lt h] at h2
    exact h2.symm

theorem pathVal_pair_succ_cases (p : List Bool) (a t : Nat) :
    pathVal p (Nat.pair a t + 1) = 0 ↔
      (a + 1 < t → pathVal p (Nat.pair (a + 1) t) = 0)
      ∧ (a + 1 = t → pathVal p (Nat.pair t 0) = 0)
      ∧ (t < a → pathVal p (Nat.pair a (t + 1)) = 0)
      ∧ (a = t → pathVal p (Nat.pair 0 (a + 1)) = 0) := by
  cases pair_succ_cases a t with
  | inl h =>
    obtain ⟨hreg, heq⟩ := h
    rw [heq]
    constructor
    · intro h0
      refine ⟨fun _ => h0, fun hc => absurd hc (by omega),
        fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩
    · intro h
      exact h.1 hreg
  | inr h =>
    cases h with
    | inl h =>
      obtain ⟨hreg, heq⟩ := h
      rw [heq]
      constructor
      · intro h0
        refine ⟨fun hc => absurd hc (by omega), fun _ => h0,
          fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩
      · intro h
        exact h.2.1 hreg
    | inr h =>
      cases h with
      | inl h =>
        obtain ⟨hreg, heq⟩ := h
        rw [heq]
        constructor
        · intro h0
          refine ⟨fun hc => absurd hc (by omega),
            fun hc => absurd hc (by omega), fun _ => h0,
            fun hc => absurd hc (by omega)⟩
        · intro h
          exact h.2.2.1 hreg
      | inr h =>
        obtain ⟨hreg, heq⟩ := h
        rw [heq]
        constructor
        · intro h0
          refine ⟨fun hc => absurd hc (by omega),
            fun hc => absurd hc (by omega),
            fun hc => absurd hc (by omega), fun _ => h0⟩
        · intro h
          exact h.2.2.2 hreg

theorem eVal_comp_succ_plain_cases {f : OCode} (hf : plainB f = true)
    (a t : Nat) :
    eVal (.comp f .succ) (Nat.pair a t) = 0 ↔
      (a + 1 < t → ∀ p ∈ zeroCoords f, pathVal p (Nat.pair (a + 1) t) = 0)
      ∧ (a + 1 = t → ∀ p ∈ zeroCoords f, pathVal p (Nat.pair t 0) = 0)
      ∧ (t < a → ∀ p ∈ zeroCoords f, pathVal p (Nat.pair a (t + 1)) = 0)
      ∧ (a = t → ∀ p ∈ zeroCoords f, pathVal p (Nat.pair 0 (a + 1)) = 0) := by
  show eVal f (Nat.pair a t + 1) = 0 ↔ _
  rw [eVal_eq_zero_iff_zeroCoords f hf]
  constructor
  · intro h
    refine ⟨fun hr p hp => ?_, fun hr p hp => ?_,
      fun hr p hp => ?_, fun hr p hp => ?_⟩
    · exact ((pathVal_pair_succ_cases p a t).mp (h p hp)).1 hr
    · exact ((pathVal_pair_succ_cases p a t).mp (h p hp)).2.1 hr
    · exact ((pathVal_pair_succ_cases p a t).mp (h p hp)).2.2.1 hr
    · exact ((pathVal_pair_succ_cases p a t).mp (h p hp)).2.2.2 hr
  · intro h p hp
    exact (pathVal_pair_succ_cases p a t).mpr
      ⟨fun hr => h.1 hr p hp, fun hr => h.2.1 hr p hp,
       fun hr => h.2.2.1 hr p hp, fun hr => h.2.2.2 hr p hp⟩

#print axioms pair_succ_cases
#print axioms pathVal_pair_succ_cases
#print axioms eVal_comp_succ_plain_cases

/-! ## Layer codes: plain or one succ layer, regime-A form (sqbound_34 S2)

`layerCoords cf` is `zeroCoords cf` for plain `cf`, and
`zeroCoords f` for a succ-layer code `comp f succ` with
plain `f` (`LayerPlain`); succ adds no coordDepth
(`layerCoords_length_le`). Regime A (`a+1 < t`) is the
only regime needing construction (S3): there the shifted
point is `pair (a+1) t`.

`eVal_layer_A`: in regime A, with true-side conditions
at `a` (plain case) resp. `a+1` (succ-layer case — the
hypotheses are conditional so each case supplies only
the side it reads), no `[]` condition, and false-side
conditions at `t`, the value vanishes.
`layer_facts_A` (converse): a vanishing value in regime
A yields exactly those conditions. Conditions are
conditional in the same way: a plain code never needs
the `a+1` side (its `plainB` is false for succ layers,
and conversely), discharged by the `plainB` equations.
Lengths stay `<= coordDepth cf` (succ adjustment `0`). -/

def layerCoords (cf : OCode) : List (List Bool) :=
  if plainB cf then zeroCoords cf
  else match cf with
    | .comp f .succ => zeroCoords f
    | _ => zeroCoords cf

def LayerPlain (cf : OCode) : Prop :=
  plainB cf = true ∨ ∃ f, cf = .comp f .succ ∧ plainB f = true

theorem layerCoords_length_le {cf : OCode} (hl : LayerPlain cf)
    {p : List Bool} (hp : p ∈ layerCoords cf) :
    p.length ≤ coordDepth cf := by
  cases hl with
  | inl hpB =>
    have hlc : layerCoords cf = zeroCoords cf := by
      simp [layerCoords, hpB]
    rw [hlc] at hp
    exact zeroCoords_length_le cf p hp
  | inr h =>
    obtain ⟨f, rfl, _⟩ := h
    have hlc : layerCoords (.comp f .succ) = zeroCoords f := by
      simp [layerCoords, plainB]
    rw [hlc] at hp
    have hlen := zeroCoords_length_le f p hp
    simpa [coordDepth] using hlen

theorem eVal_layer_A {cf : OCode} {a t : Nat} (hl : LayerPlain cf)
    (hre : a + 1 < t)
    (hT0 : plainB cf = true →
      ∀ q, (true :: q) ∈ layerCoords cf → pathVal q a = 0)
    (hT1 : (∃ f, cf = .comp f .succ ∧ plainB f = true) →
      ∀ q, (true :: q) ∈ layerCoords cf → pathVal q (a + 1) = 0)
    (hnil : [] ∉ layerCoords cf)
    (hF : ∀ q, (false :: q) ∈ layerCoords cf → pathVal q t = 0) :
    eVal cf (Nat.pair a t) = 0 := by
  cases hl with
  | inl hpB =>
    have hlc : layerCoords cf = zeroCoords cf := by
      simp [layerCoords, hpB]
    apply (eVal_eq_zero_iff_zeroCoords cf hpB _).mpr
    intro p hp
    rw [← hlc] at hp
    cases p with
    | nil => exact absurd hp hnil
    | cons b q =>
      cases b with
      | true =>
        rw [pathVal_true_cons_pair]
        exact hT0 hpB q hp
      | false =>
        rw [pathVal_false_cons_pair]
        exact hF q hp
  | inr h =>
    obtain ⟨f, rfl, hf⟩ := h
    have hlc : layerCoords (.comp f .succ) = zeroCoords f := by
      simp [layerCoords, plainB]
    show eVal f (Nat.pair a t + 1) = 0
    have hshift : Nat.pair a t + 1 = Nat.pair (a + 1) t := by
      have h2 := Nat.pair_unpair (Nat.pair a t + 1)
      rw [unpair_succ_fst_lt hre] at h2
      exact h2.symm
    rw [hshift]
    apply (eVal_eq_zero_iff_zeroCoords f hf _).mpr
    intro p hp
    rw [← hlc] at hp
    cases p with
    | nil => exact absurd hp hnil
    | cons b q =>
      cases b with
      | true =>
        rw [pathVal_true_cons_pair]
        exact hT1 ⟨f, rfl, hf⟩ q hp
      | false =>
        rw [pathVal_false_cons_pair]
        exact hF q hp

theorem layer_facts_A {cf : OCode} {a t : Nat} (hl : LayerPlain cf)
    (hre : a + 1 < t) (hz : eVal cf (Nat.pair a t) = 0) :
    (plainB cf = true →
      ∀ q, (true :: q) ∈ layerCoords cf → pathVal q a = 0)
    ∧ ((∃ f, cf = .comp f .succ ∧ plainB f = true) →
      ∀ q, (true :: q) ∈ layerCoords cf → pathVal q (a + 1) = 0)
    ∧ [] ∉ layerCoords cf
    ∧ ∀ q, (false :: q) ∈ layerCoords cf → pathVal q t = 0 := by
  cases hl with
  | inl hpB =>
    have hlc : layerCoords cf = zeroCoords cf := by
      simp [layerCoords, hpB]
    have hcond : ∀ p ∈ zeroCoords cf, pathVal p (Nat.pair a t) = 0 :=
      (eVal_eq_zero_iff_zeroCoords cf hpB _).mp hz
    refine ⟨fun _ q hq => ?_, fun h => ?_, ?_, fun q hq => ?_⟩
    · rw [hlc] at hq
      have h := hcond (true :: q) hq
      rwa [pathVal_true_cons_pair] at h
    · obtain ⟨f, hf, -⟩ := h
      rw [hf] at hpB
      simp [plainB] at hpB
    · intro hmem
      rw [hlc] at hmem
      have h := hcond [] hmem
      simp only [pathVal] at h
      have h1 := sq_fst_le_pair a t
      have hpos : 0 < (a + 1) * (a + 1) := by positivity
      omega
    · rw [hlc] at hq
      have h := hcond (false :: q) hq
      rwa [pathVal_false_cons_pair] at h
  | inr h =>
    obtain ⟨f, rfl, hf⟩ := h
    have hlc : layerCoords (.comp f .succ) = zeroCoords f := by
      simp [layerCoords, plainB]
    have hshift : Nat.pair a t + 1 = Nat.pair (a + 1) t := by
      have h2 := Nat.pair_unpair (Nat.pair a t + 1)
      rw [unpair_succ_fst_lt hre] at h2
      exact h2.symm
    have hcond : ∀ p ∈ zeroCoords f, pathVal p (Nat.pair (a + 1) t) = 0 := by
      have hz2 : eVal f (Nat.pair a t + 1) = 0 := hz
      rw [hshift] at hz2
      exact (eVal_eq_zero_iff_zeroCoords f hf _).mp hz2
    refine ⟨fun hpB => ?_, fun _ q hq => ?_, ?_, fun q hq => ?_⟩
    · simp [plainB] at hpB
    · rw [hlc] at hq
      have h := hcond (true :: q) hq
      rwa [pathVal_true_cons_pair] at h
    · intro hmem
      rw [hlc] at hmem
      have h := hcond [] hmem
      simp only [pathVal] at h
      have h1 := sq_fst_le_pair (a + 1) t
      have hpos : 0 < (a + 1) * (a + 1) := by positivity
      omega
    · rw [hlc] at hq
      have h := hcond (false :: q) hq
      rwa [pathVal_false_cons_pair] at h

#print axioms eVal_layer_A
#print axioms layer_facts_A
#print axioms layerCoords_length_le

/-! ## Uniform Phi_pair for layer pairs, all regimes (sqbound_34 S3)

Main theorem: for `LayerPlain` pairs (plain or one succ
layer, S2), given a simultaneous hit, regime A
(`a+1 < t0`) constructs the fresh hit
`zeroPoint D F (max m (a+2))` via `eVal_layer_A` with
false-side conditions from `zeroPoint_spec` (lengths by
`layerCoords_length_le`, succ adjustment `0`); regimes
B (`a+1 = t0`), C (`t0 < a`), D (`a = t0`) take `t' = t0`
itself, bounded by `a+1` in those regimes. Uniform
bound for all regimes:
`t' <= (max m (a+2) + 2)^(2^D)`, `D = max coordDepth` —
explicit in `(a, m, codeDepth)`, no `t0` dependence.
Corollary `hitBound2_pair_layer`: unconditional
`HitBound2` for layer pairs. Plain pairs recover the
sharper sqbound_33 bound `(m+2)^(2^D)` (no `a`
dependence); both bounds stand, layer bound is the
succ-inclusive one. Remaining term: succ depth `>= 2`
or succ under `pair` components in mixed positions —
regime conditions then iterate shifts (record D4). -/

theorem pair_hit_bound_layer {cf1 cf2 : OCode}
    (hl1 : LayerPlain cf1) (hl2 : LayerPlain cf2) (a m : Nat)
    (hex : ∃ t0, m ≤ t0 ∧ eVal cf1 (Nat.pair a t0) = 0
      ∧ eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (max m (a + 2) + 2)
          ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2)))
      ∧ eVal cf1 (Nat.pair a t') = 0
      ∧ eVal cf2 (Nat.pair a t') = 0 := by
  obtain ⟨t0, hm0, hz1, hz2⟩ := hex
  set Z := layerCoords cf1 ++ layerCoords cf2 with hZdef
  set F := Z.filterMap (fun p => match p with
    | false :: q => some q
    | _ => none) with hFdef
  set D := max (coordDepth cf1) (coordDepth cf2) with hDdef
  have hle_bound : ∀ t : Nat, t ≤ a + 1 →
      t ≤ (max m (a + 2) + 2) ^ (2 ^ D) := by
    intro t ht
    have h1 : a + 1 ≤ max m (a + 2) + 2 := by omega
    have h2 : max m (a + 2) + 2
        ≤ (max m (a + 2) + 2) ^ (2 ^ D) := by
      apply Nat.le_self_pow
      have : 0 < 2 ^ D := by positivity
      omega
    omega
  cases pair_succ_cases a t0 with
  | inl h =>
    obtain ⟨hre, -⟩ := h
    obtain ⟨hT01, hT11, hnil1, hF1⟩ := layer_facts_A hl1 hre hz1
    obtain ⟨hT02, hT12, hnil2, hF2⟩ := layer_facts_A hl2 hre hz2
    have hFcond : ∀ q ∈ F, q.length ≤ D → pathVal q t0 = 0 := by
      intro q hq _
      rw [hFdef] at hq
      obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
      have hpZ' : p ∈ layerCoords cf1 ∨ p ∈ layerCoords cf2 := by
        rw [hZdef] at hpZ
        exact List.mem_append.mp hpZ
      cases p with
      | nil => simp at hpeq
      | cons b p' =>
        cases b with
        | true => simp at hpeq
        | false =>
          obtain rfl : p' = q := Option.some.inj hpeq
          cases hpZ' with
          | inl hp1 => exact hF1 q hp1
          | inr hp2 => exact hF2 q hp2
    have hF1' : ∀ q, (false :: q) ∈ layerCoords cf1 →
        pathVal q (zeroPoint D F (max m (a + 2))) = 0 := by
      intro q hq
      apply zeroPoint_spec
      · exact List.mem_filterMap.mpr
          ⟨false :: q, List.mem_append_left _ hq, rfl⟩
      · have hlen := layerCoords_length_le hl1 hq
        simp only [List.length_cons] at hlen
        simp only [hDdef]
        omega
    have hF2' : ∀ q, (false :: q) ∈ layerCoords cf2 →
        pathVal q (zeroPoint D F (max m (a + 2))) = 0 := by
      intro q hq
      apply zeroPoint_spec
      · exact List.mem_filterMap.mpr
          ⟨false :: q, List.mem_append_right _ hq, rfl⟩
      · have hlen := layerCoords_length_le hl2 hq
        simp only [List.length_cons] at hlen
        simp only [hDdef]
        omega
    have hmle : max m (a + 2) ≤ zeroPoint D F (max m (a + 2)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + 2)) with
      | inl h => exact h
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + 2)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + 2 ≤ max m (a + 2) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hbound := zeroPoint_bound D F (max m (a + 2))
    refine ⟨zeroPoint D F (max m (a + 2)), by omega, by omega,
      eVal_layer_A hl1 hre hT01 hT11 hnil1 hF1',
      eVal_layer_A hl2 hre hT02 hT12 hnil2 hF2'⟩
  | inr h =>
    cases h with
    | inl h =>
      obtain ⟨hreg, -⟩ := h
      exact ⟨t0, hm0, hle_bound t0 (by omega), hz1, hz2⟩
    | inr h =>
      cases h with
      | inl h =>
        obtain ⟨hreg, -⟩ := h
        exact ⟨t0, hm0, hle_bound t0 (by omega), hz1, hz2⟩
      | inr h =>
        obtain ⟨hreg, -⟩ := h
        exact ⟨t0, hm0, hle_bound t0 (by omega), hz1, hz2⟩

theorem hitBound2_pair_layer {cf1 cf2 : OCode}
    (hl1 : LayerPlain cf1) (hl2 : LayerPlain cf2) :
    HitBound2 (fun a t => eVal (.pair cf1 cf2) (Nat.pair a t) = 0)
      (fun a m => (max m (a + 2) + 2)
        ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2)))) := by
  intro a m hex
  obtain ⟨t0, hm0, hz⟩ := hex
  have hz' : eVal cf1 (Nat.pair a t0) = 0
      ∧ eVal cf2 (Nat.pair a t0) = 0 := by
    have h := hz
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht1, ht2, h1', h2'⟩ :=
    pair_hit_bound_layer hl1 hl2 a m ⟨t0, hm0, hz'.1, hz'.2⟩
  refine ⟨t', ht1, ht2, ?_⟩
  simp only [eVal]
  exact pair_eq_zero_iff.mpr ⟨h1', h2'⟩

#print axioms pair_hit_bound_layer
#print axioms hitBound2_pair_layer

/-! ## Iterated succ layers: stripped-core class (sqbound_35 S1)

PHASE 2 fill-in (verdict settled elsewhere; classification
residual A1). `SuccLayerK k cf`: `cf` is plain, or
`cf = comp f succ` with `SuccLayerK (k-1) f` — succ
layers stripped from the comp-inner position, depth
`<= k`, succ under plain/pair structure admitted at the
leaves of the stripping recursion. `stripSucc k cf`
removes up to `k` such layers, landing on a plain core
(`SuccLayerK_plain_core`); plain codes are untouched
(`stripSucc_plain`). Evaluation shifts by the stripped
count: `eVal cf z = eVal (stripSucc k cf) (z + k)`
(`eVal_stripSucc`, induction on `k`). Stripping does not
increase depth: `coordDepth (stripSucc k cf) <=
coordDepth cf` (`coordDepth_stripSucc_le`, succ adds
depth `0`). Interior shifts: `a + k < t` implies
`pair a t + k = pair (a + k) t` (`pair_add_interior`,
induction on `k` via `unpair_succ_fst_lt`). The layer
coordinates are `zeroCoords` of the stripped core,
lengths `<= coordDepth cf` (`layerCoordsK_length_le`). -/

def SuccLayerK : Nat → OCode → Prop
  | 0, cf => plainB cf = true
  | k + 1, cf => plainB cf = true
      ∨ ∃ f, cf = .comp f .succ ∧ SuccLayerK k f

def stripSucc : Nat → OCode → OCode
  | 0, cf => cf
  | k + 1, .comp f .succ => stripSucc k f
  | _, cf => cf

theorem stripSucc_plain : ∀ (k : Nat) (cf : OCode),
    plainB cf = true → stripSucc k cf = cf := by
  intro k
  induction k with
  | zero =>
    intro cf _
    rfl
  | succ k ih =>
    intro cf hp
    cases cf with
    | comp f g =>
      cases g with
      | succ =>
        simp [plainB] at hp
      | _ =>
        rfl
    | _ =>
      rfl

theorem SuccLayerK_plain_core : ∀ (k : Nat) (cf : OCode),
    SuccLayerK k cf → plainB (stripSucc k cf) = true := by
  intro k
  induction k with
  | zero =>
    intro cf h
    exact h
  | succ k ih =>
    intro cf h
    cases h with
    | inl hp =>
      rw [stripSucc_plain (k + 1) cf hp]
      exact hp
    | inr h =>
      obtain ⟨f, rfl, hf⟩ := h
      exact ih f hf

theorem eVal_stripSucc : ∀ (k : Nat) (cf : OCode),
    SuccLayerK k cf → ∀ z,
    eVal cf z = eVal (stripSucc k cf) (z + k) := by
  intro k
  induction k with
  | zero =>
    intro cf _ z
    simp [stripSucc]
  | succ k ih =>
    intro cf h z
    cases h with
    | inl hp =>
      rw [stripSucc_plain (k + 1) cf hp]
      simp
    | inr h =>
      obtain ⟨f, rfl, hf⟩ := h
      have h1 : eVal (.comp f .succ) z = eVal f (z + 1) := rfl
      rw [h1, ih f hf (z + 1)]
      congr 2
      omega

theorem coordDepth_stripSucc_le : ∀ (k : Nat) (cf : OCode),
    coordDepth (stripSucc k cf) ≤ coordDepth cf := by
  intro k
  induction k with
  | zero =>
    intro cf
    simp [stripSucc]
  | succ k ih =>
    intro cf
    cases cf with
    | comp f g =>
      cases g with
      | succ =>
        have h := ih f
        simp only [stripSucc, coordDepth] at h ⊢
        omega
      | _ =>
        simp [stripSucc]
    | _ =>
      simp [stripSucc]

theorem pair_add_interior : ∀ (k a t : Nat), a + k < t →
    Nat.pair a t + k = Nat.pair (a + k) t := by
  intro k
  induction k with
  | zero =>
    intro a t _
    simp
  | succ k ih =>
    intro a t h
    have h1 : Nat.pair a t + (k + 1) = (Nat.pair a t + k) + 1 := by
      omega
    rw [h1, ih a t (by omega)]
    have h2 := Nat.pair_unpair (Nat.pair (a + k) t + 1)
    rw [unpair_succ_fst_lt (by omega)] at h2
    have h3 : a + (k + 1) = a + k + 1 := by omega
    rw [h3]
    exact h2.symm

def layerCoordsK (k : Nat) (cf : OCode) : List (List Bool) :=
  zeroCoords (stripSucc k cf)

theorem layerCoordsK_length_le {k : Nat} {cf : OCode}
    (hl : SuccLayerK k cf) {p : List Bool}
    (hp : p ∈ layerCoordsK k cf) :
    p.length ≤ coordDepth cf :=
  le_trans (zeroCoords_length_le _ p hp)
    (coordDepth_stripSucc_le k cf)

#print axioms eVal_stripSucc
#print axioms pair_add_interior
#print axioms layerCoordsK_length_le

/-! ## Regime-A form for SuccLayerK codes (sqbound_35 S2)

In the interior regime `a + k < t`, the shifted point is
`pair (a+k) t` (`pair_add_interior`), and the value at
`pair a t` is the plain core's value there
(`eVal_stripSucc`). Hence one true-side hypothesis (at
the shifted first coordinate `a+k`, unlike sqbound_34's
two conditional sides), no `[]` condition, and false-side
conditions at `t` give vanishing (`eVal_layerK_A`), and
conversely a vanishing value yields exactly those
conditions (`layerK_facts_A`); `[]` is excluded in regime
A since `pair (a+k) t = 0` would force `t = 0 <= a+k`.
This is sqbound_34's layer lemma with `1` replaced by
the stripped depth `k` throughout. -/

theorem eVal_layerK_A {k : Nat} {cf : OCode} {a t : Nat}
    (hl : SuccLayerK k cf) (hre : a + k < t)
    (hT : ∀ q, (true :: q) ∈ layerCoordsK k cf →
      pathVal q (a + k) = 0)
    (hnil : [] ∉ layerCoordsK k cf)
    (hF : ∀ q, (false :: q) ∈ layerCoordsK k cf →
      pathVal q t = 0) :
    eVal cf (Nat.pair a t) = 0 := by
  have hcore : plainB (stripSucc k cf) = true :=
    SuccLayerK_plain_core k cf hl
  rw [eVal_stripSucc k cf hl (Nat.pair a t), pair_add_interior k a t hre]
  apply (eVal_eq_zero_iff_zeroCoords _ hcore _).mpr
  intro p hp
  cases p with
  | nil => exact absurd hp hnil
  | cons b q =>
    cases b with
    | true =>
      rw [pathVal_true_cons_pair]
      exact hT q hp
    | false =>
      rw [pathVal_false_cons_pair]
      exact hF q hp

theorem layerK_facts_A {k : Nat} {cf : OCode} {a t : Nat}
    (hl : SuccLayerK k cf) (hre : a + k < t)
    (hz : eVal cf (Nat.pair a t) = 0) :
    (∀ q, (true :: q) ∈ layerCoordsK k cf → pathVal q (a + k) = 0)
    ∧ [] ∉ layerCoordsK k cf
    ∧ ∀ q, (false :: q) ∈ layerCoordsK k cf → pathVal q t = 0 := by
  have hcore : plainB (stripSucc k cf) = true :=
    SuccLayerK_plain_core k cf hl
  rw [eVal_stripSucc k cf hl (Nat.pair a t),
    pair_add_interior k a t hre] at hz
  have hcond : ∀ p ∈ layerCoordsK k cf,
      pathVal p (Nat.pair (a + k) t) = 0 :=
    (eVal_eq_zero_iff_zeroCoords _ hcore _).mp hz
  refine ⟨fun q hq => ?_, ?_, fun q hq => ?_⟩
  · have h := hcond (true :: q) hq
    rwa [pathVal_true_cons_pair] at h
  · intro hmem
    have h := hcond [] hmem
    simp only [pathVal] at h
    obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp h
    omega
  · have h := hcond (false :: q) hq
    rwa [pathVal_false_cons_pair] at h

#print axioms eVal_layerK_A
#print axioms layerK_facts_A

/-! ## Uniform Phi_pair for SuccLayerK pairs (sqbound_35 S3)

Main theorem: for `SuccLayerK k1 cf1`, `SuccLayerK k2 cf2`
(any succ depths, succ under pair components admitted by
the class recursion), given a simultaneous hit, there is
one with
`t' <= (max m (a + max k1 k2 + 1) + 2)^(2^D)`,
`D = max coordDepth` — explicit in
`(a, m, codeDepth, succDepth)`, no `t0` dependence.
Case split on the maximal shift: if `a + K < t0`
(`K = max k1 k2`), regime A (S2) constructs
`zeroPoint D F (max m (a+K+1))`; else `t0 <= a + K` and
the given hit itself is within the bound. Corollary
`hitBound2_pair_layerK`. Recovery: `k = 0` is the plain
case (sqbound_33's sharper `(m+2)^(2^D)` also stands;
this bound has the `a+K` term), `k = 1` recovers
sqbound_34's layer bound shape. Remaining: succ in
comp-outer position over non-plain cores (pullback of
regime conditions through a SuccLayerK outer code) and
prec/rfind' — record D4. Assembly: sq31 pullbacks with
plain/layerK inners via S2 forms. -/

theorem pair_hit_bound_layerK {k1 k2 : Nat} {cf1 cf2 : OCode}
    (hl1 : SuccLayerK k1 cf1) (hl2 : SuccLayerK k2 cf2) (a m : Nat)
    (hex : ∃ t0, m ≤ t0 ∧ eVal cf1 (Nat.pair a t0) = 0
      ∧ eVal cf2 (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (max m (a + max k1 k2 + 1) + 2)
          ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2)))
      ∧ eVal cf1 (Nat.pair a t') = 0
      ∧ eVal cf2 (Nat.pair a t') = 0 := by
  obtain ⟨t0, hm0, hz1, hz2⟩ := hex
  set K := max k1 k2 with hKdef
  set D := max (coordDepth cf1) (coordDepth cf2) with hDdef
  have hle_bound : ∀ t : Nat, t ≤ a + K →
      t ≤ (max m (a + K + 1) + 2) ^ (2 ^ D) := by
    intro t ht
    have h1 : a + K ≤ max m (a + K + 1) + 2 := by omega
    have h2 : max m (a + K + 1) + 2
        ≤ (max m (a + K + 1) + 2) ^ (2 ^ D) := by
      apply Nat.le_self_pow
      have : 0 < 2 ^ D := by positivity
      omega
    omega
  by_cases hre : a + K < t0
  · have hre1 : a + k1 < t0 := by
      have : k1 ≤ K := le_max_left _ _
      omega
    have hre2 : a + k2 < t0 := by
      have : k2 ≤ K := le_max_right _ _
      omega
    obtain ⟨hT1, hnil1, hF1⟩ := layerK_facts_A hl1 hre1 hz1
    obtain ⟨hT2, hnil2, hF2⟩ := layerK_facts_A hl2 hre2 hz2
    set Z := layerCoordsK k1 cf1 ++ layerCoordsK k2 cf2 with hZdef
    set F := Z.filterMap (fun p => match p with
      | false :: q => some q
      | _ => none) with hFdef
    have hFcond : ∀ q ∈ F, q.length ≤ D → pathVal q t0 = 0 := by
      intro q hq _
      rw [hFdef] at hq
      obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
      have hpZ' : p ∈ layerCoordsK k1 cf1
          ∨ p ∈ layerCoordsK k2 cf2 := by
        rw [hZdef] at hpZ
        exact List.mem_append.mp hpZ
      cases p with
      | nil => simp at hpeq
      | cons b p' =>
        cases b with
        | true => simp at hpeq
        | false =>
          obtain rfl : p' = q := Option.some.inj hpeq
          cases hpZ' with
          | inl hp1 => exact hF1 q hp1
          | inr hp2 => exact hF2 q hp2
    have hF1' : ∀ q, (false :: q) ∈ layerCoordsK k1 cf1 →
        pathVal q (zeroPoint D F (max m (a + K + 1))) = 0 := by
      intro q hq
      apply zeroPoint_spec
      · exact List.mem_filterMap.mpr
          ⟨false :: q, List.mem_append_left _ hq, rfl⟩
      · have hlen := layerCoordsK_length_le hl1 hq
        simp only [List.length_cons] at hlen
        simp only [hDdef]
        omega
    have hF2' : ∀ q, (false :: q) ∈ layerCoordsK k2 cf2 →
        pathVal q (zeroPoint D F (max m (a + K + 1))) = 0 := by
      intro q hq
      apply zeroPoint_spec
      · exact List.mem_filterMap.mpr
          ⟨false :: q, List.mem_append_right _ hq, rfl⟩
      · have hlen := layerCoordsK_length_le hl2 hq
        simp only [List.length_cons] at hlen
        simp only [hDdef]
        omega
    have hre1' : a + k1 < zeroPoint D F (max m (a + K + 1)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + K + 1)) with
      | inl h =>
        have hk : k1 ≤ K := le_max_left _ _
        omega
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + K + 1)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + K + 1 ≤ max m (a + K + 1) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hre2' : a + k2 < zeroPoint D F (max m (a + K + 1)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + K + 1)) with
      | inl h =>
        have hk : k2 ≤ K := le_max_right _ _
        omega
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + K + 1)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + K + 1 ≤ max m (a + K + 1) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hmle : m ≤ zeroPoint D F (max m (a + K + 1)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + K + 1)) with
      | inl h =>
        exact le_trans (le_max_left _ _) h
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + K + 1)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + K + 1 ≤ max m (a + K + 1) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hbound := zeroPoint_bound D F (max m (a + K + 1))
    refine ⟨zeroPoint D F (max m (a + K + 1)), hmle, by omega,
      eVal_layerK_A hl1 hre1' hT1 hnil1 hF1',
      eVal_layerK_A hl2 hre2' hT2 hnil2 hF2'⟩
  · have ht0le : t0 ≤ a + K := by omega
    exact ⟨t0, hm0, hle_bound t0 ht0le, hz1, hz2⟩

theorem hitBound2_pair_layerK {k1 k2 : Nat} {cf1 cf2 : OCode}
    (hl1 : SuccLayerK k1 cf1) (hl2 : SuccLayerK k2 cf2) :
    HitBound2 (fun a t => eVal (.pair cf1 cf2) (Nat.pair a t) = 0)
      (fun a m => (max m (a + max k1 k2 + 1) + 2)
        ^ (2 ^ (max (coordDepth cf1) (coordDepth cf2)))) := by
  intro a m hex
  obtain ⟨t0, hm0, hz⟩ := hex
  have hz' : eVal cf1 (Nat.pair a t0) = 0
      ∧ eVal cf2 (Nat.pair a t0) = 0 := by
    have h := hz
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht1, ht2, h1', h2'⟩ :=
    pair_hit_bound_layerK hl1 hl2 a m ⟨t0, hm0, hz'.1, hz'.2⟩
  refine ⟨t', ht1, ht2, ?_⟩
  simp only [eVal]
  exact pair_eq_zero_iff.mpr ⟨h1', h2'⟩

#print axioms pair_hit_bound_layerK
#print axioms hitBound2_pair_layerK

/-! ## Shifted-coordinate pullback + comp-outer composed form (sqbound_36 S1)

PHASE 2 fill-in. `shiftCoords k pref p`: coordinate paths
on the current input `w` equivalent to
`pathVal p (pathVal pref w + k) = 0` under interior
regimes along `p` (`none` = unsatisfiable terminal
`current + k = 0` with `k >= 1`). Recursion on `p`:
`true` accumulates the shift (`pref ++ [true]`),
`false` unshifts (second coordinate of the interior
shifted point is unshifted, giving one appended path).
`pathVal_add_iff_shiftCoords`: the iff, given interior
inequalities at every prefix of `pref ++ p`.
`compOuterCoords coreCg coreF k`: composed coordinates
for `eVal (comp cg f)` (cg stripped to `coreCg` with
shift `k`, f stripped to `coreF`), with the
unsatisfiable case encoded by the empty path.
`eVal_comp_outer_A`: in the doubly-interior regime
(`a + k1 < t`, interior inequalities for the composed
shift at `w = eVal coreF (pair (a+k1) t)`), vanishing of
`comp cg f` at `pair a t` is vanishing of all composed
coordinates at `pair (a+k1) t`. Lengths:
`shiftCoords_length`, `compOuterCoords_length_le`. -/

theorem pathVal_append_gen : ∀ (pref q : List Bool) (w : Nat),
    pathVal (pref ++ q) w = pathVal q (pathVal pref w) := by
  intro pref q
  induction q generalizing pref with
  | nil =>
    intro w
    simp [pathVal]
  | cons b q ih =>
    intro w
    have h1 : pref ++ b :: q = (pref ++ [b]) ++ q := by
      simp [List.append_assoc]
    rw [h1, ih (pref ++ [b]) w, pathVal_append pref b w]
    rfl

def shiftCoords : Nat → List Bool → List Bool →
    Option (List (List Bool))
  | k, pref, [] => if k = 0 then some [pref] else none
  | k, pref, true :: q => shiftCoords k (pref ++ [true]) q
  | _, pref, false :: q => some [pref ++ false :: q]

theorem shiftCoords_length : ∀ (k : Nat) (pref p : List Bool)
    (sc : List (List Bool)), shiftCoords k pref p = some sc →
    ∀ r ∈ sc, r.length ≤ pref.length + p.length := by
  intro k pref p
  induction p generalizing pref with
  | nil =>
    intro sc hsc r hr
    by_cases hk : k = 0
    · simp [shiftCoords, hk] at hsc
      rw [← hsc] at hr
      simp only [List.mem_singleton] at hr
      rw [hr]
      simp
    · simp [shiftCoords, hk] at hsc
  | cons b q ih =>
    intro sc hsc r hr
    cases b with
    | true =>
      have h := ih (pref ++ [true]) sc hsc r hr
      simp only [List.length_append, List.length_cons,
        List.length_singleton] at h ⊢
      omega
    | false =>
      simp only [shiftCoords] at hsc
      rw [← hsc] at hr
      simp only [List.mem_singleton] at hr
      rw [hr]
      simp [List.length_append]

theorem pathVal_add_iff_shiftCoords : ∀ (p : List Bool) (k : Nat)
    (pref : List Bool) (w : Nat),
    (∀ (u sfx : List Bool), u ++ sfx = pref ++ p →
      pathVal (u ++ [true]) w + k < pathVal (u ++ [false]) w) →
    (pathVal p (pathVal pref w + k) = 0 ↔
      ∃ sc, shiftCoords k pref p = some sc
        ∧ ∀ r ∈ sc, pathVal r w = 0) := by
  intro p
  induction p with
  | nil =>
    intro k pref w _
    by_cases hk : k = 0
    · subst hk
      simp [shiftCoords, pathVal]
    · have hne : pathVal pref w + k ≠ 0 := by omega
      simp [shiftCoords, hk, pathVal, hne]
  | cons b q ih =>
    intro k pref w hint
    have h0 : pathVal (pref ++ [true]) w + k
        < pathVal (pref ++ [false]) w :=
      hint pref (b :: q) rfl
    have hfst : (pathVal pref w).unpair.1
        = pathVal (pref ++ [true]) w := by
      rw [pathVal_append]
      rfl
    have hsnd : (pathVal pref w).unpair.2
        = pathVal (pref ++ [false]) w := by
      rw [pathVal_append]
      rfl
    have hpair : pathVal pref w + k
        = Nat.pair (pathVal (pref ++ [true]) w + k)
            (pathVal (pref ++ [false]) w) := by
      have h1 : Nat.pair (pathVal pref w).unpair.1
          (pathVal pref w).unpair.2 + k
          = Nat.pair ((pathVal pref w).unpair.1 + k)
              (pathVal pref w).unpair.2 :=
        pair_add_interior k _ _ (by rwa [hfst, hsnd] at h0 ⊢; exact h0)
      rwa [Nat.pair_unpair, hfst, hsnd] at h1 ⊢
    cases b with
    | true =>
      have hL : pathVal (true :: q) (pathVal pref w + k)
          = pathVal q (pathVal (pref ++ [true]) w + k) := by
        rw [hpair]
        simp [pathVal, Nat.unpair_pair]
      rw [hL]
      have hint' : ∀ (u sfx : List Bool),
          u ++ sfx = (pref ++ [true]) ++ q →
          pathVal (u ++ [true]) w + k < pathVal (u ++ [false]) w := by
        intro u sfx hu
        apply hint u sfx
        rw [hu]
        simp [List.append_assoc]
      exact ih k (pref ++ [true]) w hint'
    | false =>
      have hL : pathVal (false :: q) (pathVal pref w + k)
          = pathVal (pref ++ false :: q) w := by
        rw [hpair, pathVal_append_gen (pref ++ [false]) q w]
        simp [pathVal, Nat.unpair_pair, pathVal_append]
      rw [hL]
      constructor
      · intro h
        exact ⟨[pref ++ false :: q], rfl, fun r hr => by
          simp only [List.mem_singleton] at hr
          rw [hr]
          exact h⟩
      · rintro ⟨sc, hsc, hr⟩
        simp only [shiftCoords] at hsc
        rw [← hsc] at hr
        exact hr _ (by simp)

def compOuterCoords (coreCg coreF : OCode) (k : Nat) :
    List (List Bool) :=
  (zeroCoords coreCg).flatMap (fun p =>
    match shiftCoords k [] p with
    | some sc => sc.flatMap (pullZ coreF)
    | none => [[]])

theorem compOuterCoords_length_le {coreCg coreF : OCode} {k : Nat}
    {q : List Bool} (hq : q ∈ compOuterCoords coreCg coreF k) :
    q.length ≤ coordDepth coreCg + coordDepth coreF := by
  rw [compOuterCoords] at hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  have hp1 : p.length ≤ coordDepth coreCg :=
    zeroCoords_length_le coreCg p hp
  cases hsc : shiftCoords k [] p with
  | none =>
    simp only [List.mem_singleton] at hq
    rw [hq]
    simp
  | some sc =>
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
    have hr1 : r.length ≤ p.length := by
      have h := shiftCoords_length k [] p sc hsc r hr
      simpa using h
    have h2 := pullZ_length_le coreF r q hqr
    omega

theorem eVal_comp_outer_A {cg f : OCode} {k1 k2 a t : Nat}
    (hlcg : SuccLayerK k2 cg) (hlf : SuccLayerK k1 f)
    (hre : a + k1 < t)
    (hint : ∀ p ∈ zeroCoords (stripSucc k2 cg),
      ∀ (u sfx : List Bool), u ++ sfx = p →
        pathVal (u ++ [true])
            (eVal (stripSucc k1 f) (Nat.pair (a + k1) t)) + k2
          < pathVal (u ++ [false])
            (eVal (stripSucc k1 f) (Nat.pair (a + k1) t))) :
    eVal (.comp cg f) (Nat.pair a t) = 0 ↔
      ∀ q ∈ compOuterCoords (stripSucc k2 cg) (stripSucc k1 f) k2,
        pathVal q (Nat.pair (a + k1) t) = 0 := by
  have hc1 : plainB (stripSucc k1 f) = true :=
    SuccLayerK_plain_core k1 f hlf
  have hc2 : plainB (stripSucc k2 cg) = true :=
    SuccLayerK_plain_core k2 cg hlcg
  have hshift : Nat.pair a t + k1 = Nat.pair (a + k1) t :=
    pair_add_interior k1 a t hre
  have hmain : eVal (.comp cg f) (Nat.pair a t) = 0 ↔
      ∀ p ∈ zeroCoords (stripSucc k2 cg),
        pathVal p (eVal (stripSucc k1 f) (Nat.pair (a + k1) t) + k2) = 0 := by
    show eVal cg (eVal f (Nat.pair a t)) = 0 ↔ _
    rw [eVal_stripSucc k2 cg hlcg, eVal_stripSucc k1 f hlf (Nat.pair a t),
      hshift]
    exact eVal_eq_zero_iff_zeroCoords _ hc2 _
  rw [hmain]
  constructor
  · intro h q hq
    rw [compOuterCoords] at hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    cases hsc : shiftCoords k2 [] p with
    | none =>
      exfalso
      obtain ⟨sc, hsc2, -⟩ :=
        (pathVal_add_iff_shiftCoords p k2 []
          (eVal (stripSucc k1 f) (Nat.pair (a + k1) t))
          (hint p hp)).mp (h p hp)
      rw [hsc] at hsc2
      exact Option.noConfusion hsc2
    | some sc =>
      have hiff := (pathVal_add_iff_shiftCoords p k2 []
        (eVal (stripSucc k1 f) (Nat.pair (a + k1) t))
        (hint p hp)).mp (h p hp)
      obtain ⟨sc', hsc', hr⟩ := hiff
      rw [hsc] at hsc'
      obtain rfl : sc' = sc := Option.some.inj hsc'
      obtain ⟨r, hrsc, hqr⟩ := List.mem_flatMap.mp hq
      exact (pullZ_correct _ hc1 r _).mp (hr r hrsc) q hqr
  · intro h p hp
    cases hsc : shiftCoords k2 [] p with
    | none =>
      exfalso
      have hmem : [] ∈ compOuterCoords (stripSucc k2 cg)
          (stripSucc k1 f) k2 := by
        rw [compOuterCoords]
        exact List.mem_flatMap.mpr ⟨p, hp, by rw [hsc]; simp⟩
      have hh := h [] hmem
      simp only [pathVal] at hh
      obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
      omega
    | some sc =>
      apply (pathVal_add_iff_shiftCoords p k2 []
        (eVal (stripSucc k1 f) (Nat.pair (a + k1) t))
        (hint p hp)).mpr
      refine ⟨sc, hsc, fun r hrsc => ?_⟩
      apply (pullZ_correct _ hc1 r _).mpr
      intro q hqr
      apply h
      rw [compOuterCoords]
      exact List.mem_flatMap.mpr ⟨p, hp, by
        rw [hsc]
        exact List.mem_flatMap.mpr ⟨r, hrsc, hqr⟩⟩

#print axioms pathVal_add_iff_shiftCoords
#print axioms eVal_comp_outer_A
#print axioms compOuterCoords_length_le

/-! ## Equality-form pullback + prec rounds for SuccLayerK (sqbound_36 S2)

`pullZ_eq`: pullback agreement form (agreement on
`pullZ g p` coordinates gives agreement of
`pathVal p (eVal g .)`), by induction on `g`.
`not_mem_pullZ_nil` / `not_mem_zeroCoords_nil`: the
empty path is never a pullback/zero coordinate of a
plain code. `eVal_eq_of_zeroCoords_agree`: plain values
agreeing on `zeroCoords` are equal (induction via
`pullZ_eq`). Application: `precRoundVal_layerK_eq` —
prec round values for SuccLayerK `cg` depend on the seed
`a` only through true-side values at `a + k`
(preserved by hypothesis), under per-round interior
regimes `a + k < pair i (round i)`; induction on rounds
via the stripped core and `eVal_eq_of_zeroCoords_agree`.
This generalises sqbound_31's `precRoundVal_eq_of_true_
agree` (mixed ess, `[]`-free) to SuccLayerK inners. -/

theorem not_mem_pullZ_nil : ∀ (g : OCode) (p : List Bool),
    [] ∉ pullZ g p := by
  intro g
  induction g with
  | zero => intro p; simp [pullZ]
  | query => intro p; simp [pullZ]
  | left => intro p; simp [pullZ]
  | right => intro p; simp [pullZ]
  | succ => intro p; simp [pullZ]
  | pair f g ihf ihg =>
    intro p
    cases p with
    | nil =>
      simp only [pullZ, not_append]
      exact ⟨ihf [], ihg []⟩
    | cons b q =>
      cases b with
      | true => exact ihf q
      | false => exact ihg q
  | comp f g ihf ihg =>
    intro p hp
    simp only [pullZ] at hp
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hp
    exact ihg r hr
  | prec f g _ _ => intro p; simp [pullZ]
  | rfind' f _ => intro p; simp [pullZ]

theorem not_mem_zeroCoords_nil : ∀ (cf : OCode), [] ∉ zeroCoords cf := by
  intro cf
  induction cf with
  | zero => simp [zeroCoords]
  | query => simp [zeroCoords]
  | left => simp [zeroCoords]
  | right => simp [zeroCoords]
  | succ => simp [zeroCoords]
  | pair f g ihf ihg =>
    simp only [zeroCoords, not_append]
    exact ⟨ihf, ihg⟩
  | comp f g ihf ihg =>
    intro hp
    simp only [zeroCoords] at hp
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hp
    exact not_mem_pullZ_nil g r hr
  | prec f g _ _ => simp [zeroCoords]
  | rfind' f _ => simp [zeroCoords]

theorem pullZ_eq : ∀ (g : OCode), plainB g = true →
    ∀ (p : List Bool) (x y : Nat),
    (∀ r ∈ pullZ g p, pathVal r x = pathVal r y) →
    pathVal p (eVal g x) = pathVal p (eVal g y) := by
  intro g
  induction g with
  | zero =>
    intro _ p x y _
    simp [eVal, pathVal_zero]
  | query =>
    intro _ p x y _
    simp [eVal, pathVal_zero]
  | left =>
    intro _ p x y h
    have h1 := h (true :: p) (by simp [pullZ])
    simpa [eVal, pathVal] using h1
  | right =>
    intro _ p x y h
    have h1 := h (false :: p) (by simp [pullZ])
    simpa [eVal, pathVal] using h1
  | succ =>
    intro hg
    simp [plainB] at hg
  | pair f g ihf ihg =>
    intro hg p x y h
    simp only [plainB, Bool.and_eq_true] at hg
    cases p with
    | nil =>
      have e1 : eVal f x = eVal f y :=
        ihf hg.1 [] x y (fun r hr => h r (by
          simp only [pullZ]
          exact List.mem_append_left _ hr))
      have e2 : eVal g x = eVal g y :=
        ihg hg.2 [] x y (fun r hr => h r (by
          simp only [pullZ]
          exact List.mem_append_right _ hr))
      simp [eVal, pathVal, e1, e2]
    | cons b q =>
      cases b with
      | true =>
        have h1 : pathVal q (eVal f x) = pathVal q (eVal f y) :=
          ihf hg.1 q x y (fun r hr => h r (by
            simp only [pullZ]
            exact hr))
        simpa [eVal, pathVal, Nat.unpair_pair] using h1
      | false =>
        have h1 : pathVal q (eVal g x) = pathVal q (eVal g y) :=
          ihg hg.2 q x y (fun r hr => h r (by
            simp only [pullZ]
            exact hr))
        simpa [eVal, pathVal, Nat.unpair_pair] using h1
  | comp f g ihf ihg =>
    intro hg p x y h
    simp only [plainB, Bool.and_eq_true] at hg
    simp only [eVal]
    apply ihf hg.1 p (eVal g x) (eVal g y)
    intro r hr
    apply ihg hg.2 r x y
    intro s hs
    apply h
    simp only [pullZ]
    exact List.mem_flatMap.mpr ⟨r, hr, hs⟩
  | prec f g _ _ =>
    intro hg
    simp [plainB] at hg
  | rfind' f _ =>
    intro hg
    simp [plainB] at hg

theorem eVal_eq_of_zeroCoords_agree : ∀ (cf : OCode),
    plainB cf = true → ∀ x y : Nat,
    (∀ p ∈ zeroCoords cf, pathVal p x = pathVal p y) →
    eVal cf x = eVal cf y := by
  intro cf
  induction cf with
  | zero =>
    intro _ x y _
    rfl
  | query =>
    intro _ x y _
    rfl
  | left =>
    intro _ x y h
    have h1 := h [true] (by simp [zeroCoords])
    simpa [eVal, pathVal] using h1
  | right =>
    intro _ x y h
    have h1 := h [false] (by simp [zeroCoords])
    simpa [eVal, pathVal] using h1
  | succ =>
    intro hg
    simp [plainB] at hg
  | pair f g ihf ihg =>
    intro hg x y h
    simp only [plainB, Bool.and_eq_true] at hg
    have e1 : eVal f x = eVal f y :=
      ihf hg.1 x y (fun p hp => h p (by
        simp only [zeroCoords]
        exact List.mem_append_left _ hp))
    have e2 : eVal g x = eVal g y :=
      ihg hg.2 x y (fun p hp => h p (by
        simp only [zeroCoords]
        exact List.mem_append_right _ hp))
    simp [eVal, e1, e2]
  | comp f g ihf ihg =>
    intro hg x y h
    simp only [plainB, Bool.and_eq_true] at hg
    simp only [eVal]
    apply ihf hg.1 (eVal g x) (eVal g y)
    intro p hp
    apply pullZ_eq g hg.2 p x y
    intro r hr
    apply h
    simp only [zeroCoords]
    exact List.mem_flatMap.mpr ⟨p, hp, hr⟩
  | prec f g _ _ =>
    intro hg
    simp [plainB] at hg
  | rfind' f _ =>
    intro hg
    simp [plainB] at hg

theorem precRoundVal_layerK_eq {cg : OCode} {k : Nat}
    (hl : SuccLayerK k cg) {a1 a2 b : Nat}
    (hagree : ∀ q, (true :: q) ∈ layerCoordsK k cg →
      pathVal q (a1 + k) = pathVal q (a2 + k))
    (s : Nat)
    (hint1 : ∀ i, i < s →
      a1 + k < Nat.pair i (precRoundVal cg a1 b i))
    (hint2 : ∀ i, i < s →
      a2 + k < Nat.pair i (precRoundVal cg a2 b i)) :
    precRoundVal cg a1 b s = precRoundVal cg a2 b s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have ih' := ih (fun i hi => hint1 i (by omega))
      (fun i hi => hint2 i (by omega))
    have h1eq : precRoundVal cg a1 b (s + 1)
        = eVal (stripSucc k cg)
            (Nat.pair (a1 + k)
              (Nat.pair s (precRoundVal cg a2 b s))) := by
      simp only [precRoundVal]
      rw [eVal_stripSucc k cg hl,
        pair_add_interior k a1 _ (hint1 s (by omega)), ih']
    have h2eq : precRoundVal cg a2 b (s + 1)
        = eVal (stripSucc k cg)
            (Nat.pair (a2 + k)
              (Nat.pair s (precRoundVal cg a2 b s))) := by
      simp only [precRoundVal]
      rw [eVal_stripSucc k cg hl,
        pair_add_interior k a2 _ (hint2 s (by omega))]
    rw [h1eq, h2eq]
    apply eVal_eq_of_zeroCoords_agree _ (SuccLayerK_plain_core k cg hl)
    intro p hp
    cases p with
    | nil =>
      exact absurd hp (not_mem_zeroCoords_nil _)
    | cons bb q =>
      cases bb with
      | true =>
        rw [pathVal_true_cons_pair, pathVal_true_cons_pair]
        exact hagree q hp
      | false =>
        simp [pathVal, Nat.unpair_pair]

#print axioms pullZ_eq
#print axioms eVal_eq_of_zeroCoords_agree
#print axioms precRoundVal_layerK_eq

/-! ## Conditional uniform bound for comp-outer pairs (sqbound_36 S3)

`pair_hit_bound_compOuter_A`: for comp-outer pairs
(`comp cg_i f_i`, all SuccLayerK), under the
regime-preservation hypothesis `hreg` (for every large
`t`, the composed interior inequalities of S1 hold at
`w = eVal (stripSucc i_i f_i) (pair (a+i_i) t)`), a
simultaneous hit exists with
`t' <= (max m (a+I+1) + 2)^(2^D)`, `I` = max inner succ
depth, `D` = max coordDepth of the comp codes.
Case split: `a + I < t0` constructs via `zeroPoint` on
false-projections of the composed coordinates (S1
lengths `<= D`); else the given hit is within `a + I`.
`hreg` is the exact remaining term for discharging:
regime control on intermediate values `eVal f_i (...)`
constructed by lower-bound-only zeroPoint is NOT
automatic (their coordinates are pullback expressions,
not lower-bounded quantities) — see record D3/D4.
Prec assembly: S2 rounds agreement plus sq18
`prec_rounds_eval_straight` gives prec evals for
SuccLayerK cg under per-round interior regimes; a
uniform prec pair hit bound needs the same regime
preservation per round (named in record). -/

theorem pair_hit_bound_compOuter_A {o1 o2 i1 i2 : Nat}
    {cg1 cg2 f1 f2 : OCode}
    (hlcg1 : SuccLayerK o1 cg1) (hlf1 : SuccLayerK i1 f1)
    (hlcg2 : SuccLayerK o2 cg2) (hlf2 : SuccLayerK i2 f2)
    (a m : Nat)
    (hex : ∃ t0, m ≤ t0 ∧ eVal (.comp cg1 f1) (Nat.pair a t0) = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t0) = 0)
    (hreg : ∀ t, max m (a + max i1 i2 + 1) ≤ t →
      (∀ p ∈ zeroCoords (stripSucc o1 cg1),
        ∀ (u sfx : List Bool), u ++ sfx = p →
          pathVal (u ++ [true])
              (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t)) + o1
            < pathVal (u ++ [false])
              (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t)))
      ∧ (∀ p ∈ zeroCoords (stripSucc o2 cg2),
        ∀ (u sfx : List Bool), u ++ sfx = p →
          pathVal (u ++ [true])
              (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t)) + o2
            < pathVal (u ++ [false])
              (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t)))) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (max m (a + max i1 i2 + 1) + 2)
          ^ (2 ^ (max (coordDepth (.comp cg1 f1))
            (coordDepth (.comp cg2 f2))))
      ∧ eVal (.comp cg1 f1) (Nat.pair a t') = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t') = 0 := by
  obtain ⟨t0, hm0, hz1, hz2⟩ := hex
  set I := max i1 i2 with hIdef
  set D := max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2))
    with hDdef
  have hle_bound : ∀ t : Nat, t ≤ a + I →
      t ≤ (max m (a + I + 1) + 2) ^ (2 ^ D) := by
    intro t ht
    have h1 : a + I ≤ max m (a + I + 1) + 2 := by omega
    have h2 : max m (a + I + 1) + 2
        ≤ (max m (a + I + 1) + 2) ^ (2 ^ D) := by
      apply Nat.le_self_pow
      have : 0 < 2 ^ D := by positivity
      omega
    omega
  by_cases hre : a + I < t0
  · have hm0' : max m (a + I + 1) ≤ t0 := by
      simp only [hIdef] at hre ⊢
      omega
    have hre1 : a + i1 < t0 := by
      have : i1 ≤ I := le_max_left _ _
      omega
    have hre2 : a + i2 < t0 := by
      have : i2 ≤ I := le_max_right _ _
      omega
    obtain ⟨htmp1, htmp2⟩ := hreg t0 hm0'
    have hfact1 := (eVal_comp_outer_A hlcg1 hlf1 hre1 htmp1).mp hz1
    have hfact2 := (eVal_comp_outer_A hlcg2 hlf2 hre2 htmp2).mp hz2
    set C1 := compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
      with hC1def
    set C2 := compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2
      with hC2def
    set F := (C1 ++ C2).filterMap (fun p => match p with
      | false :: q => some q
      | _ => none) with hFdef
    have hFcond : ∀ q ∈ F, q.length ≤ D → pathVal q t0 = 0 := by
      intro q hq _
      rw [hFdef] at hq
      obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
      have hpZ' : p ∈ C1 ∨ p ∈ C2 := List.mem_append.mp hpZ
      cases p with
      | nil => simp at hpeq
      | cons b p' =>
        cases b with
        | true => simp at hpeq
        | false =>
          obtain rfl : p' = q := Option.some.inj hpeq
          cases hpZ' with
          | inl hp1 =>
            have h := hfact1 (false :: q) hp1
            rwa [pathVal_false_cons_pair] at h
          | inr hp2 =>
            have h := hfact2 (false :: q) hp2
            rwa [pathVal_false_cons_pair] at h
    have hmle : max m (a + I + 1)
        ≤ zeroPoint D F (max m (a + I + 1)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + I + 1)) with
      | inl h => exact h
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + I + 1)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + I + 1 ≤ max m (a + I + 1) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hhit1 : eVal (.comp cg1 f1)
        (Nat.pair a (zeroPoint D F (max m (a + I + 1)))) = 0 := by
      have hre1' : a + i1 < zeroPoint D F (max m (a + I + 1)) := by
        have hk : i1 ≤ I := le_max_left _ _
        omega
      obtain ⟨hreg1', -⟩ := hreg _ hmle
      apply (eVal_comp_outer_A hlcg1 hlf1 hre1' hreg1').mpr
      intro q hq
      cases q with
      | nil =>
        exfalso
        have hmem : ([] : List Bool) ∈ C1 := hq
        rw [hC1def, compOuterCoords] at hmem
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
        cases hsc : shiftCoords o1 [] p with
        | some sc =>
          obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
          exact not_mem_pullZ_nil _ r hr
        | none =>
          have hh := hfact1 [] hmem
          simp only [pathVal] at hh
          obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
          omega
      | cons b s =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hfact1 (true :: s) hq
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr
              ⟨false :: s, List.mem_append_left _ hq, rfl⟩
          · have hlen := compOuterCoords_length_le hq
            have hcd1 : coordDepth (stripSucc o1 cg1)
                ≤ coordDepth cg1 := coordDepth_stripSucc_le o1 cg1
            have hcd2 : coordDepth (stripSucc i1 f1)
                ≤ coordDepth f1 := coordDepth_stripSucc_le i1 f1
            simp only [hDdef, coordDepth] at hlen ⊢
            omega
    have hhit2 : eVal (.comp cg2 f2)
        (Nat.pair a (zeroPoint D F (max m (a + I + 1)))) = 0 := by
      have hre2' : a + i2 < zeroPoint D F (max m (a + I + 1)) := by
        have hk : i2 ≤ I := le_max_right _ _
        omega
      obtain ⟨-, hreg2'⟩ := hreg _ hmle
      apply (eVal_comp_outer_A hlcg2 hlf2 hre2' hreg2').mpr
      intro q hq
      cases q with
      | nil =>
        exfalso
        have hmem : ([] : List Bool) ∈ C2 := hq
        rw [hC2def, compOuterCoords] at hmem
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
        cases hsc : shiftCoords o2 [] p with
        | some sc =>
          obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
          exact not_mem_pullZ_nil _ r hr
        | none =>
          have hh := hfact2 [] hmem
          simp only [pathVal] at hh
          obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
          omega
      | cons b s =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hfact2 (true :: s) hq
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr
              ⟨false :: s, List.mem_append_right _ hq, rfl⟩
          · have hlen := compOuterCoords_length_le hq
            have hcd1 : coordDepth (stripSucc o2 cg2)
                ≤ coordDepth cg2 := coordDepth_stripSucc_le o2 cg2
            have hcd2 : coordDepth (stripSucc i2 f2)
                ≤ coordDepth f2 := coordDepth_stripSucc_le i2 f2
            simp only [hDdef, coordDepth] at hlen ⊢
            omega
    have hbound := zeroPoint_bound D F (max m (a + I + 1))
    exact ⟨zeroPoint D F (max m (a + I + 1)),
      le_trans (le_max_left _ _) hmle, by omega, hhit1, hhit2⟩
  · have ht0le : t0 ≤ a + I := by omega
    exact ⟨t0, hm0, hle_bound t0 ht0le, hz1, hz2⟩

#print axioms pair_hit_bound_compOuter_A

/-! ## hreg disposition I: counterexample + weakened form (sqbound_37 S1)

PHASE 2 fill-in. The sqbound_36 `hreg` hypothesis
(interior inequalities at intermediate values for ALL
large `t`) is FALSE as stated: `hreg_counterexample_swap`
(kernel computation: inner swap code makes
`fst w + 1 < snd w` fail at every large searched input).
Two weakenings are nevertheless sufficient and proved:

1. `pathVal_add_iff_shiftCoords'`: the shifted-coordinate
   iff needs interior inequalities only at all-true
   prefixes `pref ++ replicate j true` (the prefixes the
   `shiftCoords` recursion actually visits), not at every
   prefix. Proof by induction on `p` generalizing `pref`,
   as in sqbound_36.
2. Outer depth `o = 0` needs NO interior hypothesis:
   `shiftCoords_zero` (`shiftCoords 0 pref p =
   some [pref ++ p]`) plus `pathVal_append_gen` gives
   `eVal_comp_outer_zero_A`, the composed iff for plain
   outer codes unconditional on regimes (only the inner
   regime `a + k1 < t` for the inner strip). This is the
   form S3 discharges unconditionally.

The genuinely remaining term is regime control at
all-true prefixes for `o >= 1` (record D3). -/

theorem shiftCoords_zero : ∀ (pref p : List Bool),
    shiftCoords 0 pref p = some [pref ++ p] := by
  intro pref p
  induction p generalizing pref with
  | nil => simp [shiftCoords]
  | cons b q ih =>
    cases b with
    | true =>
      have h := ih (pref ++ [true])
      simp only [shiftCoords] at h ⊢
      rw [h]
      congr 1
      simp [List.append_assoc]
    | false =>
      simp [shiftCoords]

theorem pathVal_add_iff_shiftCoords' : ∀ (p : List Bool) (k : Nat)
    (pref : List Bool) (w : Nat),
    (∀ (j : Nat) (sfx : List Bool),
      List.replicate j true ++ sfx = p →
      pathVal (pref ++ List.replicate j true ++ [true]) w + k
        < pathVal (pref ++ List.replicate j true ++ [false]) w) →
    (pathVal p (pathVal pref w + k) = 0 ↔
      ∃ sc, shiftCoords k pref p = some sc
        ∧ ∀ r ∈ sc, pathVal r w = 0) := by
  intro p
  induction p with
  | nil =>
    intro k pref w _
    by_cases hk : k = 0
    · subst hk
      simp [shiftCoords, pathVal]
    · have hne : pathVal pref w + k ≠ 0 := by omega
      simp [shiftCoords, hk, pathVal, hne]
  | cons b q ih =>
    intro k pref w hint
    have h0 : pathVal (pref ++ [true]) w + k
        < pathVal (pref ++ [false]) w := by
      have h := hint 0 (b :: q) (by simp)
      simpa using h
    have hfst : (pathVal pref w).unpair.1
        = pathVal (pref ++ [true]) w := by
      rw [pathVal_append]
      rfl
    have hsnd : (pathVal pref w).unpair.2
        = pathVal (pref ++ [false]) w := by
      rw [pathVal_append]
      rfl
    have hpair : pathVal pref w + k
        = Nat.pair (pathVal (pref ++ [true]) w + k)
            (pathVal (pref ++ [false]) w) := by
      have h1 : Nat.pair (pathVal pref w).unpair.1
          (pathVal pref w).unpair.2 + k
          = Nat.pair ((pathVal pref w).unpair.1 + k)
              (pathVal pref w).unpair.2 :=
        pair_add_interior k _ _ (by rwa [hfst, hsnd] at h0 ⊢; exact h0)
      rwa [Nat.pair_unpair, hfst, hsnd] at h1 ⊢
    cases b with
    | true =>
      have hL : pathVal (true :: q) (pathVal pref w + k)
          = pathVal q (pathVal (pref ++ [true]) w + k) := by
        rw [hpair]
        simp [pathVal, Nat.unpair_pair]
      rw [hL]
      have hint' : ∀ (j : Nat) (sfx : List Bool),
          List.replicate j true ++ sfx = q →
          pathVal ((pref ++ [true]) ++ List.replicate j true ++ [true]) w + k
            < pathVal ((pref ++ [true]) ++ List.replicate j true
                ++ [false]) w := by
        intro j sfx hj
        have hj' : List.replicate (j + 1) true ++ sfx = true :: q := by
          rw [List.replicate_succ]
          simp [hj]
        have h := hint (j + 1) sfx hj'
        simp only [List.replicate_succ, List.cons_append,
          List.append_assoc] at h
        exact h
      exact ih k (pref ++ [true]) w hint'
    | false =>
      have hL : pathVal (false :: q) (pathVal pref w + k)
          = pathVal (pref ++ false :: q) w := by
        rw [hpair, pathVal_append_gen (pref ++ [false]) q w]
        simp [pathVal, Nat.unpair_pair, pathVal_append]
      rw [hL]
      constructor
      · intro h
        exact ⟨[pref ++ false :: q], rfl, fun r hr => by
          simp only [List.mem_singleton] at hr
          rw [hr]
          exact h⟩
      · rintro ⟨sc, hsc, hr⟩
        simp only [shiftCoords] at hsc
        rw [← hsc] at hr
        exact hr _ (by simp)

theorem hreg_counterexample_swap :
    ¬ ∀ t : Nat, 1 ≤ t →
      (eVal (.pair .right .left) (Nat.pair 0 t)).unpair.1 + 1
        < (eVal (.pair .right .left) (Nat.pair 0 t)).unpair.2 := by
  intro h
  have h1 := h 1 (by norm_num)
  simp [eVal, Nat.unpair_pair] at h1

theorem eVal_comp_outer_zero_A {cg f : OCode} {k a t : Nat}
    (hlcg : plainB cg = true) (hlf : SuccLayerK k f)
    (hre : a + k < t) :
    eVal (.comp cg f) (Nat.pair a t) = 0 ↔
      ∀ q ∈ compOuterCoords cg (stripSucc k f) 0,
        pathVal q (Nat.pair (a + k) t) = 0 := by
  have hc1 : plainB (stripSucc k f) = true :=
    SuccLayerK_plain_core k f hlf
  have hshift : Nat.pair a t + k = Nat.pair (a + k) t :=
    pair_add_interior k a t hre
  have hmain : eVal (.comp cg f) (Nat.pair a t) = 0 ↔
      ∀ p ∈ zeroCoords cg,
        pathVal p (eVal (stripSucc k f) (Nat.pair (a + k) t)) = 0 := by
    show eVal cg (eVal f (Nat.pair a t)) = 0 ↔ _
    rw [eVal_stripSucc k f hlf (Nat.pair a t), hshift]
    exact eVal_eq_zero_iff_zeroCoords cg hlcg _
  rw [hmain]
  constructor
  · intro h q hq
    rw [compOuterCoords] at hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    rw [shiftCoords_zero] at hq
    simp only [List.mem_singleton] at hq
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_singleton] at hr
    subst hr
    exact (pullZ_correct _ hc1 p _).mp (h p hp) q hqr
  · intro h p hp
    apply (pullZ_correct _ hc1 p _).mpr
    intro q hqr
    apply h
    rw [compOuterCoords]
    exact List.mem_flatMap.mpr ⟨p, hp, by
      rw [shiftCoords_zero]
      simp only [List.mem_singleton]
      exact List.mem_flatMap.mpr ⟨p, by simp, hqr⟩⟩

#print axioms pathVal_add_iff_shiftCoords'
#print axioms hreg_counterexample_swap
#print axioms eVal_comp_outer_zero_A

/-! ## Weakened-hint composed iff (sqbound_37 S2)

`eVal_comp_outer_A'`: sqbound_36's composed iff with the
hint weakened to all-true prefixes only (S1's
`pathVal_add_iff_shiftCoords'`): for each
`p ∈ zeroCoords (stripSucc k2 cg)` and each all-true
prefix `replicate j true` of `p`, the interior
inequality at `w = eVal (stripSucc k1 f) (pair (a+k1) t)`
with shift `k2`. Proof identical to sqbound_36 modulo
the hint adaptation (`[] ++ replicate j true` is
definitionally `replicate j true`). This is the weakest
form the shiftCoords recursion reads; the remaining
discharge problem for `k2 >= 1` is exactly these
all-true-prefix inequalities at constructed points
(record D3). -/

theorem eVal_comp_outer_A' {cg f : OCode} {k1 k2 a t : Nat}
    (hlcg : SuccLayerK k2 cg) (hlf : SuccLayerK k1 f)
    (hre : a + k1 < t)
    (hint : ∀ p ∈ zeroCoords (stripSucc k2 cg),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc k1 f) (Nat.pair (a + k1) t)) + k2
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc k1 f) (Nat.pair (a + k1) t))) :
    eVal (.comp cg f) (Nat.pair a t) = 0 ↔
      ∀ q ∈ compOuterCoords (stripSucc k2 cg) (stripSucc k1 f) k2,
        pathVal q (Nat.pair (a + k1) t) = 0 := by
  have hc1 : plainB (stripSucc k1 f) = true :=
    SuccLayerK_plain_core k1 f hlf
  have hc2 : plainB (stripSucc k2 cg) = true :=
    SuccLayerK_plain_core k2 cg hlcg
  have hshift : Nat.pair a t + k1 = Nat.pair (a + k1) t :=
    pair_add_interior k1 a t hre
  have hmain : eVal (.comp cg f) (Nat.pair a t) = 0 ↔
      ∀ p ∈ zeroCoords (stripSucc k2 cg),
        pathVal p (eVal (stripSucc k1 f) (Nat.pair (a + k1) t) + k2) = 0 := by
    show eVal cg (eVal f (Nat.pair a t)) = 0 ↔ _
    rw [eVal_stripSucc k2 cg hlcg, eVal_stripSucc k1 f hlf (Nat.pair a t),
      hshift]
    exact eVal_eq_zero_iff_zeroCoords _ hc2 _
  have hiff : ∀ p ∈ zeroCoords (stripSucc k2 cg),
      pathVal p (eVal (stripSucc k1 f) (Nat.pair (a + k1) t) + k2) = 0 ↔
        ∃ sc, shiftCoords k2 [] p = some sc
          ∧ ∀ r ∈ sc,
            pathVal r (eVal (stripSucc k1 f) (Nat.pair (a + k1) t)) = 0 := by
    intro p hp
    have h := pathVal_add_iff_shiftCoords' p k2 []
      (eVal (stripSucc k1 f) (Nat.pair (a + k1) t))
      (fun j sfx hj => hint p hp j sfx hj)
    simpa using h
  rw [hmain]
  constructor
  · intro h q hq
    rw [compOuterCoords] at hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    cases hsc : shiftCoords k2 [] p with
    | none =>
      exfalso
      obtain ⟨sc, hsc2, -⟩ := (hiff p hp).mp (h p hp)
      rw [hsc] at hsc2
      exact Option.noConfusion hsc2
    | some sc =>
      have hiffp := (hiff p hp).mp (h p hp)
      obtain ⟨sc', hsc', hr⟩ := hiffp
      rw [hsc] at hsc'
      obtain rfl : sc' = sc := Option.some.inj hsc'
      obtain ⟨r, hrsc, hqr⟩ := List.mem_flatMap.mp hq
      exact (pullZ_correct _ hc1 r _).mp (hr r hrsc) q hqr
  · intro h p hp
    cases hsc : shiftCoords k2 [] p with
    | none =>
      exfalso
      have hmem : [] ∈ compOuterCoords (stripSucc k2 cg)
          (stripSucc k1 f) k2 := by
        rw [compOuterCoords]
        exact List.mem_flatMap.mpr ⟨p, hp, by rw [hsc]; simp⟩
      have hh := h [] hmem
      simp only [pathVal] at hh
      obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
      omega
    | some sc =>
      apply (hiff p hp).mpr
      refine ⟨sc, hsc, fun r hrsc => ?_⟩
      apply (pullZ_correct _ hc1 r _).mpr
      intro q hqr
      apply h
      rw [compOuterCoords]
      exact List.mem_flatMap.mpr ⟨p, hp, by
        rw [hsc]
        exact List.mem_flatMap.mpr ⟨r, hrsc, hqr⟩⟩

#print axioms eVal_comp_outer_A'

/-! ## Unconditional o=0 comp-outer bound + rfind' succ (sqbound_37 S3)

`pair_hit_bound_compOuter_zero`: comp-outer pairs with
PLAIN outer codes (`cg_i` plain, no succ in outer
position) and SuccLayerK inners get the unconditional
bound `(max m (a+I+1) + 2)^(2^D)` — via S1's
`eVal_comp_outer_zero_A` (no regime hint needed at
outer depth `0`): case split on `a + I < t0`; regime A
constructs via `zeroPoint` on composed false-
projections (`[]` composed coordinates impossible by
`not_mem_pullZ_nil` + `shiftCoords_zero`), else the
given hit is within `a + I`. Corollary
`hitBound2_pair_compOuter_zero`. For `rfind'`-headed
succ: `hitBound1_comp_succ_plain` — first-hit bound for
the succ-layer search predicate `eVal (comp f succ)`
(plain `f`) from sq35's pair bound at `k = 1` (the input
sq18's `rfind'_abstract_eval` consumes); general
`rfind'`-headed succ assembly remains via that banked
triangular form (record D4). -/

theorem pair_hit_bound_compOuter_zero {cg1 cg2 f1 f2 : OCode}
    {i1 i2 : Nat}
    (hcg1 : plainB cg1 = true) (hlf1 : SuccLayerK i1 f1)
    (hcg2 : plainB cg2 = true) (hlf2 : SuccLayerK i2 f2)
    (a m : Nat)
    (hex : ∃ t0, m ≤ t0 ∧ eVal (.comp cg1 f1) (Nat.pair a t0) = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t0) = 0) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (max m (a + max i1 i2 + 1) + 2)
          ^ (2 ^ (max (coordDepth (.comp cg1 f1))
            (coordDepth (.comp cg2 f2))))
      ∧ eVal (.comp cg1 f1) (Nat.pair a t') = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t') = 0 := by
  obtain ⟨t0, hm0, hz1, hz2⟩ := hex
  set I := max i1 i2 with hIdef
  set D := max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2))
    with hDdef
  have hle_bound : ∀ t : Nat, t ≤ a + I →
      t ≤ (max m (a + I + 1) + 2) ^ (2 ^ D) := by
    intro t ht
    have h1 : a + I ≤ max m (a + I + 1) + 2 := by omega
    have h2 : max m (a + I + 1) + 2
        ≤ (max m (a + I + 1) + 2) ^ (2 ^ D) := by
      apply Nat.le_self_pow
      have : 0 < 2 ^ D := by positivity
      omega
    omega
  by_cases hre : a + I < t0
  · have hre1 : a + i1 < t0 := by
      have : i1 ≤ I := le_max_left _ _
      omega
    have hre2 : a + i2 < t0 := by
      have : i2 ≤ I := le_max_right _ _
      omega
    have hfact1 := (eVal_comp_outer_zero_A hcg1 hlf1 hre1).mp hz1
    have hfact2 := (eVal_comp_outer_zero_A hcg2 hlf2 hre2).mp hz2
    set C1 := compOuterCoords cg1 (stripSucc i1 f1) 0 with hC1def
    set C2 := compOuterCoords cg2 (stripSucc i2 f2) 0 with hC2def
    set F := (C1 ++ C2).filterMap (fun p => match p with
      | false :: q => some q
      | _ => none) with hFdef
    have hFcond : ∀ q ∈ F, q.length ≤ D → pathVal q t0 = 0 := by
      intro q hq _
      rw [hFdef] at hq
      obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
      have hpZ' : p ∈ C1 ∨ p ∈ C2 := List.mem_append.mp hpZ
      cases p with
      | nil => simp at hpeq
      | cons b p' =>
        cases b with
        | true => simp at hpeq
        | false =>
          obtain rfl : p' = q := Option.some.inj hpeq
          cases hpZ' with
          | inl hp1 =>
            have h := hfact1 (false :: q) hp1
            rwa [pathVal_false_cons_pair] at h
          | inr hp2 =>
            have h := hfact2 (false :: q) hp2
            rwa [pathVal_false_cons_pair] at h
    have hmle : max m (a + I + 1)
        ≤ zeroPoint D F (max m (a + I + 1)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + I + 1)) with
      | inl h => exact h
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + I + 1)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + I + 1 ≤ max m (a + I + 1) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hhit1 : eVal (.comp cg1 f1)
        (Nat.pair a (zeroPoint D F (max m (a + I + 1)))) = 0 := by
      have hre1' : a + i1 < zeroPoint D F (max m (a + I + 1)) := by
        have hk : i1 ≤ I := le_max_left _ _
        omega
      apply (eVal_comp_outer_zero_A hcg1 hlf1 hre1').mpr
      intro q hq
      cases q with
      | nil =>
        exfalso
        have hmem : ([] : List Bool) ∈ C1 := hq
        rw [hC1def, compOuterCoords] at hmem
        obtain ⟨p, -, hqp⟩ := List.mem_flatMap.mp hmem
        rw [shiftCoords_zero] at hqp
        obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
        exact not_mem_pullZ_nil _ r hr
      | cons b s =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hfact1 (true :: s) hq
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr
              ⟨false :: s, List.mem_append_left _ hq, rfl⟩
          · have hlen := compOuterCoords_length_le hq
            have hcd2 : coordDepth (stripSucc i1 f1)
                ≤ coordDepth f1 := coordDepth_stripSucc_le i1 f1
            simp only [hDdef, coordDepth] at hlen ⊢
            omega
    have hhit2 : eVal (.comp cg2 f2)
        (Nat.pair a (zeroPoint D F (max m (a + I + 1)))) = 0 := by
      have hre2' : a + i2 < zeroPoint D F (max m (a + I + 1)) := by
        have hk : i2 ≤ I := le_max_right _ _
        omega
      apply (eVal_comp_outer_zero_A hcg2 hlf2 hre2').mpr
      intro q hq
      cases q with
      | nil =>
        exfalso
        have hmem : ([] : List Bool) ∈ C2 := hq
        rw [hC2def, compOuterCoords] at hmem
        obtain ⟨p, -, hqp⟩ := List.mem_flatMap.mp hmem
        rw [shiftCoords_zero] at hqp
        obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
        exact not_mem_pullZ_nil _ r hr
      | cons b s =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hfact2 (true :: s) hq
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr
              ⟨false :: s, List.mem_append_right _ hq, rfl⟩
          · have hlen := compOuterCoords_length_le hq
            have hcd2 : coordDepth (stripSucc i2 f2)
                ≤ coordDepth f2 := coordDepth_stripSucc_le i2 f2
            simp only [hDdef, coordDepth] at hlen ⊢
            omega
    have hbound := zeroPoint_bound D F (max m (a + I + 1))
    exact ⟨zeroPoint D F (max m (a + I + 1)),
      le_trans (le_max_left _ _) hmle, by omega, hhit1, hhit2⟩
  · have ht0le : t0 ≤ a + I := by omega
    exact ⟨t0, hm0, hle_bound t0 ht0le, hz1, hz2⟩

theorem hitBound2_pair_compOuter_zero {cg1 cg2 f1 f2 : OCode}
    {i1 i2 : Nat}
    (hcg1 : plainB cg1 = true) (hlf1 : SuccLayerK i1 f1)
    (hcg2 : plainB cg2 = true) (hlf2 : SuccLayerK i2 f2) :
    HitBound2 (fun a t =>
        eVal (.pair (.comp cg1 f1) (.comp cg2 f2)) (Nat.pair a t) = 0)
      (fun a m => (max m (a + max i1 i2 + 1) + 2)
        ^ (2 ^ (max (coordDepth (.comp cg1 f1))
          (coordDepth (.comp cg2 f2))))) := by
  intro a m hex
  obtain ⟨t0, hm0, hz⟩ := hex
  have hz' : eVal (.comp cg1 f1) (Nat.pair a t0) = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t0) = 0 := by
    have h := hz
    simp only [eVal] at h
    exact pair_eq_zero_iff.mp h
  obtain ⟨t', ht1, ht2, h1', h2'⟩ :=
    pair_hit_bound_compOuter_zero hcg1 hlf1 hcg2 hlf2 a m
      ⟨t0, hm0, hz'.1, hz'.2⟩
  refine ⟨t', ht1, ht2, ?_⟩
  simp only [eVal]
  exact pair_eq_zero_iff.mpr ⟨h1', h2'⟩

theorem hitBound1_comp_succ_plain {f : OCode} (hf : plainB f = true)
    (a : Nat) :
    HitBound1 (fun t => eVal (.comp f .succ) (Nat.pair a t) = 0)
      (fun m => (max m (a + 2) + 2)
        ^ (2 ^ (coordDepth (.comp f .succ)))) := by
  intro m hex
  obtain ⟨t0, hm0, hz⟩ := hex
  have hl : SuccLayerK 1 (.comp f .succ) := Or.inr ⟨f, rfl, hf⟩
  obtain ⟨t', ht1, ht2, h1', -⟩ :=
    pair_hit_bound_layerK hl hl a m ⟨t0, hm0, hz, hz⟩
  exact ⟨t', ht1, by simpa using ht2, h1'⟩

#print axioms pair_hit_bound_compOuter_zero
#print axioms hitBound2_pair_compOuter_zero
#print axioms hitBound1_comp_succ_plain

/-! ## Control counterexample at constructed points (sqbound_38 S1)

PHASE 2 fill-in. The all-true-prefix interior control at
zeroPoint-constructed points is FALSE in general for
outer depth `o >= 1`: kernel counterexample
`compOuter_control_counterexample` (all components by
`decide`): outer code `comp (comp right right) succ`
(SuccLayerK 1, core `comp right right`), inner `right`
(plain), `a = 0`, `m = 2`.

- Hit at `t0 = 4` in regime A (`0 + 0 < 4`) with
  intermediate value `w0 = eVal right (pair 0 4) = 4`
  satisfying the `u = []` interior inequality
  `fst w0 + 1 < snd w0` (`4 = pair 0 2`: `0 + 1 < 2`).
- The sq37 construction point
  `t' = zeroPoint 3 [[false,false]] 2` (here
  `D = 3 = coordDepth (comp cg f)`,
  `F = {[false,false]}` the composed false-projections,
  lower bound `max m (a+I+1) = 2`) has intermediate
  value `w' = eVal right (pair 0 t') = t'` with
  `fst w' + 1 < snd w'` FALSE, and is not a hit.

So no proof of regime preservation from vanishing
prescriptions alone exists; the remaining term is
two-sided prescription (prescribe queried-prefix
inequalities, not only vanishing) or a different
construction (record D3). The `o = 0` unconditional
bound (sq37) is unaffected. -/

theorem compOuter_control_counterexample :
    eVal (.comp (.comp (.comp .right .right) .succ) .right)
        (Nat.pair 0 4) = 0
      ∧ (0 + 0 < 4)
      ∧ (eVal .right (Nat.pair 0 4)).unpair.1 + 1
          < (eVal .right (Nat.pair 0 4)).unpair.2
      ∧ eVal (.comp (.comp (.comp .right .right) .succ) .right)
          (Nat.pair 0 (zeroPoint 3 [[false, false]] 2)) ≠ 0
      ∧ ¬ ((eVal .right
            (Nat.pair 0 (zeroPoint 3 [[false, false]] 2))).unpair.1 + 1
          < (eVal .right
            (Nat.pair 0 (zeroPoint 3 [[false, false]] 2))).unpair.2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

#print axioms compOuter_control_counterexample

/-! ## Conditional comp-outer bound under weakened hreg' (sqbound_38 S2)

`pair_hit_bound_compOuter_A'`: sqbound_36's conditional
bound with `hreg` weakened to all-true-prefix interior
inequalities only (the form `eVal_comp_outer_A'` reads):
for every large `t`, every `p ∈ zeroCoords (stripSucc o_i
cg_i)` and every all-true prefix `replicate j true` of
`p`, the interior inequality at
`w = eVal (stripSucc i_i f_i) (pair (a+i_i) t)` with
shift `o_i`. Conclusion identical to sq36:
`t' <= (max m (a+I+1) + 2)^(2^D)`. Proof = sq36 S3 with
`eVal_comp_outer_A'` substituted. By S1's counterexample
this hypothesis is not discharged by vanishing
prescriptions in general; it is the weakest sufficient
form the composed iff reads (record D3). -/

theorem pair_hit_bound_compOuter_A' {o1 o2 i1 i2 : Nat}
    {cg1 cg2 f1 f2 : OCode}
    (hlcg1 : SuccLayerK o1 cg1) (hlf1 : SuccLayerK i1 f1)
    (hlcg2 : SuccLayerK o2 cg2) (hlf2 : SuccLayerK i2 f2)
    (a m : Nat)
    (hex : ∃ t0, m ≤ t0 ∧ eVal (.comp cg1 f1) (Nat.pair a t0) = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t0) = 0)
    (hreg : ∀ t, max m (a + max i1 i2 + 1) ≤ t →
      (∀ p ∈ zeroCoords (stripSucc o1 cg1),
        ∀ (j : Nat) (sfx : List Bool),
          List.replicate j true ++ sfx = p →
          pathVal (List.replicate j true ++ [true])
              (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t)) + o1
            < pathVal (List.replicate j true ++ [false])
              (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t)))
      ∧ (∀ p ∈ zeroCoords (stripSucc o2 cg2),
        ∀ (j : Nat) (sfx : List Bool),
          List.replicate j true ++ sfx = p →
          pathVal (List.replicate j true ++ [true])
              (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t)) + o2
            < pathVal (List.replicate j true ++ [false])
              (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t)))) :
    ∃ t', m ≤ t'
      ∧ t' ≤ (max m (a + max i1 i2 + 1) + 2)
          ^ (2 ^ (max (coordDepth (.comp cg1 f1))
            (coordDepth (.comp cg2 f2))))
      ∧ eVal (.comp cg1 f1) (Nat.pair a t') = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t') = 0 := by
  obtain ⟨t0, hm0, hz1, hz2⟩ := hex
  set I := max i1 i2 with hIdef
  set D := max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2))
    with hDdef
  have hle_bound : ∀ t : Nat, t ≤ a + I →
      t ≤ (max m (a + I + 1) + 2) ^ (2 ^ D) := by
    intro t ht
    have h1 : a + I ≤ max m (a + I + 1) + 2 := by omega
    have h2 : max m (a + I + 1) + 2
        ≤ (max m (a + I + 1) + 2) ^ (2 ^ D) := by
      apply Nat.le_self_pow
      have : 0 < 2 ^ D := by positivity
      omega
    omega
  by_cases hre : a + I < t0
  · have hm0' : max m (a + I + 1) ≤ t0 := by
      simp only [hIdef] at hre ⊢
      omega
    have hre1 : a + i1 < t0 := by
      have : i1 ≤ I := le_max_left _ _
      omega
    have hre2 : a + i2 < t0 := by
      have : i2 ≤ I := le_max_right _ _
      omega
    obtain ⟨htmp1, htmp2⟩ := hreg t0 hm0'
    have hfact1 := (eVal_comp_outer_A' hlcg1 hlf1 hre1 htmp1).mp hz1
    have hfact2 := (eVal_comp_outer_A' hlcg2 hlf2 hre2 htmp2).mp hz2
    set C1 := compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
      with hC1def
    set C2 := compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2
      with hC2def
    set F := (C1 ++ C2).filterMap (fun p => match p with
      | false :: q => some q
      | _ => none) with hFdef
    have hFcond : ∀ q ∈ F, q.length ≤ D → pathVal q t0 = 0 := by
      intro q hq _
      rw [hFdef] at hq
      obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
      have hpZ' : p ∈ C1 ∨ p ∈ C2 := List.mem_append.mp hpZ
      cases p with
      | nil => simp at hpeq
      | cons b p' =>
        cases b with
        | true => simp at hpeq
        | false =>
          obtain rfl : p' = q := Option.some.inj hpeq
          cases hpZ' with
          | inl hp1 =>
            have h := hfact1 (false :: q) hp1
            rwa [pathVal_false_cons_pair] at h
          | inr hp2 =>
            have h := hfact2 (false :: q) hp2
            rwa [pathVal_false_cons_pair] at h
    have hmle : max m (a + I + 1)
        ≤ zeroPoint D F (max m (a + I + 1)) := by
      cases zeroPoint_ge_or_zero D F (max m (a + I + 1)) with
      | inl h => exact h
      | inr hz0 =>
        cases zeroPoint_zero_forces D F (max m (a + I + 1)) t0 hz0
          hFcond with
        | inl hm00 =>
          have hle : a + I + 1 ≤ max m (a + I + 1) := le_max_right _ _
          omega
        | inr ht00 => omega
    have hhit1 : eVal (.comp cg1 f1)
        (Nat.pair a (zeroPoint D F (max m (a + I + 1)))) = 0 := by
      have hre1' : a + i1 < zeroPoint D F (max m (a + I + 1)) := by
        have hk : i1 ≤ I := le_max_left _ _
        omega
      obtain ⟨hreg1', -⟩ := hreg _ hmle
      apply (eVal_comp_outer_A' hlcg1 hlf1 hre1' hreg1').mpr
      intro q hq
      cases q with
      | nil =>
        exfalso
        have hmem : ([] : List Bool) ∈ C1 := hq
        rw [hC1def, compOuterCoords] at hmem
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
        cases hsc : shiftCoords o1 [] p with
        | some sc =>
          obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
          exact not_mem_pullZ_nil _ r hr
        | none =>
          have hh := hfact1 [] hmem
          simp only [pathVal] at hh
          obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
          omega
      | cons b s =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hfact1 (true :: s) hq
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr
              ⟨false :: s, List.mem_append_left _ hq, rfl⟩
          · have hlen := compOuterCoords_length_le hq
            have hcd1 : coordDepth (stripSucc o1 cg1)
                ≤ coordDepth cg1 := coordDepth_stripSucc_le o1 cg1
            have hcd2 : coordDepth (stripSucc i1 f1)
                ≤ coordDepth f1 := coordDepth_stripSucc_le i1 f1
            simp only [hDdef, coordDepth] at hlen ⊢
            omega
    have hhit2 : eVal (.comp cg2 f2)
        (Nat.pair a (zeroPoint D F (max m (a + I + 1)))) = 0 := by
      have hre2' : a + i2 < zeroPoint D F (max m (a + I + 1)) := by
        have hk : i2 ≤ I := le_max_right _ _
        omega
      obtain ⟨-, hreg2'⟩ := hreg _ hmle
      apply (eVal_comp_outer_A' hlcg2 hlf2 hre2' hreg2').mpr
      intro q hq
      cases q with
      | nil =>
        exfalso
        have hmem : ([] : List Bool) ∈ C2 := hq
        rw [hC2def, compOuterCoords] at hmem
        obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
        cases hsc : shiftCoords o2 [] p with
        | some sc =>
          obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
          exact not_mem_pullZ_nil _ r hr
        | none =>
          have hh := hfact2 [] hmem
          simp only [pathVal] at hh
          obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
          omega
      | cons b s =>
        cases b with
        | true =>
          rw [pathVal_true_cons_pair]
          have h := hfact2 (true :: s) hq
          rwa [pathVal_true_cons_pair] at h
        | false =>
          rw [pathVal_false_cons_pair]
          apply zeroPoint_spec
          · exact List.mem_filterMap.mpr
              ⟨false :: s, List.mem_append_right _ hq, rfl⟩
          · have hlen := compOuterCoords_length_le hq
            have hcd1 : coordDepth (stripSucc o2 cg2)
                ≤ coordDepth cg2 := coordDepth_stripSucc_le o2 cg2
            have hcd2 : coordDepth (stripSucc i2 f2)
                ≤ coordDepth f2 := coordDepth_stripSucc_le i2 f2
            simp only [hDdef, coordDepth] at hlen ⊢
            omega
    have hbound := zeroPoint_bound D F (max m (a + I + 1))
    exact ⟨zeroPoint D F (max m (a + I + 1)),
      le_trans (le_max_left _ _) hmle, by omega, hhit1, hhit2⟩
  · have ht0le : t0 ≤ a + I := by omega
    exact ⟨t0, hm0, hle_bound t0 ht0le, hz1, hz2⟩

#print axioms pair_hit_bound_compOuter_A'

/-! ## Prec seed transfer for SuccLayerK (sqbound_38 S3)

`precRoundVal_layerK_seed_agree`: prec round values at
two seeds `a1 a2` with equal `cf` seed values
(`eVal cf a1 = eVal cf a2`, the seed `b`) and true-side
agreement at `a + k`, under per-round interior regimes
at both seeds, are equal for all rounds — direct
corollary of sqbound_36 `precRoundVal_layerK_eq`.
Composed with sqbound_18 `prec_rounds_eval_straight`
(straight `cg` round evaluations, values forced to
`precRoundVal`), prec values at agreeing seeds agree;
a uniform prec pair hit bound still needs per-round
all-true-prefix regime control at constructed round
points (the D4 term, record): round inputs
`pair s (rv s)` have regimes depending on `rv s`
values, which vanishing prescriptions do not control
in general (S1 counterexample mechanism). -/

theorem precRoundVal_layerK_seed_agree {cf cg : OCode} {k : Nat}
    (hlcg : SuccLayerK k cg) {a1 a2 : Nat}
    (hseed : eVal cf a1 = eVal cf a2)
    (hagree : ∀ q, (true :: q) ∈ layerCoordsK k cg →
      pathVal q (a1 + k) = pathVal q (a2 + k))
    (s : Nat)
    (hint1 : ∀ i, i < s →
      a1 + k < Nat.pair i (precRoundVal cg a1 (eVal cf a1) i))
    (hint2 : ∀ i, i < s →
      a2 + k < Nat.pair i (precRoundVal cg a2 (eVal cf a2) i)) :
    precRoundVal cg a1 (eVal cf a1) s
      = precRoundVal cg a2 (eVal cf a2) s := by
  rw [← hseed]
  exact precRoundVal_layerK_eq hlcg hagree s hint1
    (fun i hi => by
      have h := hint2 i hi
      rwa [← hseed] at h ⊢)

#print axioms precRoundVal_layerK_seed_agree

/-! ## Two-sided point construction (sqbound_39 S1)

PHASE 2 fill-in. `bndTS o d lo`: explicit recursive bound
(tower form via pair-doubling). `twoSidedPoint o d V lo`:
depth-`d` point prescribing vanishing on `V` (paths) and
lower bounds propagated along construction branches:
true-branch keeps `lo`, false-branch jumps to
`bndTS o d lo + o + 1` — so at every non-forced node the
second component exceeds any bound on the first by the
outer-depth margin `o` (the queried-prefix inequalities,
S2). Lemmas: size bound (`twoSidedPoint_le_bndTS`),
lower-or-zero (`twoSidedPoint_ge_or_zero`), vanishing
spec (`twoSidedPoint_spec`), zero-forcing
(`twoSidedPoint_eq_zero`: value `0` forces `lo = 0` or a
short `V`-path), and node lower bound
(`twoSidedPoint_node_ge`: at any path `u` with no
`V`-path a prefix of it, the coordinate at `u` is
`>= lo`). `stripB` strips one head bit from paths. -/

def stripB (V : List (List Bool)) (b : Bool) : List (List Bool) :=
  V.filterMap (fun p => match p with
    | b' :: q => if b' = b then some q else none
    | _ => none)

def bndTS (o : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | d + 1, lo => (max (bndTS o d lo)
      (bndTS o d (bndTS o d lo + o + 1)) + 1) ^ 2

def twoSidedPoint (o : Nat) : Nat → List (List Bool) → Nat → Nat
  | 0, V, lo => if [] ∈ V then 0 else lo
  | d + 1, V, lo => if [] ∈ V then 0
      else Nat.pair (twoSidedPoint o d (stripB V true) lo)
        (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1))

theorem bndTS_ge : ∀ (o d lo : Nat), lo ≤ bndTS o d lo := by
  intro o d
  induction d with
  | zero => intro lo; simp [bndTS]
  | succ d ih =>
    intro lo
    have h1 : lo ≤ bndTS o d lo + o + 1 := by
      have := ih lo
      omega
    have h2 := ih (bndTS o d lo + o + 1)
    simp only [bndTS]
    have h3 : max (bndTS o d lo) (bndTS o d (bndTS o d lo + o + 1)) + 1
        ≤ (max (bndTS o d lo) (bndTS o d (bndTS o d lo + o + 1)) + 1) ^ 2 := by
      apply Nat.le_self_pow
      norm_num
    omega

theorem mem_stripB {V : List (List Bool)} {b : Bool} {q : List Bool} :
    q ∈ stripB V b ↔ (b :: q) ∈ V := by
  simp only [stripB, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    cases p with
    | nil => simp at hpeq
    | cons b' q' =>
      by_cases hb : b' = b
      · subst hb
        simp at hpeq
        obtain rfl : q' = q := by simpa using hpeq
        exact hp
      · simp [hb] at hpeq
  · intro hp
    exact ⟨b :: q, hp, by cases b <;> simp⟩

theorem twoSidedPoint_le_bndTS : ∀ (o d : Nat)
    (V : List (List Bool)) (lo : Nat),
    twoSidedPoint o d V lo ≤ bndTS o d lo := by
  intro o d
  induction d with
  | zero =>
    intro V lo
    by_cases h : [] ∈ V <;> simp [twoSidedPoint, bndTS, h]
  | succ d ih =>
    intro V lo
    by_cases h : [] ∈ V
    · simp [twoSidedPoint, bndTS, h]
    · have hx := ih (stripB V true) lo
      have hy := ih (stripB V false) (bndTS o d lo + o + 1)
      have hpair := pair_add_one_le
        (twoSidedPoint o d (stripB V true) lo)
        (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1))
      have hmax : max (twoSidedPoint o d (stripB V true) lo)
            (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) + 1
          ≤ max (bndTS o d lo) (bndTS o d (bndTS o d lo + o + 1)) + 1 := by
        omega
      have hpow := Nat.pow_le_pow_left hmax 2
      simp only [twoSidedPoint, bndTS] at h ⊢
      rw [if_neg h] at h ⊢
      have := Nat.le_trans (by omega : Nat.pair _ _ ≤ (max _ _ + 1) ^ 2) hpow
      exact this

theorem le_pair_fst {x y : Nat} : x ≤ Nat.pair x y := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_mul_of_pos_right x hpos) (sq_fst_le_pair x y)

theorem le_pair_snd {x y : Nat} : y ≤ Nat.pair x y := by
  rcases Nat.eq_zero_or_pos y with rfl | hpos
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_mul_of_pos_right y hpos) (sq_snd_le_pair x y)

theorem twoSidedPoint_ge_or_zero : ∀ (o d : Nat)
    (V : List (List Bool)) (lo : Nat),
    lo ≤ twoSidedPoint o d V lo ∨ twoSidedPoint o d V lo = 0 := by
  intro o d
  induction d with
  | zero =>
    intro V lo
    by_cases h : [] ∈ V <;> simp [twoSidedPoint, h]
  | succ d ih =>
    intro V lo
    by_cases h : [] ∈ V
    · exact Or.inr (by simp [twoSidedPoint, h])
    · have hz : twoSidedPoint o (d + 1) V lo = Nat.pair
          (twoSidedPoint o d (stripB V true) lo)
          (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) := by
        simp [twoSidedPoint, h]
      rw [hz]
      cases ih (stripB V true) lo with
      | inl hx =>
        refine Or.inl (le_trans hx le_pair_fst)
      | inr hx =>
        cases ih (stripB V false) (bndTS o d lo + o + 1) with
        | inl hy =>
          refine Or.inl (le_trans ?_ (le_trans hy le_pair_snd))
          have := bndTS_ge o d lo
          omega
        | inr hy =>
          exact Or.inr (by rw [hx, hy]; rfl)

theorem twoSidedPoint_spec : ∀ (o d : Nat) (V : List (List Bool))
    (lo : Nat) (p : List Bool), p ∈ V → p.length ≤ d →
    pathVal p (twoSidedPoint o d V lo) = 0 := by
  intro o d
  induction d with
  | zero =>
    intro V lo p hp hlen
    cases p with
    | nil =>
      simp [twoSidedPoint, hp]
    | cons b q =>
      simp at hlen
  | succ d ih =>
    intro V lo p hp hlen
    by_cases hnil : [] ∈ V
    · have h0 : twoSidedPoint o (d + 1) V lo = 0 := by
        simp [twoSidedPoint, hnil]
      rw [h0]
      exact pathVal_zero p 0
    · have hz : twoSidedPoint o (d + 1) V lo = Nat.pair
          (twoSidedPoint o d (stripB V true) lo)
          (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) := by
        simp [twoSidedPoint, hnil]
      cases p with
      | nil =>
        exact absurd hp hnil
      | cons b q =>
        cases b with
        | true =>
          rw [hz]
          simp only [pathVal, Nat.unpair_pair]
          apply ih _ _ _ _ (by
            simp only [List.length_cons] at hlen
            omega)
          exact mem_stripB.mpr hp
        | false =>
          rw [hz]
          simp only [pathVal, Nat.unpair_pair]
          apply ih _ _ _ _ (by
            simp only [List.length_cons] at hlen
            omega)
          exact mem_stripB.mpr hp

theorem twoSidedPoint_eq_zero : ∀ (o d : Nat)
    (V : List (List Bool)) (lo : Nat),
    twoSidedPoint o d V lo = 0 →
    lo = 0 ∨ ∃ r ∈ V, r.length ≤ d := by
  intro o d
  induction d with
  | zero =>
    intro V lo hz
    by_cases h : [] ∈ V
    · exact Or.inr ⟨[], h, by simp⟩
    · left
      simpa [twoSidedPoint, h] using hz
  | succ d ih =>
    intro V lo hz
    by_cases h : [] ∈ V
    · exact Or.inr ⟨[], h, by simp⟩
    · have hz' : Nat.pair (twoSidedPoint o d (stripB V true) lo)
          (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) = 0 := by
        have hze : twoSidedPoint o (d + 1) V lo = Nat.pair
            (twoSidedPoint o d (stripB V true) lo)
            (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) := by
          simp [twoSidedPoint, h]
        rw [← hze]
        exact hz
      obtain ⟨-, hy⟩ := pair_eq_zero_iff.mp hz'
      cases ih (stripB V false) (bndTS o d lo + o + 1) hy with
      | inl h0 =>
        have : 0 < bndTS o d lo + o + 1 := by omega
        omega
      | inr h =>
        obtain ⟨r, hr, hrlen⟩ := h
        exact Or.inr ⟨false :: r, mem_stripB.mp hr, by
          simp only [List.length_cons]
          omega⟩

#print axioms twoSidedPoint_le_bndTS

/-! ## Queried-prefix inequality at constructed points (sqbound_39 S2)

`stripPath V u` strips path `u` from `V`
(`mem_stripPath`). `loAlong o d V lo u`: lower-bound
parameter propagated to node `u` (true steps keep it,
false steps inflate via `bndTS`).
`pathVal_twoSidedPoint_strip`: the sub-point at node `u`
is again a `twoSidedPoint` (stripped `V`, propagated
`lo`), under the no-prefix hypothesis.
`twoSidedPoint_ineq_at`: at every non-forced node `u`
(no `V`-path a prefix of `u`, false-branch not forced),
the queried interior inequality
`pathVal (u++[true]) Z + o < pathVal (u++[false]) Z`
holds for `Z = twoSidedPoint o d V lo` — false-branch
lower bound beats any bound on the true-branch.
`twoSidedPoint_eq_zero_forces`: value `0` forces
`lo = 0` or every `V`-satisfying index is `0`.
Instance `twoSidedPoint_instance_counterexample`
(by `decide`): on the sqbound_38 counterexample codes,
the two-sided point IS a hit and satisfies the root
interior inequality — the construction repairs that
instance (where the plain zeroPoint failed). -/

def stripPath (V : List (List Bool)) : List Bool → List (List Bool)
  | [] => V
  | b :: u => stripPath (stripB V b) u

def loAlong (o : Nat) (d : Nat) (V : List (List Bool)) (lo : Nat) :
    List Bool → Nat
  | [] => lo
  | true :: u => loAlong o (d - 1) (stripB V true) lo u
  | false :: u =>
      loAlong o (d - 1) (stripB V false) (bndTS o (d - 1) lo + o + 1) u

theorem mem_stripPath : ∀ (V : List (List Bool)) (u q : List Bool),
    q ∈ stripPath V u ↔ (u ++ q) ∈ V := by
  intro V u
  induction u generalizing V with
  | nil =>
    intro q
    simp [stripPath]
  | cons b u ih =>
    intro q
    simp only [stripPath]
    rw [ih]
    exact mem_stripB

theorem pathVal_twoSidedPoint_strip : ∀ (o d : Nat)
    (V : List (List Bool)) (lo : Nat) (u : List Bool),
    u.length ≤ d →
    (∀ r ∈ V, ∀ sfx, r ++ sfx ≠ u) →
    pathVal u (twoSidedPoint o d V lo)
      = twoSidedPoint o (d - u.length) (stripPath V u)
          (loAlong o d V lo u) := by
  intro o d
  induction d with
  | zero =>
    intro V lo u hlen _
    cases u with
    | nil => simp [stripPath, loAlong]
    | cons b u' => simp at hlen
  | succ d ih =>
    intro V lo u hlen hpre
    have hnode : [] ∉ V := by
      intro hmem
      exact hpre [] hmem u (by simp)
    have hz : twoSidedPoint o (d + 1) V lo = Nat.pair
        (twoSidedPoint o d (stripB V true) lo)
        (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) := by
      simp [twoSidedPoint, hnode]
    cases u with
    | nil =>
      simp [stripPath, loAlong]
    | cons b u' =>
      have hlen' : u'.length ≤ d := by
        simp only [List.length_cons] at hlen
        omega
      have hpre' : ∀ r ∈ stripB V b, ∀ sfx, r ++ sfx ≠ u' := by
        intro r hr sfx hsfx
        have hmem : (b :: r) ∈ V := mem_stripB.mp hr
        exact hpre (b :: r) hmem sfx (by
          rw [hsfx]
          simp)
      cases b with
      | true =>
        rw [hz]
        simp only [pathVal, Nat.unpair_pair]
        have h := ih (stripB V true) lo u' hlen' hpre'
        rw [h]
        simp only [stripPath, loAlong, List.length_cons]
        congr 2
        omega
      | false =>
        rw [hz]
        simp only [pathVal, Nat.unpair_pair]
        have h := ih (stripB V false) (bndTS o d lo + o + 1) u' hlen' hpre'
        rw [h]
        simp only [stripPath, loAlong, List.length_cons]
        congr 2
        omega

theorem twoSidedPoint_eq_zero_forces : ∀ (o d : Nat)
    (V : List (List Bool)) (lo t : Nat),
    twoSidedPoint o d V lo = 0 →
    (∀ q ∈ V, q.length ≤ d → pathVal q t = 0) →
    lo = 0 ∨ t = 0 := by
  intro o d
  induction d with
  | zero =>
    intro V lo t hz hcond
    by_cases h : [] ∈ V
    · right
      have h1 := hcond [] h (by simp)
      simpa [pathVal] using h1
    · left
      simpa [twoSidedPoint, h] using hz
  | succ d ih =>
    intro V lo t hz hcond
    by_cases h : [] ∈ V
    · right
      have h1 := hcond [] h (by simp)
      simpa [pathVal] using h1
    · have hz' : Nat.pair (twoSidedPoint o d (stripB V true) lo)
          (twoSidedPoint o d (stripB V false) (bndTS o d lo + o + 1)) = 0 := by
        have hze : twoSidedPoint o (d + 1) V lo = Nat.pair
            (twoSidedPoint o d (stripB V true) lo)
            (twoSidedPoint o d (stripB V false)
              (bndTS o d lo + o + 1)) := by
          simp [twoSidedPoint, h]
        rw [← hze]
        exact hz
      obtain ⟨hx, hy⟩ := pair_eq_zero_iff.mp hz'
      have ht1 : lo = 0 ∨ t.unpair.1 = 0 :=
        ih (stripB V true) lo t.unpair.1 hx (fun q hq hlen => by
          have hmem : (true :: q) ∈ V := mem_stripB.mp hq
          have hh := hcond (true :: q) hmem (by
            simp only [List.length_cons]
            omega)
          simpa [pathVal] using hh)
      have ht2 : bndTS o d lo + o + 1 = 0 ∨ t.unpair.2 = 0 :=
        ih (stripB V false) (bndTS o d lo + o + 1) t.unpair.2 hy
          (fun q hq hlen => by
            have hmem : (false :: q) ∈ V := mem_stripB.mp hq
            have hh := hcond (false :: q) hmem (by
              simp only [List.length_cons]
              omega)
            simpa [pathVal] using hh)
      cases ht1 with
      | inl h0 => exact Or.inl h0
      | inr hf =>
        cases ht2 with
        | inl h0 => omega
        | inr hs =>
          right
          have hpair := Nat.pair_unpair t
          rw [hf, hs] at hpair
          simpa using hpair

theorem twoSidedPoint_ineq_at {o d : Nat} {V : List (List Bool)}
    {lo : Nat} {u : List Bool} (hlen : u.length < d)
    (hpre : ∀ r ∈ V, ∀ sfx, r ++ sfx ≠ u)
    (hsnd : ∀ sfx, (u ++ [false]) ++ sfx ∉ V)
    (hsnd2 : ∀ sfx, (u ++ [false, true]) ++ sfx ∉ V) :
    pathVal (u ++ [true]) (twoSidedPoint o d V lo) + o
      < pathVal (u ++ [false]) (twoSidedPoint o d V lo) := by
  have hstrip : pathVal u (twoSidedPoint o d V lo)
      = twoSidedPoint o (d - u.length) (stripPath V u)
          (loAlong o d V lo u) :=
    pathVal_twoSidedPoint_strip o d V lo u (by omega) hpre
  obtain ⟨d', hd'⟩ : ∃ d', d - u.length = d' + 1 :=
    ⟨d - u.length - 1, by omega⟩
  have hnode : [] ∉ stripPath V u := by
    rw [mem_stripPath]
    intro hmem
    exact hpre u hmem [] (by simp)
  have hzsub : twoSidedPoint o (d - u.length) (stripPath V u)
        (loAlong o d V lo u)
      = Nat.pair
        (twoSidedPoint o d' (stripB (stripPath V u) true)
          (loAlong o d V lo u))
        (twoSidedPoint o d' (stripB (stripPath V u) false)
          (bndTS o d' (loAlong o d V lo u) + o + 1)) := by
    rw [hd']
    simp [twoSidedPoint, hnode]
  have hfst : pathVal (u ++ [true]) (twoSidedPoint o d V lo)
      = twoSidedPoint o d' (stripB (stripPath V u) true)
          (loAlong o d V lo u) := by
    rw [pathVal_append_gen u [true] (twoSidedPoint o d V lo), hstrip, hzsub]
    simp [pathVal, Nat.unpair_pair]
  have hsndv : pathVal (u ++ [false]) (twoSidedPoint o d V lo)
      = twoSidedPoint o d' (stripB (stripPath V u) false)
          (bndTS o d' (loAlong o d V lo u) + o + 1) := by
    rw [pathVal_append_gen u [false] (twoSidedPoint o d V lo), hstrip, hzsub]
    simp [pathVal, Nat.unpair_pair]
  rw [hfst, hsndv]
  have hFle := twoSidedPoint_le_bndTS o d' (stripB (stripPath V u) true)
    (loAlong o d V lo u)
  have hSge : bndTS o d' (loAlong o d V lo u) + o + 1
        ≤ twoSidedPoint o d' (stripB (stripPath V u) false)
            (bndTS o d' (loAlong o d V lo u) + o + 1)
      ∨ twoSidedPoint o d' (stripB (stripPath V u) false)
            (bndTS o d' (loAlong o d V lo u) + o + 1) = 0 :=
    twoSidedPoint_ge_or_zero o d' _ _
  cases hSge with
  | inl hS =>
    omega
  | inr hS0 =>
    exfalso
    cases twoSidedPoint_eq_zero o d' (stripB (stripPath V u) false)
        (bndTS o d' (loAlong o d V lo u) + o + 1) hS0 with
    | inl h0 =>
      have : 0 < bndTS o d' (loAlong o d V lo u) + o + 1 := by omega
      omega
    | inr h =>
      obtain ⟨r, hr, hrlen⟩ := h
      have hmem : (u ++ [false]) ++ r ∈ V := by
        have h1 : (false :: r) ∈ stripPath V u := mem_stripB.mp hr
        have h2 := (mem_stripPath V u (false :: r)).mp h1
        simpa [List.append_assoc] using h2
      cases r with
      | nil =>
        exact hsnd [] (by simpa using hmem)
      | cons b1 r1 =>
        cases b1 with
        | true =>
          have hmem2 : (u ++ [false, true]) ++ r1 ∈ V := by
            simpa [List.append_assoc] using hmem
          exact hsnd2 r1 hmem2
        | false =>
          exact hsnd (false :: r1) (by
            simpa [List.append_assoc] using hmem)

theorem twoSidedPoint_instance_counterexample :
    eVal (.comp (.comp (.comp .right .right) .succ) .right)
        (Nat.pair 0 (twoSidedPoint 1 3 [[false, false]] 2)) = 0
      ∧ (eVal .right
            (Nat.pair 0 (twoSidedPoint 1 3 [[false, false]] 2))).unpair.1 + 1
          < (eVal .right
            (Nat.pair 0 (twoSidedPoint 1 3 [[false, false]] 2))).unpair.2 := by
  refine ⟨by decide, by decide⟩

#print axioms twoSidedPoint_ineq_at
#print axioms twoSidedPoint_instance_counterexample

/-! ## Conditional comp-outer bound via two-sided construction (sqbound_39 S3)

`CoordialPrefix coreF c`: every coordinate of `eVal coreF z`
is the single coordinate `c ++ u` of `z` (e.g. `right`:
`c = [false]`; `comp right right`: `c = [false, false]`).
`pair_hit_bound_compOuter_twoSided`: comp-outer pairs
with CoordialPrefix inners (snd-headed prefixes
`false :: c_i'`), given a doubly-interior hit `t0`
(`a + I < t0` and the translated interior inequalities
`hhitint` at `t0`), a simultaneous hit within
`bndTS O D (max m (a+I+O+1))` — no `t0` in the bound.
Construction: `twoSidedPoint O D V_t L0` on `t'`:
vanishing on composed false-projections (spec) and
queried inequalities at all-true prefixes (S2
`twoSidedPoint_ineq_at` at nodes `c_i' ++ replicate j`,
translated through coordiality), under the explicit
finite hypotheses `hV` (no composed path extends the
queried false-branches) and length bounds `hc1len`/
`hc2len`. `hhitint`/`hV` are the exact remaining
discharge terms (record D3); on the sq38 instance they
hold by computation (S2 validation). -/

def CoordialPrefix (coreF : OCode) (c : List Bool) : Prop :=
  ∀ (u : List Bool) (z : Nat),
    pathVal u (eVal coreF z) = pathVal (c ++ u) z

theorem pair_hit_bound_compOuter_twoSided {o1 o2 i1 i2 : Nat}
    {cg1 cg2 f1 f2 : OCode} {c1' c2' : List Bool}
    (hlcg1 : SuccLayerK o1 cg1) (hlf1 : SuccLayerK i1 f1)
    (hlcg2 : SuccLayerK o2 cg2) (hlf2 : SuccLayerK i2 f2)
    (hcoord1 : CoordialPrefix (stripSucc i1 f1) (false :: c1'))
    (hcoord2 : CoordialPrefix (stripSucc i2 f2) (false :: c2'))
    (hc1len : c1'.length + coordDepth (stripSucc o1 cg1)
      < max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2)))
    (hc2len : c2'.length + coordDepth (stripSucc o2 cg2)
      < max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2)))
    (a m t0 : Nat) (hm0 : m ≤ t0)
    (hz1 : eVal (.comp cg1 f1) (Nat.pair a t0) = 0)
    (hz2 : eVal (.comp cg2 f2) (Nat.pair a t0) = 0)
    (hre : a + max i1 i2 < t0)
    (hhitint1 : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal ((c1' ++ List.replicate j true) ++ [true]) t0 + o1
          < pathVal ((c1' ++ List.replicate j true) ++ [false]) t0)
    (hhitint2 : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal ((c2' ++ List.replicate j true) ++ [true]) t0 + o2
          < pathVal ((c2' ++ List.replicate j true) ++ [false]) t0)
    (hV1 : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        (∀ r ∈ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)),
          ∀ sfx2, r ++ sfx2 ≠ c1' ++ List.replicate j true)
        ∧ (∀ sfx2, ((c1' ++ List.replicate j true) ++ [false]) ++ sfx2
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)))
        ∧ (∀ sfx2, ((c1' ++ List.replicate j true) ++ [false, true]) ++ sfx2
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none))))
    (hV2 : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        (∀ r ∈ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)),
          ∀ sfx2, r ++ sfx2 ≠ c2' ++ List.replicate j true)
        ∧ (∀ sfx2, ((c2' ++ List.replicate j true) ++ [false]) ++ sfx2
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)))
        ∧ (∀ sfx2, ((c2' ++ List.replicate j true) ++ [false, true]) ++ sfx2
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)))) :
    ∃ t', m ≤ t'
      ∧ t' ≤ bndTS (max o1 o2)
          (max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2)))
          (max m (a + max i1 i2 + max o1 o2 + 1))
      ∧ eVal (.comp cg1 f1) (Nat.pair a t') = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t') = 0 := by
  set I := max i1 i2 with hIdef
  set O := max o1 o2 with hOdef
  set D := max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2))
    with hDdef
  have hc1 : plainB (stripSucc i1 f1) = true :=
    SuccLayerK_plain_core i1 f1 hlf1
  have hc2 : plainB (stripSucc i2 f2) = true :=
    SuccLayerK_plain_core i2 f2 hlf2
  have hre1 : a + i1 < t0 := by
    have : i1 ≤ I := le_max_left _ _
    omega
  have hre2 : a + i2 < t0 := by
    have : i2 ≤ I := le_max_right _ _
    omega
  have hhint1 : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t0)) + o1
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t0)) := by
    intro p hp j sfx hj
    have e1 := hcoord1 (List.replicate j true ++ [true])
      (Nat.pair (a + i1) t0)
    have e2 := hcoord1 (List.replicate j true ++ [false])
      (Nat.pair (a + i1) t0)
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hh := hhitint1 p hp j sfx hj
    simp only [List.append_assoc] at hh
    exact hh
  have hhint2 : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t0)) + o2
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t0)) := by
    intro p hp j sfx hj
    have e1 := hcoord2 (List.replicate j true ++ [true])
      (Nat.pair (a + i2) t0)
    have e2 := hcoord2 (List.replicate j true ++ [false])
      (Nat.pair (a + i2) t0)
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hh := hhitint2 p hp j sfx hj
    simp only [List.append_assoc] at hh
    exact hh
  have hfact1 := (eVal_comp_outer_A' hlcg1 hlf1 hre1 hhint1).mp hz1
  have hfact2 := (eVal_comp_outer_A' hlcg2 hlf2 hre2 hhint2).mp hz2
  set C1 := compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
    with hC1def
  set C2 := compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2
    with hC2def
  set Vt := (C1 ++ C2).filterMap (fun p => match p with
    | false :: q => some q
    | _ => none) with hVtdef
  have hFcond : ∀ q ∈ Vt, q.length ≤ D → pathVal q t0 = 0 := by
    intro q hq _
    rw [hVtdef] at hq
    obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
    have hpZ' : p ∈ C1 ∨ p ∈ C2 := List.mem_append.mp hpZ
    cases p with
    | nil => simp at hpeq
    | cons b p' =>
      cases b with
      | true => simp at hpeq
      | false =>
        obtain rfl : p' = q := Option.some.inj hpeq
        cases hpZ' with
        | inl hp1 =>
          have h := hfact1 (false :: q) hp1
          rwa [pathVal_false_cons_pair] at h
        | inr hp2 =>
          have h := hfact2 (false :: q) hp2
          rwa [pathVal_false_cons_pair] at h
  have hmle : max m (a + I + O + 1)
      ≤ twoSidedPoint O D Vt (max m (a + I + O + 1)) := by
    cases twoSidedPoint_ge_or_zero O D Vt (max m (a + I + O + 1)) with
    | inl h => exact h
    | inr hz0 =>
      cases twoSidedPoint_eq_zero_forces O D Vt _ t0 hz0 hFcond with
      | inl h0 =>
        have hle : a + I + O + 1 ≤ max m (a + I + O + 1) :=
          le_max_right _ _
        omega
      | inr ht00 => omega
  have hhint1' : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i1 f1)
              (Nat.pair (a + i1)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) + o1
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i1 f1)
              (Nat.pair (a + i1)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) := by
    intro p hp j sfx hj
    have e1 := hcoord1 (List.replicate j true ++ [true])
      (Nat.pair (a + i1) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    have e2 := hcoord1 (List.replicate j true ++ [false])
      (Nat.pair (a + i1) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hlen : (c1' ++ List.replicate j true).length < D := by
      have hjlen : j ≤ p.length := by
        have h2 := congrArg List.length hj
        simp only [List.length_append, List.length_replicate] at h2
        omega
      have hple := zeroCoords_length_le (stripSucc o1 cg1) p hp
      simp only [hDdef] at hc1len
      simp only [List.length_append, List.length_replicate]
      omega
    have hineq := twoSidedPoint_ineq_at (o := O) (d := D) (V := Vt)
      (lo := max m (a + I + O + 1)) (u := c1' ++ List.replicate j true)
      hlen (hV1 p hp j sfx hj).1 (hV1 p hp j sfx hj).2.1
      (hV1 p hp j sfx hj).2.2
    have ho : o1 ≤ O := le_max_left _ _
    simp only [List.append_assoc] at hineq ⊢
    omega
  have hhint2' : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i2 f2)
              (Nat.pair (a + i2)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) + o2
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i2 f2)
              (Nat.pair (a + i2)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) := by
    intro p hp j sfx hj
    have e1 := hcoord2 (List.replicate j true ++ [true])
      (Nat.pair (a + i2) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    have e2 := hcoord2 (List.replicate j true ++ [false])
      (Nat.pair (a + i2) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hlen : (c2' ++ List.replicate j true).length < D := by
      have hjlen : j ≤ p.length := by
        have h2 := congrArg List.length hj
        simp only [List.length_append, List.length_replicate] at h2
        omega
      have hple := zeroCoords_length_le (stripSucc o2 cg2) p hp
      simp only [hDdef] at hc2len
      simp only [List.length_append, List.length_replicate]
      omega
    have hineq := twoSidedPoint_ineq_at (o := O) (d := D) (V := Vt)
      (lo := max m (a + I + O + 1)) (u := c2' ++ List.replicate j true)
      hlen (hV2 p hp j sfx hj).1 (hV2 p hp j sfx hj).2.1
      (hV2 p hp j sfx hj).2.2
    have ho : o2 ≤ O := le_max_right _ _
    simp only [List.append_assoc] at hineq ⊢
    omega
  have hhit1 : eVal (.comp cg1 f1)
      (Nat.pair a (twoSidedPoint O D Vt (max m (a + I + O + 1)))) = 0 := by
    have hre1' : a + i1
        < twoSidedPoint O D Vt (max m (a + I + O + 1)) := by
      have hk : i1 ≤ I := le_max_left _ _
      have hle : a + I + O + 1 ≤ max m (a + I + O + 1) := le_max_right _ _
      omega
    apply (eVal_comp_outer_A' hlcg1 hlf1 hre1' hhint1').mpr
    intro q hq
    cases q with
    | nil =>
      exfalso
      have hmem : ([] : List Bool) ∈ C1 := hq
      rw [hC1def, compOuterCoords] at hmem
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
      cases hsc : shiftCoords o1 [] p with
      | some sc =>
        obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
        exact not_mem_pullZ_nil _ r hr
      | none =>
        have hh := hfact1 [] hmem
        simp only [pathVal] at hh
        obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
        omega
    | cons b s =>
      cases b with
      | true =>
        rw [pathVal_true_cons_pair]
        have h := hfact1 (true :: s) hq
        rwa [pathVal_true_cons_pair] at h
      | false =>
        rw [pathVal_false_cons_pair]
        apply twoSidedPoint_spec
        · exact List.mem_filterMap.mpr
            ⟨false :: s, List.mem_append_left _ hq, rfl⟩
        · have hlen := compOuterCoords_length_le hq
          have hcd1 : coordDepth (stripSucc o1 cg1)
              ≤ coordDepth cg1 := coordDepth_stripSucc_le o1 cg1
          have hcd2 : coordDepth (stripSucc i1 f1)
              ≤ coordDepth f1 := coordDepth_stripSucc_le i1 f1
          simp only [hDdef, coordDepth] at hlen ⊢
          omega
  have hhit2 : eVal (.comp cg2 f2)
      (Nat.pair a (twoSidedPoint O D Vt (max m (a + I + O + 1)))) = 0 := by
    have hre2' : a + i2
        < twoSidedPoint O D Vt (max m (a + I + O + 1)) := by
      have hk : i2 ≤ I := le_max_right _ _
      have hle : a + I + O + 1 ≤ max m (a + I + O + 1) := le_max_right _ _
      omega
    apply (eVal_comp_outer_A' hlcg2 hlf2 hre2' hhint2').mpr
    intro q hq
    cases q with
    | nil =>
      exfalso
      have hmem : ([] : List Bool) ∈ C2 := hq
      rw [hC2def, compOuterCoords] at hmem
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
      cases hsc : shiftCoords o2 [] p with
      | some sc =>
        obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
        exact not_mem_pullZ_nil _ r hr
      | none =>
        have hh := hfact2 [] hmem
        simp only [pathVal] at hh
        obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
        omega
    | cons b s =>
      cases b with
      | true =>
        rw [pathVal_true_cons_pair]
        have h := hfact2 (true :: s) hq
        rwa [pathVal_true_cons_pair] at h
      | false =>
        rw [pathVal_false_cons_pair]
        apply twoSidedPoint_spec
        · exact List.mem_filterMap.mpr
            ⟨false :: s, List.mem_append_right _ hq, rfl⟩
        · have hlen := compOuterCoords_length_le hq
          have hcd1 : coordDepth (stripSucc o2 cg2)
              ≤ coordDepth cg2 := coordDepth_stripSucc_le o2 cg2
          have hcd2 : coordDepth (stripSucc i2 f2)
              ≤ coordDepth f2 := coordDepth_stripSucc_le i2 f2
          simp only [hDdef, coordDepth] at hlen ⊢
          omega
  have hbound := twoSidedPoint_le_bndTS O D Vt (max m (a + I + O + 1))
  exact ⟨twoSidedPoint O D Vt (max m (a + I + O + 1)),
    le_trans (le_max_left _ _) hmle, hbound, hhit1, hhit2⟩

#print axioms pair_hit_bound_compOuter_twoSided

/-! ## Weakened queried inequality + boundary-only hits (sqbound_40 S1)

PHASE 2 fill-in. `twoSidedPoint_ineq_at'`: the queried
interior inequality needs only `hsnd0`
(`(u++[false]) ∉ V`, for remaining depth `1`) and
`hsnd2` (no `V`-path extending `u++[false,true]`, via
the fst-grandchild forcing argument) — not full `hsnd`
(no extensions of `u++[false]`): at remaining depth
`>= 2`, `S = 0` forces the fst-grandchild `0`, whose
zero-forcing paths all extend `[false,true]`.
`prefixB x r := r.take x.length = x` (decidable finite
prefix check); `forall_append_not_mem_iff_prefixB`:
`∀ sfx, x ++ sfx ∉ V` iff `∀ r ∈ V, prefixB x r = false`
— hV-style hypotheses are finite decidable checks on
the (finite, computable) composed-coordinate lists.
`compOuter_boundary_only_hits`: kernel family
(outer `comp (comp left succ) right`-shape:
`comp (comp .left .succ) .right`, `a = 0`) where every
hit is boundary-regime (`fst = snd` diagonal hits at
`pair x x` exist for all `x`; no interior hit at any
`t`) — `hhitint` is NOT dischargeable in general by
choosing a doubly-interior hit. -/

theorem twoSidedPoint_ineq_at' {o d : Nat} {V : List (List Bool)}
    {lo : Nat} {u : List Bool} (hlen : u.length < d)
    (hpre : ∀ r ∈ V, ∀ sfx, r ++ sfx ≠ u)
    (hsnd0 : (u ++ [false]) ∉ V)
    (hsnd2 : ∀ sfx, (u ++ [false, true]) ++ sfx ∉ V) :
    pathVal (u ++ [true]) (twoSidedPoint o d V lo) + o
      < pathVal (u ++ [false]) (twoSidedPoint o d V lo) := by
  have hstrip : pathVal u (twoSidedPoint o d V lo)
      = twoSidedPoint o (d - u.length) (stripPath V u)
          (loAlong o d V lo u) :=
    pathVal_twoSidedPoint_strip o d V lo u (by omega) hpre
  obtain ⟨d', hd'⟩ : ∃ d', d - u.length = d' + 1 :=
    ⟨d - u.length - 1, by omega⟩
  have hnode : [] ∉ stripPath V u := by
    rw [mem_stripPath]
    intro hmem
    exact hpre u hmem [] (by simp)
  have hzsub : twoSidedPoint o (d - u.length) (stripPath V u)
        (loAlong o d V lo u)
      = Nat.pair
        (twoSidedPoint o d' (stripB (stripPath V u) true)
          (loAlong o d V lo u))
        (twoSidedPoint o d' (stripB (stripPath V u) false)
          (bndTS o d' (loAlong o d V lo u) + o + 1)) := by
    rw [hd']
    simp [twoSidedPoint, hnode]
  have hfst : pathVal (u ++ [true]) (twoSidedPoint o d V lo)
      = twoSidedPoint o d' (stripB (stripPath V u) true)
          (loAlong o d V lo u) := by
    rw [pathVal_append_gen u [true] (twoSidedPoint o d V lo), hstrip, hzsub]
    simp [pathVal, Nat.unpair_pair]
  have hsndv : pathVal (u ++ [false]) (twoSidedPoint o d V lo)
      = twoSidedPoint o d' (stripB (stripPath V u) false)
          (bndTS o d' (loAlong o d V lo u) + o + 1) := by
    rw [pathVal_append_gen u [false] (twoSidedPoint o d V lo), hstrip, hzsub]
    simp [pathVal, Nat.unpair_pair]
  rw [hfst, hsndv]
  have hFle := twoSidedPoint_le_bndTS o d' (stripB (stripPath V u) true)
    (loAlong o d V lo u)
  have hSge : bndTS o d' (loAlong o d V lo u) + o + 1
        ≤ twoSidedPoint o d' (stripB (stripPath V u) false)
            (bndTS o d' (loAlong o d V lo u) + o + 1)
      ∨ twoSidedPoint o d' (stripB (stripPath V u) false)
            (bndTS o d' (loAlong o d V lo u) + o + 1) = 0 :=
    twoSidedPoint_ge_or_zero o d' _ _
  cases hSge with
  | inl hS =>
    omega
  | inr hS0 =>
    exfalso
    cases d' with
    | zero =>
      have hmem : [false] ∈ stripPath V u := by
        have h1 : twoSidedPoint o 0 (stripB (stripPath V u) false)
            (bndTS o 0 (loAlong o d V lo u) + o + 1) = 0 := hS0
        by_cases h2 : [] ∈ stripB (stripPath V u) false
        · exact mem_stripB.mp h2
        · have h3 : bndTS o 0 (loAlong o d V lo u) + o + 1 = 0 := by
            simpa [twoSidedPoint, h2] using h1
          exact absurd h3 (by omega)
      have hmem2 : (u ++ [false]) ∈ V := by
        have h2 := (mem_stripPath V u [false]).mp hmem
        simpa using h2
      exact hsnd0 hmem2
    | succ d'' =>
      have hzS : Nat.pair
          (twoSidedPoint o d'' (stripB (stripB (stripPath V u) false) true)
            (bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1))
          (twoSidedPoint o d'' (stripB (stripB (stripPath V u) false) false)
            (bndTS o d'' (bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1)
              + o + 1)) = 0 := by
        have hnode2 : [] ∉ stripB (stripPath V u) false := by
          rw [mem_stripB]
          intro hmem
          have h2 := (mem_stripPath V u [false]).mp hmem
          exact hsnd0 (by simpa using h2)
        have hze : twoSidedPoint o (d'' + 1) (stripB (stripPath V u) false)
            (bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1)
          = Nat.pair
            (twoSidedPoint o d'' (stripB (stripB (stripPath V u) false) true)
              (bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1))
            (twoSidedPoint o d'' (stripB (stripB (stripPath V u) false) false)
              (bndTS o d'' (bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1)
                + o + 1)) := by
          simp [twoSidedPoint, hnode2]
        rw [← hze]
        exact hS0
      obtain ⟨hF1, -⟩ := pair_eq_zero_iff.mp hzS
      cases twoSidedPoint_eq_zero o d''
          (stripB (stripB (stripPath V u) false) true)
          (bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1) hF1 with
      | inl h0 =>
        have : 0 < bndTS o (d'' + 1) (loAlong o d V lo u) + o + 1 := by omega
        omega
      | inr h =>
        obtain ⟨r, hr, -⟩ := h
        have hmem : (u ++ [false, true]) ++ r ∈ V := by
          have h1 : (true :: r) ∈ stripB (stripPath V u) false :=
            mem_stripB.mp hr
          have h2 : (false :: true :: r) ∈ stripPath V u :=
            mem_stripB.mp h1
          have h3 := (mem_stripPath V u (false :: true :: r)).mp h2
          simpa [List.append_assoc] using h3
        exact hsnd2 r hmem

def prefixB (x r : List Bool) : Bool :=
  decide (r.take x.length = x)

theorem forall_append_not_mem_iff_prefixB {V : List (List Bool)}
    {x : List Bool} :
    (∀ sfx, x ++ sfx ∉ V) ↔ ∀ r ∈ V, prefixB x r = false := by
  constructor
  · intro h r hr
    by_contra hcon
    have hpre : r.take x.length = x := by
      have : prefixB x r = true := by
        cases hb : prefixB x r with
        | false => exact absurd hb hcon
        | true => rfl
      simpa [prefixB] using this
    exact h (r.drop x.length) (by
      have h2 : x ++ r.drop x.length = r := by
        calc x ++ r.drop x.length
            = r.take x.length ++ r.drop x.length := by rw [hpre]
          _ = r := List.take_append_drop x.length r
      rw [h2]
      exact hr)
  · intro h sfx hmem
    have hpre : (x ++ sfx).take x.length = x := by
      rw [List.take_left]
    have := h (x ++ sfx) hmem
    simp [prefixB, hpre] at this

theorem compOuter_boundary_only_hits :
    (∀ t : Nat,
      eVal (.comp (.comp .left .succ) .right) (Nat.pair 0 t) = 0 →
      ¬ ((eVal .right (Nat.pair 0 t)).unpair.1 + 1
        < (eVal .right (Nat.pair 0 t)).unpair.2))
    ∧ (∀ x : Nat,
      eVal (.comp (.comp .left .succ) .right) (Nat.pair 0 (Nat.pair x x)) = 0) := by
  constructor
  · intro t ht
    obtain ⟨x, y, rfl⟩ : ∃ x y, t = Nat.pair x y :=
      ⟨t.unpair.1, t.unpair.2, (Nat.pair_unpair t).symm⟩
    obtain ⟨y1, y2, rfl⟩ : ∃ y1 y2, y = Nat.pair y1 y2 :=
      ⟨y.unpair.1, y.unpair.2, (Nat.pair_unpair y).symm⟩
    simp only [eVal, Nat.unpair_pair] at ht ⊢
    rcases pair_succ_cases y1 y2 with ⟨hreg, heq⟩ | ⟨hreg, heq⟩
      | ⟨hreg, heq⟩ | ⟨hreg, heq⟩ <;>
      rw [heq] at ht <;>
      simp [Nat.unpair_pair] at ht <;>
      omega
  · intro x
    have heq : Nat.pair x x + 1 = Nat.pair 0 (x + 1) := by
      have h2 := Nat.pair_unpair (Nat.pair x x + 1)
      rw [unpair_succ_diag] at h2
      exact h2.symm
    simp [eVal, Nat.unpair_pair, heq]

#print axioms twoSidedPoint_ineq_at'
#print axioms compOuter_boundary_only_hits
#print axioms forall_append_not_mem_iff_prefixB

/-! ## Conditional bound under weakened hV' (sqbound_40 S2)

pair_hit_bound_compOuter_twoSided': sq39's conditional
bound with hV weakened to the form 	woSidedPoint_ineq_at'
reads (hsnd0: queried false-branch itself not in Vt;
hsnd2: no Vt-extension of [false,true] branch) — proof
identical modulo the ineq_at' substitution. These are
finite decidable checks on the computable composed-
coordinate lists (prefixB form, S1), discharged for the
sq38 instance family in S3 by computation. -/

theorem pair_hit_bound_compOuter_twoSided' {o1 o2 i1 i2 : Nat}
    {cg1 cg2 f1 f2 : OCode} {c1' c2' : List Bool}
    (hlcg1 : SuccLayerK o1 cg1) (hlf1 : SuccLayerK i1 f1)
    (hlcg2 : SuccLayerK o2 cg2) (hlf2 : SuccLayerK i2 f2)
    (hcoord1 : CoordialPrefix (stripSucc i1 f1) (false :: c1'))
    (hcoord2 : CoordialPrefix (stripSucc i2 f2) (false :: c2'))
    (hc1len : c1'.length + coordDepth (stripSucc o1 cg1)
      < max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2)))
    (hc2len : c2'.length + coordDepth (stripSucc o2 cg2)
      < max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2)))
    (a m t0 : Nat) (hm0 : m ≤ t0)
    (hz1 : eVal (.comp cg1 f1) (Nat.pair a t0) = 0)
    (hz2 : eVal (.comp cg2 f2) (Nat.pair a t0) = 0)
    (hre : a + max i1 i2 < t0)
    (hhitint1 : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal ((c1' ++ List.replicate j true) ++ [true]) t0 + o1
          < pathVal ((c1' ++ List.replicate j true) ++ [false]) t0)
    (hhitint2 : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal ((c2' ++ List.replicate j true) ++ [true]) t0 + o2
          < pathVal ((c2' ++ List.replicate j true) ++ [false]) t0)
    (hV1 : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        (∀ r ∈ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)),
          ∀ sfx2, r ++ sfx2 ≠ c1' ++ List.replicate j true)
        ∧ (((c1' ++ List.replicate j true) ++ [false])
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none))
        ∧ (∀ sfx2, ((c1' ++ List.replicate j true) ++ [false, true]) ++ sfx2
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none))))
    (hV2 : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        (∀ r ∈ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)),
          ∀ sfx2, r ++ sfx2 ≠ c2' ++ List.replicate j true)
        ∧ (((c2' ++ List.replicate j true) ++ [false])
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none))
        ∧ (∀ sfx2, ((c2' ++ List.replicate j true) ++ [false, true]) ++ sfx2
            ∉ ((compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
              ++ compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)))) :
    ∃ t', m ≤ t'
      ∧ t' ≤ bndTS (max o1 o2)
          (max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2)))
          (max m (a + max i1 i2 + max o1 o2 + 1))
      ∧ eVal (.comp cg1 f1) (Nat.pair a t') = 0
      ∧ eVal (.comp cg2 f2) (Nat.pair a t') = 0 := by
  set I := max i1 i2 with hIdef
  set O := max o1 o2 with hOdef
  set D := max (coordDepth (.comp cg1 f1)) (coordDepth (.comp cg2 f2))
    with hDdef
  have hc1 : plainB (stripSucc i1 f1) = true :=
    SuccLayerK_plain_core i1 f1 hlf1
  have hc2 : plainB (stripSucc i2 f2) = true :=
    SuccLayerK_plain_core i2 f2 hlf2
  have hre1 : a + i1 < t0 := by
    have : i1 ≤ I := le_max_left _ _
    omega
  have hre2 : a + i2 < t0 := by
    have : i2 ≤ I := le_max_right _ _
    omega
  have hhint1 : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t0)) + o1
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i1 f1) (Nat.pair (a + i1) t0)) := by
    intro p hp j sfx hj
    have e1 := hcoord1 (List.replicate j true ++ [true])
      (Nat.pair (a + i1) t0)
    have e2 := hcoord1 (List.replicate j true ++ [false])
      (Nat.pair (a + i1) t0)
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hh := hhitint1 p hp j sfx hj
    simp only [List.append_assoc] at hh
    exact hh
  have hhint2 : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t0)) + o2
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i2 f2) (Nat.pair (a + i2) t0)) := by
    intro p hp j sfx hj
    have e1 := hcoord2 (List.replicate j true ++ [true])
      (Nat.pair (a + i2) t0)
    have e2 := hcoord2 (List.replicate j true ++ [false])
      (Nat.pair (a + i2) t0)
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hh := hhitint2 p hp j sfx hj
    simp only [List.append_assoc] at hh
    exact hh
  have hfact1 := (eVal_comp_outer_A' hlcg1 hlf1 hre1 hhint1).mp hz1
  have hfact2 := (eVal_comp_outer_A' hlcg2 hlf2 hre2 hhint2).mp hz2
  set C1 := compOuterCoords (stripSucc o1 cg1) (stripSucc i1 f1) o1
    with hC1def
  set C2 := compOuterCoords (stripSucc o2 cg2) (stripSucc i2 f2) o2
    with hC2def
  set Vt := (C1 ++ C2).filterMap (fun p => match p with
    | false :: q => some q
    | _ => none) with hVtdef
  have hFcond : ∀ q ∈ Vt, q.length ≤ D → pathVal q t0 = 0 := by
    intro q hq _
    rw [hVtdef] at hq
    obtain ⟨p, hpZ, hpeq⟩ := List.mem_filterMap.mp hq
    have hpZ' : p ∈ C1 ∨ p ∈ C2 := List.mem_append.mp hpZ
    cases p with
    | nil => simp at hpeq
    | cons b p' =>
      cases b with
      | true => simp at hpeq
      | false =>
        obtain rfl : p' = q := Option.some.inj hpeq
        cases hpZ' with
        | inl hp1 =>
          have h := hfact1 (false :: q) hp1
          rwa [pathVal_false_cons_pair] at h
        | inr hp2 =>
          have h := hfact2 (false :: q) hp2
          rwa [pathVal_false_cons_pair] at h
  have hmle : max m (a + I + O + 1)
      ≤ twoSidedPoint O D Vt (max m (a + I + O + 1)) := by
    cases twoSidedPoint_ge_or_zero O D Vt (max m (a + I + O + 1)) with
    | inl h => exact h
    | inr hz0 =>
      cases twoSidedPoint_eq_zero_forces O D Vt _ t0 hz0 hFcond with
      | inl h0 =>
        have hle : a + I + O + 1 ≤ max m (a + I + O + 1) :=
          le_max_right _ _
        omega
      | inr ht00 => omega
  have hhint1' : ∀ p ∈ zeroCoords (stripSucc o1 cg1),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i1 f1)
              (Nat.pair (a + i1)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) + o1
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i1 f1)
              (Nat.pair (a + i1)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) := by
    intro p hp j sfx hj
    have e1 := hcoord1 (List.replicate j true ++ [true])
      (Nat.pair (a + i1) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    have e2 := hcoord1 (List.replicate j true ++ [false])
      (Nat.pair (a + i1) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hlen : (c1' ++ List.replicate j true).length < D := by
      have hjlen : j ≤ p.length := by
        have h2 := congrArg List.length hj
        simp only [List.length_append, List.length_replicate] at h2
        omega
      have hple := zeroCoords_length_le (stripSucc o1 cg1) p hp
      simp only [hDdef] at hc1len
      simp only [List.length_append, List.length_replicate]
      omega
    have hineq := twoSidedPoint_ineq_at' (o := O) (d := D) (V := Vt)
      (lo := max m (a + I + O + 1)) (u := c1' ++ List.replicate j true)
      hlen (hV1 p hp j sfx hj).1 (hV1 p hp j sfx hj).2.1
      (hV1 p hp j sfx hj).2.2
    have ho : o1 ≤ O := le_max_left _ _
    simp only [List.append_assoc] at hineq ⊢
    omega
  have hhint2' : ∀ p ∈ zeroCoords (stripSucc o2 cg2),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (List.replicate j true ++ [true])
            (eVal (stripSucc i2 f2)
              (Nat.pair (a + i2)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) + o2
          < pathVal (List.replicate j true ++ [false])
            (eVal (stripSucc i2 f2)
              (Nat.pair (a + i2)
                (twoSidedPoint O D Vt (max m (a + I + O + 1))))) := by
    intro p hp j sfx hj
    have e1 := hcoord2 (List.replicate j true ++ [true])
      (Nat.pair (a + i2) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    have e2 := hcoord2 (List.replicate j true ++ [false])
      (Nat.pair (a + i2) (twoSidedPoint O D Vt (max m (a + I + O + 1))))
    rw [e1, e2]
    simp only [List.cons_append, List.append_assoc,
      pathVal_false_cons_pair]
    have hlen : (c2' ++ List.replicate j true).length < D := by
      have hjlen : j ≤ p.length := by
        have h2 := congrArg List.length hj
        simp only [List.length_append, List.length_replicate] at h2
        omega
      have hple := zeroCoords_length_le (stripSucc o2 cg2) p hp
      simp only [hDdef] at hc2len
      simp only [List.length_append, List.length_replicate]
      omega
    have hineq := twoSidedPoint_ineq_at' (o := O) (d := D) (V := Vt)
      (lo := max m (a + I + O + 1)) (u := c2' ++ List.replicate j true)
      hlen (hV2 p hp j sfx hj).1 (hV2 p hp j sfx hj).2.1
      (hV2 p hp j sfx hj).2.2
    have ho : o2 ≤ O := le_max_right _ _
    simp only [List.append_assoc] at hineq ⊢
    omega
  have hhit1 : eVal (.comp cg1 f1)
      (Nat.pair a (twoSidedPoint O D Vt (max m (a + I + O + 1)))) = 0 := by
    have hre1' : a + i1
        < twoSidedPoint O D Vt (max m (a + I + O + 1)) := by
      have hk : i1 ≤ I := le_max_left _ _
      have hle : a + I + O + 1 ≤ max m (a + I + O + 1) := le_max_right _ _
      omega
    apply (eVal_comp_outer_A' hlcg1 hlf1 hre1' hhint1').mpr
    intro q hq
    cases q with
    | nil =>
      exfalso
      have hmem : ([] : List Bool) ∈ C1 := hq
      rw [hC1def, compOuterCoords] at hmem
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
      cases hsc : shiftCoords o1 [] p with
      | some sc =>
        obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
        exact not_mem_pullZ_nil _ r hr
      | none =>
        have hh := hfact1 [] hmem
        simp only [pathVal] at hh
        obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
        omega
    | cons b s =>
      cases b with
      | true =>
        rw [pathVal_true_cons_pair]
        have h := hfact1 (true :: s) hq
        rwa [pathVal_true_cons_pair] at h
      | false =>
        rw [pathVal_false_cons_pair]
        apply twoSidedPoint_spec
        · exact List.mem_filterMap.mpr
            ⟨false :: s, List.mem_append_left _ hq, rfl⟩
        · have hlen := compOuterCoords_length_le hq
          have hcd1 : coordDepth (stripSucc o1 cg1)
              ≤ coordDepth cg1 := coordDepth_stripSucc_le o1 cg1
          have hcd2 : coordDepth (stripSucc i1 f1)
              ≤ coordDepth f1 := coordDepth_stripSucc_le i1 f1
          simp only [hDdef, coordDepth] at hlen ⊢
          omega
  have hhit2 : eVal (.comp cg2 f2)
      (Nat.pair a (twoSidedPoint O D Vt (max m (a + I + O + 1)))) = 0 := by
    have hre2' : a + i2
        < twoSidedPoint O D Vt (max m (a + I + O + 1)) := by
      have hk : i2 ≤ I := le_max_right _ _
      have hle : a + I + O + 1 ≤ max m (a + I + O + 1) := le_max_right _ _
      omega
    apply (eVal_comp_outer_A' hlcg2 hlf2 hre2' hhint2').mpr
    intro q hq
    cases q with
    | nil =>
      exfalso
      have hmem : ([] : List Bool) ∈ C2 := hq
      rw [hC2def, compOuterCoords] at hmem
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hmem
      cases hsc : shiftCoords o2 [] p with
      | some sc =>
        obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hqp
        exact not_mem_pullZ_nil _ r hr
      | none =>
        have hh := hfact2 [] hmem
        simp only [pathVal] at hh
        obtain ⟨-, h2⟩ := pair_eq_zero_iff.mp hh
        omega
    | cons b s =>
      cases b with
      | true =>
        rw [pathVal_true_cons_pair]
        have h := hfact2 (true :: s) hq
        rwa [pathVal_true_cons_pair] at h
      | false =>
        rw [pathVal_false_cons_pair]
        apply twoSidedPoint_spec
        · exact List.mem_filterMap.mpr
            ⟨false :: s, List.mem_append_right _ hq, rfl⟩
        · have hlen := compOuterCoords_length_le hq
          have hcd1 : coordDepth (stripSucc o2 cg2)
              ≤ coordDepth cg2 := coordDepth_stripSucc_le o2 cg2
          have hcd2 : coordDepth (stripSucc i2 f2)
              ≤ coordDepth f2 := coordDepth_stripSucc_le i2 f2
          simp only [hDdef, coordDepth] at hlen ⊢
          omega
  have hbound := twoSidedPoint_le_bndTS O D Vt (max m (a + I + O + 1))
  exact ⟨twoSidedPoint O D Vt (max m (a + I + O + 1)),
    le_trans (le_max_left _ _) hmle, hbound, hhit1, hhit2⟩

#print axioms pair_hit_bound_compOuter_twoSided'
/-! ## Instance discharge: sq38 codes under weakened hV' (sqbound_40 S3)

`compOuter_instance_bound`: the sq38 counterexample codes
(`comp (comp right right) succ` outer depth 1, `right`
inner, both pair components) satisfy S2's hypotheses by
computation: CoordialPrefix `right` with `c = [false]`
(`c' = []`), hit at `t0 = 4` (sq38 decide component),
`hhitint` by decide on the unique zero-coordinate,
`hV'` components by finite computation on the explicit
composed lists (`compOuterCoords = [[false,false,false]]`,
`Vt = [[false,false]]`: hsnd0 `[false] ∉ Vt`,
hsnd2 extensions of `[false,true]` absent, hpre appends
nonempty). Conclusion: simultaneous hit within
`bndTS 1 (max cd cd) (max 2 (0+0+1+1))` — the two-sided
construction's bound (not the explicit point of sq39 S2,
whose existence the theorem re-derives). Prec per-round
analog remains the D4 term (record). -/

theorem compOuter_instance_bound :
    ∃ t', 2 ≤ t'
      ∧ t' ≤ bndTS (max 1 1)
          (max (coordDepth (.comp (.comp (.comp .right .right) .succ) .right))
            (coordDepth (.comp (.comp (.comp .right .right) .succ) .right)))
          (max 2 (0 + max 0 0 + max 1 1 + 1))
      ∧ eVal (.comp (.comp (.comp .right .right) .succ) .right)
          (Nat.pair 0 t') = 0 := by
  have hcg : SuccLayerK 1 (.comp (.comp .right .right) .succ) :=
    Or.inr ⟨.comp .right .right, rfl, by decide⟩
  have hf : SuccLayerK 0 .right := by decide
  have hcoord : ∀ u z, pathVal u (eVal (stripSucc 0 .right) z)
      = pathVal ([false] ++ u) z := fun u z => rfl
  have hhitint : ∀ p ∈ zeroCoords (.comp .right .right),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        pathVal (([] ++ List.replicate j true) ++ [true]) 4 + 1
          < pathVal (([] ++ List.replicate j true) ++ [false]) 4 := by
    intro p hp j sfx hj
    simp only [zeroCoords, pullZ] at hp
    obtain rfl : p = [false, false] := by simpa using hp
    cases j with
    | zero => decide
    | succ j' =>
      simp [List.replicate_succ] at hj
  have hV : ∀ p ∈ zeroCoords (.comp .right .right),
      ∀ (j : Nat) (sfx : List Bool),
        List.replicate j true ++ sfx = p →
        (∀ r ∈ ((compOuterCoords (.comp .right .right) .right 1
              ++ compOuterCoords (.comp .right .right) .right 1).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)),
          ∀ sfx2, r ++ sfx2 ≠ [] ++ List.replicate j true)
        ∧ ((([] ++ List.replicate j true) ++ [false])
            ∉ ((compOuterCoords (.comp .right .right) .right 1
              ++ compOuterCoords (.comp .right .right) .right 1).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none)))
        ∧ (∀ sfx2, (([] ++ List.replicate j true) ++ [false, true]) ++ sfx2
            ∉ ((compOuterCoords (.comp .right .right) .right 1
              ++ compOuterCoords (.comp .right .right) .right 1).filterMap
            (fun q => match q with
              | false :: q' => some q'
              | _ => none))) := by
    intro p hp j sfx hj
    simp only [zeroCoords, pullZ] at hp
    obtain rfl : p = [false, false] := by simpa using hp
    cases j with
    | zero =>
      have hVt : ((compOuterCoords (stripSucc 1
              (.comp (.comp .right .right) .succ))
              (stripSucc 0 .right) 1
            ++ compOuterCoords (stripSucc 1
              (.comp (.comp .right .right) .succ))
              (stripSucc 0 .right) 1).filterMap
          (fun q => match q with
            | false :: q' => some q'
            | _ => none)) = [[false, false]] := by decide
      rw [hVt]
      refine ⟨?_, by simp, ?_⟩
      · intro r hr sfx2 _
        simp only [List.mem_singleton] at hr
        subst hr
        simp
      · intro sfx2 hmem
        simp only [List.mem_singleton] at hmem
        simp at hmem
    | succ j' =>
      simp [List.replicate_succ] at hj
  obtain ⟨t', ht1, ht2, hz1', -⟩ :=
    pair_hit_bound_compOuter_twoSided' hcg hf hcg hf
      hcoord hcoord (by decide) (by decide) 0 2 4 (by norm_num)
      (by decide) (by decide) (by norm_num) hhitint hhitint hV hV
  exact ⟨t', ht1, ht2, hz1'⟩

#print axioms compOuter_instance_bound

end SquaredBoundShadow
