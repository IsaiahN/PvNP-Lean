import LeanReceipts.Block0
import LeanReceipts.Block1b
import Mathlib.Tactic

open Dual

/-!
# B2 — THE STALL-CHARACTERIZATION (the paper-form, run 355)
## the island-condition lemma's Lean block — the body's deepest block

Provenance: the body draft's C3-fractional case; the run-332 pre-test (the
fractional failures = the zone; the pair-census: +0.5 repaired by +1.5/+1.0,
no delta ever ≤ 0); the dual-diff census's F3 (the stall's mechanism: the
half-entries + the unit-demotion — run 341); B1b's banked arithmetic
(adjust/adjustOneNat/demotedPartNat/promotedPartNat/adjust_mass). The
honest scope: the biconditional's SKELETON — the stallCond predicate + the
two halves' statements, with the deep proofs' remainders named precisely.

THE CHARACTERIZED CONDITION (the paper-form's §2): the entering point p's
collision set — the support points q whose admissible cubes contain both
p and q — contains a DEGENERATE cluster: formally, there is NO choice of
demote/promote classes (satisfying the disjointness; the monotonicity O3'
is automatic — adjust_retains) whose adjusted dual nets the entering unit
in mass while keeping every p-covering admissible cube's units-free load
at most cap − 1 AND every non-covering admissible cube at most cap (the
O1′ slack side, named explicitly per the paper's exchange-set target).

THE TWO HALVES (the paper-form's §1/§4):
- **(the soundness half)** `stall_failure_explained`: at a fractional rung
  (the measured ν* = s + 1/2, formalized as the scaled mass ratio
  2·M = cap·(2s+1)), the stall-condition HOLDS. **REFUTED AS STATED (this
  pass): the kernel-checked falsifier `stall_failure_refuted` (§5) exhibits
  an instance satisfying every hypothesis whose stallCond FAILS — the
  hypotheses carry complementary slackness only on the collision cubes
  (`htight`), leaving the slack-promotion escape open. The sorry stands
  with the precise blocker named; the statement is untouched.** The
  localization core `stall_from_no_full_gain` [BANKED, proven] is sound as
  an implication; the falsified step is the CS extraction's hypothesis
  delivery.
- **(the completeness half)** `no_stall_outside`: outside the condition,
  the unit-extension SUCCEEDS — the witness is the adjustment rule's
  construction itself, verified by the B1b arithmetic [PROVEN].

THE FALSIFIERS (the paper-form's §5, standing): a fractional rung outside
the characterized condition (an unexplained stall); an integral rung
inside the condition (a missed stall); a lag with a growing denominator.
**The first falsifier is now MACHINE-CHECKED against the soundness half's
stated hypotheses (§5: `stall_failure_refuted`)** — the stated hypothesis
set does not force the stall-condition.

Unit convention: the entering point p carries THE UNIT wp = 1 (B1's +1,
the paper's "+1/rung"); the scaled-integer weights and cap follow B0.
**No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-! ## §0 — THE LOAD ARITHMETIC BRIDGES (proven, B1b-style) -/

/-- THE FOLDL-ZERO LEMMA: a foldl whose integrand vanishes on the list's
members accumulates 0. -/
theorem foldl_zero_of_zero {α : Type} (k : α → Nat) (l : List α)
    (hk : ∀ x ∈ l, k x = 0) : List.foldl (fun acc x => acc + k x) 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have h1 : List.foldl (fun acc x => acc + k x) (0 + k y) tl
        = (0 + k y) + List.foldl (fun acc x => acc + k x) 0 tl := foldl_gen _ _ _
    have hy : k y = 0 := hk y (by simp)
    have h2 : List.foldl (fun acc x => acc + k x) 0 tl = 0 :=
      ih (fun x hx => hk x (by simp [hx]))
    rw [List.foldl_cons, h1, hy, h2]

/-- THE LOAD'S ZERO LEMMA: a cube covering no support point carries no
load (the exact-cube shape). -/
theorem loadW_zero_of_no_cover (t : List Lit) (wps : List (List Bool × Nat))
    (h : ∀ x ∈ wps, termSat t x.1 = false) : loadW t wps = 0 := by
  unfold loadW
  refine foldl_zero_of_zero _ wps ?_
  intro x hx
  simp [h x hx]

/-- The load over an appended assignment decomposes. -/
theorem loadW_append (t : List Lit) (l1 l2 : List (List Bool × Nat)) :
    loadW t (l1 ++ l2) = loadW t l1 + loadW t l2 := by
  unfold loadW
  rw [List.foldl_append,
    foldl_gen (fun pr => (if termSat t pr.1 then pr.2 else 0)) l2
      (List.foldl (fun acc pr => acc + (if termSat t pr.1 then pr.2 else 0)) 0 l1)]

/-- The empty-class adjustment is the identity (the mapped part
unchanged, the entries appended). -/
theorem map_adjustOne_nil (wps : List (List Bool × Nat)) :
    wps.map (adjustOne [] []) = wps := by
  induction wps with
  | nil => rfl
  | cons y tl ih =>
    rw [List.map_cons, List.cons.injEq]
    exact ⟨rfl, ih⟩

theorem adjust_id_nil (wps : List (List Bool × Nat)) (e : List (List Bool × Nat)) :
    adjust wps e [] [] = wps ++ e := by
  unfold adjust
  rw [map_adjustOne_nil]

/-- THE ENTRY-IDENTITY: appending the entering point's unit as an entry
gains exactly the unit on the cubes covering p, nothing on the rest. -/
theorem loadW_adjust_entry (t : List Lit) (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) :
    loadW t (adjust wps [(p, wp)] demote promote)
      = loadW t (adjust wps [] demote promote)
        + (if covers t p then wp else 0) := by
  unfold adjust covers
  rw [loadW_append, loadW_append]
  have hentry : loadW t [(p, wp)] = (if termSat t p then wp else 0) := by
    unfold loadW
    simp
  have hnil : loadW t ([] : List (List Bool × Nat)) = 0 := rfl
  rw [hentry, hnil]
  simp

/-- The entry-identity's covering case. -/
theorem loadW_adjust_entry_cov (t : List Lit) (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (hcov : covers t p = true) :
    loadW t (adjust wps [(p, wp)] demote promote)
      = loadW t (adjust wps [] demote promote) + wp := by
  have h := loadW_adjust_entry t wps p wp demote promote
  rw [h]
  simp [hcov]

/-- The entry-identity's non-covering case. -/
theorem loadW_adjust_entry_nocov (t : List Lit) (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (hcov : covers t p = false) :
    loadW t (adjust wps [(p, wp)] demote promote)
      = loadW t (adjust wps [] demote promote) := by
  have h := loadW_adjust_entry t wps p wp demote promote
  rw [h]
  simp [hcov]

/-! ## §1 — THE MASS BRIDGE (the B1b arithmetic's application) -/

/-- THE ADJUSTED MASS'S PARTS-FORM: the adjusted dual, extended by the
entering point's unit as an entry, carries mass
M + wp + promoted − demoted (the banked dualMass_map_lift + the
append-identity; the demote-side never truncates since
demotedPartNat ≤ dualMass wps always). -/
theorem adjust_mass_parts (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    dualMass (adjust wps [(p, wp)] demote promote)
      = dualMass wps + wp + promotedPartNat promote wps
        - demotedPartNat demote wps := by
  unfold adjust
  have h1 := dualMass_append (wps.map (adjustOne demote promote)) [(p, wp)]
  have hsame : dualMass (wps.map (adjustOne demote promote))
      = dualMass (wps.map (adjustOneNat demote promote)) := rfl
  have h2 := dualMass_map_lift demote promote wps hdisj
  have h3 : dualMass [(p, wp)] = wp := by simp [dualMass]
  rw [h1, hsame, h3]
  omega

/-- The demoted part never exceeds the mass (the fold's sub-multiset
bound — the truncation-safety of the mass-net bridge). -/
theorem demotedPartNat_le_mass (demote : List (List Bool)) (wps : List (List Bool × Nat)) :
    demotedPartNat demote wps ≤ dualMass wps := by
  induction wps with
  | nil => rfl
  | cons y tl ih =>
    have h1 : demotedPartNat demote (y :: tl)
        = (if demote.contains y.1 then y.2 else 0) + demotedPartNat demote tl := by
      unfold demotedPartNat
      rw [List.foldl_cons, foldl_gen _ tl _, Nat.zero_add]
    have h2 : dualMass (y :: tl) = y.2 + dualMass tl := by
      unfold dualMass
      rw [List.foldl_cons, foldl_mass_gen tl _, Nat.zero_add]
    have hite : (if demote.contains y.1 then y.2 else 0) ≤ y.2 := by
      cases hd : demote.contains y.1 <;> simp
    rw [h1, h2]
    omega

/-- THE MASS-NET BRIDGE (the paper's "the mass nets +1"): nets the unit
⟺ the promoted part covers the demoted part. -/
theorem mass_net_iff_parts (wps : List (List Bool × Nat)) (p : List Bool) (wp : Nat)
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hdm : demotedPartNat demote wps ≤ dualMass wps) :
    (dualMass wps + wp ≤ dualMass (adjust wps [(p, wp)] demote promote))
      ↔ (demotedPartNat demote wps ≤ promotedPartNat promote wps) := by
  rw [adjust_mass_parts wps p wp demote promote hdisj]
  omega

/-- The empty classes demote/promote nothing. -/
theorem demotedPartNat_nil (wps : List (List Bool × Nat)) :
    demotedPartNat ([] : List (List Bool)) wps = 0 := by
  unfold demotedPartNat
  refine foldl_zero_of_zero _ wps ?_
  intro x _
  rfl

theorem promotedPartNat_nil (wps : List (List Bool × Nat)) :
    promotedPartNat ([] : List (List Bool × Nat)) wps = 0 := by
  unfold promotedPartNat
  refine foldl_zero_of_zero _ wps ?_
  intro x _
  rfl

/-! ## §2 — THE STRUCTURES: the collision set, the success, the condition -/

/-- THE COLLISION SET'S MEMBERSHIP (the paper's §2, as a predicate over
the support: q's admissible cubes contain both q and p — the collision
relation is the banked Block1b `collide`). -/
def inCollisionSet (off : List (List Bool)) (wps : List (List Bool × Nat))
    (p : List Bool) (q : List Bool) : Prop :=
  q ∈ wps.map Prod.fst ∧ ∃ t : List Lit, collide t off q p = true

/-- THE UNIT-EXTENSION'S SUCCESS (B1's goal, the dual-Prop form —
B0's B1_goal shape with the scan replaced by the all-cubes Prop): the
extended dual stays feasible AND gains the entering point's weight (the
mass threshold is the extended support's — extendW's, via the banked
extendW_mass). -/
def unitExtensionSucceeds (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (wp : Nat) : Prop :=
  ∃ w' : List (List Bool × Nat),
    dualMass w' ≥ dualMass (extendW wps p wp) ∧
    (∀ t : List Lit, admissible t off = true → loadW t w' ≤ cap)

/-- THE WITNESS'S FEASIBILITY ASSEMBLY: the headroom clause (the
p-covering cubes at cap − 1) + the slack clause (the non-covering cubes
at cap) + the entry-identity assemble the extended adjusted dual's full
feasibility. -/
theorem witness_feasible (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hcap : 1 ≤ cap)
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap) :
    ∀ t : List Lit, admissible t off = true →
      loadW t (adjust wps [(p, 1)] demote promote) ≤ cap := by
  intro t ht
  cases hcovp : covers t p with
  | true =>
    have h2 := hcov t ht hcovp
    rw [loadW_adjust_entry_cov t wps p 1 demote promote hcovp]
    omega
  | false =>
    rw [loadW_adjust_entry_nocov t wps p 1 demote promote hcovp]
    exact hslack t ht hcovp

/-- THE HEADROOM READING (the paper-form's cap−1 clause, bridged): a
witness's extended dual's feasibility puts every p-covering admissible
cube's UNITS-FREE adjusted load at most cap − wp (at the unit wp = 1: at
most cap − 1). -/
theorem headroom_of_feasible (t : List Lit) (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (cap : Nat)
    (hcov : covers t p = true)
    (hfeas : loadW t (adjust wps [(p, wp)] demote promote) ≤ cap) :
    loadW t (adjust wps [] demote promote) ≤ cap - wp := by
  have h := loadW_adjust_entry_cov t wps p wp demote promote hcov
  rw [h] at hfeas
  omega

/-- THE MONOTONICITY (O3′, the banked adjust_retains at the extension's
shape): every adjustment's dual RETAINS the support — the old support
points never depart; the entering unit rides as the appended entry. -/
theorem adjust_retains_entry (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (pr : List Bool × Nat) (hpr : pr ∈ wps) :
    ∃ pr' : List Bool × Nat, pr'.1 = pr.1 ∧
      pr' ∈ adjust wps [(p, wp)] demote promote := by
  obtain ⟨pr', h1, h2⟩ := adjust_retains wps [] demote promote pr hpr
  refine ⟨pr', h1, ?_⟩
  unfold adjust at h2 ⊢
  simp only [List.mem_append] at h2
  rcases h2 with h2' | h2'
  · exact List.mem_append_left _ h2'
  · simp at h2'

/-- **THE STALL-CONDITION'S PREDICATE** (the paper-form's §2, formal):
the entering point p's collision cluster is DEGENERATE — there is NO
demote/promote adjustment (the B1b vocabulary; the disjointness is the
witness's obligation; the monotonicity O3' is automatic —
adjust_retains_entry) whose adjusted dual
- nets the entering unit in mass (the parts-form, via mass_net_iff_parts),
- keeps every p-covering admissible cube's units-free load ≤ cap − 1
  (the paper's headroom clause), and
- keeps every non-covering admissible cube ≤ cap (the O1′ slack side:
  the re-solve must remain a dual — the exchange-set target the paper
  routes through O1′). -/
def stallCond (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) : Prop :=
  ¬ ∃ demote : List (List Bool), ∃ promote : List (List Bool × Nat),
    (∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) ∧
    (demotedPartNat demote wps ≤ promotedPartNat promote wps) ∧
    (∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1) ∧
    (∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)

/-- THE STALL'S LOCALIZATION (the collision set's non-emptiness): if the
entering point collides with NO support point, the empty classes are a
legal witness, so the stall-condition forces a genuine collision. -/
theorem stallCond_collides (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (h : stallCond off wps cap p) :
    ∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit, collide t off q p = true := by
  by_contra hno
  push Not at hno
  -- hno : ∀ q, q ∈ wps.map Prod.fst → ∀ t, collide t off q p ≠ true
  have WIT : (∃ demote : List (List Bool), ∃ promote : List (List Bool × Nat),
      (∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) ∧
      (demotedPartNat demote wps ≤ promotedPartNat promote wps) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = true →
        loadW t (adjust wps [] demote promote) ≤ cap - 1) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = false →
        loadW t (adjust wps [] demote promote) ≤ cap)) := by
    refine ⟨[], [], ?_, ?_, ?_, ?_⟩
    · -- the disjointness at the empty classes
      intro x _ hcon
      exact absurd hcon.1 (by simp)
    · rw [demotedPartNat_nil wps, promotedPartNat_nil wps]
    · -- the headroom: the identity adjustment leaves the covering cubes
      -- at zero load (they cover no support point)
      intro t ht hcp
      have hzero : loadW t wps = 0 := by
        refine loadW_zero_of_no_cover t wps ?_
        intro x hx
        cases hq : termSat t x.1 with
        | false => rfl
        | true =>
          exfalso
          have hxmem : x.1 ∈ wps.map Prod.fst :=
            List.mem_map_of_mem (f := Prod.fst) hx
          have hcp' : termSat t p = true := hcp
          have hc : collide t off x.1 p = true := by
            unfold collide
            rw [ht, hq, hcp']
            rfl
          exact absurd hc (hno x.1 hxmem t)
      rw [adjust_id_nil wps [], List.append_nil, hzero]
      omega
    · -- the slack: the identity adjustment is the old dual
      intro t ht hcp
      rw [adjust_id_nil wps [], List.append_nil]
      exact hfeas t ht
  exact h WIT

/-! ## §3 — THE TWO HALVES -/

/-- THE SOUNDNESS HALF'S LOCALIZATION CORE (proven): if NO feasible
extended dual reaches the full unit (the measured stall — the extended
LP's optimum nets only the half), then the stall-condition HOLDS: every
legal demote/promote adjustment fails too. This is the failure's
localization to the collision structure — the soundness half's formal
route once the LP-duality step (§4's sorry) delivers its hypothesis. -/
theorem stall_from_no_full_gain (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hstall : ∀ w' : List (List Bool × Nat),
      (∀ t : List Lit, admissible t off = true → loadW t w' ≤ cap) →
      dualMass w' < dualMass wps + 1) :
    stallCond off wps cap p := by
  unfold stallCond
  refine fun hwit => ?_
  obtain ⟨demote, promote, hdisj, hparts, hcov, hslack⟩ := hwit
  -- the witness assembles a feasible extended dual carrying the unit:
  have hfeas' := witness_feasible off wps cap p demote promote hcap hcov hslack
  have hmass : dualMass wps + 1 ≤ dualMass (adjust wps [(p, 1)] demote promote) := by
    rw [adjust_mass_parts wps p 1 demote promote hdisj]
    omega
  have hcontra := hstall (adjust wps [(p, 1)] demote promote) hfeas'
  omega

/-- **B2's COMPLETENESS HALF** `no_stall_outside` (proven): outside the
characterized condition, the unit-extension SUCCEEDS — the witness is
the adjustment rule's construction itself: the B1b arithmetic verifies
the mass (adjust_mass_parts) and the witness's own headroom + slack
clauses assemble the feasibility (witness_feasible). -/
theorem no_stall_outside (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (h : ¬ stallCond off wps cap p) :
    unitExtensionSucceeds off wps cap p 1 := by
  have hW : (∃ demote : List (List Bool), ∃ promote : List (List Bool × Nat),
      (∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) ∧
      (demotedPartNat demote wps ≤ promotedPartNat promote wps) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = true →
        loadW t (adjust wps [] demote promote) ≤ cap - 1) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = false →
        loadW t (adjust wps [] demote promote) ≤ cap)) := by
    by_contra hno
    exact h hno
  obtain ⟨demote, promote, hdisj, hparts, hcov, hslack⟩ := hW
  refine ⟨adjust wps [(p, 1)] demote promote, ?_,
    witness_feasible off wps cap p demote promote hcap hcov hslack⟩
  rw [extendW_mass, adjust_mass_parts wps p 1 demote promote hdisj]
  omega

/-! ## §4 — THE SOUNDNESS HALF'S PAPER STATEMENT (the LP-duality half) -/

/-- **B2's SOUNDNESS HALF** `stall_failure_explained` (the paper-form's
§4, stated; the proof's deep half remains): at a fractional rung — the
measured ν* = s + 1/2, formalized as the scaled-integer mass ratio
2·M = cap·(2s+1) (at the rung-12 receipt's scale: cap = 2, mass 25,
s = 12) — the stall-condition HOLDS: no unexplained stalls.

Hypotheses (the data side the LP-duality argument consumes):
- `hfeas`: the old dual is feasible (load ≤ cap on the admissible cubes);
- `hfrac`: the fractional mass ratio (the measured s + 1/2);
- `hp`: the entering point is fresh (not in the support, not in the OFF
  set — the point enters from outside the certificate);
- `hwell`: the support never coincides with the OFF set (kills the
  dead-support loophole: every support point's exact cube is admissible,
  so its weight genuinely loads the cube family);
- `hcol`: the collision set is nonempty (the entering point genuinely
  collides — stallCond_collides's forced shape);
- `htight`: the collision cubes are TIGHT — the complementary-slackness
  structure at the fractional optimum (the CS extraction's deliverable,
  carried as a hypothesis here).

THE NAMED REMAINDER (the body's deepest step, left as the sorry): the
LP-duality's complementary-slackness extraction — from (a) the old
dual's feasibility, (b) the fractional mass ratio 2·M = cap·(2s+1),
(c) the collision cubes' tightness, (d) the freshness/well-formedness,
conclude the MEASURED STALL: no feasible extended dual reaches mass
M + 1 (then `stall_from_no_full_gain` closes stallCond). **REFUTED AS
STATED (this pass): §5's `stall_failure_refuted` (kernel-checked)
satisfies every hypothesis above and violates the conclusion — `htight`
carries complementary slackness only on the collision cubes, so the
slack-promotion escape (ii) is NOT excluded; the sorry stands with the
blocker named in place.** The intended work: the
extended LP's optimum via complementary slackness — at the fractional
optimum the collision cluster's demote/promote exchange budget is forced
to zero (the census's F3 half-entry + unit-demotion mechanism). Two
escape structures the extraction must exclude: (i) the dead-support
loophole (a support point loading no admissible cube — excluded here by
hwell + the exact-cube argument); (ii) the slack-promotion escape
(promoting non-collided points whose covering cubes carry slack — the
O1′ counting-selection target: the exchange-set's existence fails
exactly at the collision cluster's degeneracy, the run-264 candidate's
dyadic rank-2 zone; §5 exhibits a concrete instance where it succeeds). -/
theorem stall_failure_explained (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (s : Nat)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hfrac : 2 * dualMass wps = cap * (2 * s + 1))
    (hp : p ∉ wps.map Prod.fst ∧ p ∉ off)
    (hwell : ∀ x ∈ wps, x.1 ∉ off)
    (hcol : ∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit,
      collide t off q p = true)
    (htight : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∀ t : List Lit,
      admissible t off = true → covers t q = true → covers t p = true →
      loadW t wps = cap) :
    stallCond off wps cap p := by
  -- THE NAMED REMAINDER — precisely characterized (this pass): the
  -- statement is REFUTED as written. The kernel-checked falsifier
  -- `stall_failure_refuted` (§5 below) exhibits an instance satisfying
  -- EVERY hypothesis of this theorem — the fractional rung cap = 2,
  -- M = 5 = 2·(2·2+1) (s = 2); fresh p = 0000; well-formed support
  -- {1000:2, 0011:1, 0101:1, 0110:1}; OFF = {0001, 0010, 0100}; the
  -- collision via 1000; tightness on the unique live p-cube {*,0,0,0} —
  -- whose stall-condition FAILS: the adjustment (demote 1000; promote
  -- 0011/0101/0110 by 1 each) passes all four clauses (the mass nets
  -- 2 ≤ 3; every p-covering admissible cube drops to 0 ≤ cap−1; every
  -- other admissible cube stays ≤ cap). THE BLOCKED SUB-STEP, NAMED:
  -- `htight` carries complementary slackness ONLY on the collision
  -- cubes, so a support point whose admissible cubes all carry slack
  -- (here each of 0011/0101/0110 — every admissible cube covering it
  -- loads 1 < cap) promotes for free, and the tight p-cube's demotion
  -- budget (2) cannot cover three free promotions (3). Closing this
  -- sorry as stated is impossible; it would take the premise the
  -- LP-duality extraction delivers but the Lean hypotheses do not
  -- carry — full CS: EVERY support point carries a tight admissible
  -- cube (the docstring's escape (ii) is NOT excluded by the stated
  -- hypotheses). The statement is left untouched (no weakening, no
  -- added hypotheses); §5's falsifier is the block's deliverable.
  sorry

/-! ## §5 — THE MACHINE-CHECKED FALSIFIER of the soundness half's stated form

The stated hypotheses of `stall_failure_explained` do NOT force the
stall-condition. The instance below satisfies EVERY hypothesis — cap = 2,
M = 5 = 2·(2·2+1) (the fractional rung s = 2), fresh entering point
p = 0000, well-formed support {1000:2, 0011:1, 0101:1, 0110:1},
OFF = {0001, 0010, 0100}, a genuine collision via 1000, tightness on the
unique live p-cube {*,0,0,0} — and yet the stall-condition FAILS: the
adjustment (demote 1000; promote 0011, 0101, 0110 by 1 each) satisfies all
four stallCond clauses (the mass nets: 2 ≤ 3; every p-covering admissible
cube drops to 0 ≤ cap−1; every other admissible cube stays ≤ cap).

THE BLOCKED SUB-STEP, NAMED PRECISELY: `htight` carries complementary
slackness ONLY on the collision cubes, so a support point whose admissible
cubes all carry SLACK (here each of 0011/0101/0110 — every admissible cube
covering it loads 1 < cap) promotes for free; the tight p-cube's demotion
budget (2) cannot cover three free promotions (3). The docstring's escape
(ii) — the slack-promotion escape — is therefore NOT excluded by the
stated hypotheses; closing the sorry as stated would take the premise the
LP-duality extraction delivers but the Lean hypotheses do not carry:
full CS — EVERY support point carries a tight admissible cube. The
statement is left untouched (no weakening, no added hypotheses); this
kernel-checked falsifier is the block's deliverable. **No P vs NP claim.** -/

/-- The pointwise-between predicate: `o` sits between `q` and `q'`
positionwise (the cons-shape forces the equal lengths). -/
inductive LitBetween : List Bool → List Bool → List Bool → Prop where
  | nil : LitBetween [] [] []
  | cons {a b c : Bool} {as bs cs : List Bool} :
      (c = a ∨ c = b) → LitBetween as bs cs → LitBetween (a :: as) (b :: bs) (c :: cs)

/-- THE CUBE-CONVEXITY LEMMA: a cube covering two points covers every
point between them (positionwise) — the falsifier's pair-facts consume it. -/
theorem termSat_inter (t : List Lit) : ∀ {q q' o : List Bool},
    termSat t q = true → termSat t q' = true → LitBetween q q' o → termSat t o = true := by
  induction t with
  | nil =>
    intro q q' o h1 _ hint
    cases hint with
    | nil => rfl
    | cons _ _ => simp [termSat] at h1
  | cons l ts ih =>
    intro q q' o h1 h2 hint
    cases hint with
    | nil => simp [termSat] at h1
    | cons hc hint' =>
      simp only [termSat] at h1 h2 ⊢
      simp at h1 h2
      obtain ⟨hl1, ht1⟩ := h1
      obtain ⟨hl2, ht2⟩ := h2
      rcases hc with rfl | rfl
      · simp [hl1, ih ht1 ht2 hint']
      · simp [hl2, ih ht1 ht2 hint']

/-- The falsifier's instance (n = 4; the bits as Bools, `true` = 1). -/
def ceP : List Bool := [false, false, false, false]
def ceE : List Bool := [true, false, false, false]
def ceZ1 : List Bool := [false, false, true, true]
def ceZ2 : List Bool := [false, true, false, true]
def ceZ3 : List Bool := [false, true, true, false]
def ceO1 : List Bool := [false, false, false, true]
def ceO2 : List Bool := [false, false, true, false]
def ceO3 : List Bool := [false, true, false, false]
def ceOff : List (List Bool) := [ceO1, ceO2, ceO3]
def ceWps : List (List Bool × Nat) := [(ceE, 2), (ceZ1, 1), (ceZ2, 1), (ceZ3, 1)]
def ceDemote : List (List Bool) := [ceE]
def cePromote : List (List Bool × Nat) := [(ceZ1, 1), (ceZ2, 1), (ceZ3, 1)]

theorem ceO1_mem : ceO1 ∈ ceOff := by simp [ceOff]
theorem ceO2_mem : ceO2 ∈ ceOff := by simp [ceOff]
theorem ceO3_mem : ceO3 ∈ ceOff := by simp [ceOff]

theorem notE_off : ¬ (ceE ∈ ceOff) := by decide
theorem notZ1_off : ¬ (ceZ1 ∈ ceOff) := by decide
theorem notZ2_off : ¬ (ceZ2 ∈ ceOff) := by decide
theorem notZ3_off : ¬ (ceZ3 ∈ ceOff) := by decide
theorem notZ1_demote : ¬ (ceZ1 ∈ ceDemote) := by decide
theorem notZ2_demote : ¬ (ceZ2 ∈ ceDemote) := by decide
theorem notZ3_demote : ¬ (ceZ3 ∈ ceDemote) := by decide

theorem lookupE : List.lookup ceE cePromote = none := by decide
theorem containsZ1 : ceDemote.contains ceZ1 = false := by decide
theorem containsZ2 : ceDemote.contains ceZ2 = false := by decide
theorem containsZ3 : ceDemote.contains ceZ3 = false := by decide

/-- The nine between-certificates (one cons-step per position). -/
theorem interE1 : LitBetween ceE ceZ1 ceO1 :=
  LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) LitBetween.nil)))
theorem interE2 : LitBetween ceE ceZ2 ceO3 :=
  LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) LitBetween.nil)))
theorem interE3 : LitBetween ceE ceZ3 ceO2 :=
  LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) LitBetween.nil)))
theorem inter12 : LitBetween ceZ1 ceZ2 ceO1 :=
  LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) LitBetween.nil)))
theorem inter13 : LitBetween ceZ1 ceZ3 ceO2 :=
  LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) LitBetween.nil)))
theorem inter23 : LitBetween ceZ2 ceZ3 ceO3 :=
  LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) LitBetween.nil)))
theorem interZ1P : LitBetween ceZ1 ceP ceO1 :=
  LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) LitBetween.nil)))
theorem interZ2P : LitBetween ceZ2 ceP ceO1 :=
  LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) LitBetween.nil)))
theorem interZ3P : LitBetween ceZ3 ceP ceO2 :=
  LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inr rfl) (LitBetween.cons (Or.inl rfl) (LitBetween.cons (Or.inl rfl) LitBetween.nil)))

/-- The instance's load, as the four coverage-terms. -/
theorem loadW_ce (t : List Lit) :
    loadW t ceWps = (if termSat t ceE then 2 else 0)
      + (if termSat t ceZ1 then 1 else 0)
      + (if termSat t ceZ2 then 1 else 0)
      + (if termSat t ceZ3 then 1 else 0) := by
  unfold loadW ceWps
  simp [List.foldl_cons, List.foldl_nil]

/-- The adjusted assignment's map-part. -/
theorem map_ceAdj : ceWps.map (adjustOne ceDemote cePromote)
    = [(ceE, 0), (ceZ1, 2), (ceZ2, 2), (ceZ3, 2)] := by
  decide

/-- The adjusted assignment's load: 1000 demoted to 0, the three escapes
promoted to 2. -/
theorem loadW_ceAdj (t : List Lit) :
    loadW t (adjust ceWps [] ceDemote cePromote)
      = (if termSat t ceE then 0 else 0)
        + (if termSat t ceZ1 then 2 else 0)
        + (if termSat t ceZ2 then 2 else 0)
        + (if termSat t ceZ3 then 2 else 0) := by
  unfold adjust
  rw [loadW_append, map_ceAdj]
  have hnil : loadW t ([] : List (List Bool × Nat)) = 0 := rfl
  rw [hnil, Nat.add_zero]
  unfold loadW
  simp [List.foldl_cons, List.foldl_nil]

theorem ifZero (t : List Lit) : (if termSat t ceE then 0 else 0) = 0 := by
  split <;> rfl

theorem false_of_ne_true {b : Bool} (h : ¬ (b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

/-- Admissible cubes cover no OFF point. -/
theorem termSat_off_false (t : List Lit)
    (ht : admissible t ceOff = true) : ∀ o ∈ ceOff, ¬ (termSat t o = true) := by
  simp only [admissible, errsOn] at ht
  have hany : ceOff.any (fun x => termSat t x) = false := by
    cases hany : ceOff.any (fun x => termSat t x) with
    | false => rfl
    | true => rw [hany] at ht; simp at ht
  intro o ho hb
  have hmem : ceOff.any (fun x => termSat t x) = true := by
    simp only [List.any_eq_true]
    exact ⟨o, ho, hb⟩
  rw [hmem] at hany
  exact absurd hany (by simp)

/-- THE PAIR-EXCLUSION: a cube covering two of the instance's points that
bracket an OFF point errs on that OFF point — so it is inadmissible. -/
theorem offHit_false (t : List Lit) (q q' o : List Bool)
    (ho : o ∈ ceOff) (hint : LitBetween q q' o)
    (h1 : termSat t q = true) (h2 : termSat t q' = true)
    (hmem : ∀ x ∈ ceOff, ¬ (termSat t x = true)) : False :=
  absurd (termSat_inter t h1 h2 hint) (hmem o ho)

/-- hfeas for the instance. -/
theorem ceFeasible : ∀ t : List Lit, admissible t ceOff = true → loadW t ceWps ≤ 2 := by
  intro t ht
  have hmem := termSat_off_false t ht
  rw [loadW_ce t]
  by_cases hE : termSat t ceE = true
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hE hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hE hc hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ3 ceO2 ceO2_mem interE3 hE hc hmem
    simp [hE, r1, r2, r3]
  · have rE : termSat t ceE = false := false_of_ne_true hE
    by_cases h1 : termSat t ceZ1 = true
    · have r2 : termSat t ceZ2 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
      have r3 : termSat t ceZ3 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 h1 hc hmem
      simp [rE, h1, r2, r3]
    · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
      by_cases h2 : termSat t ceZ2 = true
      · have r3 : termSat t ceZ3 = false :=
          false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 h2 hc hmem
        simp [rE, r1, h2, r3]
      · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
        by_cases h3 : termSat t ceZ3 = true
        · simp [rE, r1, r2, h3]
        · have r3 : termSat t ceZ3 = false := false_of_ne_true h3
          simp [rE, r1, r2, r3]

theorem ceWellFormed : ∀ x ∈ ceWps, x.1 ∉ ceOff := by
  intro x hx
  simp [ceWps] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact notE_off
  · exact notZ1_off
  · exact notZ2_off
  · exact notZ3_off

/-- htight for the instance: the unique live p-cube {*,0,0,0} is at cap. -/
theorem ceTight : ∀ q : List Bool, q ∈ ceWps.map Prod.fst → ∀ t : List Lit,
    admissible t ceOff = true → covers t q = true → covers t ceP = true →
    loadW t ceWps = 2 := by
  intro q hq t ht hq1 hq2
  simp only [covers] at hq1 hq2
  have hmem := termSat_off_false t ht
  simp [ceWps] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hq1 hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hq1 hc hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ3 ceO2 ceO2_mem interE3 hq1 hc hmem
    rw [loadW_ce t]
    simp [hq1, r1, r2, r3]
  · exact (offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hq1 hq2 hmem).elim
  · exact (offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hq1 hq2 hmem).elim
  · exact (offHit_false t ceZ3 ceP ceO2 ceO2_mem interZ3P hq1 hq2 hmem).elim

/-- THE WITNESS'S NEGATION: the adjustment (demote 1000; promote each
escape by 1) passes all four stallCond clauses. -/
theorem ceStallNeg : ¬ stallCond ceOff ceWps 2 ceP := by
  intro hcon
  refine hcon ⟨ceDemote, cePromote, ?_, ?_, ?_, ?_⟩
  · -- the disjointness: 1000 is demoted and unpromoted; the escapes
    -- are promoted and undemoted
    intro x hx hcon'
    simp [ceWps] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [lookupE] at hcon'
    · exact notZ1_demote (List.contains_iff_mem.mp hcon'.1)
    · exact notZ2_demote (List.contains_iff_mem.mp hcon'.1)
    · exact notZ3_demote (List.contains_iff_mem.mp hcon'.1)
  · -- the mass nets: the demotion budget 2 ≤ the promotion total 3
    have hD : demotedPartNat ceDemote ceWps = 2 := by decide
    have hP : promotedPartNat cePromote ceWps = 3 := by decide
    omega
  · -- the headroom: every p-covering admissible cube is {*,0,0,0} or
    -- finer, and the only support on it (1000) is demoted to 0
    intro t ht hcov
    simp only [covers] at hcov
    have hmem := termSat_off_false t ht
    rw [loadW_ceAdj t, ifZero t]
    have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hc hcov hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hc hcov hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ3 ceP ceO2 ceO2_mem interZ3P hc hcov hmem
    simp [r1, r2, r3]
  · -- the slack: at most one escape per admissible cube (pairwise
    -- exclusion), each promoted to 2 ≤ cap
    intro t ht hnc
    have hmem := termSat_off_false t ht
    rw [loadW_ceAdj t, ifZero t]
    by_cases h1 : termSat t ceZ1 = true
    · have r2 : termSat t ceZ2 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
      have r3 : termSat t ceZ3 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 h1 hc hmem
      simp [h1, r2, r3]
    · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
      by_cases h2 : termSat t ceZ2 = true
      · have r3 : termSat t ceZ3 = false :=
          false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 h2 hc hmem
        simp [r1, h2, r3]
      · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
        by_cases h3 : termSat t ceZ3 = true
        · simp [r1, r2, h3]
        · have r3 : termSat t ceZ3 = false := false_of_ne_true h3
          simp [r1, r2, r3]

/-- **THE MACHINE-CHECKED FALSIFIER**: an instance satisfying EVERY
hypothesis of `stall_failure_explained` whose `stallCond` FAILS. The
soundness half's stated form is refutable; see §5's comment for the
precise blocker. -/
theorem stall_failure_refuted :
    ∃ (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat)
        (p : List Bool) (s : Nat),
      (1 ≤ cap) ∧
      (∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap) ∧
      (2 * dualMass wps = cap * (2 * s + 1)) ∧
      (p ∉ wps.map Prod.fst ∧ p ∉ off) ∧
      (∀ x ∈ wps, x.1 ∉ off) ∧
      (∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit,
        collide t off q p = true) ∧
      (∀ q : List Bool, q ∈ wps.map Prod.fst → ∀ t : List Lit,
        admissible t off = true → covers t q = true → covers t p = true →
        loadW t wps = cap) ∧
      ¬ stallCond off wps cap p := by
  refine ⟨ceOff, ceWps, 2, ceP, 2, by norm_num, ceFeasible, ?_, ?_, ceWellFormed, ?_, ceTight,
    ceStallNeg⟩
  · have hM : dualMass ceWps = 5 := by decide
    omega
  · refine ⟨?_, ?_⟩
    · intro hc
      exact absurd hc (by decide)
    · intro hc
      exact absurd hc (by decide)
  · refine ⟨ceE, by simp [ceWps], [Lit.any, Lit.zero, Lit.zero, Lit.zero], by decide⟩

end Dual
