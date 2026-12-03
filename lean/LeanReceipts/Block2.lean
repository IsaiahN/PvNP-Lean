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
  2·M = cap·(2s+1)), the stall-condition HOLDS. The proof route:
  (i) the LP-duality's complementary-slackness extraction [THE SORRY —
  the body's deepest step, the remainder named in place]; (ii) the
  localization core `stall_from_no_full_gain` [BANKED, proven].
- **(the completeness half)** `no_stall_outside`: outside the condition,
  the unit-extension SUCCEEDS — the witness is the adjustment rule's
  construction itself, verified by the B1b arithmetic [PROVEN].

THE FALSIFIERS (the paper-form's §5, standing): a fractional rung outside
the characterized condition (an unexplained stall); an integral rung
inside the condition (a missed stall); a lag with a growing denominator.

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
M + 1 (then `stall_from_no_full_gain` closes stallCond). The work: the
extended LP's optimum via complementary slackness — at the fractional
optimum the collision cluster's demote/promote exchange budget is forced
to zero (the census's F3 half-entry + unit-demotion mechanism). Two
escape structures the extraction must exclude: (i) the dead-support
loophole (a support point loading no admissible cube — excluded here by
hwell + the exact-cube argument); (ii) the slack-promotion escape
(promoting non-collided points whose covering cubes carry slack — the
O1′ counting-selection target: the exchange-set's existence fails
exactly at the collision cluster's degeneracy, the run-264 candidate's
dyadic rank-2 zone). -/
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
  -- THE NAMED REMAINDER: the complementary-slackness extraction (the
  -- route is stated in the docstring: fractional ν* + tightness ⟹ the
  -- measured stall ⟹ stallCond via stall_from_no_full_gain). The LP
  -- work routes to the Mathlib gateway's session (the body's deepest
  -- block; est. 3–5 sessions per the paper-form's §6).
  sorry

end Dual
