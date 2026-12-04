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
- **THE REPAIRED RESTATEMENT (§6):** `stall_failure_explained_fullCS` adds
  the missing premise the refutation named — full complementary slackness
  (every support point carries a tight admissible cube, `hfullCS`) — and
  is stated with the Farkas-style dual certificate's existence
  (`stall_dual_certificate_exists`) as its named remainder. **REFUTED
  REMAINDER (§6½, this pass): the certificate's existence is FALSE as
  stated — the kernel-checked falsifier
  `stall_dual_certificate_exists_refuted` exhibits an instance satisfying
  EVERY hypothesis (full CS included, at the fractional rung s = 2) with
  NO certificate: the tight-cube-overlap multiplicity is REALIZABLE (a
  demoted point inside the tight cubes of two promoted points whose
  mutual cubes are OFF-blocked). The §6 proof route through the
  certificate is dead; `ceNoFullCS` still confirms the hypothesis
  excludes §5's falsifier, and the §6½ instance does NOT refute
  `stall_failure_explained_fullCS` itself (it still stalls).**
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


/-! ## §6 — THE FULL-CS RESTATEMENT (the soundness half's repaired form)

Subagent G's machine-checked refutation (§5: `stall_failure_refuted`) named
the missing premise: FULL complementary slackness — every support point
carries a TIGHT admissible cube (`hfullCS`). This section adds that premise
and proves the restated soundness half `stall_failure_explained_fullCS`,
decomposed into (each PROVEN unless marked):

- the per-cube load-change identity `loadW_adjust_parts` — the budget
  argument's sub-lemma (a): under the demote/promote disjointness, the
  adjusted units-free load plus the demoted mass landing on a cube equals
  the old load plus the promoted mass landing on it;
- the tight-cube budgets `tight_cube_budget_cov/_nocov` — sub-lemma (b):
  a tight p-covering cube's promotions are STRICTLY paid by its demotions
  (the headroom −1), a tight non-covering cube's non-strictly;
- the transfer bounds `demotedLoadOn_ge`/`promotedLoadOn_ge` — sub-lemma
  (c): a promoted (demoted) entry's rise (drop) lands on every cube
  covering it — in particular on its own tight cube;
- the Farkas-style dual certificate `stall_dual_certificate_exists` —
  **THE NAMED REMAINDER, NOW REFUTED (§6½)**: a weighted family of tight
  admissible cubes covering every promoted point ≥ 1 and every demoted
  point ≤ 1, with ≥ 1 unit on a p-covering cube. The kernel-checked
  falsifier `stall_dual_certificate_exists_refuted` realizes the
  tight-cube-overlap multiplicity under full CS (the §5 falsifier with
  the third escape re-pointed to 0111: it gains tight cubes, satisfying
  `hfullCS`, while the demoted 0111 sits in the tight cubes of BOTH
  promoted escapes and no cube covers both escapes) — the certificate
  does NOT exist there; the sorry stands, unprovable as stated;
- the consumption `certificate_mass_net` (proven): certificate + the
  witness's clauses force `P + 1 ≤ D`, contradicting the mass-net clause;
- the consistency check `ceNoFullCS` (proven): the §5 falsifier does NOT
  satisfy `hfullCS` (the escape points own no tight cube), so the repair
  genuinely excludes the machine-checked falsifier.

THE PARITY NOTE (honest): the budget route does NOT consume `hfrac` (the
requested statement keeps it; the fractional rung's parity enters the
paper's LP-duality extraction, whose Lean content here is exactly the
certificate). The route through `stall_from_no_full_gain` is NOT used:
the all-feasible-assignments mass bound is false even under full CS (a
fresh point on slack cubes can exceed M + 1 — the falsifier instance
itself admits feasible mass 7 > 5 via the fresh point 1001); the witness
is refuted directly instead. Vocabulary note: the adjustment's vocabulary
allows NO new support entries beyond the appended `(p, 1)` entry (`adjust`
maps the old support through `adjustOne` and appends `entries`), so the
headroom clause (b) needs no extra exclusion — `hcol` + `htight` deliver
the tight p-cube `t*` that clause (c) consumes. **No P vs NP claim.** -/

/-! ### the adjustOne atoms -/

theorem adjustOne_eq_adjustOneNat (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    adjustOne demote promote x = adjustOneNat demote promote x := rfl

theorem adjustOne_point (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : (adjustOne demote promote x).1 = x.1 := by
  unfold adjustOne
  split
  · rfl
  · cases h : promote.lookup x.1 with
    | none => rfl
    | some dp => rfl

/-! ### the per-cube load bookkeeping -/

/-- The demoted mass landing on cube `t`. -/
def demotedLoadOn (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc x => acc + (if termSat t x.1 && demote.contains x.1 then x.2 else 0)) 0

/-- The promoted mass landing on cube `t`. -/
def promotedLoadOn (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc x =>
    acc + (if termSat t x.1 then promotedPartAt promote x else 0)) 0

theorem loadW_cons (t : List Lit) (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t (x :: tl) = (if termSat t x.1 then x.2 else 0) + loadW t tl := by
  unfold loadW
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 then x.2 else 0))]
  simp

theorem loadW_map_cons (t : List Lit) (f : List Bool × Nat → List Bool × Nat)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t ((x :: tl).map f) = (if termSat t (f x).1 then (f x).2 else 0) + loadW t (tl.map f) := by
  simp only [List.map_cons]
  exact loadW_cons t (f x) (tl.map f)

theorem demotedLoadOn_cons (demote : List (List Bool)) (t : List Lit)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    demotedLoadOn demote t (x :: tl)
      = (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
        + demotedLoadOn demote t tl := by
  unfold demotedLoadOn
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 && demote.contains pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 && demote.contains x.1 then x.2 else 0))]
  simp

theorem promotedLoadOn_cons (promote : List (List Bool × Nat)) (t : List Lit)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    promotedLoadOn promote t (x :: tl)
      = (if termSat t x.1 then promotedPartAt promote x else 0)
        + promotedLoadOn promote t tl := by
  unfold promotedLoadOn
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then promotedPartAt promote pr else 0)) tl
      (0 + (if termSat t x.1 then promotedPartAt promote x else 0))]
  simp

/-- THE PER-CUBE LOAD-CHANGE IDENTITY (the budget argument's sub-lemma (a)). -/
theorem loadW_adjust_parts (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    loadW t (adjust wps [] demote promote) + demotedLoadOn demote t wps
      = loadW t wps + promotedLoadOn promote t wps := by
  have hmap : adjust wps [] demote promote = wps.map (adjustOne demote promote) := by
    unfold adjust; simp
  rw [hmap]
  induction wps with
  | nil => rfl
  | cons x tl ih =>
    have ih' : loadW t (tl.map (adjustOne demote promote)) + demotedLoadOn demote t tl
        = loadW t tl + promotedLoadOn promote t tl :=
      ih (fun y hy => hdisj y (by simp [hy])) (by unfold adjust; simp)
    have hval : ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp) :=
      hdisj x (by simp)
    have hpt := adjustOne_point demote promote x
    have hid := adjustOneNat_id demote promote x hval
    have hstep : (if termSat t (adjustOne demote promote x).1 then (adjustOne demote promote x).2 else 0)
        + (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
        = (if termSat t x.1 then x.2 else 0)
          + (if termSat t x.1 then promotedPartAt promote x else 0) := by
      cases hs : termSat t x.1 with
      | false =>
        rw [hpt, hs]
        simp
      | true =>
        rw [hpt, hs]
        simp only [Bool.true_and]
        have hid' : (adjustOne demote promote x).2 + demotedPartAt demote x
            = x.2 + promotedPartAt promote x := by
          rw [adjustOne_eq_adjustOneNat]; exact hid
        show (adjustOne demote promote x).2 + demotedPartAt demote x
          = x.2 + promotedPartAt promote x
        exact hid'
    rw [loadW_map_cons t (adjustOne demote promote) x tl,
        demotedLoadOn_cons demote t x tl,
        loadW_cons t x tl,
        promotedLoadOn_cons promote t x tl]
    omega

/-- The demotion transfer (sub-lemma (c), demote side). -/
theorem demotedLoadOn_cons_self (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat)
    (hsat : termSat t x.1 = true) (hdem : demote.contains x.1 = true) :
    demotedPartAt demote x ≤ demotedLoadOn demote t (x :: wps) := by
  rw [demotedLoadOn_cons demote t x wps]
  have h1 : (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
      = demotedPartAt demote x := by
    unfold demotedPartAt
    rw [hsat, hdem]
    rfl
  omega

theorem demotedLoadOn_ge (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat) (hx : x ∈ wps)
    (hsat : termSat t x.1 = true) (hdem : demote.contains x.1 = true) :
    demotedPartAt demote x ≤ demotedLoadOn demote t wps := by
  induction wps with
  | nil => exact absurd hx (by simp)
  | cons y tl ih =>
    by_cases hyx : x = y
    · rw [hyx] at hsat hdem ⊢
      exact demotedLoadOn_cons_self demote t tl y hsat hdem
    · rw [demotedLoadOn_cons demote t y tl]
      rcases List.mem_cons.mp hx with h1 | h2
      · exact absurd h1 hyx
      · have ih' := ih h2
        omega

/-- The promotion transfer (sub-lemma (c), promote side). -/
theorem promotedLoadOn_cons_self (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat)
    (hsat : termSat t x.1 = true) :
    promotedPartAt promote x ≤ promotedLoadOn promote t (x :: wps) := by
  rw [promotedLoadOn_cons promote t x wps]
  have h1 : (if termSat t x.1 then promotedPartAt promote x else 0)
      = promotedPartAt promote x := by
    rw [hsat]; rfl
  omega

theorem promotedLoadOn_ge (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) (x : List Bool × Nat) (hx : x ∈ wps)
    (hsat : termSat t x.1 = true) :
    promotedPartAt promote x ≤ promotedLoadOn promote t wps := by
  induction wps with
  | nil => exact absurd hx (by simp)
  | cons y tl ih =>
    by_cases hyx : x = y
    · rw [hyx] at hsat ⊢
      exact promotedLoadOn_cons_self promote t tl y hsat
    · rw [promotedLoadOn_cons promote t y tl]
      rcases List.mem_cons.mp hx with h1 | h2
      · exact absurd h1 hyx
      · have ih' := ih h2
        omega

/-- THE PER-TIGHT-CUBE BUDGET, p-covering case (sub-lemma (b)). -/
theorem tight_cube_budget_cov (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) (cap : Nat)
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (htight : loadW t wps = cap)
    (hcl : loadW t (adjust wps [] demote promote) ≤ cap - 1) :
    promotedLoadOn promote t wps + 1 ≤ demotedLoadOn demote t wps := by
  have h := loadW_adjust_parts t wps demote promote hdisj
  omega

/-- THE PER-TIGHT-CUBE BUDGET, non-covering case (sub-lemma (b)). -/
theorem tight_cube_budget_nocov (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) (cap : Nat)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (htight : loadW t wps = cap)
    (hsl : loadW t (adjust wps [] demote promote) ≤ cap) :
    promotedLoadOn promote t wps ≤ demotedLoadOn demote t wps := by
  have h := loadW_adjust_parts t wps demote promote hdisj
  omega

/-! ### the fold helpers -/

theorem foldl_sum_congr {α : Type} (l : List α) (g h : α → Nat)
    (hgh : ∀ x ∈ l, g x = h x) :
    List.foldl (fun acc x => acc + g x) 0 l = List.foldl (fun acc x => acc + h x) 0 l := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_gen g tl (0 + g y), foldl_gen h tl (0 + h y), hgh y (by simp),
      ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))]

theorem foldl_sum_mono {α : Type} (l : List α) (g h : α → Nat)
    (hgh : ∀ x ∈ l, g x ≤ h x) :
    List.foldl (fun acc x => acc + g x) 0 l ≤ List.foldl (fun acc x => acc + h x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    have hy := hgh y (by simp)
    have hIH : List.foldl (fun acc x => acc + g x) 0 tl
        ≤ List.foldl (fun acc x => acc + h x) 0 tl :=
      ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    rw [foldl_gen g tl (0 + g y), foldl_gen h tl (0 + h y)]
    omega

theorem foldl_sum_scale {α : Type} (c : Nat) (k : α → Nat) (l : List α) :
    List.foldl (fun acc x => acc + c * k x) 0 l = c * List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rw [foldl_gen (fun x => c * k x) tl (0 + c * k y), foldl_gen k tl (0 + k y), ih,
      Nat.mul_add]
    simp

/-- The accumulator-shift for the SPLIT-shaped fold (the integrand written
`acc + k1 x + k2 x`). -/
theorem foldl_split_gen {α : Type} (k1 k2 : α → Nat) (l : List α) (a : Nat) :
    List.foldl (fun acc x => acc + k1 x + k2 x) a l
      = a + List.foldl (fun acc x => acc + k1 x + k2 x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons y tl ih =>
    simp only [List.foldl_cons]
    rw [ih ((a + k1 y) + k2 y), ih ((0 + k1 y) + k2 y)]
    omega

/-- The pointwise congruence for SPLIT-shaped folds. -/
theorem foldl_sum_congr2 {α : Type} (l : List α) (k1 k2 h1 h2 : α → Nat)
    (hgh : ∀ x ∈ l, k1 x + k2 x = h1 x + h2 x) :
    List.foldl (fun acc x => acc + k1 x + k2 x) 0 l
      = List.foldl (fun acc x => acc + h1 x + h2 x) 0 l := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have hy := hgh y (by simp)
    have hIH := ih (fun x hx => hgh x (List.mem_cons_of_mem _ hx))
    have hL : List.foldl (fun acc x => acc + k1 x + k2 x) 0 (y :: tl)
        = ((0 + k1 y) + k2 y) + List.foldl (fun acc x => acc + k1 x + k2 x) 0 tl := by
      simp only [List.foldl_cons]
      rw [foldl_split_gen k1 k2 tl ((0 + k1 y) + k2 y)]
    have hR : List.foldl (fun acc x => acc + h1 x + h2 x) 0 (y :: tl)
        = ((0 + h1 y) + h2 y) + List.foldl (fun acc x => acc + h1 x + h2 x) 0 tl := by
      simp only [List.foldl_cons]
      rw [foldl_split_gen h1 h2 tl ((0 + h1 y) + h2 y)]
    rw [hL, hR]
    omega

/-! ### the weighted cube-family machinery -/

/-- The weighted fold: the family `lam` of (cube, weight) pairs, integrated
against the cube-function `f`. -/
def wsum (f : List Lit → Nat) (lam : List (List Lit × Nat)) : Nat :=
  lam.foldl (fun acc pr => acc + pr.2 * f pr.1) 0

/-- The cube-function: 1 on cubes covering `v`, 0 elsewhere. -/
def covIntegrand (v : List Bool) (t : List Lit) : Nat := if termSat t v then 1 else 0

/-- The cube-function: 1 on cubes covering `p`. -/
def pIntegrand (p : List Bool) (t : List Lit) : Nat := if termSat t p then 1 else 0

/-- The cube-function: the constant `c`. -/
def constIntegrand (c : Nat) (_t : List Lit) : Nat := c

/-- The cube-function: the pointwise sum. -/
def addIntegrand (f g : List Lit → Nat) (t : List Lit) : Nat := f t + g t

/-- The cube-function: the pointwise scale. -/
def scaleIntegrand (c : Nat) (f : List Lit → Nat) (t : List Lit) : Nat := c * f t

/-- The cube-function: the adjusted units-free load. -/
def adjLoadOf (wps : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (t : List Lit) : Nat :=
  loadW t (adjust wps [] demote promote)

/-- The cube-function: the old load. -/
def oldLoadOf (wps : List (List Bool × Nat)) (t : List Lit) : Nat := loadW t wps

/-- THE Λ-FUNCTION of a weighted cube family: the total family weight landing
on the point `v` (the certificate's coverage coefficient). -/
def wLambda (lam : List (List Lit × Nat)) (v : List Bool) : Nat := wsum (covIntegrand v) lam

/-- THE P-UNIT: the total family weight on p-covering cubes. -/
def wPunit (lam : List (List Lit × Nat)) (p : List Bool) : Nat := wsum (pIntegrand p) lam

/-- THE FAMILY WEIGHT: the total weight of the cube family. -/
def wTotal (lam : List (List Lit × Nat)) : Nat :=
  lam.foldl (fun acc pr => acc + pr.2) 0

theorem wsum_cons (f : List Lit → Nat) (lam : List (List Lit × Nat)) (pr : List Lit × Nat) :
    wsum f (pr :: lam) = pr.2 * f pr.1 + wsum f lam := by
  unfold wsum
  simp only [List.foldl_cons]
  rw [foldl_gen (fun pr' => pr'.2 * f pr'.1) lam (0 + pr.2 * f pr.1)]
  simp

theorem wsum_add (f g : List Lit → Nat) (lam : List (List Lit × Nat)) :
    wsum (addIntegrand f g) lam = wsum f lam + wsum g lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    rw [wsum_cons (addIntegrand f g) tl pr, wsum_cons f tl pr, wsum_cons g tl pr, ih]
    have h1 : addIntegrand f g pr.1 = f pr.1 + g pr.1 := rfl
    rw [h1, Nat.mul_add]
    ring

theorem wsum_congr (f g : List Lit → Nat) (lam : List (List Lit × Nat))
    (hfg : ∀ pr ∈ lam, f pr.1 = g pr.1) :
    wsum f lam = wsum g lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    rw [wsum_cons f tl pr, wsum_cons g tl pr,
        ih (fun y hy => hfg y (by simp [hy])), hfg pr (by simp)]

theorem wsum_scale (c : Nat) (f : List Lit → Nat) (lam : List (List Lit × Nat)) :
    wsum (scaleIntegrand c f) lam = c * wsum f lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    rw [wsum_cons (scaleIntegrand c f) tl pr, wsum_cons f tl pr, ih]
    have h1 : scaleIntegrand c f pr.1 = c * f pr.1 := rfl
    rw [h1, Nat.mul_left_comm, Nat.mul_add]

theorem wsum_const (c : Nat) (lam : List (List Lit × Nat)) :
    wsum (constIntegrand c) lam = c * wTotal lam := by
  induction lam with
  | nil => rfl
  | cons pr tl ih =>
    have hw : wTotal (pr :: tl) = pr.2 + wTotal tl := by
      unfold wTotal
      simp only [List.foldl_cons]
      rw [foldl_gen (fun pr' => pr'.2) tl (0 + pr.2)]
      simp
    rw [wsum_cons (constIntegrand c) tl pr, ih, hw]
    have h1 : constIntegrand c pr.1 = c := rfl
    rw [h1, Nat.mul_add, Nat.mul_comm pr.2 c]

/-- The weighted-fold interchange: the family-integrated load over `l`
equals the entry-fold with the Λ-coefficients (the two folds commute). -/
theorem wsum_loadW (lam : List (List Lit × Nat)) (l : List (List Bool × Nat)) :
    wsum (oldLoadOf l) lam
      = l.foldl (fun acc x => acc + x.2 * wLambda lam x.1) 0 := by
  induction l with
  | nil =>
    rw [wsum_congr (oldLoadOf []) (constIntegrand 0) lam (fun pr _ => rfl),
      wsum_const 0 lam, Nat.zero_mul]
    rfl
  | cons x tl ih =>
    have hpt : ∀ (t : List Lit), oldLoadOf (x :: tl) t
        = addIntegrand (scaleIntegrand x.2 (covIntegrand x.1)) (oldLoadOf tl) t := by
      intro t
      unfold oldLoadOf addIntegrand scaleIntegrand covIntegrand
      rw [loadW_cons t x tl]
      cases hb : termSat t x.1 <;> simp
    rw [wsum_congr (oldLoadOf (x :: tl))
        (addIntegrand (scaleIntegrand x.2 (covIntegrand x.1)) (oldLoadOf tl)) lam
        (fun pr _ => hpt pr.1),
      wsum_add (scaleIntegrand x.2 (covIntegrand x.1)) (oldLoadOf tl) lam]
    have h2 : wsum (scaleIntegrand x.2 (covIntegrand x.1)) lam = x.2 * wLambda lam x.1 := by
      unfold wLambda
      rw [wsum_scale x.2 (covIntegrand x.1) lam]
    rw [h2, ih]
    simp only [List.foldl_cons]
    rw [foldl_gen (fun y => y.2 * wLambda lam y.1) tl (0 + x.2 * wLambda lam x.1)]
    simp

/-- The map-fold rearrangement. -/
theorem fold_loadW_map (lam : List (List Lit × Nat)) (f : List Bool × Nat → List Bool × Nat)
    (l : List (List Bool × Nat)) :
    (l.map f).foldl (fun acc y => acc + y.2 * wLambda lam y.1) 0
      = l.foldl (fun acc x => acc + (f x).2 * wLambda lam (f x).1) 0 := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_gen (fun y => y.2 * wLambda lam y.1) (tl.map f) (0 + (f x).2 * wLambda lam (f x).1),
        foldl_gen (fun z => (f z).2 * wLambda lam (f z).1) tl (0 + (f x).2 * wLambda lam (f x).1),
        ih]

/-- THE LIFTED PER-CUBE LOAD-CHANGE IDENTITY (the certificate chain's core
bridge). -/
theorem wsum_adjust_parts (lam : List (List Lit × Nat)) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    wsum (adjLoadOf wps demote promote) lam
      + wps.foldl (fun acc x => acc + demotedPartAt demote x * wLambda lam x.1) 0
      = wsum (oldLoadOf wps) lam
        + wps.foldl (fun acc x => acc + promotedPartAt promote x * wLambda lam x.1) 0 := by
  have hmap : ∀ (t : List Lit), adjLoadOf wps demote promote t
      = oldLoadOf (wps.map (adjustOne demote promote)) t := by
    intro t
    unfold adjLoadOf oldLoadOf
    rw [show adjust wps [] demote promote = wps.map (adjustOne demote promote) ++ [] from rfl]
    simp
  rw [wsum_congr (adjLoadOf wps demote promote)
      (oldLoadOf (wps.map (adjustOne demote promote))) lam (fun pr _ => hmap pr.1),
    wsum_loadW lam (wps.map (adjustOne demote promote)),
    fold_loadW_map lam (adjustOne demote promote) wps,
    wsum_loadW lam wps]
  rw [foldl_sum_congr wps
      (fun x => (adjustOne demote promote x).2 * wLambda lam (adjustOne demote promote x).1)
      (fun x => (adjustOne demote promote x).2 * wLambda lam x.1)
      (fun x _ => by rw [adjustOne_point demote promote x])]
  have hpt2 : ∀ x ∈ wps,
      (adjustOne demote promote x).2 * wLambda lam x.1
        + demotedPartAt demote x * wLambda lam x.1
        = x.2 * wLambda lam x.1 + promotedPartAt promote x * wLambda lam x.1 := by
    intro x hx
    have hid : (adjustOneNat demote promote x).2 + demotedPartAt demote x
        = x.2 + promotedPartAt promote x :=
      adjustOneNat_id demote promote x (hdisj x hx)
    rw [← adjustOne_eq_adjustOneNat] at hid
    calc (adjustOne demote promote x).2 * wLambda lam x.1
          + demotedPartAt demote x * wLambda lam x.1
        = ((adjustOne demote promote x).2 + demotedPartAt demote x) * wLambda lam x.1 :=
          (Nat.add_mul _ _ _).symm
      _ = (x.2 + promotedPartAt promote x) * wLambda lam x.1 := by rw [hid]
      _ = x.2 * wLambda lam x.1 + promotedPartAt promote x * wLambda lam x.1 :=
          Nat.add_mul _ _ _
  rw [← foldl_split (fun x => (adjustOne demote promote x).2 * wLambda lam x.1)
        (fun x => demotedPartAt demote x * wLambda lam x.1) wps 0,
    ← foldl_split (fun x => x.2 * wLambda lam x.1)
        (fun x => promotedPartAt promote x * wLambda lam x.1) wps 0,
    foldl_sum_congr2 wps
      (fun x => (adjustOne demote promote x).2 * wLambda lam x.1)
      (fun x => demotedPartAt demote x * wLambda lam x.1)
      (fun x => x.2 * wLambda lam x.1)
      (fun x => promotedPartAt promote x * wLambda lam x.1) hpt2]

/-- **THE CERTIFICATE'S MASS-NET** (proven): the dual certificate plus the
witness's headroom/slack clauses force the mass-net to FAIL strictly: the
promoted part plus one is at most the demoted part. -/
theorem certificate_mass_net (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (lam : List (List Lit × Nat))
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (hsup : ∀ pr ∈ lam, admissible pr.1 off = true ∧ loadW pr.1 wps = cap)
    (hprom : ∀ x ∈ wps, promotedPartAt promote x > 0 → 1 ≤ wLambda lam x.1)
    (hdem : ∀ x ∈ wps, demote.contains x.1 = true → wLambda lam x.1 ≤ 1)
    (hpunit : 1 ≤ wPunit lam p) :
    promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps := by
  -- the per-cube budget: every family cube's promotions (+ the p-unit on
  -- p-covering cubes) are paid by its demotions
  have hpc : ∀ pr ∈ lam,
      pr.2 * adjLoadOf wps demote promote pr.1 + pr.2 * pIntegrand p pr.1 ≤ pr.2 * cap := by
    intro pr hmem
    obtain ⟨hadm, htight⟩ := hsup pr hmem
    by_cases hz : pr.2 = 0
    · simp [hz]
    · by_cases hp : termSat pr.1 p = true
      · have hcl := hcov pr.1 hadm hp
        have hm1 : pr.2 * adjLoadOf wps demote promote pr.1 ≤ pr.2 * (cap - 1) :=
          Nat.mul_le_mul_left _ hcl
        have h2 : pr.2 * pIntegrand p pr.1 = pr.2 := by
          unfold pIntegrand; simp [hp]
        have hm2 : pr.2 * (cap - 1) + pr.2 = pr.2 * cap := by
          have h1 : pr.2 * (cap - 1) + pr.2 * 1 = pr.2 * (cap - 1 + 1) :=
            (Nat.mul_add _ _ _).symm
          rw [Nat.mul_one, show cap - 1 + 1 = cap from by omega] at h1
          exact h1
        omega
      · have hpf : termSat pr.1 p = false := by
          cases hpp : termSat pr.1 p with
          | true => exact absurd hpp hp
          | false => rfl
        have hsl := hslack pr.1 hadm hpf
        have hm1 : pr.2 * adjLoadOf wps demote promote pr.1 ≤ pr.2 * cap :=
          Nat.mul_le_mul_left _ hsl
        have h2 : pr.2 * pIntegrand p pr.1 = 0 := by
          unfold pIntegrand; simp [hpf]
        omega
  -- fold the per-cube budget
  have h4 : wsum (addIntegrand (adjLoadOf wps demote promote) (pIntegrand p)) lam
      = wsum (adjLoadOf wps demote promote) lam + wPunit lam p := by
    rw [wsum_add (adjLoadOf wps demote promote) (pIntegrand p) lam]
    rfl
  have hpt : ∀ x ∈ lam, x.2 * (adjLoadOf wps demote promote x.1 + pIntegrand p x.1)
      ≤ x.2 * cap := by
    intro pr hmem
    have hpc' := hpc pr hmem
    rw [Nat.mul_add]
    exact hpc'
  have h5' : List.foldl (fun acc pr =>
        acc + pr.2 * (addIntegrand (adjLoadOf wps demote promote) (pIntegrand p) pr.1)) 0 lam
      ≤ List.foldl (fun acc pr => acc + pr.2 * cap) 0 lam :=
    foldl_sum_mono lam
      (fun pr => pr.2 * (addIntegrand (adjLoadOf wps demote promote) (pIntegrand p) pr.1))
      (fun pr => pr.2 * cap) hpt
  have h5 : wsum (addIntegrand (adjLoadOf wps demote promote) (pIntegrand p)) lam
      ≤ List.foldl (fun acc pr => acc + pr.2 * cap) 0 lam := h5'
  have h6 : List.foldl (fun acc pr => acc + pr.2 * cap) 0 lam = cap * wTotal lam := by
    have hA1 : List.foldl (fun acc pr => acc + pr.2 * cap) 0 lam
        = List.foldl (fun acc pr => acc + cap * pr.2) 0 lam :=
      foldl_sum_congr lam (fun pr => pr.2 * cap) (fun pr => cap * pr.2)
        (fun pr _ => Nat.mul_comm _ _)
    have hA2 : List.foldl (fun acc pr => acc + cap * pr.2) 0 lam
        = cap * List.foldl (fun acc pr => acc + pr.2) 0 lam :=
      foldl_sum_scale cap (fun pr => pr.2) lam
    rw [hA1, hA2]
    rfl
  have hB : wsum (adjLoadOf wps demote promote) lam + wPunit lam p ≤ cap * wTotal lam := by
    rw [← h4, ← h6]; exact h5
  -- the old-load side is the family's tight capacity
  have hOld : wsum (oldLoadOf wps) lam = cap * wTotal lam := by
    rw [wsum_congr (oldLoadOf wps) (constIntegrand cap) lam
        (fun pr hmem => (hsup pr hmem).2),
      wsum_const cap lam]
  have hA := wsum_adjust_parts lam wps demote promote hdisj
  rw [hOld] at hA
  -- the pointwise entry bounds (the certificate's coverage conditions)
  have hpw : ∀ x ∈ wps, promotedPartAt promote x
      ≤ promotedPartAt promote x * wLambda lam x.1 := by
    intro x hx
    by_cases hp0 : promotedPartAt promote x = 0
    · simp [hp0]
    · have hpos : promotedPartAt promote x > 0 := by omega
      have hΛ := hprom x hx hpos
      have hmul := Nat.mul_le_mul_left (promotedPartAt promote x) hΛ
      rw [Nat.mul_one] at hmul
      omega
  have hdw : ∀ x ∈ wps, demotedPartAt demote x * wLambda lam x.1
      ≤ demotedPartAt demote x := by
    intro x hx
    by_cases hmem : demote.contains x.1 = true
    · have hΛ := hdem x hx hmem
      have hmul := Nat.mul_le_mul_left (demotedPartAt demote x) hΛ
      rw [Nat.mul_one] at hmul
      exact hmul
    · unfold demotedPartAt
      cases hbc : demote.contains x.1 with
      | true => exact absurd hbc hmem
      | false => simp
  have hPN : promotedPartNat promote wps
      = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 := rfl
  have hDN : demotedPartNat demote wps
      = wps.foldl (fun acc x => acc + demotedPartAt demote x) 0 := rfl
  have hP1 : promotedPartNat promote wps
      ≤ List.foldl (fun acc x => acc + promotedPartAt promote x * wLambda lam x.1) 0 wps := by
    rw [hPN]
    exact foldl_sum_mono wps (fun x => promotedPartAt promote x)
      (fun x => promotedPartAt promote x * wLambda lam x.1) hpw
  have hD1 : List.foldl (fun acc x => acc + demotedPartAt demote x * wLambda lam x.1) 0 wps
      ≤ demotedPartNat demote wps := by
    rw [hDN]
    exact foldl_sum_mono wps (fun x => demotedPartAt demote x * wLambda lam x.1)
      (fun x => demotedPartAt demote x) hdw
  have hmid : List.foldl (fun acc x => acc + promotedPartAt promote x * wLambda lam x.1) 0 wps
      + wPunit lam p
      ≤ List.foldl (fun acc x => acc + demotedPartAt demote x * wLambda lam x.1) 0 wps := by
    omega
  omega

/-- **THE DUAL CERTIFICATE'S EXISTENCE — THE NAMED REMAINDER of the full-CS
repair** (honest sorry, precisely characterized): the Farkas-style
certificate the budget argument consumes. A weighted family `lam` of
cubes, every member TIGHT and admissible (weight-0 members excluded from
the support obligation), such that
- every PROMOTED entry's point is covered by total family weight ≥ 1,
- every DEMOTED entry's point is covered by total family weight ≤ 1, and
- at least one unit of family weight sits on a p-covering cube.

Given the certificate, `certificate_mass_net` forces the strict mass-net
failure `promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps`,
contradicting the witness's clause (b) — closing the restated soundness
half. The existence itself is the deep combinatorial core: the natural
candidate (one tight cube per promoted point via full CS, plus the tight
collision cube `t*` that hcol + htight deliver) fails the demotion side
exactly when a demoted point lies inside the tight cubes of two promoted
points — the tight-cube-overlap multiplicity. Every counterexample
construction attempted for the falsifier's shape died on `hfeas`/`htight`
walls (the coarse cube covering a promoted cluster overloads), so the
certificate is conjectured derivable from the stated hypotheses; proving
it is the LP-duality extraction's remaining content. **REFUTED AS STATED
(§6½, this pass):** the kernel-checked falsifier
`stall_dual_certificate_exists_refuted` exhibits an instance satisfying
EVERY hypothesis above — `hfeas`, `hp`, `hwell`, `hcol`, `htight`,
`hfullCS`, `hdisj`, `hcov`, `hslack` — whose certificate does NOT exist
(`fdNoCert`): the demoted point 0111 lies inside the tight cubes of BOTH
promoted points 0011/0101 (each's tight cubes are exactly the 0111-pairing
cubes `0*11`/`**11` resp. `01*1`/`*1*1`), and no cube covers both promoted
points (every such cube contains the OFF point 0001), so any family
covering both promoted points covers 0111 with weight ≥ 2 > 1. The
natural candidate's failure mode is thus REALIZABLE under full CS; the
certificate's existence needs a strictly stronger premise. The instance
even sits at the fractional rung (2·M = 10 = cap·(2s+1), s = 2) — the
parity does not rescue it. The statement is left untouched (no weakening,
no added hypotheses); §6½'s falsifier is the block's deliverable.
**No P vs NP claim.** -/
theorem stall_dual_certificate_exists
    (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hp : p ∉ wps.map Prod.fst ∧ p ∉ off)
    (hwell : ∀ x ∈ wps, x.1 ∉ off)
    (hcol : ∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit,
      collide t off q p = true)
    (htight : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∀ t : List Lit,
      admissible t off = true → covers t q = true → covers t p = true →
      loadW t wps = cap)
    (hfullCS : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap) :
    ∃ lam : List (List Lit × Nat),
      (∀ pr ∈ lam, admissible pr.1 off = true ∧ loadW pr.1 wps = cap) ∧
      (∀ x ∈ wps, promotedPartAt promote x > 0 → 1 ≤ wLambda lam x.1) ∧
      (∀ x ∈ wps, demote.contains x.1 = true → wLambda lam x.1 ≤ 1) ∧
      (1 ≤ wPunit lam p) := by
  -- THE NAMED REMAINDER: the certificate's existence — the tight-cube
  -- covering with the demotion-side ≤ 1 bound. Precisely characterized
  -- above; see the docstring for the multiplicity obstruction. REFUTED
  -- AS STATED: §6½ below kernel-checks an instance satisfying EVERY
  -- hypothesis whose certificate does NOT exist.
  sorry

/-! ### §6½ — THE MACHINE-CHECKED FALSIFIER of the certificate's existence

**REFUTED AS STATED (this pass):** the Farkas-style dual certificate
`stall_dual_certificate_exists` does NOT follow from the stated hypotheses —
full complementary slackness included. The instance below is the §5
falsifier with the third escape's last bit flipped (`ceZ3 = 0110 ↦
fdZ3 = 0111`), which RESTORES full CS — every support point gains a tight
admissible cube — while REALIZING the tight-cube-overlap multiplicity the
docstring named as the blocker:

- the demoted point `fdZ3 = 0111` (weight 1) lies inside the tight cubes of
  BOTH promoted points: ceZ1 = 0011's load-2 admissible cubes are exactly
  the 0111-pairing ones (`fd_cube_Z1`) and ceZ2 = 0101's likewise
  (`fd_cube_Z2`);
- ceZ1 and ceZ2 can never share a cube: every cube covering both contains
  the OFF point 0001 (the positionwise-between kill, `inter12`);
- so any certificate family covering both promoted points covers 0111 with
  total family weight ≥ 2 > 1 — the demotion-side bound fails (`fdNoCert`).
  No certificate exists.

Every hypothesis is kernel-checked below: feasibility (`fdFeasible`),
freshness + well-formedness, the collision via 1000 through the unique live
p-cube `*000` (`fdCol`), tightness (`fdTight`), FULL complementary
slackness (`fdFullCS`), the class disjointness (`fdDisj`), and BOTH witness
clauses — headroom (`fdCov`) and slack (`fdSlack`). The instance even sits
AT the fractional rung: 2·M = 10 = cap·(2s+1) with cap = 2, s = 2 (M = 5) —
the parity does NOT rescue the certificate. And `stallCond` still HOLDS in
the instance (every mass-netting adjustment violates the headroom or the
slack clause: demoting only 1000 leaves `0*11` at adjusted load 2 + 1 = 3 >
cap; demoting only 0111 leaves the live p-cube `*000` at 2 > cap − 1;
demoting 1000 alone nets the mass 2 ≰ 2 while `0*11` sits at 3), so the §6
restatement `stall_failure_explained_fullCS` is NOT refuted by this
instance — but its proof route THROUGH the certificate is dead: the
certificate's existence needs a premise strictly stronger than full CS
(the tight-cube family's demoted-side disjointness — which is the
certificate itself). **No P vs NP claim.** -/

/-- The falsifier's third escape: 0111 (ceZ3 = 0110 with the last bit
flipped), carrying weight 1 and DEMOTED. -/
def fdZ3 : List Bool := [false, true, true, true]

/-- The falsifier's support: 1000 at weight 2 (= cap), 0011/0101/0111 at
weight 1 — the §5 falsifier's support with the third escape re-pointed. -/
def fdWps : List (List Bool × Nat) := [(ceE, 2), (ceZ1, 1), (ceZ2, 1), (fdZ3, 1)]

/-- The falsifier's demote class: 1000 and 0111. -/
def fdDemote : List (List Bool) := [ceE, fdZ3]

/-- The falsifier's promote class: 0011 and 0101, each by 1. -/
def fdPromote : List (List Bool × Nat) := [(ceZ1, 1), (ceZ2, 1)]

/-- The betweenness for the E–0111 pair through the OFF point 0001 (the
feasibility kill for every cube covering both). -/
theorem interEfd3 : LitBetween ceE fdZ3 ceO1 :=
  LitBetween.cons (Or.inr rfl)
    (LitBetween.cons (Or.inl rfl)
      (LitBetween.cons (Or.inl rfl)
        (LitBetween.cons (Or.inr rfl) LitBetween.nil)))

/-- The betweenness for the 0111–p pair through the OFF point 0001 (the
kill for every cube covering both — 0111 has NO admissible p-cube). -/
theorem interfd3P : LitBetween fdZ3 ceP ceO1 :=
  LitBetween.cons (Or.inl rfl)
    (LitBetween.cons (Or.inr rfl)
      (LitBetween.cons (Or.inr rfl)
        (LitBetween.cons (Or.inl rfl) LitBetween.nil)))

/-- The Bool-ite rewrite helpers (the falsifier's load arithmetic). -/
theorem ite_true' {b : Bool} (h : b = true) {α : Type} (x y : α) :
    (if b then x else y) = x := by
  rw [h]; rfl

theorem ite_false' {b : Bool} (h : b = false) {α : Type} (x y : α) :
    (if b then x else y) = y := by
  rw [h]; rfl

/-- The falsifier's load, as the four coverage-terms. -/
theorem loadW_fd (t : List Lit) :
    loadW t fdWps = (if termSat t ceE then 2 else 0)
      + (if termSat t ceZ1 then 1 else 0)
      + (if termSat t ceZ2 then 1 else 0)
      + (if termSat t fdZ3 then 1 else 0) := by
  unfold loadW fdWps
  simp [List.foldl_cons, List.foldl_nil]

/-- The falsifier's adjusted assignment's map-part: 1000 and 0111 demoted
to 0, 0011/0101 promoted to 2. -/
theorem map_fdAdj : fdWps.map (adjustOne fdDemote fdPromote)
    = [(ceE, 0), (ceZ1, 2), (ceZ2, 2), (fdZ3, 0)] := by
  decide

/-- The falsifier's adjusted load: the demotions zero out 1000/0111, the
promotions lift 0011/0101 to 2. -/
theorem loadW_fdAdj (t : List Lit) :
    loadW t (adjust fdWps [] fdDemote fdPromote)
      = (if termSat t ceE then 0 else 0)
        + (if termSat t ceZ1 then 2 else 0)
        + (if termSat t ceZ2 then 2 else 0)
        + (if termSat t fdZ3 then 0 else 0) := by
  unfold adjust
  rw [loadW_append, map_fdAdj]
  have hnil : loadW t ([] : List (List Bool × Nat)) = 0 := rfl
  rw [hnil, Nat.add_zero]
  unfold loadW
  simp [List.foldl_cons, List.foldl_nil]

/-- The falsifier's 0111 zero-branch (the adjusted load's 0111-term is 0
either way). -/
theorem fdZero3 (t : List Lit) : (if termSat t fdZ3 then 0 else 0) = 0 := by
  split <;> rfl

/-- hfeas for the falsifier. -/
theorem fdFeasible : ∀ t : List Lit, admissible t ceOff = true → loadW t fdWps ≤ 2 := by
  intro t ht
  have hmem := termSat_off_false t ht
  rw [loadW_fd t]
  by_cases hE : termSat t ceE = true
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hE hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hE hc hmem
    have r3 : termSat t fdZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE fdZ3 ceO1 ceO1_mem interEfd3 hE hc hmem
    rw [ite_true' hE, ite_false' r1, ite_false' r2, ite_false' r3]
  · have rE : termSat t ceE = false := false_of_ne_true hE
    by_cases h1 : termSat t ceZ1 = true
    · by_cases h2 : termSat t ceZ2 = true
      · exact (offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 h2 hmem).elim
      · by_cases h3 : termSat t fdZ3 = true
        · rw [ite_false' rE, ite_true' h1, ite_false' (false_of_ne_true h2), ite_true' h3]
        · rw [ite_false' rE, ite_true' h1, ite_false' (false_of_ne_true h2),
            ite_false' (false_of_ne_true h3)]
          omega
    · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
      by_cases h2 : termSat t ceZ2 = true
      · by_cases h3 : termSat t fdZ3 = true
        · rw [ite_false' rE, ite_false' r1, ite_true' h2, ite_true' h3]
        · rw [ite_false' rE, ite_false' r1, ite_true' h2, ite_false' (false_of_ne_true h3)]
          omega
      · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
        by_cases h3 : termSat t fdZ3 = true
        · rw [ite_false' rE, ite_false' r1, ite_false' r2, ite_true' h3]
          omega
        · rw [ite_false' rE, ite_false' r1, ite_false' r2, ite_false' (false_of_ne_true h3)]
          omega

/-- htight for the falsifier: the only admissible p-cubes are the exact
p-cube `{0,0,0,0}` (load 0, covering no support point) and the live `*000`
(load 2 = cap via 1000 alone; every other support point's p-cubes all
contain the OFF point 0001). -/
theorem fdTight : ∀ q : List Bool, q ∈ fdWps.map Prod.fst → ∀ t : List Lit,
    admissible t ceOff = true → covers t q = true → covers t ceP = true →
    loadW t fdWps = 2 := by
  intro q hq t ht hq1 hq2
  simp only [covers] at hq1 hq2
  have hmem := termSat_off_false t ht
  simp [fdWps] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hq1 hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hq1 hc hmem
    have r3 : termSat t fdZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE fdZ3 ceO1 ceO1_mem interEfd3 hq1 hc hmem
    rw [loadW_fd t, ite_true' hq1, ite_false' r1, ite_false' r2, ite_false' r3]
  · exact (offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hq1 hq2 hmem).elim
  · exact (offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hq1 hq2 hmem).elim
  · exact (offHit_false t fdZ3 ceP ceO1 ceO1_mem interfd3P hq1 hq2 hmem).elim

/-- hfullCS for the falsifier — THE DIFFERENCE from §5: every support point
now owns a tight admissible cube. 1000 owns `*000` (load 2); 0011 and 0111
own `0*11` (covering both, load 2); 0101 owns `01*1` (covering 0101/0111,
load 2). -/
theorem fdFullCS : ∀ q : List Bool, q ∈ fdWps.map Prod.fst → ∃ t : List Lit,
    admissible t ceOff = true ∧ covers t q = true ∧ loadW t fdWps = 2 := by
  intro q hq
  simp [fdWps] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨[Lit.any, Lit.zero, Lit.zero, Lit.zero], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.any, Lit.one, Lit.one], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.one, Lit.any, Lit.one], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.any, Lit.one, Lit.one], by decide, by decide, by decide⟩

/-- hcol for the falsifier: the collision via 1000 through the live p-cube
`*000`. -/
theorem fdCol : ∃ q : List Bool, q ∈ fdWps.map Prod.fst ∧ ∃ t : List Lit,
    collide t ceOff q ceP = true :=
  ⟨ceE, by simp [fdWps], [Lit.any, Lit.zero, Lit.zero, Lit.zero], by decide⟩

/-- Well-formedness for the falsifier (the support never coincides with
the OFF set). -/
theorem fdWellFormed : ∀ x ∈ fdWps, x.1 ∉ ceOff := by
  intro x hx
  simp [fdWps] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact notE_off
  · exact notZ1_off
  · exact notZ2_off
  · decide

/-- The class disjointness for the falsifier. -/
theorem fdDisj : ∀ x ∈ fdWps,
    ¬ (fdDemote.contains x.1 = true ∧ ∃ dp, fdPromote.lookup x.1 = some dp) := by
  intro x hx
  simp [fdWps] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rintro ⟨_, hdp⟩
    rw [show fdPromote.lookup ceE = none from by decide] at hdp
    simp at hdp
  · rintro ⟨hc, _⟩
    rw [show fdDemote.contains ceZ1 = false from by decide] at hc
    exact absurd hc (by simp)
  · rintro ⟨hc, _⟩
    rw [show fdDemote.contains ceZ2 = false from by decide] at hc
    exact absurd hc (by simp)
  · rintro ⟨_, hdp⟩
    rw [show fdPromote.lookup fdZ3 = none from by decide] at hdp
    simp at hdp

/-- The headroom clause for the falsifier: a p-covering admissible cube
covers none of 0011/0101/0111 (each pairs with p through the OFF point
0001) and 1000 is demoted to 0 — the adjusted load is 0 ≤ cap − 1. -/
theorem fdCov : ∀ t : List Lit, admissible t ceOff = true → covers t ceP = true →
    loadW t (adjust fdWps [] fdDemote fdPromote) ≤ 2 - 1 := by
  intro t ht hcp
  simp only [covers] at hcp
  have hmem := termSat_off_false t ht
  rw [loadW_fdAdj t, ifZero t, fdZero3 t]
  have r1 : termSat t ceZ1 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hc hcp hmem
  have r2 : termSat t ceZ2 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hc hcp hmem
  rw [ite_false' r1, ite_false' r2]
  omega

/-- The slack clause for the falsifier: a non-p-covering admissible cube
carries at most one of 0011/0101 (they exclude each other through the OFF
point 0001), each at adjusted weight 2 ≤ cap; 1000/0111 are demoted to 0. -/
theorem fdSlack : ∀ t : List Lit, admissible t ceOff = true → covers t ceP = false →
    loadW t (adjust fdWps [] fdDemote fdPromote) ≤ 2 := by
  intro t ht _hnc
  have hmem := termSat_off_false t ht
  rw [loadW_fdAdj t, ifZero t, fdZero3 t]
  by_cases h1 : termSat t ceZ1 = true
  · by_cases h2 : termSat t ceZ2 = true
    · exact (offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 h2 hmem).elim
    · rw [ite_true' h1, ite_false' (false_of_ne_true h2)]
  · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
    by_cases h2 : termSat t ceZ2 = true
    · rw [ite_false' r1, ite_true' h2]
    · rw [ite_false' r1, ite_false' (false_of_ne_true h2)]
      omega

/-! #### THE MULTIPLICITY CORE — the certificate's blocker, realized

An admissible cube of load 2 (= cap) covering 0011 cannot cover 1000 (the
load would be 3) and cannot cover 0101 (the OFF point 0001 sits between
them), so its only remaining weight-1 partner is the DEMOTED 0111 —
symmetrically for 0101. Both promoted points' every tight cube therefore
covers the same demoted point. -/

theorem fd_cube_Z1 (t : List Lit) (hadm : admissible t ceOff = true)
    (hL : loadW t fdWps = 2) (hsat : termSat t ceZ1 = true) :
    termSat t ceE = false ∧ termSat t ceZ2 = false ∧ termSat t fdZ3 = true := by
  have hmem := termSat_off_false t hadm
  have hZ2 : termSat t ceZ2 = false := by
    cases h2 : termSat t ceZ2 with
    | false => rfl
    | true => exact (offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat h2 hmem).elim
  have hE : termSat t ceE = false := by
    cases hE' : termSat t ceE with
    | false => rfl
    | true =>
      rw [loadW_fd t, ite_true' hE', ite_true' hsat, ite_false' hZ2] at hL
      cases hC : termSat t fdZ3 with
      | true => rw [ite_true' hC] at hL; exact absurd hL (by omega)
      | false => rw [ite_false' hC] at hL; exact absurd hL (by omega)
  have h3 : termSat t fdZ3 = true := by
    cases h3' : termSat t fdZ3 with
    | true => rfl
    | false =>
      rw [loadW_fd t, ite_false' hE, ite_true' hsat, ite_false' hZ2, ite_false' h3'] at hL
      exact absurd hL (by omega)
  exact ⟨hE, hZ2, h3⟩

theorem fd_cube_Z2 (t : List Lit) (hadm : admissible t ceOff = true)
    (hL : loadW t fdWps = 2) (hsat : termSat t ceZ2 = true) :
    termSat t ceE = false ∧ termSat t ceZ1 = false ∧ termSat t fdZ3 = true := by
  have hmem := termSat_off_false t hadm
  have hZ1 : termSat t ceZ1 = false := by
    cases h1 : termSat t ceZ1 with
    | false => rfl
    | true => exact (offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hsat hmem).elim
  have hE : termSat t ceE = false := by
    cases hE' : termSat t ceE with
    | false => rfl
    | true =>
      rw [loadW_fd t, ite_true' hE', ite_true' hsat, ite_false' hZ1] at hL
      cases hC : termSat t fdZ3 with
      | true => rw [ite_true' hC] at hL; exact absurd hL (by omega)
      | false => rw [ite_false' hC] at hL; exact absurd hL (by omega)
  have h3 : termSat t fdZ3 = true := by
    cases h3' : termSat t fdZ3 with
    | true => rfl
    | false =>
      rw [loadW_fd t, ite_false' hE, ite_true' hsat, ite_false' hZ1, ite_false' h3'] at hL
      exact absurd hL (by omega)
  exact ⟨hE, hZ1, h3⟩

/-! #### the foldl-extraction helpers for the certificate's Λ-function -/

/-- A single member's contribution is absorbed by the foldl-sum. -/
theorem foldl_sum_single {α : Type} (k : α → Nat) (l : List α) (a : α)
    (ha : a ∈ l) : k a ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons y tl ih =>
    rcases List.mem_cons.mp ha with heq | htl
    · rw [heq, List.foldl_cons, foldl_gen k tl (0 + k y)]
      omega
    · rw [List.foldl_cons, foldl_gen k tl (0 + k y)]
      have h1 := ih htl
      omega

/-- Two DISTINCT members' contributions are jointly absorbed. -/
theorem foldl_sum_two {α : Type} (k : α → Nat) (l : List α) :
    ∀ a b : α, a ∈ l → b ∈ l → a ≠ b →
      k a + k b ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil =>
    intro a b ha _ _ 
    exact absurd ha (by simp)
  | cons y tl ih =>
    intro a b ha hb hab
    rcases List.mem_cons.mp ha with hea | hatl
    · rcases List.mem_cons.mp hb with heb | hbtl
      · exact absurd (hea.trans heb.symm) hab
      · rw [hea, List.foldl_cons, foldl_gen k tl (0 + k y)]
        have h1 := foldl_sum_single k tl b hbtl
        omega
    · rcases List.mem_cons.mp hb with heb | hbtl
      · rw [heb, List.foldl_cons, foldl_gen k tl (0 + k y)]
        have h1 := foldl_sum_single k tl a hatl
        omega
      · rw [List.foldl_cons, foldl_gen k tl (0 + k y)]
        have h2 := ih a b hatl hbtl hab
        omega

/-- A positive foldl-sum has a positive member. -/
theorem foldl_sum_pos {α : Type} (k : α → Nat) (l : List α)
    (h : 1 ≤ List.foldl (fun acc x => acc + k x) 0 l) :
    ∃ a ∈ l, 1 ≤ k a := by
  induction l with
  | nil => simp at h
  | cons y tl ih =>
    rw [List.foldl_cons, foldl_gen k tl (0 + k y)] at h
    by_cases hy : 1 ≤ k y
    · exact ⟨y, by simp, hy⟩
    · have h' : 1 ≤ List.foldl (fun acc x => acc + k x) 0 tl := by omega
      obtain ⟨a, ham, hka⟩ := ih h'
      exact ⟨a, List.mem_cons_of_mem _ ham, hka⟩

/-- THE Λ-EXTRACTION: a positive Λ has a covering member of weight ≥ 1. -/
theorem wLambda_pos_member (lam : List (List Lit × Nat)) (v : List Bool)
    (h : 1 ≤ wLambda lam v) :
    ∃ pr ∈ lam, termSat pr.1 v = true ∧ 1 ≤ pr.2 := by
  have h' : 1 ≤ List.foldl
      (fun acc pr => acc + pr.2 * (if termSat pr.1 v then 1 else 0)) 0 lam := h
  obtain ⟨pr, hmem, hk⟩ := foldl_sum_pos
    (fun pr => pr.2 * (if termSat pr.1 v then 1 else 0)) lam h'
  cases hts : termSat pr.1 v with
  | false =>
    rw [hts] at hk
    simp at hk
  | true =>
    rw [hts] at hk
    simp at hk
    exact ⟨pr, hmem, hts, hk⟩

/-- THE Λ-TWO-MEMBERS: two DISTINCT covering members' weights are jointly
absorbed by the Λ-function. -/
theorem wLambda_two_members (lam : List (List Lit × Nat)) (v : List Bool)
    (pr1 pr2 : List Lit × Nat) (h1 : pr1 ∈ lam) (h2 : pr2 ∈ lam) (h12 : pr1 ≠ pr2)
    (hs1 : termSat pr1.1 v = true) (hs2 : termSat pr2.1 v = true) :
    pr1.2 + pr2.2 ≤ wLambda lam v := by
  have h' := foldl_sum_two (fun pr => pr.2 * (if termSat pr.1 v then 1 else 0))
    lam pr1 pr2 h1 h2 h12
  have h2' : pr1.2 + pr2.2
      ≤ pr1.2 * (if termSat pr1.1 v then 1 else 0)
        + pr2.2 * (if termSat pr2.1 v then 1 else 0) := by
    rw [hs1, hs2]
    simp
  exact Nat.le_trans h2' h'

/-- THE CERTIFICATE'S NONEXISTENCE for the falsifier: any family of tight
admissible cubes satisfying the Λ-bounds fails. The promoted points 0011
and 0101 force covering members c1, c2 (weight ≥ 1 each); each covers the
DEMOTED 0111 (`fd_cube_Z1`/`fd_cube_Z2`); the two members are DISTINCT (a
cube covering both 0011 and 0101 contains the OFF point 0001 —
inadmissible, contradicting the tightness clause); so Λ(0111) ≥ 1 + 1 = 2
> 1 — the demotion-side bound fails. The p-unit clause is not even
needed. -/
theorem fdNoCert : ¬ ∃ lam : List (List Lit × Nat),
    (∀ pr ∈ lam, admissible pr.1 ceOff = true ∧ loadW pr.1 fdWps = 2) ∧
    (∀ x ∈ fdWps, promotedPartAt fdPromote x > 0 → 1 ≤ wLambda lam x.1) ∧
    (∀ x ∈ fdWps, fdDemote.contains x.1 = true → wLambda lam x.1 ≤ 1) ∧
    (1 ≤ wPunit lam ceP) := by
  rintro ⟨lam, hsup, hprom, hdem, -⟩
  have hΛ1 : 1 ≤ wLambda lam ceZ1 :=
    hprom (ceZ1, 1) (by simp [fdWps]) (by decide)
  obtain ⟨pr1, hm1, hsat1, hw1⟩ := wLambda_pos_member lam ceZ1 hΛ1
  obtain ⟨hadm1, hL1⟩ := hsup pr1 hm1
  obtain ⟨_, _, hfd3_1⟩ := fd_cube_Z1 pr1.1 hadm1 hL1 hsat1
  have hΛ2 : 1 ≤ wLambda lam ceZ2 :=
    hprom (ceZ2, 1) (by simp [fdWps]) (by decide)
  obtain ⟨pr2, hm2, hsat2, hw2⟩ := wLambda_pos_member lam ceZ2 hΛ2
  obtain ⟨hadm2, hL2⟩ := hsup pr2 hm2
  obtain ⟨_, _, hfd3_2⟩ := fd_cube_Z2 pr2.1 hadm2 hL2 hsat2
  have hne : pr1 ≠ pr2 := by
    intro h12
    rw [h12] at hsat1
    exact offHit_false pr2.1 ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat1 hsat2
      (termSat_off_false pr2.1 hadm2)
  have hbound := wLambda_two_members lam fdZ3 pr1 pr2 hm1 hm2 hne hfd3_1 hfd3_2
  have hdem3 : wLambda lam fdZ3 ≤ 1 :=
    hdem (fdZ3, 1) (by simp [fdWps]) (by decide)
  omega

/-- **THE KERNEL-CHECKED FALSIFIER** of `stall_dual_certificate_exists`:
the §6½ instance satisfies EVERY hypothesis of the certificate's existence
— full complementary slackness included, at the fractional rung s = 2 —
and admits NO certificate (`fdNoCert`). The certificate's existence is
therefore NOT closable from the stated hypotheses; the §6 soundness-half
repair needs a stronger premise (the tight-cube family's demoted-side
disjointness — which is the certificate itself). **No P vs NP claim.** -/
theorem stall_dual_certificate_exists_refuted :
    ∃ (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat)
        (p : List Bool) (demote : List (List Bool))
        (promote : List (List Bool × Nat)),
      (1 ≤ cap) ∧
      (∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap) ∧
      (p ∉ wps.map Prod.fst ∧ p ∉ off) ∧
      (∀ x ∈ wps, x.1 ∉ off) ∧
      (∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit,
        collide t off q p = true) ∧
      (∀ q : List Bool, q ∈ wps.map Prod.fst → ∀ t : List Lit,
        admissible t off = true → covers t q = true → covers t p = true →
        loadW t wps = cap) ∧
      (∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
        admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap) ∧
      (∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = true →
        loadW t (adjust wps [] demote promote) ≤ cap - 1) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = false →
        loadW t (adjust wps [] demote promote) ≤ cap) ∧
      ¬ ∃ lam : List (List Lit × Nat),
        (∀ pr ∈ lam, admissible pr.1 off = true ∧ loadW pr.1 wps = cap) ∧
        (∀ x ∈ wps, promotedPartAt promote x > 0 → 1 ≤ wLambda lam x.1) ∧
        (∀ x ∈ wps, demote.contains x.1 = true → wLambda lam x.1 ≤ 1) ∧
        (1 ≤ wPunit lam p) := by
  refine ⟨ceOff, fdWps, 2, ceP, fdDemote, fdPromote, by norm_num, fdFeasible, ⟨?_, ?_⟩,
    fdWellFormed, fdCol, fdTight, fdFullCS, fdDisj, fdCov, fdSlack, fdNoCert⟩
  · intro hc
    exact absurd hc (by decide)
  · intro hc
    exact absurd hc (by decide)

/-- **B2's SOUNDNESS HALF, REPAIRED** `stall_failure_explained_fullCS`
(proven modulo the named certificate remainder): at the fractional rung
(the scaled mass ratio 2·M = cap·(2s+1)), with complementary slackness
carried in FULL — every support point owns a tight admissible cube
(`hfullCS`, the exact premise Subagent G's machine-checked refutation
`stall_failure_refuted` named as missing from the original statement) —
the stall-condition HOLDS.

The proof route: the witness's negation — given any demote/promote
adjustment satisfying the four stallCond clauses, the dual certificate
(the named remainder) yields, via `certificate_mass_net`, the strict
mass-net failure `P + 1 ≤ D`, contradicting the witness's mass-net clause
`D ≤ P`. The mechanical half (the per-cube load-change identity, the
tight-cube budgets, the promotion/demotion transfer bounds) is fully
proven in this section; `stall_from_no_full_gain` is NOT needed (the
fresh-point escape makes the all-feasible-assignments mass bound false —
see the section comment). STATUS NOTE (§6½, this pass): the certificate
remainder this proof consumes is REFUTED as stated
(`stall_dual_certificate_exists_refuted`), so this theorem's proof route
is BLOCKED — the theorem itself is not refuted by the §6½ instance (that
instance still satisfies `stallCond`, checked exhaustively), but closing
it needs a route that does not run through the dual certificate's
existence. **No P vs NP claim.** -/
theorem stall_failure_explained_fullCS (off : List (List Bool)) (wps : List (List Bool × Nat))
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
      loadW t wps = cap)
    (hfullCS : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap) :
    stallCond off wps cap p := by
  unfold stallCond
  intro hwit
  obtain ⟨demote, promote, hdisj, hnet, hcov, hslack⟩ := hwit
  obtain ⟨lam, hsup, hprom, hdem, hpunit⟩ :=
    stall_dual_certificate_exists off wps cap p demote promote hcap hfeas hp hwell hcol
      htight hfullCS hdisj hcov hslack
  have hnet' := certificate_mass_net off wps cap p demote promote lam hcap hdisj hcov hslack
    hsup hprom hdem hpunit
  omega

/-- The termSat length discipline: satisfaction forces the cube-lit list
and the point to have equal lengths. -/
theorem termSat_len_eq (t : List Lit) (b : List Bool) (h : termSat t b = true) :
    t.length = b.length := by
  induction t generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b' bs =>
      exact absurd h ((Bool.not_eq_true (termSat [] (b' :: bs))).mpr
        (show termSat [] (b' :: bs) = false from rfl))
  | cons l tl ih =>
    cases b with
    | nil =>
      exact absurd h ((Bool.not_eq_true (termSat (l :: tl) [])).mpr
        (show termSat (l :: tl) [] = false from rfl))
    | cons b' bs =>
      simp only [termSat, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      simp only [List.length_cons]
      exact congrArg Nat.succ (ih bs h2)

/-- The length-mismatch absurdity, packaged for the falsifier's cube
case-analysis. -/
theorem termSat_len_absurd {t : List Lit} {b : List Bool} (h : termSat t b = true)
    (hne : t.length ≠ b.length) : False :=
  hne (termSat_len_eq t b h)

/-- **THE FULL-CS HYPOTHESIS EXCLUDES THE FALSIFIER** (consistency check):
the §5 instance (`ceOff`/`ceWps`/`ceP`) does NOT satisfy `hfullCS` — the
escape points Z1 = 0011, Z2 = 0101, Z3 = 0110 own no tight admissible
cube. Witness: Z1. Any admissible cube covering Z1 fixes b3 = 1, b4 = 1
(else it errs on 0001/0010) and b2 = 0 (else it errs on 0100); its load is
Z1's unit 1 — Z1's tight-cube partners would have to share b3 = b4 = 1,
and Z2 (b3 = 0) and Z3 (b4 = 0) do not — so the load is 1 ≠ cap = 2.
This is exactly the slack-promotion escape the original statement left
open. **No P vs NP claim.** -/
theorem ceNoFullCS : ¬ (∀ q : List Bool, q ∈ ceWps.map Prod.fst → ∃ t : List Lit,
    admissible t ceOff = true ∧ covers t q = true ∧ loadW t ceWps = 2) := by
  intro h
  obtain ⟨t, hadm, hcov, hload⟩ := h ceZ1 (by simp [ceWps])
  have hcov' : termSat t ceZ1 = true := hcov
  have hnoO := termSat_off_false t hadm
  cases t with
  | nil => exact absurd hcov' (fun hh => termSat_len_absurd hh (by
      simp only [List.length_nil, ceZ1, List.length_cons] at hh ⊢
      omega))
  | cons l1 t1 =>
    cases t1 with
    | nil => exact absurd hcov' (fun hh => termSat_len_absurd hh (by
        simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
        omega))
    | cons l2 t2 =>
      cases t2 with
      | nil => exact absurd hcov' (fun hh => termSat_len_absurd hh (by
          simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
          omega))
      | cons l3 t3 =>
        cases t3 with
        | nil => exact absurd hcov' (fun hh => termSat_len_absurd hh (by
            simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
            omega))
        | cons l4 t4 =>
          cases t4 with
          | nil =>
            have hcov' : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, true, true] = true := hcov
            have hO1 : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, false, true] = false :=
              false_of_ne_true (hnoO ceO1 ceO1_mem)
            have hO2 : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, true, false] = false :=
              false_of_ne_true (hnoO ceO2 ceO2_mem)
            simp only [termSat, Bool.and_true, Bool.and_eq_true] at hcov'
            obtain ⟨hf1, hf2, hf3, hf4⟩ := hcov'
            simp only [termSat] at hO1 hO2
            cases l3 with
            | zero => simp [litSat] at hf3
            | any =>
              rw [hf1, hf2, hf4] at hO1
              simp [litSat] at hO1
            | one =>
              cases l4 with
              | zero => simp [litSat] at hf4
              | any =>
                rw [hf1, hf2, hf3] at hO2
                simp [litSat] at hO2
              | one =>
                -- every other support point is killed by the b3 = 1 / b4 = 1 bits
                have hE : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceE = false := by
                  simp only [termSat, ceE]; simp [litSat]
                have hZ2 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ2 = false := by
                  simp only [termSat, ceZ2]; simp [litSat]
                have hZ3 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ3 = false := by
                  simp only [termSat, ceZ3]; simp [litSat]
                have hz1 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ1 = true := hcov
                rw [loadW_ce (l1 :: l2 :: Lit.one :: Lit.one :: []), hE, hZ2, hZ3] at hload
                simp [hz1] at hload
          | cons _ _ =>
            exact absurd hcov' (fun hh => termSat_len_absurd hh (by
              have hlen := termSat_len_eq _ _ hh
              simp only [ceZ1, List.length_cons, List.length_nil] at hlen
              omega))

/-! ## §7 — THE DIRECT ROUTE'S TERMINUS: `stall_failure_explained_fullCS`
IS FALSE AS STATED (this pass; the block's deliverable)

The certificate route died at §6½ (the tight-cube-overlap multiplicity). The
commissioned direct route — by_contra on the witness, no certificate — was
worked to its terminus, and it terminates in a REFUTATION of the theorem
itself, not a proof. The honest bookkeeping of the direct route's core
inequality, derived here from the banked machinery (per-cube budgets +
transfers, all §6-proven):

- For each PROMOTED point q, full CS gives a tight cube T(q); the slack
  clause (c) on T(q) forces q's rise to be paid by the demotions landing on
  T(q): `promotedLoadOn promote T(q) ≤ demotedLoadOn demote T(q)`.
  Summing over promoted q: **P ≤ Σ_d δ_d · n(d)**, where δ_d is d's drop and
  n(d) = #{promoted q : d ∈ T(q)} — the tight-cube MULTIPLICITY of d.
- The witness's mass-net clause is **D ≤ P**. So a mass-netting witness
  needs Σ_d δ_d · n(d) ≥ D = Σ_d δ_d, i.e. the multiplicity must PAY: the
  drops forced by the p-covering headroom (the p-unit's own +1) have to be
  carried by demoted points sitting in SEVERAL promoted tight cubes.
- §6½'s instance sits exactly one unit short: cap = 2, the tight cubes
  {Z1, 0111}/{Z2, 0111} force n(0111) = 2 with δ = 1, and the p-cube's
  unique support point 1000 carries weight = cap, so demoting it costs
  δ = 2: the budget 2 ≤ 1·(2−1) fails — the stall.
- §7's instance below BREAKS the budget the other way: cap = 4, the p-cube
  point 1000 at weight 4 (= cap), the shared demoted point 0111 at weight 3
  (so its tight cubes {Zi, 0111} carry 1 + 3 = 4 = cap and each promoted
  rise is bounded by 3), and THREE promoted escapes (0011, 0101, 0110) at
  rise 3. Then D = 4 + 3 = 7 ≤ P = 9: the multiplicity n(0111) = 3 with
  δ = 3 pays 3·(3−1) = 6 ≥ cap = 4. EVERY per-cube budget holds (each
  tight cube's rises 3 ≤ its drops 3; the p-cube's drop 4 ≥ its rises 0+1)
  — but the global mass-net survives, because the drop 3 is single-counted
  in D while serving three tight cubes. This is precisely the accounting
  gap the Farkas certificate's demotion-side capacity clause (Λ(0111) ≤ 1)
  was supposed to close — and here the certificate is unrealizable even
  more strongly (any family covering all three promoted points covers
  0111 with weight ≥ 3), so NO true intermediate of the certificate shape
  exists: the theorem's hypothesis set is jointly consistent with the
  stall-condition's FAILURE.

The kernel-checked falsifier `stall_failure_explained_fullCS_refuted`
below satisfies EVERY hypothesis of `stall_failure_explained_fullCS`
(feasibility, the fractional rung 2·M = 20 = 4·(2·2+1) at s = 2, freshness,
well-formedness, the collision via 1000 through `*000`, tightness, FULL
complementary slackness) and violates its conclusion — the adjustment
(demote 1000 and 0111; promote 0011/0101/0110 by 3 each) passes all four
stallCond clauses. The geometry reuses §6½'s OFF set and betweenness kills
wholesale; only the weights and cap change. Consequence: the §6 theorem's
proof route is unfillable — not because a stronger lemma is missing, but
because the statement is refutable. The named blocker, precisely: **the
hypotheses carry no bound on a demoted support point's tight-cube
multiplicity relative to its own weight**; any repair must ADD a premise
(e.g. an anti-multiplicity capacity condition on the demote class — a
premise stronger than full CS and independent of the certificate), not
merely reroute the proof. **No P vs NP claim.** -/

/-- The falsifier's support: 1000 at weight 4 (= cap), the three escapes
0011/0101/0110 at weight 1, and the shared demoted point 0111 at weight 3 —
the §6½ geometry with cap 4 and the multiplicity PAID. -/
def gwWps : List (List Bool × Nat) := [(ceE, 4), (ceZ1, 1), (ceZ2, 1), (ceZ3, 1), (fdZ3, 3)]

/-- The falsifier's demote class: 1000 and 0111. -/
def gwDemote : List (List Bool) := [ceE, fdZ3]

/-- The falsifier's promote class: 0011/0101/0110, each by 3. -/
def gwPromote : List (List Bool × Nat) := [(ceZ1, 3), (ceZ2, 3), (ceZ3, 3)]

/-- The falsifier's mass: 4 + 1 + 1 + 1 + 3 = 10 (the fractional rung's
M; 2·M = 20 = cap·(2s+1) at cap = 4, s = 2). -/
theorem gwM : dualMass gwWps = 10 := by decide

/-- The falsifier's load, as the five coverage-terms. -/
theorem loadW_gw (t : List Lit) :
    loadW t gwWps = (if termSat t ceE then 4 else 0)
      + (if termSat t ceZ1 then 1 else 0)
      + (if termSat t ceZ2 then 1 else 0)
      + (if termSat t ceZ3 then 1 else 0)
      + (if termSat t fdZ3 then 3 else 0) := by
  unfold loadW gwWps
  simp [List.foldl_cons, List.foldl_nil]

/-- The falsifier's adjusted assignment's map-part: 1000 and 0111 demoted
to 0, 0011/0101/0110 promoted to 4. -/
theorem map_gwAdj : gwWps.map (adjustOne gwDemote gwPromote)
    = [(ceE, 0), (ceZ1, 4), (ceZ2, 4), (ceZ3, 4), (fdZ3, 0)] := by
  decide

/-- The falsifier's adjusted load: the demotions zero out 1000/0111, the
promotions lift 0011/0101/0110 to 4. -/
theorem loadW_gwAdj (t : List Lit) :
    loadW t (adjust gwWps [] gwDemote gwPromote)
      = (if termSat t ceE then 0 else 0)
        + (if termSat t ceZ1 then 4 else 0)
        + (if termSat t ceZ2 then 4 else 0)
        + (if termSat t ceZ3 then 4 else 0)
        + (if termSat t fdZ3 then 0 else 0) := by
  unfold adjust
  rw [loadW_append, map_gwAdj]
  have hnil : loadW t ([] : List (List Bool × Nat)) = 0 := rfl
  rw [hnil, Nat.add_zero]
  unfold loadW
  simp [List.foldl_cons, List.foldl_nil]

theorem notfdZ3_off : ¬ (fdZ3 ∈ ceOff) := by decide

/-- hfeas for the falsifier: 1000 excludes every escape and 0111 (the load
would be 5); 0111 excludes any second escape (each pair brackets an OFF
point: 0011–0101 via 0001, 0011–0110 via 0010, 0101–0110 via 0100); so an
admissible cube carries 1000 alone (4), 0111 with at most one escape (4),
one escape alone (1), or nothing — all ≤ cap = 4. -/
theorem gwFeasible : ∀ t : List Lit, admissible t ceOff = true → loadW t gwWps ≤ 4 := by
  intro t ht
  have hmem := termSat_off_false t ht
  rw [loadW_gw t]
  by_cases hE : termSat t ceE = true
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hE hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hE hc hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ3 ceO2 ceO2_mem interE3 hE hc hmem
    have r4 : termSat t fdZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE fdZ3 ceO1 ceO1_mem interEfd3 hE hc hmem
    simp [hE, r1, r2, r3, r4]
  · have rE : termSat t ceE = false := false_of_ne_true hE
    by_cases h4 : termSat t fdZ3 = true
    · by_cases h1 : termSat t ceZ1 = true
      · have r2 : termSat t ceZ2 = false :=
          false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
        have r3 : termSat t ceZ3 = false :=
          false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 h1 hc hmem
        simp [rE, h1, r2, r3, h4]
      · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
        by_cases h2 : termSat t ceZ2 = true
        · have r3 : termSat t ceZ3 = false :=
            false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 h2 hc hmem
          simp [rE, r1, h2, r3, h4]
        · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
          by_cases h3 : termSat t ceZ3 = true
          · simp [rE, r1, r2, h3, h4]
          · have r3 : termSat t ceZ3 = false := false_of_ne_true h3
            simp [rE, r1, r2, r3, h4]
    · have r4 : termSat t fdZ3 = false := false_of_ne_true h4
      by_cases h1 : termSat t ceZ1 = true
      · have r2 : termSat t ceZ2 = false :=
          false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
        have r3 : termSat t ceZ3 = false :=
          false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 h1 hc hmem
        simp [rE, h1, r2, r3, r4]
      · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
        by_cases h2 : termSat t ceZ2 = true
        · have r3 : termSat t ceZ3 = false :=
            false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 h2 hc hmem
          simp [rE, r1, h2, r3, r4]
        · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
          by_cases h3 : termSat t ceZ3 = true
          · simp [rE, r1, r2, h3, r4]
          · have r3 : termSat t ceZ3 = false := false_of_ne_true h3
            simp [rE, r1, r2, r3, r4]

theorem gwFresh : ceP ∉ gwWps.map Prod.fst ∧ ceP ∉ ceOff := by
  refine ⟨?_, ?_⟩
  · intro hc
    exact absurd hc (by decide)
  · intro hc
    exact absurd hc (by decide)

theorem gwWellFormed : ∀ x ∈ gwWps, x.1 ∉ ceOff := by
  intro x hx
  simp [gwWps] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact notE_off
  · exact notZ1_off
  · exact notZ2_off
  · exact notZ3_off
  · exact notfdZ3_off

/-- hcol for the falsifier: the collision via 1000 through the live p-cube
`*000` (load 4 = cap). -/
theorem gwCol : ∃ q : List Bool, q ∈ gwWps.map Prod.fst ∧ ∃ t : List Lit,
    collide t ceOff q ceP = true :=
  ⟨ceE, by simp [gwWps], [Lit.any, Lit.zero, Lit.zero, Lit.zero], by decide⟩

/-- htight for the falsifier: an admissible p-cube covering 1000 covers no
escape and no 0111 (each brackets 0001/0010/0100 with 1000), so its load is
1000's 4 = cap; an admissible p-cube covering any other support point does
not exist (each pairs with p = 0000 through an OFF point: 0011/0101/0111 via
0001, 0110 via 0100). -/
theorem gwTight : ∀ q : List Bool, q ∈ gwWps.map Prod.fst → ∀ t : List Lit,
    admissible t ceOff = true → covers t q = true → covers t ceP = true →
    loadW t gwWps = 4 := by
  intro q hq t ht hq1 hq2
  simp only [covers] at hq1 hq2
  have hmem := termSat_off_false t ht
  simp [gwWps] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hq1 hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hq1 hc hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ3 ceO2 ceO2_mem interE3 hq1 hc hmem
    have r4 : termSat t fdZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceE fdZ3 ceO1 ceO1_mem interEfd3 hq1 hc hmem
    rw [loadW_gw t]
    simp [hq1, r1, r2, r3, r4]
  · exact (offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hq1 hq2 hmem).elim
  · exact (offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hq1 hq2 hmem).elim
  · exact (offHit_false t ceZ3 ceP ceO2 ceO2_mem interZ3P hq1 hq2 hmem).elim
  · exact (offHit_false t fdZ3 ceP ceO1 ceO1_mem interfd3P hq1 hq2 hmem).elim

/-- hfullCS for the falsifier — full complementary slackness holds here too:
1000 owns `*000` (load 4); 0011 and 0111 own `0*11` (1 + 3 = 4); 0101 owns
`01*1` (1 + 3 = 4); 0110 owns `011*` (1 + 3 = 4). -/
theorem gwFullCS : ∀ q : List Bool, q ∈ gwWps.map Prod.fst → ∃ t : List Lit,
    admissible t ceOff = true ∧ covers t q = true ∧ loadW t gwWps = 4 := by
  intro q hq
  simp [gwWps] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[Lit.any, Lit.zero, Lit.zero, Lit.zero], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.any, Lit.one, Lit.one], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.one, Lit.any, Lit.one], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.one, Lit.one, Lit.any], by decide, by decide, by decide⟩
  · exact ⟨[Lit.zero, Lit.any, Lit.one, Lit.one], by decide, by decide, by decide⟩

/-- THE FALSIFIER'S ADJUSTMENT: demote 1000 and 0111; promote 0011, 0101,
0110 by 3 each. The demotion budget is 4 + 3 = 7; the promotion total is
9 — the mass nets the entering unit with two units to spare. -/
theorem gwD : demotedPartNat gwDemote gwWps = 7 := by decide

theorem gwP : promotedPartNat gwPromote gwWps = 9 := by decide

theorem gwLookupE : List.lookup ceE gwPromote = none := by decide

theorem gwLookup3 : List.lookup fdZ3 gwPromote = none := by decide

/-- THE STALL-CONDITION'S FAILURE for the falsifier: the adjustment passes
all four stallCond clauses —
- the disjointness (1000/0111 demoted and unpromoted; the escapes promoted
  and undemoted);
- the mass-net 7 ≤ 9;
- the headroom: every admissible p-cube covers at most 1000 among the
  support (each escape and 0111 pairs with p through an OFF point), and
  1000 is demoted to 0 — the adjusted load is 0 ≤ cap − 1 = 3;
- the slack: 1000/0111 contribute 0; the escapes exclude each other
  pairwise (each pair brackets an OFF point), so at most one escape's
  promoted 4 rides any admissible non-p-cube — 4 ≤ cap. -/
theorem gwStallNeg : ¬ stallCond ceOff gwWps 4 ceP := by
  intro hcon
  refine hcon ⟨gwDemote, gwPromote, ?_, ?_, ?_, ?_⟩
  · -- the disjointness
    intro x hx hcon'
    simp [gwWps] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp [gwLookupE] at hcon'
    · exact absurd hcon'.1 (by decide)
    · exact absurd hcon'.1 (by decide)
    · exact absurd hcon'.1 (by decide)
    · simp [gwLookup3] at hcon'
  · -- the mass nets: the demotion budget 7 ≤ the promotion total 9
    rw [gwD, gwP]
    omega
  · -- the headroom
    intro t ht hcov
    simp only [covers] at hcov
    have hmem := termSat_off_false t ht
    rw [loadW_gwAdj t, ifZero t, fdZero3 t]
    have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hc hcov hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hc hcov hmem
    have r3 : termSat t ceZ3 = false :=
      false_of_ne_true fun hc => offHit_false t ceZ3 ceP ceO2 ceO2_mem interZ3P hc hcov hmem
    simp [r1, r2, r3]
  · -- the slack
    intro t ht hnc
    have hmem := termSat_off_false t ht
    rw [loadW_gwAdj t, ifZero t, fdZero3 t]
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

/-- **THE KERNEL-CHECKED FALSIFIER** of `stall_failure_explained_fullCS`:
the instance below satisfies EVERY hypothesis of the full-CS soundness half
— cap = 4, mass M = 10 at the fractional rung 2·M = 20 = 4·(2·2+1) (s = 2),
fresh entering point p = 0000, well-formed support
{1000:4, 0011:1, 0101:1, 0110:1, 0111:3}, OFF = {0001, 0010, 0100}, a
genuine collision via 1000 through `*000`, tightness, and FULL
complementary slackness — and yet its stall-condition FAILS: the
adjustment (demote 1000 and 0111; promote 0011/0101/0110 by 3 each) nets
the mass (7 ≤ 9) while every p-covering admissible cube sits at 0 ≤ cap−1
and every other admissible cube at ≤ cap (the escapes pairwise exclude
each other, so no cube rides two promoted 4s). The tight-cube multiplicity
of the demoted 0111 — it lies in the tight cube of EACH of the three
promoted escapes (`0*11`, `01*1`, `011*`, each at load 4 = cap) — is what
pays the p-cube's forced drop: the drop 3 is single-counted in the
demotion budget while serving three rise-forcing cubes. The
`stall_failure_explained_fullCS` statement is therefore REFUTED as stated;
its §6 proof route (through the certificate, itself refuted at §6½) is
unfillable, and no certificate-shaped intermediate can close it (any
family covering all three promoted points covers 0111 with weight ≥ 3).
Any repair must add a premise bounding the demote class's tight-cube
multiplicity — a hypothesis strictly stronger than full CS. **No P vs NP
claim.** -/
theorem stall_failure_explained_fullCS_refuted :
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
      (∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
        admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap) ∧
      ¬ stallCond off wps cap p := by
  refine ⟨ceOff, gwWps, 4, ceP, 2, by norm_num, gwFeasible, ?_, gwFresh,
    gwWellFormed, gwCol, gwTight, gwFullCS, gwStallNeg⟩
  · -- the fractional rung: 2·10 = 20 = 4·(2·2+1)
    rw [gwM]

/-! ## §8 — THE ANTI-MULTIPLICITY CAPACITY PREMISE (the stall-side's THIRD
repair)

K3's named missing premise (§7's header), now formalized. The two falsifiers'
geometry: a demoted point `d` sitting inside the chosen tight cubes of
SEVERAL promoted points lets one drop unit δ_d serve several per-cube rise
budgets — the drop is single-counted in `D` while absorbing multiple rises.

THE FIRST CANDIDATE (the multiplicity-vs-weight form: a demoted point's
tight-cube multiplicity among the PROMOTED support points ≤ its own weight)
was checked against both falsifiers and REJECTED: at §7 (cap = 4) the
demotee 0111's promoted-multiplicity is 3 = its weight, so the bound holds
there while the escape still pays (the charged sum 3·3 = 9 covers P = 9) —
the weight form binds the multiplicity COUNT, not the CHARGE. Kernel-checked
below, both directions:
- the weight form DOES exclude §6½ (`fdNoWeightBound`: 0111's
  promoted-multiplicity is 2 > 1 = its weight), and
- §7's falsifier SATISFIES the weight form
  (`stall_failure_weightBound_refuted`: the instance carries a tight choice
  whose demote-class weight bound holds, every full-CS hypothesis included,
  at the fractional rung, and its stallCond still FAILS) — the weight form
  is insufficient, kernel-checked.

THE FINAL FORM (the charge-binding one): the tight-cube multiplicity of a
support point `d` AMONG THE SUPPORT — #{q ∈ support : d ∈ T(q)} for the
full-CS choice function T — is bounded by **1**. Stated BOTH ways and proven
equivalent:
- the COUNT form `antiMultCount`: for each support point, the filter of the
  support by "its chosen tight cube covers d" has length ≤ 1;
- the PAIRWISE form `antiMultPair`: no support point lies in two chosen
  tight cubes.
The equivalence: count → pairwise holds unconditionally; pairwise → count
holds under the support's `Nodup` (`antiMult_pair_to_count`, packaged as
`stallAntiMultHyp_count_of_pair`) — the two forms differ exactly on
duplicate support entries, which no falsifier instance has.

THE COLLAPSE (`antiMult_lone`): because the owner's own cube covers it
(`covers (T d) d` from the tight choice), the all-support count ≤ 1 forces
every chosen tight cube to contain EXACTLY ONE support point — its owner
(the premise is strictly stronger than full CS, `stallAntiMultHyp_fullCS`).
That is what kills the charge escape: a demoted point riding a promoted
point's tight cube would make that cube 2-pointed, so NO demoted mass can
ride any promoted tight cube (`antiMult_rise_zero`: every promotion is
unpaid, its rise ≤ the zero demoted load on its own tight cube, both the
strict p-covering budget and the non-strict one), the mass-net clause then
forces P = D = 0, every demoted weight is zero, the collision cube's load is
untouched (= cap), and the witness's own headroom clause (≤ cap − 1) closes
the contradiction. The commissioned budget arithmetic — P ≤ Σ_d δ_d·n(d) ≤
D with n(d) ≤ 1, and the p-unit's strict +1 per p-covering tight cube — is
subsumed: under the collapse the charged sum is 0 outright.

EXCLUSIONS (both falsifiers violate the premise; the small lemmas reuse the
banked instance lemmas):
- §6½ (`fdNoAntiMultPair`/`fdNoAntiMult`): every tight cube of 0011 and of
  0101 covers 0111 (`fd_cube_Z1`/`fd_cube_Z2`) — the demotee rides two
  chosen tight cubes;
- §7 (`gwNoAntiMultPair`/`gwNoAntiMult`): every tight cube of 0011, 0101 and
  0110 covers 0111 (`gw_cube_Z1`/`gw_cube_Z2`/`gw_cube_Z3`) — the demotee
  rides three.

THE THEOREM: `stall_failure_explained_antiMult` — the full-CS soundness half
with `hfullCS` AUGMENTED by the anti-multiplicity premise (`hanti`, whose
choice subsumes hfullCS) — is CLOSED, fully, no sorry. Consumed: hcap, hcol,
htight, hanti, and the witness's four clauses. Carried but unconsumed by
this route (as at §6, the parity note): hfeas, hfrac, hp, hwell, hfullCS.

THE WEAKENING NOTE (honest scope): a witness-relative, demote-class-only
weakening (each demoted point lies in at most one PROMOTED point's chosen
tight cube) also excludes both falsifiers, but the budget under it closes
only to P + k ≤ D against the mass-net's D ≤ P — the consistent terminal
regime k = 0 ∧ P = D is not excluded by the arithmetic, so the weakening
does not close the theorem by this route. The structural all-support form
is what closes.

THE NON-VACUITY DATA QUESTION (a filter for a later instrument; NOT decided
here): do the tower + OFF-ball certificate families admit a tight choice
whose support-multiplicity is singleton everywhere? Trivially satisfiable
whenever every support weight equals cap (each tight cube then carries a
single support point — any second point overloads it past cap), but at the
fractional rungs the pairing-cube geometry (the §6½/§7 shape) is 2–3-pointed,
so the verdict on the real rung families is open empirical data (the
D-checker's d_checker_results.json A-sets; the LP-side tight-cube structure
is the filter's input). **No P vs NP claim.** -/

/-! ### the list-count helpers -/

/-- Two DISTINCT members force a list's length past 2. -/
theorem two_le_of_mem_of_ne {α : Type} [DecidableEq α] (a b : α) :
    ∀ l : List α, a ∈ l → b ∈ l → a ≠ b → 2 ≤ l.length := by
  intro l
  induction l with
  | nil => intro ha _ _; exact absurd ha (by simp)
  | cons y tl ih =>
    intro ha hb hab
    rcases List.mem_cons.mp ha with rfl | hatl
    · rcases List.mem_cons.mp hb with rfl | hbtl
      · exact absurd rfl hab
      · have hb1 : 1 ≤ tl.length := List.length_pos_of_mem hbtl
        simp only [List.length_cons]
        omega
    · rcases List.mem_cons.mp hb with rfl | hbtl
      · have ha1 : 1 ≤ tl.length := List.length_pos_of_mem hatl
        simp only [List.length_cons]
        omega
      · have h2 := ih hatl hbtl hab
        simp only [List.length_cons]
        omega

/-- A list of positive length has a member. -/
theorem exists_mem_of_length_pos {α : Type} {l : List α} (h : 1 ≤ l.length) :
    ∃ a : α, a ∈ l := by
  cases l with
  | nil => simp at h
  | cons y tl => exact ⟨y, by simp⟩

/-- A zero-length list is empty. -/
theorem nil_of_length_zero {α : Type} {l : List α} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons y tl => simp [List.length_cons] at h

/-- THE FILTER-COUNT BOUND: on a Nodup list, a pairwise-coincidence condition
on the filter-passing members forces the filtered length ≤ 1. -/
theorem filter_le_one_of_pairwise {α : Type} [DecidableEq α] (f : α → Bool) :
    ∀ l : List α, l.Nodup →
      (∀ a b : α, a ∈ l → b ∈ l → f a = true → f b = true → a = b) →
      (l.filter f).length ≤ 1 := by
  intro l
  induction l with
  | nil => simp
  | cons y tl ih =>
    intro hnd hpair
    have hndtl : tl.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hf : f y = true
    · rw [List.filter_cons_of_pos hf]
      have hmem : ∀ b ∈ tl.filter f, False := by
        intro b hb
        have hbm : b ∈ tl := (List.mem_filter.mp hb).1
        have hbf : f b = true := (List.mem_filter.mp hb).2
        have hby : b = y :=
          hpair b y (List.mem_cons_of_mem _ hbm) List.mem_cons_self hbf hf
        rw [hby] at hbm
        exact (List.nodup_cons.mp hnd).1 hbm
      have hnil : tl.filter f = [] := by
        by_cases hlen : 1 ≤ (tl.filter f).length
        · obtain ⟨b, hbm⟩ := exists_mem_of_length_pos hlen
          exact (hmem b hbm).elim
        · exact nil_of_length_zero (by omega)
      rw [hnil]
      simp
    · rw [List.filter_cons_of_neg hf]
      exact ih hndtl (fun a b ha hb hfa hfb =>
        hpair a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hfa hfb)

/-! ### the premise, both forms -/

/-- THE TIGHT-CHOICE STRUCTURE: the full-CS choice function — every support
point maps to one of ITS tight admissible cubes. -/
def tightChoiceOf (T : List Bool → List Lit) (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) : Prop :=
  ∀ q : List Bool, q ∈ wps.map Prod.fst →
    admissible (T q) off = true ∧ covers (T q) q = true ∧ loadW (T q) wps = cap

/-- **THE ANTI-MULTIPLICITY PREMISE — COUNT FORM**: the tight-cube
multiplicity of each support point among the support (the number of support
points whose chosen tight cube covers it) is at most 1. -/
def antiMultCount (T : List Bool → List Lit) (wps : List (List Bool × Nat)) : Prop :=
  ∀ d : List Bool, d ∈ wps.map Prod.fst →
    ((wps.map Prod.fst).filter (fun q => termSat (T q) d)).length ≤ 1

/-- **THE ANTI-MULTIPLICITY PREMISE — PAIRWISE FORM**: no support point lies
in two chosen tight cubes. -/
def antiMultPair (T : List Bool → List Lit) (wps : List (List Bool × Nat)) : Prop :=
  ∀ d q q' : List Bool, d ∈ wps.map Prod.fst → q ∈ wps.map Prod.fst →
    q' ∈ wps.map Prod.fst → termSat (T q) d = true → termSat (T q') d = true →
    q = q'

/-- THE EQUIVALENCE, count → pairwise (unconditional). -/
theorem antiMult_count_to_pair (T : List Bool → List Lit) (wps : List (List Bool × Nat))
    (hcount : antiMultCount T wps) : antiMultPair T wps := by
  intro d q q' hd hq hq' h1 h2
  by_cases hne : q = q'
  · exact hne
  · exfalso
    have m1 : q ∈ (wps.map Prod.fst).filter (fun r => termSat (T r) d) :=
      List.mem_filter.mpr ⟨hq, h1⟩
    have m2 : q' ∈ (wps.map Prod.fst).filter (fun r => termSat (T r) d) :=
      List.mem_filter.mpr ⟨hq', h2⟩
    have h2le := two_le_of_mem_of_ne q q'
      ((wps.map Prod.fst).filter (fun r => termSat (T r) d)) m1 m2 (fun hc => hne hc)
    have hle := hcount d hd
    omega

/-- THE EQUIVALENCE, pairwise → count (under the support's `Nodup` — the two
forms differ exactly on duplicate support entries). -/
theorem antiMult_pair_to_count (T : List Bool → List Lit) (wps : List (List Bool × Nat))
    (hnd : (wps.map Prod.fst).Nodup) (hpair : antiMultPair T wps) : antiMultCount T wps := by
  intro d hd
  exact filter_le_one_of_pairwise (fun q => termSat (T q) d) (wps.map Prod.fst) hnd
    (fun a b ha hb hfa hfb => hpair d a b hd ha hb hfa hfb)

/-- **THE ANTI-MULTIPLICITY PREMISE** (the count form, packaged with the
tight choice — the theorem's hypothesis shape). -/
def stallAntiMultHyp (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat) :
    Prop :=
  ∃ T : List Bool → List Lit,
    tightChoiceOf T off wps cap ∧ antiMultCount T wps

/-- The pairwise-form package. -/
def stallAntiMultHypPair (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat) :
    Prop :=
  ∃ T : List Bool → List Lit,
    tightChoiceOf T off wps cap ∧ antiMultPair T wps

/-- The packaged equivalence, count → pairwise. -/
theorem stallAntiMultHyp_pair_of_count (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (h : stallAntiMultHyp off wps cap) :
    stallAntiMultHypPair off wps cap := by
  obtain ⟨T, hc, hco⟩ := h
  exact ⟨T, hc, antiMult_count_to_pair T wps hco⟩

/-- The packaged equivalence, pairwise → count (under the support's `Nodup`). -/
theorem stallAntiMultHyp_count_of_pair (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (hnd : (wps.map Prod.fst).Nodup)
    (h : stallAntiMultHypPair off wps cap) : stallAntiMultHyp off wps cap := by
  obtain ⟨T, hc, hpa⟩ := h
  exact ⟨T, hc, antiMult_pair_to_count T wps hnd hpa⟩

/-- THE PACKAGED EQUIVALENCE (both forms, with the Nodup hypothesis). -/
theorem stallAntiMultHyp_iff_pair (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (hnd : (wps.map Prod.fst).Nodup) :
    stallAntiMultHyp off wps cap ↔ stallAntiMultHypPair off wps cap :=
  ⟨stallAntiMultHyp_pair_of_count off wps cap, stallAntiMultHyp_count_of_pair off wps cap hnd⟩

/-- THE PREMISE SUBSUMES FULL CS: the anti-multiplicity premise's choice
function delivers full complementary slackness. -/
theorem stallAntiMultHyp_fullCS (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (h : stallAntiMultHyp off wps cap) :
    ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap := by
  obtain ⟨T, hchoice, _⟩ := h
  intro q hq
  exact ⟨T q, (hchoice q hq).1, (hchoice q hq).2.1, (hchoice q hq).2.2⟩

/-! ### the collapse — the premise's structural consequence -/

/-- **THE SINGLETON-COVER COLLAPSE**: under the anti-multiplicity premise, a
chosen tight cube covers NO support point other than its owner — the owner's
own cube already covers it, so a second covering supporter would make the
multiplicity ≥ 2. Given the tight choice, the premise is exactly the
statement that the support's tight-cube coverage PARTITIONS into singletons. -/
theorem antiMult_lone (T : List Bool → List Lit) (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat)
    (hchoice : tightChoiceOf T off wps cap) (hanti : antiMultCount T wps)
    (x : List Bool × Nat) (hx : x ∈ wps) (q : List Bool) (hq : q ∈ wps.map Prod.fst)
    (hcover : termSat (T q) x.1 = true) : x.1 = q := by
  have hxsup : x.1 ∈ wps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
  have hself : termSat (T x.1) x.1 = true := (hchoice x.1 hxsup).2.1
  by_cases hne : x.1 = q
  · exact hne
  · exfalso
    have f1 : x.1 ∈ (wps.map Prod.fst).filter (fun r => termSat (T r) x.1) :=
      List.mem_filter.mpr ⟨hxsup, hself⟩
    have f2 : q ∈ (wps.map Prod.fst).filter (fun r => termSat (T r) x.1) :=
      List.mem_filter.mpr ⟨hq, hcover⟩
    have h2 := two_le_of_mem_of_ne q x.1
      ((wps.map Prod.fst).filter (fun r => termSat (T r) x.1)) f2 f1
      (fun hc => hne hc.symm)
    have hle := hanti x.1 hxsup
    omega

/-! ### the budget helpers — the unpaid-promotion lemma -/

/-- The demoted-load vanishing helper: if every demoted entry's weight is 0,
no cube carries demoted mass. -/
theorem demotedLoadOn_zero_of_weight_zero (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat))
    (h : ∀ x ∈ wps, demote.contains x.1 = true → x.2 = 0) :
    demotedLoadOn demote t wps = 0 := by
  unfold demotedLoadOn
  refine foldl_zero_of_zero _ wps ?_
  intro y hy
  cases hc : (termSat t y.1 && demote.contains y.1) with
  | false => rfl
  | true => exact h y hy (Bool.and_eq_true_iff.mp hc).2

/-- **THE UNPAID-PROMOTION LEMMA** (the budget core under the anti-multiplicity
premise): every promotion is unpaid. The collapse (`antiMult_lone`) forbids
any demoted point from riding a promoted point's chosen tight cube (the
owner is promoted, hence not demoted, by the class disjointness), so the
demoted load on that tight cube is 0; the per-cube tight-cube budgets (§6's
sub-lemma (b)) then force the rise to zero — strictly on the p-covering
cubes (+1), non-strictly on the rest. -/
theorem antiMult_rise_zero (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (T : List Bool → List Lit)
    (hcap : 1 ≤ cap)
    (hchoice : tightChoiceOf T off wps cap)
    (hanti : antiMultCount T wps)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (x : List Bool × Nat) (hx : x ∈ wps) :
    promotedPartAt promote x = 0 := by
  by_cases hp0 : promotedPartAt promote x = 0
  · exact hp0
  · exfalso
    have hxsup : x.1 ∈ wps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨hadm, hcvx, hl⟩ := hchoice x.1 hxsup
    have hpos : 0 < promotedPartAt promote x := by omega
    obtain ⟨dp, hdp⟩ : ∃ dp, promote.lookup x.1 = some dp := by
      unfold promotedPartAt at hpos
      cases hlk : promote.lookup x.1 with
      | none => rw [hlk] at hpos; simp at hpos
      | some dp' => exact ⟨dp', rfl⟩
    have hnotdem : demote.contains x.1 = false := by
      cases hbc : demote.contains x.1 with
      | false => rfl
      | true => exact absurd ⟨hbc, dp, hdp⟩ (hdisj x hx)
    have hdem0 : demotedLoadOn demote (T x.1) wps = 0 := by
      unfold demotedLoadOn
      refine foldl_zero_of_zero _ wps ?_
      intro y hy
      cases hc : (termSat (T x.1) y.1 && demote.contains y.1) with
      | false => rfl
      | true =>
        have hcy : demote.contains y.1 = true := (Bool.and_eq_true_iff.mp hc).2
        have hty : termSat (T x.1) y.1 = false := by
          cases hno : termSat (T x.1) y.1 with
          | false => rfl
          | true =>
            have hy1 : y.1 = x.1 :=
              antiMult_lone T off wps cap hchoice hanti y hy x.1 hxsup hno
            rw [hy1] at hcy
            rw [hcy] at hnotdem
            exact absurd hnotdem (by decide)
        -- hc and hty are contradictory (the and's first conjunct is false)
        rw [hty] at hc
        exact absurd hc (by simp)
    have hprog : promotedPartAt promote x ≤ promotedLoadOn promote (T x.1) wps :=
      promotedLoadOn_ge promote (T x.1) wps x hx hcvx
    cases hp : termSat (T x.1) p with
    | true =>
      have hb := tight_cube_budget_cov (T x.1) wps demote promote cap hcap hdisj hl
        (hcov (T x.1) hadm hp)
      omega
    | false =>
      have hb := tight_cube_budget_nocov (T x.1) wps demote promote cap hdisj hl
        (hslack (T x.1) hadm hp)
      omega

/-! ### the first candidate, rejected — the weight form, kernel-checked -/

/-- THE FIRST CANDIDATE (rejected): the demote-class multiplicity-vs-weight
form — a demoted point's tight-cube multiplicity among the PROMOTED support
entries is bounded by its own weight. This binds the multiplicity count, not
the charge, and §7's falsifier survives it (`stall_failure_weightBound_refuted`
below). -/
def antiMultWeightBound (T : List Bool → List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) : Prop :=
  ∀ d ∈ wps, demote.contains d.1 = true →
    (wps.filter (fun e =>
        decide (0 < promotedPartAt promote e) && termSat (T e.1) d.1)).length ≤ d.2

/-- The weight form, packaged with the tight choice. -/
def stallWeightBoundHyp (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat)
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) : Prop :=
  ∃ T : List Bool → List Lit,
    tightChoiceOf T off wps cap ∧ antiMultWeightBound T wps demote promote

/-- **THE §6½ EXCLUSION by the weight form**: the §6½ falsifier violates it —
the demoted 0111's promoted-multiplicity is 2 > 1 = its weight (every tight
cube of 0011 and of 0101 covers 0111, `fd_cube_Z1`/`fd_cube_Z2`). -/
theorem fdNoWeightBound : ¬ ∃ T : List Bool → List Lit,
    tightChoiceOf T ceOff fdWps 2 ∧ antiMultWeightBound T fdWps fdDemote fdPromote := by
  rintro ⟨T, hchoice, hwb⟩
  have hΛ1 : termSat (T ceZ1) fdZ3 = true := by
    obtain ⟨ha, hcv, hl⟩ := hchoice ceZ1 (by simp [fdWps])
    exact (fd_cube_Z1 (T ceZ1) ha hl hcv).2.2
  have hΛ2 : termSat (T ceZ2) fdZ3 = true := by
    obtain ⟨ha, hcv, hl⟩ := hchoice ceZ2 (by simp [fdWps])
    exact (fd_cube_Z2 (T ceZ2) ha hl hcv).2.2
  have hp1 : 0 < promotedPartAt fdPromote (ceZ1, 1) := by decide
  have hp2 : 0 < promotedPartAt fdPromote (ceZ2, 1) := by decide
  have mZ1 : (ceZ1, 1) ∈ (fdWps.filter (fun e =>
      decide (0 < promotedPartAt fdPromote e) && termSat (T e.1) fdZ3)) :=
    List.mem_filter.mpr ⟨by simp [fdWps], by simp [hp1, hΛ1]⟩
  have mZ2 : (ceZ2, 1) ∈ (fdWps.filter (fun e =>
      decide (0 < promotedPartAt fdPromote e) && termSat (T e.1) fdZ3)) :=
    List.mem_filter.mpr ⟨by simp [fdWps], by simp [hp2, hΛ2]⟩
  have htwo := two_le_of_mem_of_ne (ceZ1, 1) (ceZ2, 1)
    (fdWps.filter (fun e =>
      decide (0 < promotedPartAt fdPromote e) && termSat (T e.1) fdZ3)) mZ1 mZ2 (by decide)
  have hle := hwb (fdZ3, 1) (by simp [fdWps]) (by decide)
  rw [show (fdZ3, 1).1 = fdZ3 from rfl] at hle
  omega

/-! #### the §7 instance's weight-form satisfaction (the insufficiency data) -/

/-- The headroom clause for the §7 falsifier, standalone (the headroom
sub-proof of `gwStallNeg`, banked as its own lemma for the weight-form
refutation's hypothesis list). -/
theorem gwCov : ∀ t : List Lit, admissible t ceOff = true → covers t ceP = true →
    loadW t (adjust gwWps [] gwDemote gwPromote) ≤ 4 - 1 := by
  intro t ht hcp
  simp only [covers] at hcp
  have hmem := termSat_off_false t ht
  rw [loadW_gwAdj t, ifZero t, fdZero3 t]
  have r1 : termSat t ceZ1 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceP ceO1 ceO1_mem interZ1P hc hcp hmem
  have r2 : termSat t ceZ2 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ2 ceP ceO1 ceO1_mem interZ2P hc hcp hmem
  have r3 : termSat t ceZ3 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ3 ceP ceO2 ceO2_mem interZ3P hc hcp hmem
  simp [r1, r2, r3]

/-- The slack clause for the §7 falsifier, standalone (the slack sub-proof of
`gwStallNeg`). -/
theorem gwSlack : ∀ t : List Lit, admissible t ceOff = true → covers t ceP = false →
    loadW t (adjust gwWps [] gwDemote gwPromote) ≤ 4 := by
  intro t ht _hnc
  have hmem := termSat_off_false t ht
  rw [loadW_gwAdj t, ifZero t, fdZero3 t]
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

/-- The class disjointness for the §7 falsifier, standalone. -/
theorem gwDisj : ∀ x ∈ gwWps,
    ¬ (gwDemote.contains x.1 = true ∧ ∃ dp, gwPromote.lookup x.1 = some dp) := by
  intro x hx
  simp [gwWps] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rintro ⟨_, hdp⟩
    rw [gwLookupE] at hdp
    simp at hdp
  · rintro ⟨hc, _⟩
    exact absurd hc (by decide)
  · rintro ⟨hc, _⟩
    exact absurd hc (by decide)
  · rintro ⟨hc, _⟩
    exact absurd hc (by decide)
  · rintro ⟨_, hdp⟩
    rw [gwLookup3] at hdp
    simp at hdp

/-- The §7 instance's tight choice: E ↦ `*000`, 0011 ↦ `0*11`, 0101 ↦
`01*1`, 0110 ↦ `011*`, 0111 ↦ `0*11`. -/
def gwT : List Bool → List Lit := fun q =>
  if q = ceE then [Lit.any, Lit.zero, Lit.zero, Lit.zero]
  else if q = ceZ1 then [Lit.zero, Lit.any, Lit.one, Lit.one]
  else if q = ceZ2 then [Lit.zero, Lit.one, Lit.any, Lit.one]
  else if q = ceZ3 then [Lit.zero, Lit.one, Lit.one, Lit.any]
  else [Lit.zero, Lit.any, Lit.one, Lit.one]

/-- The tight choice is a full-CS choice (`tightChoiceOf`). -/
theorem gwT_choice : tightChoiceOf gwT ceOff gwWps 4 := by
  intro q hq
  simp [gwWps] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩

/-- The §7 instance SATISFIES the weight form: the demoted 1000's
promoted-multiplicity is 0 ≤ 4 and the demoted 0111's is 3 ≤ 3 — the bound
holds exactly where the task's check put it, and the escape pays anyway. -/
theorem gwWeightBound : antiMultWeightBound gwT gwWps gwDemote gwPromote := by
  intro d hd _hdem
  simp [gwWps] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

/-- **THE KERNEL-CHECKED INSUFFICIENCY of the weight form**: the §7 falsifier
satisfies EVERY hypothesis of the repaired soundness half — full CS included,
at the fractional rung 2·M = 20 = 4·(2·2+1) — plus the weight-form premise,
and its stall-condition still FAILS (`gwStallNeg`). The weight form binds
the multiplicity count, not the charge: at this instance the demotee 0111's
promoted-multiplicity is 3 = its weight, and the drop 3, single-counted in
D, serves three rise budgets of 3 (the charged sum 3·3 = 9 pays P = 9). Any
repair must bind the charge — §8's final form does. **No P vs NP claim.** -/
theorem stall_failure_weightBound_refuted :
    ∃ (off : List (List Bool)) (wps : List (List Bool × Nat)) (cap : Nat)
        (p : List Bool) (s : Nat) (demote : List (List Bool))
        (promote : List (List Bool × Nat)),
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
      (∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
        admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap) ∧
      (∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = true →
        loadW t (adjust wps [] demote promote) ≤ cap - 1) ∧
      (∀ t : List Lit, admissible t off = true → covers t p = false →
        loadW t (adjust wps [] demote promote) ≤ cap) ∧
      (∃ T : List Bool → List Lit,
        tightChoiceOf T off wps cap ∧ antiMultWeightBound T wps demote promote) ∧
      ¬ stallCond off wps cap p := by
  refine ⟨ceOff, gwWps, 4, ceP, 2, gwDemote, gwPromote, by norm_num, gwFeasible, ?_, gwFresh,
    gwWellFormed, gwCol, gwTight, gwFullCS, gwDisj, gwCov, gwSlack,
    ⟨gwT, gwT_choice, gwWeightBound⟩, gwStallNeg⟩
  · -- the fractional rung: 2·10 = 20 = 4·(2·2+1); the rw's own rfl closes
    rw [gwM]

/-! ### the exclusions — both falsifiers violate the anti-multiplicity premise -/

/-! #### THE §7 MULTIPLICITY CORE — the three-escape geometry, banked

An admissible cube of load 4 (= cap) covering an escape cannot cover 1000
(the load would be 5) and cannot cover a second escape (each escape pair
brackets an OFF point: 0011–0101 via 0001, 0011–0110 via 0010, 0101–0110 via
0100), so its only remaining weight is the DEMOTED 0111 (3) — every tight
cube of every escape covers 0111. -/

theorem gw_cube_Z1 (t : List Lit) (hadm : admissible t ceOff = true)
    (hL : loadW t gwWps = 4) (hsat : termSat t ceZ1 = true) :
    termSat t ceE = false ∧ termSat t ceZ2 = false ∧ termSat t ceZ3 = false ∧
      termSat t fdZ3 = true := by
  have hmem := termSat_off_false t hadm
  have hE : termSat t ceE = false := by
    cases hE' : termSat t ceE with
    | false => rfl
    | true =>
      rw [loadW_gw t, ite_true' hE', ite_true' hsat] at hL
      have b2 : (if termSat t ceZ2 then 1 else 0) ≤ 1 := by split <;> omega
      have b3 : (if termSat t ceZ3 then 1 else 0) ≤ 1 := by split <;> omega
      have b4 : (if termSat t fdZ3 then 3 else 0) ≤ 3 := by split <;> omega
      omega
  have hZ2 : termSat t ceZ2 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat hc hmem
  have hZ3 : termSat t ceZ3 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 hsat hc hmem
  have h4 : termSat t fdZ3 = true := by
    cases h4' : termSat t fdZ3 with
    | true => rfl
    | false =>
      rw [loadW_gw t, ite_false' hE, ite_true' hsat, ite_false' hZ2, ite_false' hZ3,
        ite_false' h4'] at hL
      exact absurd hL (by omega)
  exact ⟨hE, hZ2, hZ3, h4⟩

theorem gw_cube_Z2 (t : List Lit) (hadm : admissible t ceOff = true)
    (hL : loadW t gwWps = 4) (hsat : termSat t ceZ2 = true) :
    termSat t ceE = false ∧ termSat t ceZ1 = false ∧ termSat t ceZ3 = false ∧
      termSat t fdZ3 = true := by
  have hmem := termSat_off_false t hadm
  have hE : termSat t ceE = false := by
    cases hE' : termSat t ceE with
    | false => rfl
    | true =>
      rw [loadW_gw t, ite_true' hE', ite_true' hsat] at hL
      have b1 : (if termSat t ceZ1 then 1 else 0) ≤ 1 := by split <;> omega
      have b3 : (if termSat t ceZ3 then 1 else 0) ≤ 1 := by split <;> omega
      have b4 : (if termSat t fdZ3 then 3 else 0) ≤ 3 := by split <;> omega
      omega
  have hZ1 : termSat t ceZ1 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 hc hsat hmem
  have hZ3 : termSat t ceZ3 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 hsat hc hmem
  have h4 : termSat t fdZ3 = true := by
    cases h4' : termSat t fdZ3 with
    | true => rfl
    | false =>
      rw [loadW_gw t, ite_false' hE, ite_false' hZ1, ite_true' hsat, ite_false' hZ3,
        ite_false' h4'] at hL
      exact absurd hL (by omega)
  exact ⟨hE, hZ1, hZ3, h4⟩

theorem gw_cube_Z3 (t : List Lit) (hadm : admissible t ceOff = true)
    (hL : loadW t gwWps = 4) (hsat : termSat t ceZ3 = true) :
    termSat t ceE = false ∧ termSat t ceZ1 = false ∧ termSat t ceZ2 = false ∧
      termSat t fdZ3 = true := by
  have hmem := termSat_off_false t hadm
  have hE : termSat t ceE = false := by
    cases hE' : termSat t ceE with
    | false => rfl
    | true =>
      rw [loadW_gw t, ite_true' hE', ite_true' hsat] at hL
      have b1 : (if termSat t ceZ1 then 1 else 0) ≤ 1 := by split <;> omega
      have b2 : (if termSat t ceZ2 then 1 else 0) ≤ 1 := by split <;> omega
      have b4 : (if termSat t fdZ3 then 3 else 0) ≤ 3 := by split <;> omega
      omega
  have hZ1 : termSat t ceZ1 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ1 ceZ3 ceO2 ceO2_mem inter13 hc hsat hmem
  have hZ2 : termSat t ceZ2 = false :=
    false_of_ne_true fun hc => offHit_false t ceZ2 ceZ3 ceO3 ceO3_mem inter23 hc hsat hmem
  have h4 : termSat t fdZ3 = true := by
    cases h4' : termSat t fdZ3 with
    | true => rfl
    | false =>
      rw [loadW_gw t, ite_false' hE, ite_false' hZ1, ite_false' hZ2, ite_true' hsat,
        ite_false' h4'] at hL
      exact absurd hL (by omega)
  exact ⟨hE, hZ1, hZ2, h4⟩

/-- **THE §6½ EXCLUSION**: the §6½ falsifier violates the anti-multiplicity
premise (pairwise form) — the demoted 0111 lies in the chosen tight cubes of
BOTH promoted points 0011/0101 (reusing `fd_cube_Z1`/`fd_cube_Z2`). -/
theorem fdNoAntiMultPair : ¬ ∃ T : List Bool → List Lit,
    tightChoiceOf T ceOff fdWps 2 ∧ antiMultPair T fdWps := by
  rintro ⟨T, hchoice, hpair⟩
  have hΛ1 : termSat (T ceZ1) fdZ3 = true := by
    obtain ⟨ha, hcv, hl⟩ := hchoice ceZ1 (by simp [fdWps])
    exact (fd_cube_Z1 (T ceZ1) ha hl hcv).2.2
  have hΛ2 : termSat (T ceZ2) fdZ3 = true := by
    obtain ⟨ha, hcv, hl⟩ := hchoice ceZ2 (by simp [fdWps])
    exact (fd_cube_Z2 (T ceZ2) ha hl hcv).2.2
  have hne : ceZ1 = ceZ2 :=
    hpair fdZ3 ceZ1 ceZ2 (by simp [fdWps]) (by simp [fdWps]) (by simp [fdWps]) hΛ1 hΛ2
  exact absurd hne (by decide)

/-- **THE §6½ EXCLUSION** (count form, via the unconditional equivalence). -/
theorem fdNoAntiMult : ¬ stallAntiMultHyp ceOff fdWps 2 := by
  unfold stallAntiMultHyp
  rintro ⟨T, hchoice, hcount⟩
  exact fdNoAntiMultPair ⟨T, hchoice, antiMult_count_to_pair T fdWps hcount⟩

/-- **THE §7 EXCLUSION**: the §7 falsifier violates the anti-multiplicity
premise (pairwise form) — the demoted 0111 lies in the chosen tight cubes of
the promoted escapes (reusing `gw_cube_Z1`/`gw_cube_Z2`; the third escape's
`gw_cube_Z3` banks the same geometry). -/
theorem gwNoAntiMultPair : ¬ ∃ T : List Bool → List Lit,
    tightChoiceOf T ceOff gwWps 4 ∧ antiMultPair T gwWps := by
  rintro ⟨T, hchoice, hpair⟩
  have hΛ1 : termSat (T ceZ1) fdZ3 = true := by
    obtain ⟨ha, hcv, hl⟩ := hchoice ceZ1 (by simp [gwWps])
    exact (gw_cube_Z1 (T ceZ1) ha hl hcv).2.2.2
  have hΛ2 : termSat (T ceZ2) fdZ3 = true := by
    obtain ⟨ha, hcv, hl⟩ := hchoice ceZ2 (by simp [gwWps])
    exact (gw_cube_Z2 (T ceZ2) ha hl hcv).2.2.2
  have hne : ceZ1 = ceZ2 :=
    hpair fdZ3 ceZ1 ceZ2 (by simp [gwWps]) (by simp [gwWps]) (by simp [gwWps]) hΛ1 hΛ2
  exact absurd hne (by decide)

/-- **THE §7 EXCLUSION** (count form, via the unconditional equivalence). -/
theorem gwNoAntiMult : ¬ stallAntiMultHyp ceOff gwWps 4 := by
  unfold stallAntiMultHyp
  rintro ⟨T, hchoice, hcount⟩
  exact gwNoAntiMultPair ⟨T, hchoice, antiMult_count_to_pair T gwWps hcount⟩

/-! ### the theorem under the premise -/

/-- **B2's SOUNDNESS HALF, THIRD REPAIR** `stall_failure_explained_antiMult`
(proven, no sorry): at the fractional rung (the scaled mass ratio
2·M = cap·(2s+1)), with complementary slackness carried in FULL (hfullCS,
the §6 repair's premise) AND the anti-multiplicity capacity premise `hanti`
(§8's final form — the tight-cube multiplicity of every support point among
the support is ≤ 1; its choice subsumes hfullCS, `stallAntiMultHyp_fullCS`),
the stall-condition HOLDS.

The proof route (the NOW-CLEAN budget, closed): the collapse
(`antiMult_lone`) makes every chosen tight cube 1-pointed over the support,
so no demoted mass can ride any promoted tight cube; `antiMult_rise_zero`
then forces every promotion unpaid (rise ≤ 0 = its tight cube's demoted
load, strictly +1 on the p-covering ones), the mass-net clause
`demotedPartNat ≤ promotedPartNat` collapses to D = P = 0, every demoted
weight is 0, and the collision cube t* (from hcol + htight, load = cap) is
untouched by the adjustment — the witness's own headroom clause (≤ cap − 1)
then contradicts cap ≥ 1. Consumed: hcap, hcol, htight, hanti and the
witness's four clauses. Carried but unconsumed by this route (as at §6, the
parity note): hfeas, hfrac, hp, hwell, hfullCS. **No P vs NP claim.** -/
theorem stall_failure_explained_antiMult (off : List (List Bool)) (wps : List (List Bool × Nat))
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
      loadW t wps = cap)
    (hfullCS : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap)
    (hanti : stallAntiMultHyp off wps cap) :
    stallCond off wps cap p := by
  unfold stallCond
  intro hwit
  obtain ⟨demote, promote, hdisj, hnet, hcov, hslack⟩ := hwit
  obtain ⟨T, hchoice, hcount⟩ := hanti
  -- THE UNPAID-PROMOTION CORE
  have hrise0 : ∀ x ∈ wps, promotedPartAt promote x = 0 := fun x hx =>
    antiMult_rise_zero off wps cap p demote promote T hcap hchoice hcount hdisj hcov hslack
      x hx
  have hPN : promotedPartNat promote wps
      = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 := rfl
  have hP0 : promotedPartNat promote wps = 0 := by
    rw [hPN]
    exact foldl_zero_of_zero _ wps (fun y hy => hrise0 y hy)
  have hD0 : demotedPartNat demote wps = 0 := by omega
  -- every demoted entry's weight is zero
  have hDN : demotedPartNat demote wps
      = wps.foldl (fun acc x => acc + demotedPartAt demote x) 0 := rfl
  have hdemw0 : ∀ x ∈ wps, demote.contains x.1 = true → x.2 = 0 := by
    intro x hx hc
    have h1 : demotedPartAt demote x ≤ demotedPartNat demote wps := by
      rw [hDN]
      exact foldl_sum_single (fun y => demotedPartAt demote y) wps x hx
    rw [hD0] at h1
    have h2 : demotedPartAt demote x = 0 := by omega
    unfold demotedPartAt at h2
    rw [hc] at h2
    exact h2
  -- the collision cube is untouched by the adjustment
  obtain ⟨qcol, hqcolsup, tc, hcol3⟩ := hcol
  have h3 := hcol3
  simp only [collide, Bool.and_eq_true] at h3
  obtain ⟨⟨hadmc, hqcsat⟩, hpsat⟩ := h3
  have htc : loadW tc wps = cap := htight qcol hqcolsup tc hadmc hqcsat hpsat
  have hDload : demotedLoadOn demote tc wps = 0 :=
    demotedLoadOn_zero_of_weight_zero demote tc wps hdemw0
  have hPload : promotedLoadOn promote tc wps = 0 := by
    unfold promotedLoadOn
    refine foldl_zero_of_zero _ wps ?_
    intro y hy
    cases _hts : termSat tc y.1 with
    | false => rfl
    | true => exact hrise0 y hy
  have hadj := loadW_adjust_parts tc wps demote promote hdisj
  rw [hDload, hPload, htc] at hadj
  -- the witness's own headroom clause closes
  have hviol := hcov tc hadmc hpsat
  omega

/-! ## §9 — THE FRACTIONAL RUNGS' PAIRING PREMISE (the stall-side's FINAL
premise form; the fractional case CLOSED — and the closure EXPOSES the
premise as VACUOUS at the fractional rungs)

§8 closed the soundness half under the anti-multiplicity premise
(`stall_failure_explained_antiMult`), and its header left the data question
open: at the fractional rungs the pairing-cube geometry is 2-pointed, so the
anti-mult choice (a partition into singleton tight cubes) does not exist.
THE DATA (record/data/antimult_check.json, the one fractional rung
(12,10), ν* = 10.5): 3 of the 12 support points are half-weight and own NO
private tight cube; the tight-cube multiplicity histogram is
{1: 5816, 2: 272} — every tight cube covering a half-weight point carries
EXACTLY two half-weight points (half + half = cap = 1; a unit point would
overload it to 1.5, so the pairing cubes are half+half only). The
pairing-graph instrument (PvNP-Lean/runs/instruments/pairing_graph.py;
banked as record/data/pairing_graph_n12s10.json) banks the decisive
structure:

- THE PAIRING GRAPH G (the vertices = the 12 support points; the edges = the
  2-pointed tight cubes' support pairs): 3 edges, ALL among the three
  half-weight points — a TRIANGLE (one component of size 3; one independent
  cycle, E−V+C = 3−12+10 = 1). G is NOT a forest: the charge-tree premise
  FAILS as a graph datum.
- THE MULTIPLICITY PROFILE n(d): the 9 unit points have n = 0 (their tight
  cubes are all private — 1-pointed); the half-weight points have
  n = 224/96/224, each pairing with BOTH other half-points.
- THE CHOICE-LEVEL ENUMERATION (exhaustive): every tight cube covering a
  half-point is half+half, so ANY full-CS tight choice maps each half-point
  to a cube pairing it with exactly one OTHER half-point — a fixed-point-
  free self-map of a 3-element set, which ALWAYS carries a directed cycle.
  All 2 full-CS partner assignments are enumerated; both carry a directed
  3-cycle. THE PAIRING-FOREST PREMISE IS UNSATISFIABLE AT THIS RUNG,
  exhaustively.

§9 FORMALIZES the premise honestly in the two statable forms and closes the
fractional case by PROVING the premise self-refutes at EVERY fractional
rung (kernel-checked, in general — not just the banked rung):

- THE RANKING FORM `pairRank` (§9's hPairForest): the pairing relation
  d ~ d' := d' ∈ T(d) ∧ d' ≠ d admits a ranking r with r d' < r d along
  every edge — on a finite support the cleanest statable acyclicity form.
  The List-based no-cycle predicate `pairNoCycle` (the task's suggested
  shape: no cycle d1 ~ d2 ~ … ~ dk ~ d1 with all distinct) is stated
  alongside; `pairRank_noCycle` banks ranking → no-cycle.
- **THE FLATNESS THEOREM `pairRank_flat`**: under the pairing premise the
  support is FLAT — every positive weight equals cap. The route: a positive
  sub-cap entry e (0 < w(e) < cap) is PAIRING-OBLIGATED — its tight cube
  loads cap = w(e) + (the rest), so the rest is positive mass riding OTHER
  entries, and any such partner d has 0 < w(d) ≤ cap − w(e) < cap (a
  cap-weight partner would overload the cube: w(e) + w(d) ≤ the tight load
  = cap) — so the positive sub-cap entries are closed under the pairing,
  and a finite nonempty set closed under fixed-point-free edges carries a
  cycle: the RANK-MINIMAL obligated entry's partner has strictly smaller
  rank, contradicting the minimality. No choice function is needed — the
  minimality IS the forest's well-founded measure at work.
- **THE THEOREM `stall_failure_explained_pairing`** — the §8 hypothesis list
  with hAntiMult REPLACED by (hfullCS + hPairForest) — CLOSED, no sorry:
  the pairing premise forces the flat support (`pairRank_flat`), the flat
  mass is a cap-multiple (`dualMass_flat`: M = k·cap), and the fractional
  rung's parity (hfrac: 2·M = cap·(2s+1), 1 ≤ cap) forces 2·k = 2·s+1 —
  impossible. THE CLOSURE IS HONEST BUT EXPOSING: the hypothesis set is
  UNSATISFIABLE at every fractional rung — the pairing-forest premise, like
  the anti-mult premise (§8), cannot hold at a fractional rung, so the
  theorem is closed-but-vacuous THERE. This matches the banked data exactly
  (the directed 3-cycle among the three half-weight points at (12,10)).
  The one honest addition to the §8 hypothesis list is `hnd` (the support's
  Nodup — the same convention as §8's packaged count↔pair equivalence:
  duplicate support entries break the obligation's mass-gap accounting, and
  no falsifier instance has duplicates).
- THE CHARGE MACHINERY (banked for the NEXT premise): `pairLeaf_rise_zero`
  (the leaf lemma: a promoted entry whose chosen tight cube covers no
  demoted entry is unpaid — strictly +1 on the p-covering cubes) and
  `pairRank_charge_bound` (the per-node budget: rise + the p-unit ≤ the
  demoted mass riding the chosen cube). THE NAMED REMAINDER the pairing
  premise does NOT deliver: a demote-side multiplicity bound (the
  in-degree collapse) — the ranking says nothing about how many chosen
  cubes may cover ONE demoted point (the star regime), and without it the
  charge arithmetic terminates in the consistent regime D = P ∧ K = 0 (the
  same wall §8's weakening note hit). The next premise must bind the
  DEMOTE-SIDE charge.

THE WEAKENING NOTE: `stallAntiMultHyp_pairForest` shows the §8 premise
delivers the §9 premise (under the singleton collapse NO pairing edge
exists, so a constant ranking works) — formally a weakening, but at the
fractional rungs BOTH are vacuous (anti-mult by the (12,10)-shaped data;
pairing by `pairRank_flat` + the parity). **No P vs NP claim.** -/

/-! ### the pairing relation and the acyclicity premise -/

/-- THE PAIRING STEP: `d'` is `d`'s pairing partner under the full-CS
choice `T` — `T d` (d's chosen tight cube) covers `d'`, a DISTINCT support
point. -/
def pairStep (T : List Bool → List Lit) (wps : List (List Bool × Nat))
    (d d' : List Bool) : Prop :=
  d ∈ wps.map Prod.fst ∧ d' ∈ wps.map Prod.fst ∧ d ≠ d' ∧ termSat (T d) d' = true

/-- **THE PAIRING PREMISE — RANKING FORM** (§9's hPairForest): the pairing
relation's graph is ACYCLIC, formalized as a ranking strictly decreasing
along every pairing edge — on a finite support the cleanest statable
acyclicity form (the List-based no-cycle predicate `pairNoCycle` is stated
alongside; `pairRank_noCycle` banks ranking → no-cycle). -/
def pairRank (T : List Bool → List Lit) (wps : List (List Bool × Nat)) : Prop :=
  ∃ r : List Bool → Nat, ∀ d d' : List Bool, pairStep T wps d d' → r d' < r d

/-- **THE PAIRING-FOREST HYPOTHESIS** (the §9 packaged premise — the §8
hypothesis-slot's new occupant: a full-CS tight choice whose pairing graph
is acyclic). -/
def stallPairForestHyp (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) : Prop :=
  ∃ T : List Bool → List Lit, tightChoiceOf T off wps cap ∧ pairRank T wps

/-- THE WEAKENING, formally genuine: the §8 anti-multiplicity premise
delivers the §9 pairing-forest premise — under the singleton collapse NO
pairing edge exists at all, so the constant ranking works. -/
theorem stallAntiMultHyp_pairForest (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (h : stallAntiMultHyp off wps cap) :
    stallPairForestHyp off wps cap := by
  obtain ⟨T, hchoice, hcount⟩ := h
  have hpair := antiMult_count_to_pair T wps hcount
  refine ⟨T, hchoice, ⟨fun _ => 0, ?_⟩⟩
  intro d d' ⟨hd, hd', hne, hsat⟩
  have hself : termSat (T d') d' = true := (hchoice d' hd').2.1
  exact absurd (hpair d' d d' hd' hd hd' hsat hself) hne

/-! ### the List-based no-cycle form (the task's suggested shape) -/

/-- The last element of a list (the cycle-form's wrap endpoint). -/
def lastOf : List (List Bool) → List Bool
  | [] => []
  | [b] => b
  | _ :: b :: rest => lastOf (b :: rest)

theorem lastOf_singleton (b : List Bool) : lastOf [b] = b := rfl

theorem lastOf_cons_cons (a b : List Bool) (rest : List (List Bool)) :
    lastOf (a :: b :: rest) = lastOf (b :: rest) := rfl

theorem lastOf_mem : ∀ (l : List (List Bool)) (b : List Bool),
    lastOf (b :: l) ∈ b :: l := by
  intro l
  induction l with
  | nil => intro b; rw [lastOf_singleton]; exact List.mem_cons_self
  | cons d tl ih =>
    intro b
    rw [lastOf_cons_cons]
    exact List.mem_cons_of_mem b (ih d)

theorem lastOf_cons_ne (a : List Bool) (l : List (List Bool)) (h : l ≠ []) :
    lastOf (a :: l) = lastOf l := by
  cases l with
  | nil => exact absurd rfl h
  | cons d tl => rw [lastOf_cons_cons]

/-- The chain predicate: `c → l[0] → l[1] → …` — each step covered by the
current node's chosen cube. -/
def pairChainTo (T : List Bool → List Lit) (c : List Bool) :
    List (List Bool) → Prop
  | [] => True
  | d :: tl => termSat (T c) d = true ∧ pairChainTo T d tl

/-- The full chain out of `a` through `l` (the empty chain is False — a
cycle always has ≥ 2 distinct nodes, the wrap's ≠ closing it). -/
def pairChain (T : List Bool → List Lit) (a : List Bool) (l : List (List Bool)) :
    Prop :=
  match l with
  | [] => False
  | b :: rest => termSat (T a) b = true ∧ pairChainTo T b rest

/-- **THE LIST-CYCLE FORM**: a directed pairing cycle over the support —
distinct nodes `a, l[0], …, lastOf l`, chained `a → l[0] → … → lastOf l`,
wrapped `lastOf l → a`, with `lastOf l ≠ a`. -/
def IsPairCycle (T : List Bool → List Lit) (wps : List (List Bool × Nat))
    (a : List Bool) (l : List (List Bool)) : Prop :=
  a ∈ wps.map Prod.fst ∧ (∀ d ∈ l, d ∈ wps.map Prod.fst) ∧ (a :: l).Nodup ∧
    pairChain T a l ∧ termSat (T (lastOf l)) a = true ∧ lastOf l ≠ a

/-- **THE PAIRING PREMISE — NO-CYCLE FORM**: no directed pairing cycle over
the support. -/
def pairNoCycle (T : List Bool → List Lit) (wps : List (List Bool × Nat)) : Prop :=
  ∀ a l, ¬ IsPairCycle T wps a l

/-- THE RANKING'S DESCENT along a chain (the forest's well-founded measure
at work). -/
theorem pairChainTo_rank_desc (T : List Bool → List Lit)
    (wps : List (List Bool × Nat)) {r : List Bool → Nat}
    (hr : ∀ d d' : List Bool, pairStep T wps d d' → r d' < r d) :
    ∀ c : List Bool, c ∈ wps.map Prod.fst →
      ∀ l : List (List Bool), (∀ e ∈ l, e ∈ wps.map Prod.fst) → l.Nodup → c ∉ l →
        pairChainTo T c l → l ≠ [] → r (lastOf (c :: l)) < r c := by
  intro c hc l
  induction l generalizing c with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons d tl ih =>
    intro hmem hnd hne hchain _
    simp only [pairChainTo] at hchain
    obtain ⟨hsat, hrest⟩ := hchain
    have hmemd : d ∈ wps.map Prod.fst := hmem d (List.mem_cons_self)
    have hcd : c ≠ d := by
      intro hcc
      apply hne
      rw [hcc]
      exact List.mem_cons_self
    have hstep : r d < r c := hr c d ⟨hc, hmemd, hcd, hsat⟩
    cases tl with
    | nil =>
      rw [lastOf_cons_cons, lastOf_singleton]
      exact hstep
    | cons e tl' =>
      obtain ⟨hdnot, hndtl⟩ := List.nodup_cons.mp hnd
      have h1 : r (lastOf (d :: e :: tl')) < r d :=
        ih d hmemd (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hndtl hdnot hrest
          (List.cons_ne_nil e tl')
      rw [lastOf_cons_cons]
      omega

/-- THE RANKING'S DESCENT along a full chain. -/
theorem pairChain_rank_desc (T : List Bool → List Lit)
    (wps : List (List Bool × Nat)) {r : List Bool → Nat}
    (hr : ∀ d d' : List Bool, pairStep T wps d d' → r d' < r d) :
    ∀ a : List Bool, a ∈ wps.map Prod.fst →
      ∀ l : List (List Bool), (∀ e ∈ l, e ∈ wps.map Prod.fst) → (a :: l).Nodup →
        pairChain T a l → r (lastOf (a :: l)) < r a := by
  intro a ha l hmem hnd hchain
  cases l with
  | nil => simp [pairChain] at hchain
  | cons b rest =>
    simp only [pairChain] at hchain
    obtain ⟨hsat, hrest⟩ := hchain
    have hbmem : b ∈ wps.map Prod.fst := hmem b (List.mem_cons_self)
    have hab : a ≠ b := by
      intro hcc
      apply (List.nodup_cons.mp hnd).1
      rw [hcc]
      exact List.mem_cons_self
    have hstep : r b < r a := hr a b ⟨ha, hbmem, hab, hsat⟩
    by_cases hrest0 : rest = []
    · subst hrest0
      rw [lastOf_cons_cons, lastOf_singleton]
      exact hstep
    · obtain ⟨hbnot, hndrest⟩ := List.nodup_cons.mp hnd
      obtain ⟨hbnot2, hndrest2⟩ := List.nodup_cons.mp hndrest
      have h1 : r (lastOf (b :: rest)) < r b :=
        pairChainTo_rank_desc T wps hr b hbmem rest
          (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hndrest2 hbnot2 hrest hrest0
      rw [lastOf_cons_cons]
      omega

/-- **RANKING → NO-CYCLE** (the two premise forms connect). -/
theorem pairRank_noCycle (T : List Bool → List Lit) (wps : List (List Bool × Nat))
    (hrank : pairRank T wps) : pairNoCycle T wps := by
  obtain ⟨r, hr⟩ := hrank
  intro a l hcyc
  obtain ⟨ha, hmem, hnd, hchain, hwrap, hne⟩ := hcyc
  have hne0 : l ≠ [] := by
    cases l with
    | nil => simp [pairChain] at hchain
    | cons _ _ => exact List.cons_ne_nil _ _
  have hLO : lastOf (a :: l) = lastOf l := lastOf_cons_ne a l hne0
  have hA : r (lastOf l) < r a := by
    rw [← hLO]
    exact pairChain_rank_desc T wps hr a ha l hmem hnd hchain
  have hmemL : lastOf l ∈ a :: l := by
    rw [← hLO]
    exact lastOf_mem l a
  have hsupL : lastOf l ∈ wps.map Prod.fst := by
    rcases List.mem_cons.mp hmemL with h1 | h2
    · rw [h1]; exact ha
    · exact hmem (lastOf l) h2
  have hB : r a < r (lastOf l) :=
    hr (lastOf l) a ⟨hsupL, ha, hne, hwrap⟩
  omega

/-! ### the pairing-obligation structure — THE FLATNESS THEOREM -/

/-- The zero-contribution load: entries that are uncovered or weight-zero
contribute nothing. -/
theorem loadW_zero_of_others (t : List Lit) (wps : List (List Bool × Nat))
    (h : ∀ y ∈ wps, termSat t y.1 = false ∨ y.2 = 0) : loadW t wps = 0 := by
  unfold loadW
  refine foldl_zero_of_zero _ wps ?_
  intro y hy
  cases ht : termSat t y.1 with
  | false => simp
  | true =>
    have hy0 : y.2 = 0 := by
      rcases h y hy with h1 | h2
      · exact absurd h1 (by simp [ht])
      · exact h2
    simp [hy0]

/-- The load isolates a single entry: on a Nodup-points support, when no
other entry is covered with positive weight, the load is just that entry's
own contribution. -/
theorem loadW_single_of_others_zero (t : List Lit) (wps : List (List Bool × Nat))
    (e : List Bool × Nat) (he : e ∈ wps) (hnd : (wps.map Prod.fst).Nodup)
    (h : ∀ y ∈ wps, y = e ∨ termSat t y.1 = false ∨ y.2 = 0) :
    loadW t wps = (if termSat t e.1 then e.2 else 0) := by
  induction wps with
  | nil => exact absurd he (by simp)
  | cons z tl ih =>
    by_cases hze : z = e
    · subst hze
      -- no other entry shares the point (Nodup), so all of tl contributes 0
      have hpt : ∀ y ∈ tl, y.1 ≠ z.1 := by
        intro y hy hc
        exact (List.nodup_cons.mp hnd).1
          (by rw [← hc]; exact List.mem_map_of_mem (f := Prod.fst) hy)
      have h0 : loadW t tl = 0 := by
        refine loadW_zero_of_others t tl ?_
        intro y hy
        rcases h y (List.mem_cons_of_mem _ hy) with h1 | h2 | h3
        · have hyy : y.1 = z.1 := by rw [h1]
          exact absurd hyy (hpt y hy)
        · exact Or.inl h2
        · exact Or.inr h3
      rw [loadW_cons t z tl, h0]
      omega
    · have hz0 : (if termSat t z.1 then z.2 else 0) = 0 := by
        rcases h z (List.mem_cons_self) with h1 | h2 | h3
        · exact absurd h1 hze
        · simp [h2]
        · cases ht : termSat t z.1 with
          | false => simp
          | true => simp [h3]
      have hem : e ∈ tl := by
        rcases List.mem_cons.mp he with h1 | h2
        · exact absurd h1.symm hze
        · exact h2
      have hndtl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have h' : ∀ y ∈ tl, y = e ∨ termSat t y.1 = false ∨ y.2 = 0 :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [loadW_cons t z tl, hz0, Nat.zero_add]
      exact ih hem hndtl h'

/-- THE OTHER-MASS EXTRACTION: a covered entry whose weight falls short of
its cube's load forces another covered positive-weight entry. -/
theorem exists_other_covered_pos (t : List Lit) (wps : List (List Bool × Nat))
    (e : List Bool × Nat) (he : e ∈ wps) (hnd : (wps.map Prod.fst).Nodup)
    (hsat : termSat t e.1 = true) (hlt : e.2 < loadW t wps) :
    ∃ y, y ∈ wps ∧ y ≠ e ∧ termSat t y.1 = true ∧ 0 < y.2 := by
  by_contra hNo
  have hdisj : ∀ y ∈ wps, y = e ∨ termSat t y.1 = false ∨ y.2 = 0 := by
    intro y hy
    by_cases h1 : y = e
    · exact Or.inl h1
    · by_cases h2 : termSat t y.1 = true
      · by_cases h3 : 0 < y.2
        · exact absurd ⟨y, hy, h1, h2, h3⟩ hNo
        · have hy0 : y.2 = 0 := by omega
          exact Or.inr (Or.inr hy0)
      · cases hb : termSat t y.1 with
        | false => exact Or.inr (Or.inl rfl)
        | true => exact absurd hb h2
  have h1 := loadW_single_of_others_zero t wps e he hnd hdisj
  simp only [hsat, ite_true] at h1
  rw [h1] at hlt
  omega

/-- THE FINITE MINIMUM: a nonempty list's entries admit a rank-minimal one
(the forest's well-founded measure, constructively). -/
theorem exists_min_rank {α : Type} (f : α → Nat) :
    ∀ l : List α, l ≠ [] → ∃ m, m ∈ l ∧ ∀ y ∈ l, f m ≤ f y := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _
    by_cases htl : tl = []
    · subst htl
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h2
      · exact Nat.le_refl _
      · exact absurd h2 (by simp)
    · obtain ⟨m, hm, hmin⟩ := ih htl
      by_cases hle : f a ≤ f m
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h2
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin y h2)
      · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h2
        · omega
        · exact hmin y h2

/-- A Nodup image separates distinct members (the support's
no-duplicate-points convention at work). -/
theorem ne_of_nodup_map {α : Type} {β : Type} [DecidableEq β] (f : α → β) :
    ∀ l : List α, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → f a ≠ f b := by
  intro l
  induction l with
  | nil => intro _ a ha; exact absurd ha (by simp)
  | cons z tl ih =>
    intro hnd a ha b hb hab
    have hndtl : (tl.map f).Nodup := (List.nodup_cons.mp hnd).2
    have hznot : f z ∉ tl.map f := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp ha with ha' | hatl <;>
      rcases List.mem_cons.mp hb with hb' | hbtl
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']
      intro hEq
      have hzm : f z ∈ tl.map f := by
        rw [hEq]; exact List.mem_map_of_mem (f := f) hbtl
      exact absurd hzm hznot
    · rw [hb']
      intro hEq
      have hzm : f z ∈ tl.map f := by
        rw [← hEq]; exact List.mem_map_of_mem (f := f) hatl
      exact absurd hzm hznot
    · exact ih hndtl a hatl b hbtl hab

/-- **THE FLATNESS THEOREM**: the pairing-forest premise forces a flat
support — every POSITIVE weight equals the cap. The route: a positive
sub-cap entry is pairing-obligated (its tight cube's load cap = its own
weight + positive mass riding OTHER entries, and each such partner's weight
is again positive sub-cap — a cap-weight partner would overload the cube:
w(e) + w(d) ≤ the tight load = cap), so the positive sub-cap entries are
closed under the pairing; a finite nonempty set closed under fixed-point-
free edges carries a cycle, and the RANK-MINIMAL obligated entry's partner
has strictly smaller rank — contradicting the minimality. -/
theorem pairRank_flat (T : List Bool → List Lit) (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat)
    (hchoice : tightChoiceOf T off wps cap)
    (hnd : (wps.map Prod.fst).Nodup)
    (hrank : pairRank T wps) :
    ∀ x ∈ wps, 0 < x.2 → x.2 = cap := by
  obtain ⟨r, hr⟩ := hrank
  intro x hx hpos
  by_contra hne
  have hxsup : x.1 ∈ wps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
  obtain ⟨hadm, hcvx, hl⟩ := hchoice x.1 hxsup
  have hcvx' : termSat (T x.1) x.1 = true := hcvx
  have hxle : x.2 ≤ loadW (T x.1) wps := by
    have h1 := foldl_sum_single (fun y => if termSat (T x.1) y.1 then y.2 else 0) wps x hx
    rw [hcvx'] at h1
    exact h1
  have hxlt : x.2 < cap := by omega
  -- the obligated set: the positive sub-cap entries
  set S : List (List Bool × Nat) :=
    wps.filter (fun e => decide (0 < e.2 ∧ e.2 < cap)) with hSdef
  have hSmem : ∀ e ∈ S, e ∈ wps ∧ 0 < e.2 ∧ e.2 < cap := by
    intro e he
    obtain ⟨hem, hdec⟩ := List.mem_filter.mp he
    exact ⟨hem, by simpa using hdec⟩
  have hxS : x ∈ S := List.mem_filter.mpr ⟨hx, by simp [hxlt, hpos]⟩
  obtain ⟨e0, he0S, he0min⟩ := exists_min_rank (fun e => r e.1) S
    (fun hnil => by rw [hnil] at hxS; simp at hxS)
  obtain ⟨he0, he0pos, he0lt⟩ := hSmem e0 he0S
  have he0sup : e0.1 ∈ wps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) he0
  obtain ⟨hadm0, hcv0, hl0⟩ := hchoice e0.1 he0sup
  have hcv0' : termSat (T e0.1) e0.1 = true := hcv0
  -- the obligation: another covered positive entry, again positive sub-cap
  obtain ⟨y, hy, hyne, hysat, hypos⟩ :=
    exists_other_covered_pos (T e0.1) wps e0 he0 hnd hcv0' (by rw [hl0]; omega)
  have htwo : (if termSat (T e0.1) e0.1 then e0.2 else 0)
      + (if termSat (T e0.1) y.1 then y.2 else 0) ≤ loadW (T e0.1) wps := by
    unfold loadW
    exact foldl_sum_two (fun z => if termSat (T e0.1) z.1 then z.2 else 0) wps e0 y he0 hy
      (fun hc => hyne hc.symm)
  have hy2lt : y.2 < cap := by
    have h1 : (if termSat (T e0.1) e0.1 then e0.2 else 0) = e0.2 := by simp [hcv0']
    have h2 : (if termSat (T e0.1) y.1 then y.2 else 0) = y.2 := by simp [hysat]
    rw [h1, h2] at htwo
    omega
  have hyS : y ∈ S := List.mem_filter.mpr ⟨hy, by simp [hy2lt, hypos]⟩
  have hy1ne : e0.1 ≠ y.1 :=
    ne_of_nodup_map Prod.fst wps hnd e0 he0 y hy (fun hc => hyne hc.symm)
  -- the partner has strictly smaller rank, contradicting the minimality
  have hstep : r y.1 < r e0.1 :=
    hr e0.1 y.1 ⟨he0sup, List.mem_map_of_mem (f := Prod.fst) hy, hy1ne, hysat⟩
  have hmin : r e0.1 ≤ r y.1 := he0min y hyS
  omega

/-- THE FLAT MASS: a flat support's mass is a cap-multiple. -/
theorem dualMass_flat (wps : List (List Bool × Nat)) (cap : Nat)
    (h : ∀ x ∈ wps, 0 < x.2 → x.2 = cap) :
    dualMass wps = cap * (wps.filter (fun x => decide (0 < x.2))).length := by
  induction wps with
  | nil => simp [dualMass]
  | cons z tl ih =>
    by_cases hz : 0 < z.2
    · have hzc : z.2 = cap := h z (List.mem_cons_self) hz
      have hlen : ((z :: tl).filter (fun x => decide (0 < x.2))).length
          = (tl.filter (fun x => decide (0 < x.2))).length + 1 := by
        simp [hz]
      have hd : dualMass (z :: tl) = z.2 + dualMass tl := by
        unfold dualMass
        rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + z.2)]
        simp
      rw [hd, hzc, hlen, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      ring
    · have hz0 : z.2 = 0 := by omega
      have hlen : ((z :: tl).filter (fun x => decide (0 < x.2))).length
          = (tl.filter (fun x => decide (0 < x.2))).length := by
        simp [hz]
      have hd : dualMass (z :: tl) = z.2 + dualMass tl := by
        unfold dualMass
        rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + z.2)]
        simp
      rw [hd, hz0, hlen, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      ring

/-! ### the theorem under the pairing premise -/

/-- **B2's SOUNDNESS HALF, FOURTH REPAIR** `stall_failure_explained_pairing`
(proven, no sorry): at the fractional rung (the scaled mass ratio
2·M = cap·(2s+1)), with complementary slackness carried in FULL (hfullCS)
AND the pairing-forest premise `hpair` (§9's final form — the full-CS tight
choice T whose pairing relation d ~ d' := d' ∈ T(d), d' ≠ d admits an
acyclic graph), plus the support's Nodup (the same convention as §8's
packaged count↔pair equivalence — duplicate support entries break the
obligation's mass-gap accounting, and no falsifier instance has
duplicates), the stall-condition HOLDS.

THE CLOSURE IS HONEST BUT EXPOSING: the route is the FLATNESS THEOREM
(`pairRank_flat` — the pairing premise forces every positive support weight
to equal cap) + the FLAT-MASS parity (`dualMass_flat` — M = k·cap) + the
fractional rung's parity (hfrac: 2·M = cap·(2s+1) forces 2·k = 2·s+1,
impossible for 1 ≤ cap): the hypothesis set is UNSATISFIABLE at every
fractional rung, so the theorem holds vacuously there — the pairing-forest
premise, like the anti-mult premise (§8), cannot be the fractional rungs'
closing premise. This matches the banked data exactly
(record/data/pairing_graph_n12s10.json: the directed 3-cycle among the
three half-weight points at (12,10), exhaustively forced over all full-CS
partner assignments). THE NAMED REMAINDER for the NEXT premise: the charge
machinery (`pairLeaf_rise_zero`, `pairRank_charge_bound`) shows the missing
bind is a DEMOTE-SIDE multiplicity bound — the ranking says nothing about
how many chosen cubes may cover one demoted point (the star regime), and
without it the charge arithmetic terminates in the consistent regime
D = P ∧ K = 0 (§8's weakening-note wall). Consumed: hcap, hfrac, hnd,
hpair. Carried but unconsumed by this route: hfeas, hp, hwell, hcol,
htight, hfullCS, s. **No P vs NP claim.** -/
theorem stall_failure_explained_pairing (off : List (List Bool)) (wps : List (List Bool × Nat))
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
      loadW t wps = cap)
    (hfullCS : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap)
    (hnd : (wps.map Prod.fst).Nodup)
    (hpair : stallPairForestHyp off wps cap) :
    stallCond off wps cap p := by
  exfalso
  obtain ⟨T, hchoice, hrank⟩ := hpair
  have hflat := pairRank_flat T off wps cap hchoice hnd hrank
  have hmass : dualMass wps
      = cap * (wps.filter (fun x => decide (0 < x.2))).length :=
    dualMass_flat wps cap hflat
  -- the flat mass is a cap-multiple; the fractional rung's parity kills it
  have h6 : 2 * (cap * (wps.filter (fun x => decide (0 < x.2))).length)
      = cap * (2 * s + 1) := by
    rw [← hmass]
    exact hfrac
  have h7 : cap * (2 * (wps.filter (fun x => decide (0 < x.2))).length)
      = 2 * (cap * (wps.filter (fun x => decide (0 < x.2))).length) := by ring
  have h8 : cap * (2 * (wps.filter (fun x => decide (0 < x.2))).length)
      = cap * (2 * s + 1) := by rw [h7]; exact h6
  have h9 : 2 * (wps.filter (fun x => decide (0 < x.2))).length = 2 * s + 1 :=
    Nat.eq_of_mul_eq_mul_left hcap h8
  omega

/-! ### the charge machinery — banked for the NEXT premise -/

/-- **THE PAIRING LEAF LEMMA** (the charge argument's leaf step): a promoted
entry whose chosen tight cube covers no demoted entry is UNPAID — its rise
is bounded by the (vanishing) demoted load on its own chosen cube, strictly
+1 on the p-covering cubes (the per-cube budgets, §6's sub-lemma (b)). This
is `antiMult_rise_zero` with the §8 collapse weakened to a per-node
hypothesis: the pairing premise does NOT deliver it (the star regime:
several promoted points' chosen cubes may all cover one demoted point), so
the NEXT premise must bind the demote-side charge. -/
theorem pairLeaf_rise_zero (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (T : List Bool → List Lit)
    (hcap : 1 ≤ cap)
    (hchoice : tightChoiceOf T off wps cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (x : List Bool × Nat) (hx : x ∈ wps)
    (hLoneQ : ∀ y ∈ wps, termSat (T x.1) y.1 = true → demote.contains y.1 = false) :
    promotedPartAt promote x = 0 := by
  by_cases hp0 : promotedPartAt promote x = 0
  · exact hp0
  · exfalso
    have hxsup : x.1 ∈ wps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨hadm, hcvx, hl⟩ := hchoice x.1 hxsup
    have hpos : 0 < promotedPartAt promote x := by omega
    obtain ⟨dp, hdp⟩ : ∃ dp, promote.lookup x.1 = some dp := by
      unfold promotedPartAt at hpos
      cases hlk : promote.lookup x.1 with
      | none => rw [hlk] at hpos; simp at hpos
      | some dp' => exact ⟨dp', rfl⟩
    have hdem0 : demotedLoadOn demote (T x.1) wps = 0 := by
      unfold demotedLoadOn
      refine foldl_zero_of_zero _ wps ?_
      intro y hy
      cases hc : (termSat (T x.1) y.1 && demote.contains y.1) with
      | false => rfl
      | true =>
        have hty : termSat (T x.1) y.1 = true := (Bool.and_eq_true_iff.mp hc).1
        have hcy : demote.contains y.1 = false := hLoneQ y hy hty
        rw [hcy] at hc
        simp at hc
    have hprog : promotedPartAt promote x ≤ promotedLoadOn promote (T x.1) wps :=
      promotedLoadOn_ge promote (T x.1) wps x hx hcvx
    cases hp : termSat (T x.1) p with
    | true =>
      have hb := tight_cube_budget_cov (T x.1) wps demote promote cap hcap hdisj hl
        (hcov (T x.1) hadm hp)
      omega
    | false =>
      have hb := tight_cube_budget_nocov (T x.1) wps demote promote cap hdisj hl
        (hslack (T x.1) hadm hp)
      omega

/-- **THE PAIRING CHARGE BOUND** (the per-node budget): every support
entry's rise, plus the p-unit on its p-covering chosen cube, is bounded by
the demoted mass riding that cube — the charge tree's per-node inequality,
the decomposition's step (i) + (iii)'s workhorse (the forest's
well-founded measure is at work in `pairRank_flat`'s minimality argument). -/
theorem pairRank_charge_bound (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (T : List Bool → List Lit)
    (hcap : 1 ≤ cap)
    (hchoice : tightChoiceOf T off wps cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (x : List Bool × Nat) (hx : x ∈ wps) :
    promotedPartAt promote x + (if termSat (T x.1) p then 1 else 0)
      ≤ demotedLoadOn demote (T x.1) wps := by
  have hxsup : x.1 ∈ wps.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hx
  obtain ⟨hadm, hcvx, hl⟩ := hchoice x.1 hxsup
  have hprog : promotedPartAt promote x ≤ promotedLoadOn promote (T x.1) wps :=
    promotedLoadOn_ge promote (T x.1) wps x hx hcvx
  cases hp : termSat (T x.1) p with
  | true =>
    have hb := tight_cube_budget_cov (T x.1) wps demote promote cap hcap hdisj hl
      (hcov (T x.1) hadm hp)
    show promotedPartAt promote x + 1 ≤ demotedLoadOn demote (T x.1) wps
    omega
  | false =>
    have hb := tight_cube_budget_nocov (T x.1) wps demote promote cap hdisj hl
      (hslack (T x.1) hadm hp)
    show promotedPartAt promote x ≤ demotedLoadOn demote (T x.1) wps
    omega



/-! ## §10.0 — the LP layer's premise definitions (ℕ) -/

/-- **THE PACKING-OPTIMALITY PREMISE** (the formal proxy of "at the covering
LP's fractional optimum"): no feasible assignment list beats the dual's
mass. The quantifier is over ALL assignment lists (any point, any weight)
— the point-packing LP's optimality in its ℕ-list form. -/
def lpPackingOptimal (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) : Prop :=
  ∀ w' : List (List Bool × Nat),
    (∀ t : List Lit, admissible t off = true → loadW t w' ≤ cap) →
    dualMass w' ≤ dualMass wps

/-- **THE CHARGE CERTIFICATE** (the demote-side-normalized dual
certificate): a family of TIGHT admissible cubes whose Λ-function is
identically 1 on the support and whose p-covering weight is at least the
unit. The demote-side charge bound (Λ ≤ 1 on the demote class) is FREE
under Λ ≡ 1 — this normalization IS the certificate content the mass-net
consumes (`certificate_mass_net`). -/
def lpChargeCert (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (lam : List (List Lit × Nat)) : Prop :=
  (∀ pr ∈ lam, admissible pr.1 off = true ∧ loadW pr.1 wps = cap) ∧
  (∀ q : List Bool, q ∈ wps.map Prod.fst → wLambda lam q = 1) ∧
  (1 ≤ wPunit lam p)

/-! ### the weak-duality interchange (ℕ, proven) -/

theorem wsum_le_cap_total (lam : List (List Lit × Nat)) (cap : Nat)
    (f : List Lit → Nat)
    (hf : ∀ pr ∈ lam, f pr.1 ≤ cap) :
    wsum f lam ≤ cap * wTotal lam := by
  unfold wsum
  refine le_trans (foldl_sum_mono lam (fun pr => pr.2 * f pr.1)
      (fun pr => pr.2 * cap) (fun pr hmem => Nat.mul_le_mul_left _ (hf pr hmem))) ?_
  rw [foldl_sum_congr lam (fun pr => pr.2 * cap) (fun pr => cap * pr.2)
      (fun pr _ => Nat.mul_comm _ _), foldl_sum_scale cap (fun pr => pr.2) lam]
  rfl

/-- **THE WEAK-DUALITY BOUND** (the certificate CERTIFIES the optimum it
was extracted from — the duality's easy half): a support-closed feasible
assignment never beats the mass under the charge certificate. -/
theorem lpChargeCert_no_beat_within (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (lam : List (List Lit × Nat)) (hcert : lpChargeCert off wps cap p lam)
    (x : List (List Bool × Nat))
    (hxsup : ∀ e ∈ x, e.1 ∈ wps.map Prod.fst)
    (hxfeas : ∀ t : List Lit, admissible t off = true → loadW t x ≤ cap) :
    dualMass x ≤ dualMass wps := by
  obtain ⟨hsup, hlam, _⟩ := hcert
  have hΛx : ∀ e ∈ x, wLambda lam e.1 = 1 := fun e he =>
    hlam e.1 (hxsup e he)
  have h1 : dualMass x
      ≤ x.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0 := by
    unfold dualMass
    refine foldl_sum_mono x (fun e => e.2)
      (fun e => e.2 * wLambda lam e.1) ?_
    intro e he
    rw [hΛx e he]
    simp
  have h2 : x.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0
      = wsum (oldLoadOf x) lam := (wsum_loadW lam x).symm
  have h3 : wsum (oldLoadOf x) lam ≤ cap * wTotal lam := by
    refine wsum_le_cap_total lam cap (oldLoadOf x) ?_
    intro pr hmem
    exact hxfeas pr.1 (hsup pr hmem).1
  have h4 : cap * wTotal lam = dualMass wps := by
    have h4a : wsum (oldLoadOf wps) lam = cap * wTotal lam := by
      rw [wsum_congr (oldLoadOf wps) (constIntegrand cap) lam
          (fun pr hmem => (hsup pr hmem).2), wsum_const cap lam]
    have h4b : wsum (oldLoadOf wps) lam
        = wps.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0 :=
      wsum_loadW lam wps
    have h4c : wps.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0
        = wps.foldl (fun acc e => acc + e.2) 0 := by
      refine foldl_sum_congr wps (fun e => e.2 * wLambda lam e.1)
        (fun e => e.2) ?_
      intro e he
      have hq : e.1 ∈ wps.map Prod.fst :=
        List.mem_map_of_mem (f := Prod.fst) he
      rw [hlam e.1 hq]
      simp
    rw [← h4a, h4b, h4c]
    rfl
  calc dualMass x
      ≤ x.foldl (fun acc e => acc + e.2 * wLambda lam e.1) 0 := h1
    _ = wsum (oldLoadOf x) lam := h2
    _ ≤ cap * wTotal lam := h3
    _ = dualMass wps := h4

/-! ### the stall-side theorems (ℕ premises, proven) -/

/-- **B2's SOUNDNESS HALF, FIFTH REPAIR** `stall_failure_explained_lp`
(proven, no sorry): the §8 hypothesis list with `hanti` REPLACED by the
LP-optimality premise `hLPopt : lpPackingOptimal off wps cap` — the
formal proxy of "at the covering LP's fractional optimum". Route: the
optimum forces the measured stall (`hstall`: no feasible assignment
reaches M + 1), and `stall_from_no_full_gain` localizes it to the
stall-condition. THE FALSIFIER ANATOMY (§10.3, kernel-checked): all three
falsifier instances FAIL `lpPackingOptimal` — the premise is not
refuted by them. Consumed: hcap, hLPopt. Carried but unconsumed by this
route: hfeas, hfrac, hp, hwell, hcol, htight, hfullCS. The fractional
rung's parity (hfrac) is the data-side rung receipt: the optimality
premise subsumes the rung structure (at the optimum no unit gain exists,
whatever the parity); the parity's formal role in §9's route (flatness +
2k = 2s+1) is here replaced by the optimality directly.
**No P vs NP claim.** -/
theorem stall_failure_explained_lp (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool) (s : Nat)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hfrac : 2 * dualMass wps = cap * (2 * s + 1))
    (hp : p ∉ wps.map Prod.fst ∧ p ∉ off)
    (hwell : ∀ x ∈ wps, x.1 ∉ off)
    (hcol : ∃ q : List Bool, q ∈ wps.map Prod.fst ∧ ∃ t : List Lit,
      collide t off q p = true)
    (htight : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∀ t : List Lit,
      admissible t off = true → covers t q = true → covers t p = true →
      loadW t wps = cap)
    (hfullCS : ∀ q : List Bool, q ∈ wps.map Prod.fst → ∃ t : List Lit,
      admissible t off = true ∧ covers t q = true ∧ loadW t wps = cap)
    (hLPopt : lpPackingOptimal off wps cap) :
    stallCond off wps cap p := by
  refine stall_from_no_full_gain off wps cap p hcap ?_
  intro w' hw'
  have h1 := hLPopt w' hw'
  omega

/-- **THE CERTIFICATE ROUTE** `stall_failure_explained_lp_cert` (proven,
no sorry): the mass-net consumption (`certificate_mass_net`) is now
LEGALLY FED — the certificate's demote-side charge bound (Λ ≤ 1 on the
demote class) is free under the charge certificate's Λ ≡ 1
normalization, and the p-unit is the certificate's own content. -/
theorem stall_failure_explained_lp_cert (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hcert : ∃ lam : List (List Lit × Nat), lpChargeCert off wps cap p lam) :
    stallCond off wps cap p := by
  obtain ⟨lam, hsup, hlam, hpunit⟩ := hcert
  unfold stallCond
  rintro ⟨demote, promote, hdisj, hnet, hcov, hslack⟩
  have hprom : ∀ x ∈ wps, promotedPartAt promote x > 0 →
      1 ≤ wLambda lam x.1 := by
    intro x hx _
    have hq : x.1 ∈ wps.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) hx
    have hle := hlam x.1 hq
    omega
  have hdem : ∀ x ∈ wps, demote.contains x.1 = true →
      wLambda lam x.1 ≤ 1 := by
    intro x hx _
    have hq : x.1 ∈ wps.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) hx
    have hle := hlam x.1 hq
    omega
  have hmass := certificate_mass_net off wps cap p demote promote lam hcap
    hdisj hcov hslack hsup hprom hdem hpunit
  omega

/-! ## §10.1 — the ℚ-layer (the LP's honest quantifier) -/

/-- The ℚ-load of a cube over a ℚ-assignment list. -/
def loadQ (t : List Lit) (l : List (List Bool × ℚ)) : ℚ :=
  l.foldl (fun acc e => acc + (if termSat t e.1 then e.2 else 0)) 0

/-- The ℚ-mass of a ℚ-assignment list. -/
def dualMassQ (l : List (List Bool × ℚ)) : ℚ :=
  l.foldl (fun acc e => acc + e.2) 0

/-- **THE SIGNED ℚ-OPTIMALITY PREMISE** (the LP's honest quantifier, the
Farkas route's premise): no SIGNED ℚ-assignment supported on the support
∪ {p} stays feasible and beats the mass. This is the support∪{p}-closed
packing LP's optimality — the premise whose LP-duality certificate IS
the charge certificate (the demote-side normalization Λ ≡ 1 and the
p-unit come out of its Farkas separation). Note the quantifier scopes:
`lpPackingOptimal` (ℕ-lists, all points) and `lpQOptimal` (signed ℚ,
support∪{p}-closed) are independent proxies; neither implies the other,
and the falsifier instances fail BOTH (§10.3). -/
def lpQOptimal (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) : Prop :=
  ∀ l : List (List Bool × ℚ),
    (∀ e ∈ l, e.1 = p ∨ e.1 ∈ wps.map Prod.fst) →
    (∀ t : List Lit, admissible t off = true → loadQ t l ≤ (cap : ℚ)) →
    dualMassQ l ≤ ((dualMass wps : Nat) : ℚ)

/-! ### the ℚ-fold helpers -/

theorem qfoldl_start {α : Type} (k : α → ℚ) (l : List α) : ∀ a : ℚ,
    List.foldl (fun acc x => acc + k x) a l
      = a + List.foldl (fun acc x => acc + k x) 0 l := by
  intro a
  induction l generalizing a with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (a + k y), ih (0 + k y)]
    ring

theorem qfoldl_congr {α : Type} (l : List α) (k1 k2 : α → ℚ) : ∀ a : ℚ,
    (∀ x ∈ l, k1 x = k2 x) →
    List.foldl (fun acc x => acc + k1 x) a l
      = List.foldl (fun acc x => acc + k2 x) a l := by
  intro a
  induction l generalizing a with
  | nil => intro _; rfl
  | cons y tl ih =>
    intro h
    rw [List.foldl_cons, List.foldl_cons, h y (by simp),
      ih (a + k2 y) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem qfoldl_nonneg {α : Type} (k : α → ℚ) (l : List α)
    (h : ∀ x ∈ l, 0 ≤ k x) :
    0 ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, qfoldl_start k tl (0 + k y)]
    have h1 : 0 ≤ k y := h y (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem qfoldl_single {α : Type} (k : α → ℚ) : ∀ (l : List α) (a : α),
    a ∈ l → (∀ x ∈ l, 0 ≤ k x) →
    k a ≤ List.foldl (fun acc x => acc + k x) 0 l := by
  intro l
  induction l with
  | nil => intro a ha _; exact absurd ha (by simp)
  | cons y tl ih =>
    intro a ha hnn
    rcases List.mem_cons.mp ha with heq | htl
    · rw [heq, List.foldl_cons, qfoldl_start k tl (0 + k y)]
      have h1 : 0 ≤ List.foldl (fun acc x => acc + k x) 0 tl :=
        qfoldl_nonneg k tl (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have h2 : 0 ≤ k y := hnn y (by simp)
      linarith
    · rw [List.foldl_cons, qfoldl_start k tl (0 + k y)]
      have h1 := ih a htl (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
      have h2 : 0 ≤ k y := hnn y (by simp)
      linarith

theorem qfoldl_eq_zero_of_nonneg {α : Type} (k : α → ℚ) (l : List α)
    (hn : ∀ x ∈ l, 0 ≤ k x)
    (hsum : List.foldl (fun acc x => acc + k x) 0 l = 0) :
    ∀ x ∈ l, k x = 0 := by
  intro x hx
  have h1 := qfoldl_single k l x hx hn
  have h2 := hn x hx
  rw [hsum] at h1
  linarith

theorem qfoldl_add {α : Type} (f g : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + (f x + g x)) 0 l
      = List.foldl (fun acc x => acc + f x) 0 l
        + List.foldl (fun acc x => acc + g x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun x => f x + g x) tl (0 + (f y + g y)),
      qfoldl_start f tl (0 + f y), qfoldl_start g tl (0 + g y), ih]
    ring

theorem qfoldl_mono {α : Type} (l : List α) (k1 k2 : α → ℚ)
    (h : ∀ x ∈ l, k1 x ≤ k2 x) :
    List.foldl (fun acc x => acc + k1 x) 0 l
      ≤ List.foldl (fun acc x => acc + k2 x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      qfoldl_start k1 tl (0 + k1 y), qfoldl_start k2 tl (0 + k2 y)]
    have hy := h y (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem qfoldl_scale {α : Type} (c : ℚ) (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + c * k x) 0 l
      = c * List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun x => c * k x) tl (0 + c * k y),
      qfoldl_start k tl (0 + k y), ih]
    ring

theorem foldlNat_castQ {α : Type} (k : α → Nat) (l : List α) :
    (((l.foldl (fun acc x => acc + k x) 0 : Nat) : ℚ))
      = l.foldl (fun acc x => acc + (k x : ℚ)) 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have hnat : (y :: tl).foldl (fun acc x => acc + k x) 0
        = k y + tl.foldl (fun acc x => acc + k x) 0 := by
      rw [List.foldl_cons, foldl_gen k tl (0 + k y)]
      simp
    rw [hnat]
    push_cast
    rw [ih, List.foldl_cons,
      qfoldl_start (fun x => (k x : ℚ)) tl (0 + (k y : ℚ))]
    push_cast
    ring

theorem dualMass_cast (l : List (List Bool × Nat)) :
    (((dualMass l : Nat) : ℚ)) = l.foldl (fun acc e => acc + (e.2 : ℚ)) 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    have h : dualMass (y :: tl) = y.2 + dualMass tl := by
      unfold dualMass
      rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + y.2)]
      simp
    rw [h]
    push_cast
    rw [ih, List.foldl_cons,
      qfoldl_start (fun e => (e.2 : ℚ)) tl (0 + (y.2 : ℚ))]
    push_cast
    ring

theorem dualMass_cons_cast (y : List Bool × Nat) (tl : List (List Bool × Nat)) :
    (((dualMass (y :: tl) : Nat) : ℚ)) = (y.2 : ℚ) + ((dualMass tl : Nat) : ℚ) := by
  have h : dualMass (y :: tl) = y.2 + dualMass tl := by
    unfold dualMass
    rw [List.foldl_cons, foldl_gen (fun pr => pr.2) tl (0 + y.2)]
    simp
  rw [h]
  push_cast
  linarith

/-! ### the ℚ-list basics -/

theorem loadQ_cons (t : List Lit) (e : List Bool × ℚ) (tl : List (List Bool × ℚ)) :
    loadQ t (e :: tl) = (if termSat t e.1 then e.2 else 0) + loadQ t tl := by
  unfold loadQ
  rw [List.foldl_cons, qfoldl_start (fun e => (if termSat t e.1 then e.2 else 0)) tl
      (0 + (if termSat t e.1 then e.2 else 0))]
  simp

theorem dualMassQ_cons (e : List Bool × ℚ) (tl : List (List Bool × ℚ)) :
    dualMassQ (e :: tl) = e.2 + dualMassQ tl := by
  unfold dualMassQ
  rw [List.foldl_cons, qfoldl_start (fun e => e.2) tl (0 + e.2)]
  simp

theorem loadQ_single (t : List Lit) (e : List Bool × ℚ) :
    loadQ t [e] = (if termSat t e.1 then e.2 else 0) := by
  simp [loadQ]

theorem loadQ_single_true (t : List Lit) (e : List Bool × ℚ)
    (h : termSat t e.1 = true) : loadQ t [e] = e.2 := by
  rw [loadQ_single, h]
  first | rfl | simp

theorem loadQ_single_false (t : List Lit) (e : List Bool × ℚ)
    (h : termSat t e.1 = false) : loadQ t [e] = 0 := by
  rw [loadQ_single, h]
  first | rfl | simp

theorem loadQ_single_zero (t : List Lit) (e : List Bool × ℚ) (h : e.2 = 0) :
    loadQ t [e] = 0 := by
  rw [loadQ_single, h]
  split <;> rfl

theorem dualMassQ_single (e : List Bool × ℚ) : dualMassQ [e] = e.2 := by
  simp [dualMassQ]

theorem loadQ_append (t : List Lit) (l1 l2 : List (List Bool × ℚ)) :
    loadQ t (l1 ++ l2) = loadQ t l1 + loadQ t l2 := by
  induction l1 with
  | nil => simp [loadQ]
  | cons y tl ih =>
    rw [List.cons_append, loadQ_cons, loadQ_cons, ih]
    ring

theorem dualMassQ_append (l1 l2 : List (List Bool × ℚ)) :
    dualMassQ (l1 ++ l2) = dualMassQ l1 + dualMassQ l2 := by
  induction l1 with
  | nil => simp [dualMassQ]
  | cons y tl ih =>
    rw [List.cons_append, dualMassQ_cons, dualMassQ_cons, ih]
    ring

theorem loadQ_map_cast (t : List Lit) (l : List (List Bool × Nat)) :
    loadQ t (l.map (fun e => (e.1, (e.2 : ℚ)))) = ((loadW t l : Nat) : ℚ) := by
  induction l with
  | nil => simp [loadQ, loadW]
  | cons y tl ih =>
    have h1 : loadQ t ((y.1, (y.2 : ℚ)) :: tl.map (fun e => (e.1, (e.2 : ℚ))))
        = (if termSat t y.1 then (y.2 : ℚ) else 0)
          + loadQ t (tl.map (fun e => (e.1, (e.2 : ℚ)))) := by
      rw [loadQ_cons]
    rw [List.map_cons, h1, ih, loadW_cons t y tl]
    cases hb : termSat t y.1 with
    | false => simp
    | true => simp

theorem dualMassQ_map_cast (l : List (List Bool × Nat)) :
    dualMassQ (l.map (fun e => (e.1, (e.2 : ℚ)))) = (((dualMass l : Nat) : ℚ)) := by
  induction l with
  | nil => simp [dualMassQ, dualMass]
  | cons y tl ih =>
    have h1 : dualMassQ ((y.1, (y.2 : ℚ)) :: tl.map (fun e => (e.1, (e.2 : ℚ))))
        = (y.2 : ℚ) + dualMassQ (tl.map (fun e => (e.1, (e.2 : ℚ)))) := by
      rw [dualMassQ_cons]
    rw [List.map_cons, h1, ih, dualMass_cons_cast y tl]

/-! ### the ℚ-cube-family integrals and THE INTERCHANGE -/

/-- The ℚ-Λ-function: the total family weight landing on the point `v`. -/
def wLambdaQ (lamQ : List (List Lit × ℚ)) (v : List Bool) : ℚ :=
  lamQ.foldl (fun acc pr =>
    acc + pr.2 * (if termSat pr.1 v then (1 : ℚ) else 0)) 0

/-- The ℚ-family's total weight. -/
def wTotalQ (lamQ : List (List Lit × ℚ)) : ℚ :=
  lamQ.foldl (fun acc pr => acc + pr.2) 0

/-- The ℚ-family-integrated load over an ℕ-assignment list. -/
def wsumLoadQ (lamQ : List (List Lit × ℚ)) (l : List (List Bool × Nat)) : ℚ :=
  lamQ.foldl (fun acc pr => acc + pr.2 * (loadW pr.1 l : ℚ)) 0

/-- The ℚ-entry-fold with the Λ-coefficients. -/
def entryLamQ (lamQ : List (List Lit × ℚ)) (l : List (List Bool × Nat)) : ℚ :=
  l.foldl (fun acc e => acc + (e.2 : ℚ) * wLambdaQ lamQ e.1) 0

/-- **THE ℚ-INTERCHANGE** (the two folds commute; the ℚ-cousin of
`wsum_loadW`). -/
theorem interchangeQ (lamQ : List (List Lit × ℚ)) (l : List (List Bool × Nat)) :
    wsumLoadQ lamQ l = entryLamQ lamQ l := by
  induction l with
  | nil =>
    unfold wsumLoadQ entryLamQ
    rw [qfoldl_congr lamQ (fun pr => pr.2 * (loadW pr.1 [] : ℚ))
        (fun _ => (0 : ℚ)) 0 (fun pr _ => by simp [loadW])]
    simp
  | cons x tl ih =>
    have hload : ∀ t : List Lit, (loadW t (x :: tl) : ℚ)
        = (x.2 : ℚ) * (if termSat t x.1 then (1 : ℚ) else 0)
          + (loadW t tl : ℚ) := by
      intro t
      rw [loadW_cons t x tl]
      simp
    unfold wsumLoadQ entryLamQ at *
    rw [qfoldl_congr lamQ
        (fun pr => pr.2 * (loadW pr.1 (x :: tl) : ℚ))
        (fun pr => pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0))
          + pr.2 * (loadW pr.1 tl : ℚ)) 0
        (fun pr _ => by rw [hload pr.1]; ring)]
    rw [qfoldl_add
        (fun pr => pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0)))
        (fun pr => pr.2 * (loadW pr.1 tl : ℚ)) lamQ]
    have hscale : List.foldl
        (fun acc pr => acc + pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0))) 0 lamQ
        = (x.2 : ℚ) * wLambdaQ lamQ x.1 := by
      rw [qfoldl_congr lamQ
          (fun pr => pr.2 * ((x.2 : ℚ) * (if termSat pr.1 x.1 then (1 : ℚ) else 0)))
          (fun pr => (x.2 : ℚ) * (pr.2 * (if termSat pr.1 x.1 then (1 : ℚ) else 0))) 0
          (fun pr _ => mul_left_comm _ _ _),
        qfoldl_scale (x.2 : ℚ)
          (fun pr => pr.2 * (if termSat pr.1 x.1 then (1 : ℚ) else 0)) lamQ]
      rfl
    rw [hscale, ih]
    rw [List.foldl_cons,
      qfoldl_start (fun e => (e.2 : ℚ) * wLambdaQ lamQ e.1) tl
        (0 + (x.2 : ℚ) * wLambdaQ lamQ x.1)]
    ring

/-- The map-fold rearrangement (the ℚ-cousin of `fold_loadW_map`). -/
theorem entryLamQ_map (lamQ : List (List Lit × ℚ))
    (f : List Bool × Nat → List Bool × Nat) (l : List (List Bool × Nat)) :
    entryLamQ lamQ (l.map f)
      = l.foldl (fun acc x => acc + ((f x).2 : ℚ) * wLambdaQ lamQ (f x).1) 0 := by
  induction l with
  | nil => rfl
  | cons y tl ih =>
    unfold entryLamQ at *
    rw [List.map_cons, List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun e => (e.2 : ℚ) * wLambdaQ lamQ e.1) (tl.map f)
        (0 + ((f y).2 : ℚ) * wLambdaQ lamQ (f y).1),
      qfoldl_start (fun x => ((f x).2 : ℚ) * wLambdaQ lamQ (f x).1) tl
        (0 + ((f y).2 : ℚ) * wLambdaQ lamQ (f y).1), ih]

/-- **THE LIFTED PER-CUBE LOAD-CHANGE IDENTITY, ℚ-form** (the ℚ-cousin of
`wsum_adjust_parts`). -/
theorem wsumQ_adjust_parts (lamQ : List (List Lit × ℚ))
    (wps : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧
      ∃ dp, promote.lookup x.1 = some dp)) :
    wsumLoadQ lamQ (adjust wps [] demote promote)
      + wps.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0
      = wsumLoadQ lamQ wps
        + wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 := by
  have hmap : adjust wps [] demote promote
      = wps.map (adjustOne demote promote) ++ [] := rfl
  have h1 : wsumLoadQ lamQ (adjust wps [] demote promote)
      = wps.foldl (fun acc x =>
          acc + ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1) 0 := by
    rw [hmap, List.append_nil, interchangeQ, entryLamQ_map lamQ (adjustOne demote promote) wps]
    refine qfoldl_congr wps _ _ 0 ?_
    intro x _
    rw [adjustOne_point demote promote x]
  have h2 : wsumLoadQ lamQ wps
      = wps.foldl (fun acc x => acc + (x.2 : ℚ) * wLambdaQ lamQ x.1) 0 := by
    rw [interchangeQ]
    rfl
  rw [h1, h2]
  have hpt : ∀ x ∈ wps,
      ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1
        + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1
      = (x.2 : ℚ) * wLambdaQ lamQ x.1
        + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1 := by
    intro x hx
    have hid : (adjustOneNat demote promote x).2 + demotedPartAt demote x
        = x.2 + promotedPartAt promote x :=
      adjustOneNat_id demote promote x (hdisj x hx)
    rw [← adjustOne_eq_adjustOneNat] at hid
    have hc : ((adjustOne demote promote x).2 : ℚ) + (demotedPartAt demote x : ℚ)
        = (x.2 : ℚ) + (promotedPartAt promote x : ℚ) := by exact_mod_cast hid
    calc ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1
          + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1
        = (((adjustOne demote promote x).2 : ℚ)
            + (demotedPartAt demote x : ℚ)) * wLambdaQ lamQ x.1 := (add_mul _ _ _).symm
      _ = ((x.2 : ℚ) + (promotedPartAt promote x : ℚ)) * wLambdaQ lamQ x.1 := by rw [hc]
      _ = (x.2 : ℚ) * wLambdaQ lamQ x.1
          + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1 := add_mul _ _ _
  have eL : List.foldl (fun acc x => acc + (((adjustOne demote promote x).2 : ℚ)
          * wLambdaQ lamQ x.1 + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps
      = List.foldl (fun acc x => acc + ((adjustOne demote promote x).2 : ℚ)
          * wLambdaQ lamQ x.1) 0 wps
        + List.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0 wps :=
    qfoldl_add (fun x => ((adjustOne demote promote x).2 : ℚ) * wLambdaQ lamQ x.1)
      (fun x => (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) wps
  have eR : List.foldl (fun acc x => acc + ((x.2 : ℚ) * wLambdaQ lamQ x.1
          + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps
      = List.foldl (fun acc x => acc + (x.2 : ℚ) * wLambdaQ lamQ x.1) 0 wps
        + List.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 wps :=
    qfoldl_add (fun x => (x.2 : ℚ) * wLambdaQ lamQ x.1)
      (fun x => (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) wps
  have eC : List.foldl (fun acc x => acc + (((adjustOne demote promote x).2 : ℚ)
          * wLambdaQ lamQ x.1 + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps
      = List.foldl (fun acc x => acc + ((x.2 : ℚ) * wLambdaQ lamQ x.1
          + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1)) 0 wps :=
    qfoldl_congr wps _ _ 0 hpt
  rw [← eL, eC, ← eR]

/-! ### the ℚ-mass-net (certificate_mass_net's ℚ-cousin) -/

/-- **THE ℚ-MASS-NET** (`certificate_mass_net`'s ℚ-cousin, for the
ℚ-normalized certificate): the charge certificate's ℚ form (Λ ≡ 1 on the
support, every member tight where positive, the p-unit ≥ 1) plus the
witness's headroom/slack clauses force the strict mass-net failure
`promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps`. -/
theorem certificate_mass_netQ (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (lamQ : List (List Lit × ℚ))
    (hcap : 1 ≤ cap)
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧
      ∃ dp, promote.lookup x.1 = some dp))
    (hcov : ∀ t : List Lit, admissible t off = true → covers t p = true →
      loadW t (adjust wps [] demote promote) ≤ cap - 1)
    (hslack : ∀ t : List Lit, admissible t off = true → covers t p = false →
      loadW t (adjust wps [] demote promote) ≤ cap)
    (hsup : ∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true ∧
      (0 < pr.2 → loadW pr.1 wps = cap))
    (hlam : ∀ x ∈ wps, wLambdaQ lamQ x.1 = 1)
    (hpunit : 1 ≤ wLambdaQ lamQ p) :
    promotedPartNat promote wps + 1 ≤ demotedPartNat demote wps := by
  -- the per-cube budget (ℚ)
  have hpc : ∀ pr ∈ lamQ,
      pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
        + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) ≤ pr.2 * (cap : ℚ) := by
    intro pr hmem
    obtain ⟨hge, hadm, ht⟩ := hsup pr hmem
    by_cases hp : termSat pr.1 p = true
    · have hcl := hcov pr.1 hadm hp
      have h1 : (loadW pr.1 (adjust wps [] demote promote) : ℚ) + 1 ≤ (cap : ℚ) := by
        have h2' : loadW pr.1 (adjust wps [] demote promote) + 1 ≤ cap := by omega
        exact_mod_cast h2'
      have h2 : ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ) = 1 := by rw [hp]; simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hge
    · have hpf : termSat pr.1 p = false := by
        cases hb : termSat pr.1 p with
        | false => rfl
        | true => exact absurd hb hp
      have hsl := hslack pr.1 hadm hpf
      have h1 : (loadW pr.1 (adjust wps [] demote promote) : ℚ) ≤ (cap : ℚ) := by
        exact_mod_cast hsl
      have h2 : ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ) = 0 := by rw [hpf]; simp
      rw [h2, add_zero]
      exact mul_le_mul_of_nonneg_left h1 hge
  -- the folded budget: wsumLoadQ(adjust) + wLambdaQ(p) ≤ cap·wTotalQ
  have hA1 : List.foldl (fun acc pr =>
        acc + pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ
      = wsumLoadQ lamQ (adjust wps [] demote promote) + wLambdaQ lamQ p := by
    have e0 : List.foldl (fun acc pr =>
          acc + pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
            + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ
        = List.foldl (fun acc pr =>
            acc + (pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ)
              + pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ :=
      qfoldl_congr lamQ
        (fun pr => pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)))
        (fun pr => pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) 0
        (fun pr _ => mul_add _ _ _)
    have e1 : List.foldl (fun acc pr =>
        acc + pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ)) 0 lamQ
        = wsumLoadQ lamQ (adjust wps [] demote promote) := rfl
    have e2 : List.foldl (fun acc pr =>
        acc + pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) 0 lamQ
        = wLambdaQ lamQ p := by
      refine qfoldl_congr lamQ
        (fun pr => pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))
        (fun pr => pr.2 * (if termSat pr.1 p then (1 : ℚ) else 0)) 0 ?_
      intro pr _
      cases hb : termSat pr.1 p <;> simp [hb]
    rw [e0, qfoldl_add (fun pr => pr.2 * (loadW pr.1 (adjust wps [] demote promote) : ℚ))
        (fun pr => pr.2 * ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)) lamQ, e1, e2]
  have hA2 : List.foldl (fun acc pr =>
        acc + pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ))) 0 lamQ
      ≤ cap * wTotalQ lamQ := by
    refine le_trans (qfoldl_mono lamQ
        (fun pr => pr.2 * ((loadW pr.1 (adjust wps [] demote promote) : ℚ)
          + ((if termSat pr.1 p then 1 else 0 : ℕ) : ℚ)))
        (fun pr => pr.2 * (cap : ℚ)) hpc) ?_
    rw [qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ)) (fun pr => (cap : ℚ) * pr.2) 0
        (fun pr _ => mul_comm _ _),
      qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
    rfl
  have hA : wsumLoadQ lamQ (adjust wps [] demote promote) + wLambdaQ lamQ p
      ≤ cap * wTotalQ lamQ := by
    rw [← hA1]
    exact hA2
  -- the tight side: wsumLoadQ lamQ wps = cap * wTotalQ lamQ
  have hT : wsumLoadQ lamQ wps = cap * wTotalQ lamQ := by
    have hc1 : ∀ pr ∈ lamQ, pr.2 * (loadW pr.1 wps : ℚ) = pr.2 * (cap : ℚ) := by
      intro pr hmem
      obtain ⟨hge, hadm, ht⟩ := hsup pr hmem
      by_cases hz : pr.2 = 0
      · simp [hz]
      · have hpos : 0 < pr.2 := lt_of_le_of_ne hge (Ne.symm hz)
        rw [(ht hpos)]
    unfold wsumLoadQ
    rw [qfoldl_congr lamQ (fun pr => pr.2 * (loadW pr.1 wps : ℚ))
        (fun pr => pr.2 * (cap : ℚ)) 0 hc1,
      qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ)) (fun pr => (cap : ℚ) * pr.2) 0
        (fun pr _ => mul_comm _ _),
      qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
    rfl
  -- the adjusted interchange
  have hI := wsumQ_adjust_parts lamQ wps demote promote hdisj
  -- the Λ ≡ 1 collapses of the π/δ folds
  have hπ : wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0
      = (((promotedPartNat promote wps : Nat) : ℚ)) := by
    rw [show promotedPartNat promote wps
          = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 from rfl,
      foldlNat_castQ (promotedPartAt promote) wps]
    refine qfoldl_congr wps
        (fun x => (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1)
        (fun x => (promotedPartAt promote x : ℚ)) 0 ?_
    intro x hx
    rw [hlam x hx]
    simp
  have hδ : wps.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0
      ≤ (((demotedPartNat demote wps : Nat) : ℚ)) := by
    rw [show demotedPartNat demote wps
          = wps.foldl (fun acc x => acc + demotedPartAt demote x) 0 from rfl,
      foldlNat_castQ (demotedPartAt demote) wps]
    exact qfoldl_mono wps
      (fun x => (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1)
      (fun x => (demotedPartAt demote x : ℚ))
      (fun x hx => by rw [hlam x hx]; simp)
  have hπle : (((promotedPartNat promote wps : Nat) : ℚ))
      ≤ wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 := by
    rw [show promotedPartNat promote wps
          = wps.foldl (fun acc x => acc + promotedPartAt promote x) 0 from rfl,
      foldlNat_castQ (promotedPartAt promote) wps]
    refine le_trans (qfoldl_mono wps (fun x => (promotedPartAt promote x : ℚ))
      (fun x => (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) ?_) (le_refl _)
    intro x hx
    rw [hlam x hx]
    simp
  -- combine
  have hcomb : (((promotedPartNat promote wps : Nat) : ℚ)) + wLambdaQ lamQ p
      ≤ (((demotedPartNat demote wps : Nat) : ℚ)) := by
    have h1 : wsumLoadQ lamQ (adjust wps [] demote promote)
        + wps.foldl (fun acc x => acc + (demotedPartAt demote x : ℚ) * wLambdaQ lamQ x.1) 0
        = cap * wTotalQ lamQ
          + wps.foldl (fun acc x => acc + (promotedPartAt promote x : ℚ) * wLambdaQ lamQ x.1) 0 := by
      rw [hI, hT]
    linarith
  have hQ : (((promotedPartNat promote wps + 1 : Nat) : ℚ))
      ≤ (((demotedPartNat demote wps : Nat) : ℚ)) := by
    have h2 := hcomb
    have h3 := hpunit
    push_cast at h2 h3 ⊢
    linarith
  exact Nat.cast_le.mp hQ

/-! ### Â§10.2a â€” the finite Farkas core (ported from ScratchFarkasApp.lean, compiles exit 0, no sorry): the â„š-dot product over a finite coordinate type, the â„š-combination foldl, the finite Farkas lemma `farkasQ` (route A: induction on the family length + the classical pivot; NO cone machinery, NO topology), and the supportâˆª{p}-closed coordinate layer. The `fk_*` foldl restatements are swapped for the existing `qfoldl_*` toolkit; the negation forms are new here. **No P vs NP claim.** -/
theorem qfoldl_neg {α : Type} (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + -(k x)) 0 l
      = -List.foldl (fun acc x => acc + k x) 0 l := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      qfoldl_start (fun y => -(k y)) tl (0 + -(k x)), qfoldl_start k tl (0 + k x), ih]
    ring

theorem qfoldl_neg' {α : Type} (k : α → ℚ) (l : List α) :
    List.foldl (fun acc x => acc + k x) 0 l
      = -List.foldl (fun acc x => acc + -(k x)) 0 l := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons, qfoldl_start k tl (0 + k x),
      qfoldl_start (fun y => -(k y)) tl (0 + -(k x)), ih]
    ring

/-! ### the dot product over a finite coordinate type -/

section FarkasCore

variable {γ : Type} [Fintype γ]

/-- The coordinate-dot product over the finite coordinate type `γ`. -/
def qdot (y v : γ → ℚ) : ℚ := ∑ j : γ, y j * v j

/-- The subtraction-in-the-first-argument form (the combined-separator form). -/
theorem qdot_sub_smul' (y' y v : γ → ℚ) (c : ℚ) :
    qdot (fun j => y' j - c * y j) v = qdot y' v - c * qdot y v := by
  unfold qdot
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hterm : ∀ x : γ, c * (y x * v x) = c * y x * v x := by intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]

/-- The subtraction-in-the-second-argument form (the pivoted-vector form). -/
theorem qdot_sub_smul (z v w : γ → ℚ) (c : ℚ) :
    qdot z (fun j => v j - c * w j) = qdot z v - c * qdot z w := by
  unfold qdot
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hterm : ∀ x : γ, z x * (c * w x) = c * (z x * w x) := by intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]

/-- The dot product is positive on a nonzero vector (take the vector itself). -/
theorem qdot_self_pos (b : γ → ℚ) (j : γ) (hj : b j ≠ 0) : 0 < qdot b b := by
  have hnn : ∀ i ∈ Finset.univ (α := γ), 0 ≤ b i * b i := fun i _ => mul_self_nonneg (b i)
  by_contra hle
  have h0 : qdot b b = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    unfold qdot at hle
    exact le_of_not_gt hle
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j (Finset.mem_univ j)
  rw [mul_self_eq_zero] at h2
  exact hj h2

/-! ### the ℚ-combination of a (member, weight)-zip -/

/-- The ℚ-combination read off a (family-member, weight)-zip `L = vs.zip w`:
the foldl accumulating `weight * incidence j`. -/
def qcomb {γ : Type} [Fintype γ] (L : List (((γ → ℚ) × List Lit) × ℚ)) (j : γ) : ℚ :=
  L.foldl (fun acc r => acc + r.2 * r.1.1 j) 0

theorem qcomb_nil {γ : Type} [Fintype γ] (j : γ) :
    qcomb ([] : List (((γ → ℚ) × List Lit) × ℚ)) j = 0 := rfl

theorem qcomb_cons {γ : Type} [Fintype γ] (r : ((γ → ℚ) × List Lit) × ℚ)
    (L : List (((γ → ℚ) × List Lit) × ℚ)) (j : γ) :
    qcomb (r :: L) j = r.2 * r.1.1 j + qcomb L j := by
  unfold qcomb
  rw [List.foldl_cons]
  simp only [zero_add]
  exact qfoldl_start (fun r => r.2 * r.1.1 j) L (r.2 * r.1.1 j)

/-- The combination passes through mapping the members (the pivot's shape). -/
theorem qcomb_map_pair {γ : Type} [Fintype γ]
    (f : (γ → ℚ) × List Lit → (γ → ℚ) × List Lit)
    (L : List (((γ → ℚ) × List Lit) × ℚ)) (j : γ) :
    qcomb (L.map (fun p => (f p.1, p.2))) j
      = L.foldl (fun acc p => acc + p.2 * (f p.1).1 j) 0 := by
  unfold qcomb
  rw [List.foldl_map]

/-- The zip-map alignment: mapping the members commutes with zipping. -/
theorem zip_map_left {α β δ : Type} (f : α → β) : ∀ (l : List α) (w : List δ),
    (l.map f).zip w = (l.zip w).map (fun p => (f p.1, p.2)) := by
  intro l
  induction l with
  | nil =>
    intro w
    cases w with
    | nil => rfl
    | cons b w' => rfl
  | cons a l ih =>
    intro w
    cases w with
    | nil => rfl
    | cons b w' =>
      show (f a, b) :: (l.map f).zip w'
        = (f a, b) :: (l.zip w').map (fun p => (f p.1, p.2))
      rw [ih w']

/-- The dot product passes through the combination foldl (linearity). -/
theorem qdot_qcomb (y : γ → ℚ) (L : List (((γ → ℚ) × List Lit) × ℚ)) :
    qdot y (qcomb L) = L.foldl (fun acc r => acc + r.2 * qdot y r.1.1) 0 := by
  induction L with
  | nil =>
    unfold qdot qcomb
    simp
  | cons r L ih =>
    unfold qdot at *
    simp only [qcomb_cons, mul_add]
    rw [Finset.sum_add_distrib, ih, List.foldl_cons]
    have h1 : (∑ j : γ, y j * (r.2 * r.1.1 j)) = r.2 * (∑ j : γ, y j * r.1.1 j) := by
      rw [Finset.sum_congr rfl (fun j _ => mul_left_comm (y j) r.2 (r.1.1 j)), Finset.mul_sum]
    rw [h1]
    simp only [zero_add]
    exact (qfoldl_start (fun r => r.2 * (∑ x : γ, y x * r.1.1 x)) L
      (r.2 * (∑ x : γ, y x * r.1.1 x))).symm

/-! ### THE FINITE FARKAS LEMMA (the exact-cover form's core) -/

/-- **THE FINITE FARKAS LEMMA (ℚ, list form).** For a finite family
`vs` of (incidence-vector, cube) pairs over the finite coordinate type `γ`
and a target `b`:
either the cone-membership (a nonneg weight list zip-aligned with `vs`
whose combination is exactly `b`), or the separating certificate
(a `y` nonpositive on every member's incidence and strictly positive on `b`).
Route A: the induction on the family length with the classical pivot step. -/
theorem farkasQ {γ : Type} [Fintype γ] :
    ∀ (n : ℕ) (vs : List ((γ → ℚ) × List Lit)), vs.length = n →
      ∀ (b : γ → ℚ),
        (∃ w : List ℚ, w.length = vs.length ∧ (∀ x ∈ w, 0 ≤ x) ∧
           ∀ j : γ, qcomb (vs.zip w) j = b j) ∨
        (∃ y : γ → ℚ, (∀ r ∈ vs, qdot y r.1 ≤ 0) ∧ 0 < qdot y b) := by
  intro n
  induction n with
  | zero =>
    intro vs hlen b
    cases vs with
    | nil =>
      by_cases h0 : ∀ j : γ, b j = 0
      · refine Or.inl ⟨[], ?_, ?_, ?_⟩
        · rfl
        · intro x hx
          simp at hx
        · intro j
          have hz : ([] : List ((γ → ℚ) × List Lit)).zip ([] : List ℚ) = [] := rfl
          rw [hz, qcomb_nil j]
          exact (h0 j).symm
      · push_neg at h0
        obtain ⟨j, hj⟩ := h0
        exact Or.inr ⟨b, fun r hr => by simp at hr, qdot_self_pos b j hj⟩
    | cons q tl =>
      rw [List.length_cons] at hlen
      omega
  | succ n ih =>
    intro vs hlen b
    cases vs with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons q tl =>
      rw [List.length_cons] at hlen
      have htl : tl.length = n := by omega
      rcases ih tl htl b with ⟨w, hlenw, hnn, hcomb⟩ | ⟨y, hy, hyb⟩
      · -- membership for `tl` ⟹ membership for `q :: tl` (prepend the zero weight)
        refine Or.inl ⟨(0 :: w), ?_, ?_, ?_⟩
        · simp [List.length_cons, hlenw]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp
          · exact hnn x hx'
        · intro j
          rw [List.zip_cons_cons, qcomb_cons, zero_mul, zero_add]
          exact hcomb j
      · by_cases hq : qdot y q.1 ≤ 0
        · -- the `tl`-separator already separates `q :: tl`
          refine Or.inr ⟨y, ?_, hyb⟩
          rintro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hq
          · exact hy r hr'
        · -- THE PIVOT
          have hqpos : 0 < qdot y q.1 := not_le.mp hq
          -- the pivoted family (each member's incidence loses its `q`-component)
          -- and the pivoted target
          rcases ih (tl.map (fun r => ((fun j => r.1 j
                  - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)))
              (by rw [List.length_map]; omega)
              (fun j => b j - (qdot y b / qdot y q.1) * q.1 j) with
            ⟨w', hlen', hnn', hcomb'⟩ | ⟨y', hy', hy'b'⟩
          · -- membership for the pivoted system ⟹ membership for `q :: tl`
            have hmaplen : (tl.map (fun r => ((fun j => r.1 j
                    - (qdot y r.1 / qdot y q.1) * q.1 j), r.2))).length = tl.length := by
              rw [List.length_map]
            have hzm : (tl.map (fun r => ((fun j => r.1 j
                    - (qdot y r.1 / qdot y q.1) * q.1 j), r.2))).zip w'
                = (tl.zip w').map (fun p =>
                    ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1, p.2)) :=
              zip_map_left _ tl w'
            -- the `q`-component mass is nonpositive
            have hSle : qdot y (qcomb (tl.zip w')) ≤ 0 := by
              have h1 := qdot_qcomb y (tl.zip w')
              rw [qfoldl_neg' (fun r => r.2 * qdot y r.1.1) (tl.zip w')] at h1
              have h2 := qfoldl_nonneg (fun r => -(r.2 * qdot y r.1.1)) (tl.zip w') ?_
              · rw [h1]; linarith
              · intro r hr
                obtain ⟨hr1, hr2⟩ := List.of_mem_zip hr
                have hw : 0 ≤ r.2 := hnn' r.2 hr2
                have hsep : qdot y r.1.1 ≤ 0 := hy r.1 hr1
                have h3 : 0 ≤ r.2 * -(qdot y r.1.1) := mul_nonneg hw (neg_nonneg.mpr hsep)
                rwa [mul_neg] at h3
            -- the per-coordinate fold identity for the mapped family
            have hkey : ∀ j : γ, qcomb ((tl.zip w').map (fun p =>
                    ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1, p.2))) j
                = qcomb (tl.zip w') j
                  - (qdot y (qcomb (tl.zip w')) / qdot y q.1) * q.1 j := by
              intro j
              rw [qcomb_map_pair (fun r => ((fun j => r.1 j
                      - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) (tl.zip w') j,
                show qcomb (tl.zip w') j
                    = (tl.zip w').foldl (fun acc p => acc + p.2 * p.1.1 j) 0 from rfl]
              have hterm : ∀ p : ((γ → ℚ) × List Lit) × ℚ,
                  p.2 * ((fun r => ((fun j => r.1 j
                          - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1).1 j
                    = p.2 * p.1.1 j + (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1) := by
                intro p
                show p.2 * (p.1.1 j - (qdot y p.1.1 / qdot y q.1) * q.1 j)
                  = p.2 * p.1.1 j + (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1)
                ring
              rw [qfoldl_congr (tl.zip w') (fun p => p.2 * ((fun r => ((fun j => r.1 j
                          - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) p.1).1 j)
                  (fun p => p.2 * p.1.1 j + (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1)) 0
                  (fun p _ => hterm p),
                qfoldl_add (fun p => p.2 * p.1.1 j)
                  (fun p => (q.1 j / qdot y q.1) * -(p.2 * qdot y p.1.1)) (tl.zip w'),
                qfoldl_scale (q.1 j / qdot y q.1) (fun p => -(p.2 * qdot y p.1.1)) (tl.zip w'),
                qfoldl_neg (fun p => p.2 * qdot y p.1.1) (tl.zip w'),
                ← qdot_qcomb y (tl.zip w')]
              have hsc : (q.1 j / qdot y q.1) * -(qdot y (qcomb (tl.zip w')))
                  = -(qdot y (qcomb (tl.zip w')) / qdot y q.1) * q.1 j := by
                ring
              rw [hsc]
              ring
            -- rewrite the pivoted combination through the alignment
            rw [hzm] at hcomb'
            refine Or.inl ⟨(((qdot y b - qdot y (qcomb (tl.zip w'))) / qdot y q.1) :: w'), ?_, ?_, ?_⟩
            · simp [List.length_cons, hlen', hmaplen]
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · refine div_nonneg ?_ hqpos.le
                linarith
              · exact hnn' x hx'
            · intro j
              rw [List.zip_cons_cons, qcomb_cons]
              simp only []
              have hrel : qcomb (tl.zip w') j
                  = b j - (qdot y b / qdot y q.1) * q.1 j
                    + (qdot y (qcomb (tl.zip w')) / qdot y q.1) * q.1 j := by
                rw [← hcomb' j, hkey j]
                ring
              rw [hrel]
              ring
          · -- separator for the pivoted system ⟹ separator for `q :: tl`
            refine Or.inr ⟨fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j, ?_, ?_⟩
            · rintro r hr
              rcases List.mem_cons.mp hr with heq | hr'
              · -- r = q
                rw [heq]
                have h1 : qdot (fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j) q.1
                    = qdot y' q.1 - (qdot y' q.1 / qdot y q.1) * qdot y q.1 := by
                  rw [qdot_sub_smul']
                rw [h1]
                have h2 : (qdot y' q.1 / qdot y q.1) * qdot y q.1 = qdot y' q.1 := by
                  field_simp
                rw [h2]
                linarith
              · -- r ∈ tl
                have hmem : ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) r)
                    ∈ tl.map (fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) :=
                  List.mem_map_of_mem hr'
                have hpiv : qdot y' ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) r).1 ≤ 0 :=
                  hy' _ hmem
                have h2 : qdot y' ((fun r => ((fun j => r.1 j
                        - (qdot y r.1 / qdot y q.1) * q.1 j), r.2)) r).1
                    = qdot y' r.1 - (qdot y r.1 / qdot y q.1) * qdot y' q.1 := by
                  show qdot y' (fun j => r.1 j - (qdot y r.1 / qdot y q.1) * q.1 j) = _
                  rw [qdot_sub_smul]
                have h3 : qdot (fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j) r.1
                    = qdot y' r.1 - (qdot y' q.1 / qdot y q.1) * qdot y r.1 := by
                  rw [qdot_sub_smul']
                rw [h3]
                have h4 : qdot y' r.1
                    ≤ (qdot y r.1 / qdot y q.1) * qdot y' q.1 := by linarith
                have h5 : (qdot y' q.1 / qdot y q.1) * qdot y r.1
                    = (qdot y r.1 / qdot y q.1) * qdot y' q.1 := by ring
                rw [h5]
                linarith
            · -- strictly positive on `b`
              have h2 : qdot y' (fun j => b j - (qdot y b / qdot y q.1) * q.1 j)
                  = qdot y' b - (qdot y b / qdot y q.1) * qdot y' q.1 := by
                rw [qdot_sub_smul]
              have h3 : qdot (fun j => y' j - (qdot y' q.1 / qdot y q.1) * y j) b
                  = qdot y' b - (qdot y' q.1 / qdot y q.1) * qdot y b := by
                rw [qdot_sub_smul']
              rw [h3]
              have h4 : qdot y' b
                  = qdot y' (fun j => b j - (qdot y b / qdot y q.1) * q.1 j)
                    + (qdot y b / qdot y q.1) * qdot y' q.1 := by linarith
              rw [h4]
              have h5 : (qdot y' q.1 / qdot y q.1) * qdot y b
                  = (qdot y b / qdot y q.1) * qdot y' q.1 := by ring
              rw [h5]
              linarith

end FarkasCore

/-- The foldl over `finRange` equals the `Fin`-sum (the coordinate bridge). -/
theorem finRange_foldl_sum : ∀ (m : ℕ) (h : Fin m → ℚ),
    (List.finRange m).foldl (fun acc c => acc + h c) 0 = ∑ c : Fin m, h c := by
  intro m
  induction m with
  | zero => intro _h; simp
  | succ n ih =>
    intro h
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map,
      ih (fun c => h (Fin.castSucc c)), Fin.sum_univ_castSucc]
    rfl

/-- The ℚ-load of the coordinate assignment list equals the coordinate sum. -/
theorem loadQ_finRange (t : List Lit) : ∀ (m : ℕ) (pt : Fin m → List Bool) (y : Fin m → ℚ),
    loadQ t ((List.finRange m).map (fun c => (pt c, y c)))
      = ∑ c : Fin m, (if termSat t (pt c) then y c else 0) := by
  intro m pt y
  unfold loadQ
  rw [List.foldl_map]
  exact finRange_foldl_sum m (fun c => (if termSat t (pt c) then y c else 0))

/-- The ℚ-mass of the coordinate assignment list equals the coordinate sum. -/
theorem dualMassQ_finRange : ∀ (m : ℕ) (pt : Fin m → List Bool) (y : Fin m → ℚ),
    dualMassQ ((List.finRange m).map (fun c => (pt c, y c))) = ∑ c : Fin m, y c := by
  intro m pt y
  unfold dualMassQ
  rw [List.foldl_map]
  exact finRange_foldl_sum m y

/-! #### the support∪{p}-closed coordinate system -/

/-- The entry-`i` support point. -/
def farkasPtE (wps : List (List Bool × Nat)) : Fin wps.length → List Bool :=
  fun i => (wps[i.val]'i.isLt).1

/-- The support∪{p}-closed coordinate type: the support entries, then `p`,
then the objective. -/
@[reducible] def farkasCoord (wps : List (List Bool × Nat)) : Type :=
  (Fin wps.length ⊕ Unit) ⊕ Unit

instance instFarkasCoordFintype (wps : List (List Bool × Nat)) :
    Fintype (farkasCoord wps) :=
  inferInstanceAs (Fintype ((Fin wps.length ⊕ Unit) ⊕ Unit))

/-- The coordinate's point: entry `i` ↦ the `i`-th support point, the `p`-
coordinate and the objective coordinate ↦ `p` (the objective's point is
irrelevant — no vector's incidence is read there). -/
def farkasPt (wps : List (List Bool × Nat)) (p : List Bool) :
    farkasCoord wps → List Bool :=
  Sum.elim (Sum.elim (fun i : Fin wps.length => (wps[i.val]'i.isLt).1)
      (fun _ : Unit => p))
    (fun _ : Unit => p)

theorem farkasPtE_mem (wps : List (List Bool × Nat)) (i : Fin wps.length) :
    farkasPtE wps i ∈ wps.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) (List.getElem_mem i.isLt)

theorem farkasPt_mem (wps : List (List Bool × Nat)) (p : List Bool) (c : farkasCoord wps) :
    farkasPt wps p c = p ∨ farkasPt wps p c ∈ wps.map Prod.fst := by
  cases c with
  | inl c' =>
    cases c' with
    | inl i => exact Or.inr (farkasPtE_mem wps i)
    | inr _ => exact Or.inl rfl
  | inr _ => exact Or.inl rfl

/-- Every support∪{p} point sits on a NON-objective coordinate: `p` itself on
the `p`-coordinate. -/
theorem farkasPt_cover_p (wps : List (List Bool × Nat)) (p : List Bool) :
    farkasPt wps p (Sum.inl (Sum.inr ())) = p ∧
      (Sum.inl (Sum.inr ()) : farkasCoord wps) ≠ Sum.inr () := by
  refine ⟨rfl, by simp⟩

/-- Every support point sits on an entry coordinate. -/
theorem farkasPt_cover_support (wps : List (List Bool × Nat)) (p : List Bool) (v : List Bool)
    (hm : v ∈ wps.map Prod.fst) :
    ∃ i : Fin wps.length, farkasPt wps p (Sum.inl (Sum.inl i)) = v ∧
      (Sum.inl (Sum.inl i) : farkasCoord wps) ≠ Sum.inr () := by
  obtain ⟨e, he, hve⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨i, hi⟩, ?_, by simp⟩
  show farkasPtE wps (⟨i, hi⟩ : Fin wps.length) = v
  simp only [farkasPtE, Sum.elim_inl, Sum.elim_inr]
  rw [hie]
  exact hve

/-! #### the pattern machinery -/

/-- The pattern of a cube `t`: its covering-profile on the support∪{p}
coordinates. -/
def farkasPat (wps : List (List Bool × Nat)) (p : List Bool) (t : List Lit) :
    farkasCoord wps → Bool :=
  fun c => termSat t (farkasPt wps p c)

/-- The pattern `σ` is REALIZED: some admissible cube induces exactly `σ`
on the support∪{p} coordinates. -/
def farkasRealized (off : List (List Bool)) (wps : List (List Bool × Nat)) (p : List Bool)
    (σ : farkasCoord wps → Bool) : Prop :=
  ∃ t : List Lit, admissible t off = true ∧
    ∀ c : farkasCoord wps, termSat t (farkasPt wps p c) = σ c

open Classical in
/-- The classical representative cube for the pattern `σ` (the `[]` dummy
when the pattern is not realized by an admissible cube). -/
noncomputable def farkasRep (off : List (List Bool)) (wps : List (List Bool × Nat))
    (p : List Bool) (σ : farkasCoord wps → Bool) : List Lit :=
  if h : farkasRealized off wps p σ then h.choose else []

theorem farkasRep_spec (off : List (List Bool)) (wps : List (List Bool × Nat)) (p : List Bool)
    (σ : farkasCoord wps → Bool) (h : farkasRealized off wps p σ) :
    admissible (farkasRep off wps p σ) off = true ∧
    ∀ c : farkasCoord wps, termSat (farkasRep off wps p σ) (farkasPt wps p c) = σ c := by
  rw [farkasRep, dif_pos h]
  exact h.choose_spec

/-- The family vector for the pattern `σ`: the representative's incidence on
the point coordinates, the cap on the objective coordinate. -/
noncomputable def farkasVec (off : List (List Bool)) (wps : List (List Bool × Nat))
    (p : List Bool) (cap : Nat) (σ : farkasCoord wps → Bool) : farkasCoord wps → ℚ :=
  Sum.elim (fun (c' : Fin wps.length ⊕ Unit) =>
      if termSat (farkasRep off wps p σ) (farkasPt wps p (Sum.inl c')) then (1 : ℚ) else 0)
    (fun _ : Unit => (cap : ℚ))

/-- The slack vector: 1 on the objective coordinate, 0 on the points. -/
def farkasSlack (wps : List (List Bool × Nat)) : farkasCoord wps → ℚ :=
  Sum.elim (fun (_ : Fin wps.length ⊕ Unit) => (0 : ℚ)) (fun _ : Unit => (1 : ℚ))

/-- The target: 1 on every point coordinate, the mass on the objective. -/
def farkasTarget (wps : List (List Bool × Nat)) : farkasCoord wps → ℚ :=
  Sum.elim (fun (_ : Fin wps.length ⊕ Unit) => (1 : ℚ))
    (fun _ : Unit => ((dualMass wps : ℕ) : ℚ))

/-- (a scratch helper: the same-denominator div-add identity) -/
theorem div_add_div_self {K : Type} [Field K] (A B c : K) (hc : c ≠ 0) :
    A / c + B / c = (A + B) / c := by
  field_simp

/-! ## §10.2 — the Farkas lemma (the named remainder) and the CS extraction -/

/-- **THE FINITE FARKAS LEMMA — THE NAMED REMAINDER (this session's one
named hole; everything else in §10 is proven).** The strong-duality
certificate half for the support∪{p}-closed packing LP: if no SIGNED
ℚ-assignment supported on the support ∪ {p} stays feasible and beats the
mass, then a nonneg ℚ-cube family exists whose Λ-function is identically
1 on the support ∪ {p} (the exact-covering structure, p INCLUDED — the
p-unit's LP source) and whose cap-scaled total weight does not exceed
the mass.

The route (for the next session): Mathlib v4.36.0's LP machinery grep —
`Farkas` appears ONLY in the infinite-dimensional cone form
(`Mathlib.Analysis.Convex.Cone.Dual`: `ProperCone.hyperplane_separation`,
the geometric Farkas; `Mathlib.Analysis.Convex.Cone.InnerDual`: the
cone double-duality); there is NO finite-dimensional matrix/simplex
Farkas and no weak/strong LP-duality pair for finite programs. Two
honest routes: (a) instantiate the cone separation over ℝ^n
(`EuclideanSpace ℝ (Fin n)`) on the cube-incidence cone and bridge
ℝ→ℚ; or (b) prove the ℚ-simplex/Farkas alternative directly (Gordan's
alternative by induction, or the Fourier–Motzkin route). The statement
here is the exact-covering form (A^Tλ = 1), whose μ-degeneracy is
vacated by strong duality with the primal point x = wps feasible at
value M (hfeas) and bounded above by hno. This lemma is a legitimate
Lean deliverable in its own right; every downstream §10 result consumes
it only here. **No P vs NP claim.** -/
theorem farkas_exact_cover (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    ∃ lamQ : List (List Lit × ℚ),
      (∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true) ∧
      (∀ v : List Bool, v = p ∨ v ∈ wps.map Prod.fst → wLambdaQ lamQ v = 1) ∧
      (cap * wTotalQ lamQ ≤ (((dualMass wps : Nat) : ℚ))) := by
  classical
  -- the pattern list: every REALIZED pattern, once
  set fPats : List (farkasCoord wps → Bool) :=
    (Finset.univ (α := farkasCoord wps → Bool)).toList.filter
      (fun σ => decide (farkasRealized off wps p σ)) with hfPats
  set mapped : List ((farkasCoord wps → ℚ) × List Lit) :=
    fPats.map (fun σ => (farkasVec off wps p cap σ, farkasRep off wps p σ)) with hmapped
  set vs : List ((farkasCoord wps → ℚ) × List Lit) :=
    (farkasSlack wps, []) :: mapped with hvs
  rcases farkasQ vs.length vs rfl (farkasTarget wps) with
    ⟨w, hlen, hnn, hcomb⟩ | ⟨y, hy, hyb⟩
  · -- THE COMBINATION ⟹ the certificate
    cases w with
    | nil =>
      rw [hvs, List.length_cons] at hlen
      simp only [List.length_nil] at hlen
      omega
    | cons c wInit =>
      rw [hvs] at hlen hcomb
      simp only [List.length_cons] at hlen
      have hwInit : wInit.length = mapped.length := by omega
      -- the combination reads off per coordinate
      have hcomb' : ∀ j : farkasCoord wps,
          c * farkasSlack wps j + qcomb (mapped.zip wInit) j = farkasTarget wps j := by
        intro j
        have hz : ((farkasSlack wps, []) :: mapped).zip (c :: wInit)
            = ((farkasSlack wps, []), c) :: mapped.zip wInit := rfl
        rw [hz] at hcomb
        simp only [qcomb_cons] at hcomb
        exact hcomb j
      -- the structure of the mapped zip's members
      have hstruct : ∀ q ∈ mapped.zip wInit,
          ∃ σ, farkasRealized off wps p σ ∧ 0 ≤ q.2 ∧
            q.1.1 = farkasVec off wps p cap σ ∧ q.1.2 = farkasRep off wps p σ := by
        intro q hq
        obtain ⟨hr1, hr2⟩ := List.of_mem_zip hq
        obtain ⟨σ, hσm, hσp⟩ := List.mem_map.mp hr1
        have hσr : farkasRealized off wps p σ := by
          rw [hfPats] at hσm
          exact of_decide_eq_true (List.mem_filter.mp hσm).2
        refine ⟨σ, hσr, hnn q.2 (List.mem_cons.mpr (Or.inr hr2)), ?_, ?_⟩
        · rw [← hσp]
        · rw [← hσp]
      -- the realized representative is admissible with the right pattern
      have freal : ∀ σ, farkasRealized off wps p σ →
          admissible (farkasRep off wps p σ) off = true ∧
          ∀ j : farkasCoord wps, termSat (farkasRep off wps p σ) (farkasPt wps p j) = σ j :=
        fun σ hσ => farkasRep_spec off wps p σ hσ
      refine ⟨mapped.zip wInit |>.map (fun q => (q.1.2, q.2)), ?_, ?_, ?_⟩
      · -- admissible, nonneg
        rintro pr hpr
        obtain ⟨q, hq, hprq⟩ := List.mem_map.mp hpr
        obtain ⟨σ, hσr, hσw, _hσv, hσc⟩ := hstruct q hq
        rw [← hprq]
        refine ⟨hσw, ?_⟩
        obtain ⟨hadm, _⟩ := freal σ hσr
        rw [hσc]
        exact hadm
      · -- the Λ ≡ 1 exact covering
        rintro v hv
        rcases hv with heq | hm
        · -- v = p: the p-coordinate
          rw [heq]
          obtain ⟨hcv, hcvo⟩ := farkasPt_cover_p wps p
          have hwl : wLambdaQ (mapped.zip wInit |>.map (fun q => (q.1.2, q.2))) p
              = qcomb (mapped.zip wInit) (Sum.inl (Sum.inr ())) := by
            unfold wLambdaQ
            rw [List.foldl_map]
            refine qfoldl_congr (mapped.zip wInit)
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * (if termSat q.1.2 p then (1 : ℚ) else 0))
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * q.1.1 (Sum.inl (Sum.inr ()))) 0 ?_
            rintro q hq
            obtain ⟨σ, hσr, _, hσv, hσc⟩ := hstruct q hq
            rw [hσv]
            show q.2 * (if termSat q.1.2 p then (1 : ℚ) else 0)
              = q.2 * (if termSat (farkasRep off wps p σ) (farkasPt wps p (Sum.inl (Sum.inr ())))
                  then (1 : ℚ) else 0)
            rw [hcv, ← hσc]
          rw [hwl]
          have hpt : qcomb (mapped.zip wInit) (Sum.inl (Sum.inr ())) = (1 : ℚ) := by
            have h1 := hcomb' (Sum.inl (Sum.inr ()))
            rw [show farkasSlack wps (Sum.inl (Sum.inr ())) = (0 : ℚ) from rfl,
              show farkasTarget wps (Sum.inl (Sum.inr ())) = (1 : ℚ) from rfl,
              mul_zero, zero_add] at h1
            exact h1
          exact hpt
        · -- v ∈ support: an entry coordinate
          obtain ⟨i, hcv, hcvo⟩ := farkasPt_cover_support wps p v hm
          have hwl : wLambdaQ (mapped.zip wInit |>.map (fun q => (q.1.2, q.2))) v
              = qcomb (mapped.zip wInit) (Sum.inl (Sum.inl i)) := by
            unfold wLambdaQ
            rw [List.foldl_map]
            refine qfoldl_congr (mapped.zip wInit)
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * (if termSat q.1.2 v then (1 : ℚ) else 0))
              (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ =>
                q.2 * q.1.1 (Sum.inl (Sum.inl i))) 0 ?_
            rintro q hq
            obtain ⟨σ, hσr, _, hσv, hσc⟩ := hstruct q hq
            rw [hσv]
            show q.2 * (if termSat q.1.2 v then (1 : ℚ) else 0)
              = q.2 * (if termSat (farkasRep off wps p σ) (farkasPt wps p (Sum.inl (Sum.inl i)))
                  then (1 : ℚ) else 0)
            rw [hcv, ← hσc]
          rw [hwl]
          have hpt : qcomb (mapped.zip wInit) (Sum.inl (Sum.inl i)) = (1 : ℚ) := by
            have h1 := hcomb' (Sum.inl (Sum.inl i))
            rw [show farkasSlack wps (Sum.inl (Sum.inl i)) = (0 : ℚ) from rfl,
              show farkasTarget wps (Sum.inl (Sum.inl i)) = (1 : ℚ) from rfl,
              mul_zero, zero_add] at h1
            exact h1
          exact hpt
      · -- cap · wTotalQ ≤ M
        have hobj : qcomb (mapped.zip wInit) (Sum.inr ())
            = ((dualMass wps : ℕ) : ℚ) - c := by
          have h1 := hcomb' (Sum.inr ())
          rw [show farkasSlack wps (Sum.inr ()) = (1 : ℚ) from rfl,
            show farkasTarget wps (Sum.inr ()) = ((dualMass wps : ℕ) : ℚ) from rfl] at h1
          linarith
        have hcapT : qcomb (mapped.zip wInit) (Sum.inr ())
            = (cap : ℚ) * wTotalQ (mapped.zip wInit |>.map (fun q => (q.1.2, q.2))) := by
          unfold qcomb wTotalQ
          rw [List.foldl_map]
          rw [← qfoldl_scale (cap : ℚ) (fun q => q.2) (mapped.zip wInit)]
          refine qfoldl_congr (mapped.zip wInit)
            (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ => q.2 * q.1.1 (Sum.inr ()))
            (fun q : ((farkasCoord wps → ℚ) × List Lit) × ℚ => (cap : ℚ) * q.2) 0 ?_
          rintro q hq
          obtain ⟨σ, hσr, _, hσv, _⟩ := hstruct q hq
          rw [hσv]
          exact mul_comm q.2 (cap : ℚ)
        rw [← hcapT]
        rw [hobj]
        have hc0 : 0 ≤ c := hnn c (List.mem_cons.mpr (Or.inl rfl))
        linarith
  · -- THE SEPARATOR ⟹ contradiction with the optimality premise
    -- the slack member forces the objective coordinate nonpositive
    have hmemslack : (farkasSlack wps, []) ∈ vs := by
      rw [hvs]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hslack : qdot y (farkasSlack wps) ≤ 0 :=
      hy (farkasSlack wps, []) hmemslack
    have hsexp : qdot y (farkasSlack wps) = y (Sum.inr ()) := by
      unfold qdot
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [farkasSlack]
    have hsle : y (Sum.inr ()) ≤ 0 := by rw [← hsexp]; exact hslack
    -- the target's expansion
    have hYb : qdot y (farkasTarget wps)
        = ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i))) + y (Sum.inl (Sum.inr ())))
          + y (Sum.inr ()) * ((dualMass wps : ℕ) : ℚ) := by
      unfold qdot
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [farkasTarget]
    rw [hYb] at hyb
    -- each admissible cube's pattern is realized and separates
    have hcondOfT : ∀ t : List Lit, admissible t off = true →
        ((∑ i : Fin wps.length,
            (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
              else 0))
          + (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0))
          + y (Sum.inr ()) * (cap : ℚ) ≤ 0 := by
      intro t ht
      have hσr : farkasRealized off wps p (farkasPat wps p t) := ⟨t, ht, fun _ => rfl⟩
      have hσmem : (farkasPat wps p t) ∈ fPats := by
        rw [hfPats]
        exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
          (decide_eq_true_eq).mpr hσr⟩
      have hpair : (farkasVec off wps p cap (farkasPat wps p t), farkasRep off wps p (farkasPat wps p t)) ∈ mapped := by
        rw [hmapped]
        exact List.mem_map.mpr ⟨(farkasPat wps p t), hσmem, rfl⟩
      have hmem : (farkasVec off wps p cap (farkasPat wps p t), farkasRep off wps p (farkasPat wps p t)) ∈ vs := by
        rw [hvs]
        exact List.mem_cons.mpr (Or.inr hpair)
      have hcond : qdot y (farkasVec off wps p cap (farkasPat wps p t)) ≤ 0 :=
        hy (farkasVec off wps p cap (farkasPat wps p t),
          farkasRep off wps p (farkasPat wps p t)) hmem
      have hexp : qdot y (farkasVec off wps p cap (farkasPat wps p t))
          = ((∑ i : Fin wps.length,
              (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
                else 0))
            + (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0))
            + y (Sum.inr ()) * (cap : ℚ) := by
        unfold qdot
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Finset.univ_unique, Finset.sum_singleton]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            show y (Sum.inl (Sum.inl i)) * farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inl i)) = _
            rw [show farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inl i))
                  = (if termSat (farkasRep off wps p (farkasPat wps p t))
                      (farkasPt wps p (Sum.inl (Sum.inl i))) then (1 : ℚ) else 0) from rfl,
              (farkasRep_spec off wps p (farkasPat wps p t) hσr).2 (Sum.inl (Sum.inl i))]
            simp only [farkasPat]
            show y (Sum.inl (Sum.inl i))
                * (if termSat t (farkasPtE wps i) then (1 : ℚ) else 0)
              = (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i)) else 0)
            cases hb : termSat t (farkasPtE wps i) <;> simp [hb]
          · show y (Sum.inl (Sum.inr ())) * farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inr ())) = _
            rw [show farkasVec off wps p cap (farkasPat wps p t) (Sum.inl (Sum.inr ()))
                  = (if termSat (farkasRep off wps p (farkasPat wps p t))
                      (farkasPt wps p (Sum.inl (Sum.inr ()))) then (1 : ℚ) else 0) from rfl,
              (farkasRep_spec off wps p (farkasPat wps p t) hσr).2 (Sum.inl (Sum.inr ()))]
            simp only [farkasPat]
            show y (Sum.inl (Sum.inr ()))
                * (if termSat t p then (1 : ℚ) else 0)
              = (if termSat t p then y (Sum.inl (Sum.inr ())) else 0)
            cases hb : termSat t p <;> simp [hb]
      rw [hexp] at hcond
      exact hcond
    -- the two cases on the objective coordinate
    rcases lt_or_eq_of_le hsle with hsneg | hs0
    · -- the scaled separator vector itself beats the mass
      have hnegs : (0 : ℚ) < -(y (Sum.inr () : farkasCoord wps)) := by linarith
      have hnez : -(y (Sum.inr () : farkasCoord wps)) ≠ 0 := ne_of_gt hnegs
      have hsupL : ∀ e ∈ ((List.finRange wps.length).map
            (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i)) / -(y (Sum.inr () : farkasCoord wps))))
            ++ [(p, y (Sum.inl (Sum.inr ())) / -(y (Sum.inr () : farkasCoord wps)))]),
          e.1 = p ∨ e.1 ∈ wps.map Prod.fst := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he1 | he2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he1
          exact Or.inr (farkasPtE_mem wps i)
        · rw [List.mem_singleton.mp he2]
          exact Or.inl rfl
      have hfeasL : ∀ t : List Lit, admissible t off = true →
          loadQ t ((List.finRange wps.length).map
              (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps)
                / -(y (Sum.inr () : farkasCoord wps))))
              ++ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps)
                / -(y (Sum.inr () : farkasCoord wps)))]) ≤ (cap : ℚ) := by
        intro t ht
        have hsplit : ∀ i : Fin wps.length,
            (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) else 0)
              = (if termSat t (farkasPtE wps i) then y (Sum.inl (Sum.inl i) : farkasCoord wps)
                else 0) / -(y (Sum.inr () : farkasCoord wps)) := by
          intro i
          cases hb : termSat t (farkasPtE wps i) <;> simp [hb]
        have hsplit2 : (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) else 0)
            = (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0)
              / -(y (Sum.inr () : farkasCoord wps)) := by
          cases hb : termSat t p <;> simp [hb]
        have hsingle : loadQ t [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)))]
            = (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) else 0) := by
          rw [loadQ_single]
        rw [loadQ_append, loadQ_finRange t wps.length (farkasPtE wps)
          (fun i => y (Sum.inl (Sum.inl i) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))), hsingle,
          Finset.sum_congr rfl (fun x _ => hsplit x), hsplit2]
        have hLy := hcondOfT t ht
        have hcap : (cap : ℚ) * -(y (Sum.inr () : farkasCoord wps))
            = -(y (Sum.inr () : farkasCoord wps) * (cap : ℚ)) := by ring
        have hge2 : (0:ℚ) ≤ -(y (Sum.inr () : farkasCoord wps)) * -(y (Sum.inr () : farkasCoord wps)) :=
          mul_self_nonneg _
        have hfact : ∑ x : Fin wps.length,
              (if termSat t (farkasPtE wps x) then y (Sum.inl (Sum.inl x) : farkasCoord wps)
                else 0) / -(y (Sum.inr () : farkasCoord wps))
            = (∑ x : Fin wps.length,
                if termSat t (farkasPtE wps x) then y (Sum.inl (Sum.inl x) : farkasCoord wps)
                  else 0) / -(y (Sum.inr () : farkasCoord wps)) :=
          (Finset.sum_div _ _ _).symm
        rw [hfact, div_add_div_self _ _ _ hnez]
        exact (div_le_iff₀ hnegs).mpr (by linarith)
      have hmass : dualMassQ ((List.finRange wps.length).map
            (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps))))
            ++ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps)))])
          = ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps))
              / -(y (Sum.inr () : farkasCoord wps))
            + y (Sum.inl (Sum.inr ()) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))) := by
        rw [dualMassQ_append, dualMassQ_finRange]
        have hfact2 : ∑ c : Fin wps.length,
              y (Sum.inl (Sum.inl c) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))
            = (∑ c : Fin wps.length, y (Sum.inl (Sum.inl c) : farkasCoord wps))
              / -(y (Sum.inr () : farkasCoord wps)) :=
          (Finset.sum_div _ _ _).symm
        rw [hfact2]
        have hsingle2 : dualMassQ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)))]
            = y (Sum.inl (Sum.inr ()) : farkasCoord wps)
              / -(y (Sum.inr () : farkasCoord wps)) := by
          rw [dualMassQ_single]
        rw [hsingle2]
      have hcomb : (∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps))
            / -(y (Sum.inr () : farkasCoord wps))
          + y (Sum.inl (Sum.inr ()) : farkasCoord wps) / -(y (Sum.inr () : farkasCoord wps))
        = (((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps)))
            + y (Sum.inl (Sum.inr ()) : farkasCoord wps))
          / -(y (Sum.inr () : farkasCoord wps)) := by
        exact div_add_div_self _ _ _ hnez
      have hbeat := hno _ hsupL hfeasL
      rw [hmass, hcomb] at hbeat
      have hXgt : ((dualMass wps : ℕ) : ℚ) * -(y (Sum.inr () : farkasCoord wps))
          < ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i))) + y (Sum.inl (Sum.inr ()))) := by
        rw [show ((dualMass wps : ℕ) : ℚ) * -(y (Sum.inr () : farkasCoord wps))
            = -(y (Sum.inr ()) * ((dualMass wps : ℕ) : ℚ)) from by ring]
        linarith
      have hlt : ((dualMass wps : ℕ) : ℚ)
          < ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i))) + y (Sum.inl (Sum.inr ())))
            / -(y (Sum.inr () : farkasCoord wps)) := (lt_div_iff₀ hnegs).mpr hXgt
      linarith
    · -- s = 0: the witness itself plus the separator vector beats the mass
      have hsupL : ∀ e ∈ ((wps.map (fun e => (e.1, (e.2 : ℚ)))
            ++ (List.finRange wps.length).map
              (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i)))))
            ++ [(p, y (Sum.inl (Sum.inr ())))]),
          e.1 = p ∨ e.1 ∈ wps.map Prod.fst := by
        intro e he
        rw [List.mem_append] at he
        rcases he with he1 | he2
        · rcases List.mem_append.mp he1 with he11 | he12
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he11
            exact Or.inr (List.mem_map_of_mem (f := Prod.fst) hx)
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he12
            exact Or.inr (farkasPtE_mem wps i)
        · rw [List.mem_singleton.mp he2]
          exact Or.inl rfl
      have hfeasL : ∀ t : List Lit, admissible t off = true →
          loadQ t ((wps.map (fun e => (e.1, (e.2 : ℚ)))
              ++ (List.finRange wps.length).map
                (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps))))
              ++ [(p, y (Sum.inl (Sum.inr ())))]) ≤ (cap : ℚ) := by
        intro t ht
        have hsingle : loadQ t [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps))]
            = (if termSat t p then y (Sum.inl (Sum.inr ()) : farkasCoord wps) else 0) := by
          rw [loadQ_single]
        rw [loadQ_append, loadQ_append, loadQ_map_cast,
          loadQ_finRange t wps.length (farkasPtE wps)
            (fun i => y (Sum.inl (Sum.inl i) : farkasCoord wps)), hsingle]
        have hLy := hcondOfT t ht
        rw [hs0] at hLy
        simp at hLy
        have hwf : ((loadW t wps : ℕ) : ℚ) ≤ (cap : ℚ) := Nat.cast_le.mpr (hfeas t ht)
        linarith
      have hmass : dualMassQ ((wps.map (fun e => (e.1, (e.2 : ℚ)))
            ++ (List.finRange wps.length).map
              (fun i => (farkasPtE wps i, y (Sum.inl (Sum.inl i) : farkasCoord wps))))
            ++ [(p, y (Sum.inl (Sum.inr ())))])
          = ((dualMass wps : ℕ) : ℚ)
            + ((∑ i : Fin wps.length, y (Sum.inl (Sum.inl i) : farkasCoord wps))
              + y (Sum.inl (Sum.inr ()))) := by
        rw [dualMassQ_append, dualMassQ_append, dualMassQ_map_cast, dualMassQ_finRange]
        have hsingle2 : dualMassQ [(p, y (Sum.inl (Sum.inr ()) : farkasCoord wps))]
            = y (Sum.inl (Sum.inr ()) : farkasCoord wps) := by
          rw [dualMassQ_single]
        rw [hsingle2]
        ring
      have hbeat := hno _ hsupL hfeasL
      rw [hmass] at hbeat
      rw [hs0] at hyb
      simp at hyb
      linarith

/-- **THE CS EXTRACTION** (proven, consuming the Farkas remainder): the
signed ℚ-optimality at a feasible wps forces the dual certificate — the
Λ ≡ 1 exact-covering family on the support ∪ {p}, positive members
TIGHT (complementary slackness, derived here from the mass arithmetic +
the interchange, NOT assumed), with the equal objective cap·Σλ = M. -/
theorem lpOpt_extract_chargeCertQ (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    ∃ lamQ : List (List Lit × ℚ),
      (∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true ∧
        (0 < pr.2 → loadW pr.1 wps = cap)) ∧
      (∀ v : List Bool, v = p ∨ v ∈ wps.map Prod.fst → wLambdaQ lamQ v = 1) ∧
      (cap * wTotalQ lamQ = (((dualMass wps : Nat) : ℚ))) := by
  obtain ⟨lamQ, hsup, hlam, hle⟩ := farkas_exact_cover off wps cap p hfeas hno
  have hE : entryLamQ lamQ wps = (((dualMass wps : Nat) : ℚ)) := by
    have hc : ∀ e ∈ wps, (e.2 : ℚ) * wLambdaQ lamQ e.1 = (e.2 : ℚ) := by
      intro e he
      rw [hlam e.1 (Or.inr (List.mem_map_of_mem (f := Prod.fst) he))]
      simp
    rw [entryLamQ, qfoldl_congr wps
        (fun e => (e.2 : ℚ) * wLambdaQ lamQ e.1) (fun e => (e.2 : ℚ)) 0 hc,
      ← dualMass_cast wps]
  have hW : wsumLoadQ lamQ wps ≤ cap * wTotalQ lamQ := by
    unfold wsumLoadQ
    refine le_trans (qfoldl_mono lamQ
        (fun pr => pr.2 * (loadW pr.1 wps : ℚ)) (fun pr => pr.2 * (cap : ℚ)) ?_) ?_
    · intro pr hmem
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast hfeas pr.1 (hsup pr hmem).2) (hsup pr hmem).1
    · rw [qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ))
          (fun pr => (cap : ℚ) * pr.2) 0 (fun pr _ => mul_comm _ _),
        qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
      rfl
  have hI : wsumLoadQ lamQ wps = entryLamQ lamQ wps := interchangeQ lamQ wps
  have hchain : cap * wTotalQ lamQ = (((dualMass wps : Nat) : ℚ)) := by
    have h1 : (((dualMass wps : Nat) : ℚ)) ≤ cap * wTotalQ lamQ := by
      rw [← hE, ← hI]
      exact hW
    have h2 := hle
    linarith
  -- complementary slackness: positive members are TIGHT
  have hsplit : List.foldl
      (fun acc pr => acc + pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) 0 lamQ
      + wsumLoadQ lamQ wps = cap * wTotalQ lamQ := by
    have hpc : ∀ pr ∈ lamQ,
        pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)) + pr.2 * (loadW pr.1 wps : ℚ)
          = pr.2 * (cap : ℚ) := by
      intro pr _; ring
    calc List.foldl
          (fun acc pr => acc + pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) 0 lamQ
        + wsumLoadQ lamQ wps
        = List.foldl (fun acc pr =>
            acc + (pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))
              + pr.2 * (loadW pr.1 wps : ℚ))) 0 lamQ := by
          rw [qfoldl_add (fun pr => pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)))
              (fun pr => pr.2 * (loadW pr.1 wps : ℚ)) lamQ]
          rfl
      _ = List.foldl (fun acc pr => acc + pr.2 * (cap : ℚ)) 0 lamQ :=
          qfoldl_congr lamQ _ _ 0 hpc
      _ = cap * wTotalQ lamQ := by
          rw [qfoldl_congr lamQ (fun pr => pr.2 * (cap : ℚ))
              (fun pr => (cap : ℚ) * pr.2) 0 (fun pr _ => mul_comm _ _),
            qfoldl_scale (cap : ℚ) (fun pr => pr.2) lamQ]
          rfl
  have hzero : List.foldl
      (fun acc pr => acc + pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) 0 lamQ = 0 := by
    have h1 := hsplit
    rw [hchain] at h1
    rw [hI, hE] at h1
    linarith
  have hnonneg : ∀ pr ∈ lamQ, 0 ≤ pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)) := by
    intro pr hmem
    obtain ⟨hge, hadm⟩ := hsup pr hmem
    have h2 : (0 : ℚ) ≤ (cap : ℚ) - (loadW pr.1 wps : ℚ) := by
      have h3 := hfeas pr.1 hadm
      have h4 : (loadW pr.1 wps : ℚ) ≤ (cap : ℚ) := by exact_mod_cast h3
      linarith
    exact mul_nonneg hge h2
  have hpt0 := qfoldl_eq_zero_of_nonneg
    (fun pr => pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ))) lamQ hnonneg hzero
  have htight : ∀ pr ∈ lamQ, 0 < pr.2 → loadW pr.1 wps = cap := by
    intro pr hmem hpos
    have hk := hpt0 pr hmem
    have hprod : pr.2 * ((cap : ℚ) - (loadW pr.1 wps : ℚ)) = 0 := hk
    rcases mul_eq_zero.mp hprod with h0 | hx0
    · linarith
    · have hq : (loadW pr.1 wps : ℚ) = (cap : ℚ) := by linarith
      exact_mod_cast hq
  refine ⟨lamQ, ?_, hlam, hchain⟩
  intro pr hmem
  obtain ⟨hge, hadm⟩ := hsup pr hmem
  exact ⟨hge, hadm, htight pr hmem⟩

/-- **THE STALL-SIDE THEOREM, LP-DUALITY FORM**
`stall_failure_explained_lp_Q` (proven modulo the Farkas remainder):
under the SIGNED ℚ-optimality (the LP's honest quantifier premise), the
CS extraction delivers the charge certificate, and the ℚ-mass-net
(`certificate_mass_netQ` — the §6 consumption's legally-fed form)
closes the stall-condition against any witness. THE CLOSURE'S SHAPE:
for every witness, the certificate's Λ ≡ 1 makes BOTH pointwise bounds
exact (the demote-side charge bound Λ ≤ 1 is the certificate content —
the star-regime bind §9 named, here delivered by the certificate's
normalization), and the p-unit's +1 on the p-covering tight cubes kills
the mass-net. Consumed: hcap, hfeas, hno. Carried: the rest of the §8
list (the falsifier anatomy, §10.3, confirms no falsifier instance
satisfies `hno`). **No P vs NP claim.** -/
theorem stall_failure_explained_lp_Q (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    stallCond off wps cap p := by
  obtain ⟨lamQ, hsup, hlam, heq⟩ :=
    lpOpt_extract_chargeCertQ off wps cap p hcap hfeas hno
  unfold stallCond
  rintro ⟨demote, promote, hdisj, hnet, hcov, hslack⟩
  have hlam2 : ∀ x ∈ wps, wLambdaQ lamQ x.1 = 1 := fun x hx =>
    hlam x.1 (Or.inr (List.mem_map_of_mem (f := Prod.fst) hx))
  have hpunit : 1 ≤ wLambdaQ lamQ p := by rw [hlam p (Or.inl rfl)]
  have hmass := certificate_mass_netQ off wps cap p demote promote lamQ hcap
    hdisj hcov hslack hsup hlam2 hpunit
  omega

/-! ## §10.3 — THE FALSIFIER ANATOMY (the three instances vs the new premises)

The honesty rule: if ANY falsifier instance satisfied a new optimality
premise while `stallCond` failed, the premise would be WRONG. All three
instances fail BOTH premises (kernel-checked below, by direct beating
assignments — the §5/§7 checks reuse the banked witness-adjustment
clauses; the §6½ check needs the beating list `fdBeat`), and all three
fail the charge certificate (`ceNoChargeCert`/`fdNoChargeCert`/
`gwNoChargeCert` — §5's instance has NO tight cube over its escape
points at all (`ceZ1_no_tight`); §6½'s and §7's fail on the demotee
0111's tight-cube multiplicity, the same arithmetic as `fdNoCert`). The
verdict: the LP-optimality premises and the charge certificate are all
STRICTLY stronger than the §5–§7 hypothesis sets, and no falsifier
threatens them. The ℚ-certificate's non-vacuity at the real rungs
remains the data question (at the banked (12,10)-shaped pairing
triangle, the ℚ-normalized certificate is infeasible too: a = b = 1
with a + b = 1 on the triangle — the §9 flatness/parity wall in ℚ
dress). **No P vs NP claim.** -/

/-- The adjusted-support points stay in the support (the anatomy's
support-closure check). -/
theorem adjust_pts (wps : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) :
    ∀ e ∈ adjust wps [] demote promote, e.1 ∈ wps.map Prod.fst := by
  intro e he
  have hmap : adjust wps [] demote promote
      = wps.map (adjustOne demote promote) ++ [] := rfl
  rw [hmap, List.mem_append] at he
  rcases he with he1 | he0
  · obtain ⟨y, hy, hxeq⟩ := List.mem_map.mp he1
    have hpt : (adjustOne demote promote y).1 = y.1 :=
      adjustOne_point demote promote y
    rw [← hxeq, hpt]
    exact List.mem_map_of_mem (f := Prod.fst) hy
  · exact absurd he0 (by simp)

/-! #### the §5 instance: the witness-adjustment beats the mass -/

/-- The §5 witness's headroom clause, standalone (extracted from
`ceStallNeg`'s third bullet). -/
theorem ceAdjCov : ∀ t : List Lit, admissible t ceOff = true →
    covers t ceP = true →
    loadW t (adjust ceWps [] ceDemote cePromote) ≤ 2 - 1 := by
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

/-- The §5 witness's slack clause, standalone (from `ceStallNeg`'s
fourth bullet). -/
theorem ceAdjSlack : ∀ t : List Lit, admissible t ceOff = true →
    covers t ceP = false →
    loadW t (adjust ceWps [] ceDemote cePromote) ≤ 2 := by
  intro t ht _hnc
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

theorem ceAdjMass : dualMass (adjust ceWps [] ceDemote cePromote) = 6 := by
  have h : adjust ceWps [] ceDemote cePromote
      = [(ceE, 0), (ceZ1, 2), (ceZ2, 2), (ceZ3, 2)] := by
    unfold adjust
    rw [map_ceAdj]
    simp
  rw [h]
  decide

theorem ceAdjFeasible : ∀ t : List Lit, admissible t ceOff = true →
    loadW t (adjust ceWps [] ceDemote cePromote) ≤ 2 := by
  intro t ht
  cases hcovp : covers t ceP with
  | true =>
    have h1 := ceAdjCov t ht hcovp
    omega
  | false =>
    exact ceAdjSlack t ht hcovp

/-- **THE §5 ANATOMY (ℕ premise)**: the §5 falsifier instance is NOT at
the packing LP's optimum — the witness's adjustment itself is a feasible
assignment of mass 6 > 5. -/
theorem ceNoLpOpt : ¬ lpPackingOptimal ceOff ceWps 2 := by
  intro h
  have hbeat := h (adjust ceWps [] ceDemote cePromote) ceAdjFeasible
  rw [ceAdjMass] at hbeat
  have hM : dualMass ceWps = 5 := by decide
  omega

/-- **THE §5 ANATOMY (ℚ premise)**: the extended adjusted assignment
(the witness's demote/promote plus the entering unit) is a feasible
SIGNED ℚ-point supported on the support ∪ {p} of mass 7 > 5. -/
theorem ceNoQOpt : ¬ lpQOptimal ceOff ceWps 2 ceP := by
  intro h
  have hsup : ∀ e ∈ ((adjust ceWps [] ceDemote cePromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 1)]),
      e.1 = ceP ∨ e.1 ∈ ceWps.map Prod.fst := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h1
      refine Or.inr ?_
      have he1 : e.1 = x.1 := by rw [← hxeq]
      rw [he1]
      exact adjust_pts ceWps ceDemote cePromote x hx
    · rw [List.mem_singleton.mp h2]
      exact Or.inl rfl
  have hfeas : ∀ t : List Lit, admissible t ceOff = true →
      loadQ t ((adjust ceWps [] ceDemote cePromote).map
          (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 1)]) ≤ 2 := by
    intro t ht
    rw [loadQ_append, loadQ_map_cast]
    cases hcovp : termSat t ceP with
    | true =>
      rw [loadQ_single_true t (ceP, 1) hcovp]
      show (loadW t (adjust ceWps [] ceDemote cePromote) : ℚ) + (1 : ℚ) ≤ 2
      have h3 : (loadW t (adjust ceWps [] ceDemote cePromote) : ℚ) ≤ (1 : ℚ) := by
        have h2 : loadW t (adjust ceWps [] ceDemote cePromote) ≤ 1 := by
          have h4 := ceAdjCov t ht (show covers t ceP = true from hcovp)
          omega
        exact Nat.cast_le.mpr h2
      linarith
    | false =>
      rw [loadQ_single_false t (ceP, 1) hcovp, add_zero]
      exact Nat.cast_le.mpr
        (ceAdjSlack t ht (show covers t ceP = false from hcovp))
  have h7 : dualMassQ ((adjust ceWps [] ceDemote cePromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 1)]) = 7 := by
    rw [dualMassQ_append, dualMassQ_map_cast, dualMassQ_single, ceAdjMass]
    simp
    norm_num
  have hbeat := h _ hsup hfeas
  have hM : (((dualMass ceWps : Nat) : ℚ)) = 5 := by
    have : dualMass ceWps = 5 := by decide
    exact_mod_cast this
  rw [h7] at hbeat
  linarith

/-! #### the §6½ instance: the beating list `fdBeat` -/

/-- The §6½ beating list: 1000 stays at cap, the two escapes rise to 2,
the demotee 0111 drops to 0 — feasible (every admissible cube carries at
most one of {1000, 0011, 0101}; 0111's weight is 0) with mass 6 > 5. -/
def fdBeat : List (List Bool × Nat) := [(ceE, 2), (ceZ1, 2), (ceZ2, 2), (fdZ3, 0)]

theorem loadW_fdBeat (t : List Lit) :
    loadW t fdBeat = (if termSat t ceE then 2 else 0)
      + (if termSat t ceZ1 then 2 else 0)
      + (if termSat t ceZ2 then 2 else 0)
      + (if termSat t fdZ3 then 0 else 0) := by
  unfold loadW fdBeat
  simp [List.foldl_cons, List.foldl_nil]

theorem fdBeatFeasible : ∀ t : List Lit, admissible t ceOff = true →
    loadW t fdBeat ≤ 2 := by
  intro t ht
  have hmem := termSat_off_false t ht
  rw [loadW_fdBeat t, fdZero3 t]
  by_cases hE : termSat t ceE = true
  · have r1 : termSat t ceZ1 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ1 ceO1 ceO1_mem interE1 hE hc hmem
    have r2 : termSat t ceZ2 = false :=
      false_of_ne_true fun hc => offHit_false t ceE ceZ2 ceO3 ceO3_mem interE2 hE hc hmem
    rw [ite_true' hE, ite_false' r1, ite_false' r2]
  · have rE : termSat t ceE = false := false_of_ne_true hE
    by_cases h1 : termSat t ceZ1 = true
    · have r2 : termSat t ceZ2 = false :=
        false_of_ne_true fun hc => offHit_false t ceZ1 ceZ2 ceO1 ceO1_mem inter12 h1 hc hmem
      rw [ite_false' rE, ite_true' h1, ite_false' r2]
    · have r1 : termSat t ceZ1 = false := false_of_ne_true h1
      by_cases h2 : termSat t ceZ2 = true
      · rw [ite_false' rE, ite_false' r1, ite_true' h2]
      · have r2 : termSat t ceZ2 = false := false_of_ne_true h2
        rw [ite_false' rE, ite_false' r1, ite_false' r2]
        omega

theorem fdNoLpOpt : ¬ lpPackingOptimal ceOff fdWps 2 := by
  intro h
  have hbeat := h fdBeat fdBeatFeasible
  have hmass : dualMass fdBeat = 6 := by decide
  have hM : dualMass fdWps = 5 := by decide
  omega

theorem fdNoQOpt : ¬ lpQOptimal ceOff fdWps 2 ceP := by
  intro h
  have hsup : ∀ e ∈ (fdBeat.map (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]),
      e.1 = ceP ∨ e.1 ∈ fdWps.map Prod.fst := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h1
      refine Or.inr ?_
      have he1 : e.1 = x.1 := by rw [← hxeq]
      rw [he1]
      have hxsup : x.1 ∈ fdWps.map Prod.fst := by
        simp [fdBeat] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [fdWps]
      exact hxsup
    · rw [List.mem_singleton.mp h2]
      exact Or.inl rfl
  have hfeas : ∀ t : List Lit, admissible t ceOff = true →
      loadQ t (fdBeat.map (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) ≤ 2 := by
    intro t ht
    rw [loadQ_append, loadQ_map_cast, loadQ_single_zero t (ceP, 0) rfl, add_zero]
    exact Nat.cast_le.mpr (fdBeatFeasible t ht)
  have h6 : dualMassQ (fdBeat.map (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) = 6 := by
    rw [dualMassQ_append, dualMassQ_map_cast, dualMassQ_single]
    have hmass : dualMass fdBeat = 6 := by decide
    simp [hmass]
  have hbeat := h _ hsup hfeas
  have hM : (((dualMass fdWps : Nat) : ℚ)) = 5 := by
    have : dualMass fdWps = 5 := by decide
    exact_mod_cast this
  rw [h6] at hbeat
  linarith

/-! #### the §7 instance: the witness-adjustment beats the mass -/

theorem gwAdjMass : dualMass (adjust gwWps [] gwDemote gwPromote) = 12 := by
  have h : adjust gwWps [] gwDemote gwPromote
      = [(ceE, 0), (ceZ1, 4), (ceZ2, 4), (ceZ3, 4), (fdZ3, 0)] := by
    unfold adjust
    rw [map_gwAdj]
    simp
  rw [h]
  decide

theorem gwAdjFeasible : ∀ t : List Lit, admissible t ceOff = true →
    loadW t (adjust gwWps [] gwDemote gwPromote) ≤ 4 := by
  intro t ht
  cases hcovp : covers t ceP with
  | true =>
    have h1 := gwCov t ht hcovp
    omega
  | false =>
    exact gwSlack t ht hcovp

theorem gwNoLpOpt : ¬ lpPackingOptimal ceOff gwWps 4 := by
  intro h
  have hbeat := h (adjust gwWps [] gwDemote gwPromote) gwAdjFeasible
  rw [gwAdjMass] at hbeat
  have hM : dualMass gwWps = 10 := gwM
  omega

theorem gwNoQOpt : ¬ lpQOptimal ceOff gwWps 4 ceP := by
  intro h
  have hsup : ∀ e ∈ ((adjust gwWps [] gwDemote gwPromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]),
      e.1 = ceP ∨ e.1 ∈ gwWps.map Prod.fst := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h1
      refine Or.inr ?_
      have he1 : e.1 = x.1 := by rw [← hxeq]
      rw [he1]
      exact adjust_pts gwWps gwDemote gwPromote x hx
    · rw [List.mem_singleton.mp h2]
      exact Or.inl rfl
  have hfeas : ∀ t : List Lit, admissible t ceOff = true →
      loadQ t ((adjust gwWps [] gwDemote gwPromote).map
          (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) ≤ 4 := by
    intro t ht
    rw [loadQ_append, loadQ_map_cast, loadQ_single_zero t (ceP, 0) rfl, add_zero]
    exact Nat.cast_le.mpr (gwAdjFeasible t ht)
  have h12 : dualMassQ ((adjust gwWps [] gwDemote gwPromote).map
        (fun e => (e.1, (e.2 : ℚ))) ++ [(ceP, 0)]) = 12 := by
    rw [dualMassQ_append, dualMassQ_map_cast, dualMassQ_single, gwAdjMass]
    simp
  have hbeat := h _ hsup hfeas
  have hM : (((dualMass gwWps : Nat) : ℚ)) = 10 := by
    have : dualMass gwWps = 10 := gwM
    exact_mod_cast this
  rw [h12] at hbeat
  linarith

/-! #### the charge certificate's anatomy -/

/-- NO tight admissible cube covers §5's escape point Z1 = 0011 (the
`ceNoFullCS` argument, standalone): every admissible cube covering 0011
fixes b3 = b4 = 1 and b2 = 0, and its load is Z1's unit 1 ≠ cap = 2. -/
theorem ceZ1_no_tight : ¬ ∃ t : List Lit, admissible t ceOff = true ∧
    termSat t ceZ1 = true ∧ loadW t ceWps = 2 := by
  rintro ⟨t, hadm, hcov, hload⟩
  have hnoO := termSat_off_false t hadm
  cases t with
  | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
      simp only [List.length_nil, ceZ1, List.length_cons] at hh ⊢
      omega))
  | cons l1 t1 =>
    cases t1 with
    | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
        simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
        omega))
    | cons l2 t2 =>
      cases t2 with
      | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
          simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
          omega))
      | cons l3 t3 =>
        cases t3 with
        | nil => exact absurd hcov (fun hh => termSat_len_absurd hh (by
            simp only [List.length_cons, List.length_nil, ceZ1] at hh ⊢
            omega))
        | cons l4 t4 =>
          cases t4 with
          | nil =>
            have hcov' : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, true, true] = true := hcov
            have hO1 : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, false, true] = false :=
              false_of_ne_true (hnoO ceO1 ceO1_mem)
            have hO2 : termSat (l1 :: l2 :: l3 :: l4 :: [])
                [false, false, true, false] = false :=
              false_of_ne_true (hnoO ceO2 ceO2_mem)
            simp only [termSat, Bool.and_true, Bool.and_eq_true] at hcov'
            obtain ⟨hf1, hf2, hf3, hf4⟩ := hcov'
            simp only [termSat] at hO1 hO2
            cases l3 with
            | zero => simp [litSat] at hf3
            | any =>
              rw [hf1, hf2, hf4] at hO1
              simp [litSat] at hO1
            | one =>
              cases l4 with
              | zero => simp [litSat] at hf4
              | any =>
                rw [hf1, hf2, hf3] at hO2
                simp [litSat] at hO2
              | one =>
                have hE : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceE = false := by
                  simp only [termSat, ceE]; simp [litSat]
                have hZ2 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ2 = false := by
                  simp only [termSat, ceZ2]; simp [litSat]
                have hZ3 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ3 = false := by
                  simp only [termSat, ceZ3]; simp [litSat]
                have hz1 : termSat (l1 :: l2 :: Lit.one :: Lit.one :: []) ceZ1 = true := hcov
                rw [loadW_ce (l1 :: l2 :: Lit.one :: Lit.one :: []), hE, hZ2, hZ3] at hload
                simp [hz1] at hload
          | cons _ _ =>
            exact absurd hcov (fun hh => termSat_len_absurd hh (by
              have hlen := termSat_len_eq _ _ hh
              simp only [ceZ1, List.length_cons, List.length_nil] at hlen
              omega))

/-- **THE §5 ANATOMY (charge certificate)**: the §5 instance admits NO
charge certificate — Λ(0011) = 1 would need a tight member covering
0011, and none exists (`ceZ1_no_tight`). -/
theorem ceNoChargeCert : ¬ ∃ lam : List (List Lit × Nat),
    lpChargeCert ceOff ceWps 2 ceP lam := by
  rintro ⟨lam, hsup, hlam, _⟩
  have hΛ : wLambda lam ceZ1 = 1 := hlam ceZ1 (by simp [ceWps])
  obtain ⟨pr, hmem, hsat, hw⟩ := wLambda_pos_member lam ceZ1 (by omega)
  obtain ⟨hadm, hload⟩ := hsup pr hmem
  exact ceZ1_no_tight ⟨pr.1, hadm, hsat, hload⟩

/-- **THE §6½ ANATOMY (charge certificate)**: the §6½ instance admits NO
charge certificate — Λ(0011) = Λ(0101) = Λ(0111) = 1 is infeasible
(every tight cube over 0011 or 0101 covers the demotee 0111, and the two
covering members are distinct, so Λ(0111) ≥ 2). -/
theorem fdNoChargeCert : ¬ ∃ lam : List (List Lit × Nat),
    lpChargeCert ceOff fdWps 2 ceP lam := by
  rintro ⟨lam, hsup, hlam, _⟩
  have hΛ1 : wLambda lam ceZ1 = 1 := hlam ceZ1 (by simp [fdWps])
  have hΛ2 : wLambda lam ceZ2 = 1 := hlam ceZ2 (by simp [fdWps])
  have hΛ3 : wLambda lam fdZ3 = 1 := hlam fdZ3 (by simp [fdWps])
  obtain ⟨pr1, hm1, hsat1, hw1⟩ := wLambda_pos_member lam ceZ1 (by omega)
  obtain ⟨pr2, hm2, hsat2, hw2⟩ := wLambda_pos_member lam ceZ2 (by omega)
  obtain ⟨hadm1, hL1⟩ := hsup pr1 hm1
  obtain ⟨hadm2, hL2⟩ := hsup pr2 hm2
  obtain ⟨_, _, hfd3_1⟩ := fd_cube_Z1 pr1.1 hadm1 hL1 hsat1
  obtain ⟨_, _, hfd3_2⟩ := fd_cube_Z2 pr2.1 hadm2 hL2 hsat2
  have hne : pr1 ≠ pr2 := by
    intro h12
    rw [h12] at hsat1
    exact offHit_false pr2.1 ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat1 hsat2
      (termSat_off_false pr2.1 hadm2)
  have hbound := wLambda_two_members lam fdZ3 pr1 pr2 hm1 hm2 hne hfd3_1 hfd3_2
  omega

/-- **THE §7 ANATOMY (charge certificate)**: the §7 instance admits NO
charge certificate — the same multiplicity obstruction (every tight cube
over 0011 or 0101 covers the demotee 0111 at weight 3, and the two
covering members are distinct, so Λ(0111) ≥ 2 > 1). -/
theorem gwNoChargeCert : ¬ ∃ lam : List (List Lit × Nat),
    lpChargeCert ceOff gwWps 4 ceP lam := by
  rintro ⟨lam, hsup, hlam, _⟩
  have hΛ1 : wLambda lam ceZ1 = 1 := hlam ceZ1 (by simp [gwWps])
  have hΛ2 : wLambda lam ceZ2 = 1 := hlam ceZ2 (by simp [gwWps])
  have hΛ3 : wLambda lam fdZ3 = 1 := hlam fdZ3 (by simp [gwWps])
  obtain ⟨pr1, hm1, hsat1, hw1⟩ := wLambda_pos_member lam ceZ1 (by omega)
  obtain ⟨pr2, hm2, hsat2, hw2⟩ := wLambda_pos_member lam ceZ2 (by omega)
  obtain ⟨hadm1, hL1⟩ := hsup pr1 hm1
  obtain ⟨hadm2, hL2⟩ := hsup pr2 hm2
  obtain ⟨_, _, _, hfd3_1⟩ := gw_cube_Z1 pr1.1 hadm1 hL1 hsat1
  obtain ⟨_, _, _, hfd3_2⟩ := gw_cube_Z2 pr2.1 hadm2 hL2 hsat2
  have hne : pr1 ≠ pr2 := by
    intro h12
    rw [h12] at hsat1
    exact offHit_false pr2.1 ceZ1 ceZ2 ceO1 ceO1_mem inter12 hsat1 hsat2
      (termSat_off_false pr2.1 hadm2)
  have hbound := wLambda_two_members lam fdZ3 pr1 pr2 hm1 hm2 hne hfd3_1 hfd3_2
  omega

end Dual

