import LeanReceipts.Block2
import Mathlib.Tactic

open Dual

/-!
# ScratchCouplingRelaxed — the coupling-relaxed premise question's Lean pricing

THE QUEUED QUESTION (the record's (12,10) coupling wall): the exact-cover
charge certificate's extraction (`farkas_exact_cover` via
`lpOpt_extract_chargeCertQ`) demands Lambda == 1 on support UNION {p}; at
the banked (12,10) failing p = 101100000100 the support rows force the
three pairing-triangle classes to total 3/2 and every tight cube in those
classes covers p, so Lambda(p) = 3/2 is FORCED and the exact p-unit is
unreachable — the wall.

THE COUPLING-RELAXED PREMISE: the p-unit as an INEQUALITY (1 <= Lambda(p))
instead of an equality. The consumption side already has this shape:
`certificate_mass_netQ` takes `hpunit : 1 <= wLambdaQ lamQ p`. The relaxed
form is strictly weaker than the Q-optimality route (the extraction
delivers Lambda(p) = 1 >= 1), and at the failing p it is SATISFIED by the
banked support-side certificate (Lambda(p) = 3/2, cap*Sum lambda = 21 = M,
tight, exact cover on the support) — the coupling that broke the exact
form is exactly the over-satisfaction the inequality form absorbs.

No P vs NP claim. Filter language only.
-/

set_option maxHeartbeats 100000000

/-- **THE COUPLING-RELAXED PREMISE** (the Q charge certificate, handed
directly — no LP-optimality quantifier, no Farkas extraction): nonneg,
admissible, tight-where-positive members; Lambda = 1 EXACTLY on the
support; the p-unit as an INEQUALITY. The mass identity
`cap * wTotalQ lamQ = dualMass wps` is deliberately NOT a hypothesis: it
is derivable from the tightness + the support clause (the same
interchange chain `lpOpt_extract_chargeCertQ` runs), and the banked
support-side certificate at (12,10) satisfies it anyway
(`lpq_nonvacuity.json`: cap_times_sum_lam = 21 = M). -/
def chargeCertQ (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (lamQ : List (List Lit × ℚ)) : Prop :=
  (∀ pr ∈ lamQ, 0 ≤ pr.2 ∧ admissible pr.1 off = true ∧
    (0 < pr.2 → loadW pr.1 wps = cap)) ∧
  (∀ x ∈ wps, wLambdaQ lamQ x.1 = 1) ∧
  (1 ≤ wLambdaQ lamQ p)

/-- **THE COUPLING-RELAXED STALL THEOREM**: the certificate handed
directly closes the stall condition — `certificate_mass_netQ` consumes it
verbatim (the proof body of `stall_failure_explained_lp_Q` with the
Farkas extraction replaced by the hypothesis). THE WALL'S CLOSURE SHAPE:
the premise is per-instance at the witness's own p, exactly the
consumption form the unbundle resolved (run 491). -/
theorem stall_failure_explained_chargeCertQ (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (lamQ : List (List Lit × ℚ))
    (hcap : 1 ≤ cap)
    (hcert : chargeCertQ off wps cap p lamQ) :
    stallCond off wps cap p := by
  obtain ⟨hsup, hlam, hpunit⟩ := hcert
  unfold stallCond
  rintro ⟨demote, promote, hdisj, hnet, hcov, hslack⟩
  have hmass := certificate_mass_netQ off wps cap p demote promote lamQ hcap
    hdisj hcov hslack hsup hlam hpunit
  omega

/-- **THE STRICT-WEAKENING PACKAGE** (the Q-optimality route implies the
relaxed certificate exists — the extraction's Lambda(p) = 1 satisfies the
inequality form; the converse fails at the banked (12,10) failing p, so
the relaxation is genuine): -/
theorem chargeCertQ_of_lpQOptimal (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool)
    (hcap : 1 ≤ cap)
    (hfeas : ∀ t : List Lit, admissible t off = true → loadW t wps ≤ cap)
    (hno : lpQOptimal off wps cap p) :
    ∃ lamQ : List (List Lit × ℚ), chargeCertQ off wps cap p lamQ := by
  obtain ⟨lamQ, hsup, hlam, _⟩ :=
    lpOpt_extract_chargeCertQ off wps cap p hcap hfeas hno
  refine ⟨lamQ, hsup, fun x hx => hlam x.1 (Or.inr ?_), le_of_eq (hlam p (Or.inl rfl)).symm⟩
  exact List.mem_map_of_mem (f := Prod.fst) hx
